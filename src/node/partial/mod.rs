use crate::block::{Aggregate, Block, Height, WHash, Work};
use anyhow::{Context, Ok, Result, bail, ensure};
use std::{
    collections::{HashMap, HashSet},
    ops::Deref,
};

/// Part of the right-to-left-flowing strand,
/// with a right-hand parent part of the strand.
/// This strand is the Nakamoto chain.
struct LeftBlockMetadata {
    /// None at oldest known block.
    parent: WHash,
    block: Block,
    aggregates: Aggregate,
    children: HashSet<WHash>,
    /// None if block isn't the intersection.
    /// Some variant carries entire right strand till next intersection.
    right_strand: Option<Vec<WHash>>,
    /// Both strands last intersected here for the chain this block is in.
    last_intersection: WHash,
}

/// Part of the left-to-right-flowing strand,
/// with a left-hand parent part of the strand.
struct RightBlockMetadata {
    block: Block,
    aggregates: Aggregate,
    last_intersection: WHash,
}

struct PartStore {
    chain_start: WHash,
    left_blocks: HashMap<WHash, LeftBlockMetadata>,
    right_blocks: HashMap<WHash, RightBlockMetadata>,
    /// Sorted by work done, ascending.
    tips: Vec<WHash>,
    /// Genesis doesn't start with an interection block.
    /// No LeftBlockMetaData has this in `right_strand`, it must be stored independently.
    genesis_right_segment: Vec<WHash>,
}

impl PartStore {
    /// `left_strand` and `right_strand` must begin at genesis and end at the same block,
    /// at their first intersection.
    fn new(left_strand: Vec<Block>, right_strand: Vec<Block>) -> Result<Self> {
        ensure!(
            left_strand.last().context("Left strand is empty")?
                == right_strand.last().context("Right strand is empty")?,
            "Malformed arguments"
        );

        let len = left_strand.len();
        let hashes: Vec<WHash> = left_strand
            .iter()
            .map(|b| b.hash())
            .collect::<Result<Vec<_>>>()?;

        let mut left_blocks = HashMap::new();

        for (i, block) in left_strand.into_iter().enumerate() {
            if i == 0 {
                left_blocks.insert(
                    hashes[0],
                    LeftBlockMetadata {
                        parent: block.header.ancestry[0].context("Bad genesis")?,
                        aggregates: Aggregate::all(&block),
                        children: HashSet::from([hashes[0]]),
                        right_strand: None,
                        last_intersection: WHash::default(),
                        block,
                    },
                );
            } else if i == len - 1 {
                left_blocks.insert(
                    hashes[len - 1],
                    LeftBlockMetadata {
                        parent: block.header.ancestry[0].context("Bad genesis")?,
                        aggregates: Aggregate::all(&block),
                        children: HashSet::new(),
                        right_strand: Some(vec![]),
                        last_intersection: hashes[len - 1],
                        block,
                    },
                );
            } else {
                left_blocks.insert(
                    hashes[i],
                    LeftBlockMetadata {
                        parent: block.header.ancestry[0].context("Bad genesis")?,
                        aggregates: Aggregate::all(&block),
                        children: HashSet::from([hashes[i + 1]]),
                        right_strand: None,
                        last_intersection: WHash::default(),
                        block,
                    },
                );
            }
        }

        let mut right_blocks = HashMap::new();
        let mut genesis_right_segment = vec![];
        for i in right_strand {
            genesis_right_segment.push(i.hash()?);
            let aggregates = Aggregate::all(&i);
            right_blocks.insert(
                i.hash()?,
                RightBlockMetadata {
                    block: i,
                    last_intersection: WHash::default(),
                    aggregates,
                },
            );
        }

        anyhow::Ok(Self {
            chain_start: hashes[0],
            tips: vec![hashes[len - 1]],
            left_blocks,
            right_blocks,
            genesis_right_segment,
        })
    }

    fn attach(&mut self, block: Block) -> Result<()> {
        let [Some(l), None, Some(r)] = block.header.ancestry else {
            unimplemented!("Elasticity not supported yet")
        };

        match (self.right_blocks.get(&l), self.left_blocks.get(&r)) {
            // Left-flowing strand
            (None, Some(right_parent)) => {
                self.tips.insert(
                    self.tips
                        .binary_search_by_key(&block.header.height, |block| {
                            self.left_blocks
                                .get(block)
                                .expect("Bad DAG")
                                .block
                                .header
                                .height
                        })
                        .unwrap_or_else(|e| e),
                    block.hash()?,
                );

                if let Some(i) = self.tips.iter().position(|&b| b == r) {
                    self.tips.remove(i);
                }

                let aggregates = Aggregate::all(&block);
                self.left_blocks.insert(
                    block.hash()?,
                    LeftBlockMetadata {
                        parent: r,
                        block,
                        aggregates,
                        children: HashSet::new(),
                        right_strand: None,
                        last_intersection: right_parent.last_intersection,
                    },
                );
            }
            // Right-flowing strand
            (Some(left_parent), None) => {
                // Attach block to the rightward strand emanating from the last intersection.
                // The left parent (l) is already in that strand;
                // we insert the new block immediately after it.
                let v = self
                    .left_blocks
                    .get_mut(&left_parent.last_intersection)
                    .and_then(|intersection| intersection.right_strand.as_mut())
                    .expect("Bad DAG");
                if let Some(pos) = v.iter().position(|&p| p == l) {
                    v.insert(pos + 1, block.hash()?)
                } else {
                    panic!("Bad DAG")
                }
            }
            // Intersection Block

            // Ensure this isn't confused with a child of the first children of the intersection,
            // since that's technically part of the Saros.
            // Verify when implementing elasticity.
            (Some(_left_parent), Some(right_parent)) => {
                self.tips.insert(
                    self.tips
                        .binary_search_by_key(&block.header.height, |block| {
                            self.left_blocks
                                .get(block)
                                .expect("Bad DAG")
                                .block
                                .header
                                .height
                        })
                        .unwrap_or_else(|e| e),
                    block.hash()?,
                );

                if let Some(i) = self.tips.iter().position(|&b| b == r) {
                    self.tips.remove(i);
                }

                let aggregates = Aggregate::all(&block);
                self.left_blocks.insert(
                    block.hash()?,
                    LeftBlockMetadata {
                        parent: r,
                        block,
                        aggregates,
                        children: HashSet::new(),
                        right_strand: Some(vec![]),
                        last_intersection: right_parent.last_intersection,
                    },
                );
            }
            (None, None) => {
                bail!("No blocks in ancestry are stored.")
            }
        }
        Ok(())
    }

    fn walk_up_left(&self, from: WHash) -> Result<impl Iterator<Item = WHash>> {
        anyhow::Ok(std::iter::successors(
            Some(self.left_blocks.get(&from).context("Bad arguments")?.parent),
            |i| self.left_blocks.get(i).map(|block| block.parent),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type TestContext = Result<(Block, Block, PartStore)>;

    /// Creates a minimal PartStore with genesis A and intersection D.
    /// left_strand = [A, D], right_strand = [A, D].
    fn init_test_state() -> TestContext {
        // Genesis block A — ancestry[0] must be Some for PartStore::new()
        let mut a = Block::default();
        a.header.ancestry = [Some(WHash::default()), None, None];
        let a_hash = a.hash()?;

        // Intersection block D — both strands meet here.
        let mut d = Block::default();
        d.header.nonce = 1;
        d.header.ancestry = [Some(a_hash), None, Some(a_hash)];

        let left_strand = vec![a.clone(), d.clone()];
        let right_strand = vec![a.clone(), d.clone()];
        let store = PartStore::new(left_strand, right_strand)?;

        Ok((a, d, store))
    }

    // -----------------------------------------------------------------------
    // PartStore::new
    // -----------------------------------------------------------------------

    /// Basic construction with minimal valid strands.
    #[test]
    fn test_new_basic() {
        let (a, d, store) = init_test_state().expect("Bad test state");
        let a_hash = a.hash().expect("Bad genesis");
        let d_hash = d.hash().expect("Bad intersection");

        // chain_start is genesis
        assert_eq!(store.chain_start, a_hash);
        // tips are just the intersection
        assert_eq!(store.tips, vec![d_hash]);

        // Both genesis and intersection appear in left_blocks
        assert!(store.left_blocks.contains_key(&a_hash));
        assert!(store.left_blocks.contains_key(&d_hash));
        // Both appear in right_blocks
        assert!(store.right_blocks.contains_key(&a_hash));
        assert!(store.right_blocks.contains_key(&d_hash));

        // Genesis → no right_strand, default last_intersection
        let a_meta = store.left_blocks.get(&a_hash).expect("A missing");
        assert!(a_meta.right_strand.is_none());
        assert_eq!(a_meta.last_intersection, WHash::default());

        // Intersection → empty right_strand, self-referencing last_intersection
        let d_meta = store.left_blocks.get(&d_hash).expect("D missing");
        assert_eq!(d_meta.right_strand, Some(vec![]));
        assert_eq!(d_meta.last_intersection, d_hash);

        // genesis_right_segment contains both A and D
        assert_eq!(store.genesis_right_segment, vec![a_hash, d_hash]);
    }

    /// Construction with intermediate blocks in both strands.
    #[test]
    fn test_new_with_intermediates() {
        let mut a = Block::default();
        a.header.ancestry = [Some(WHash::default()), None, None];
        let a_hash = a.hash().expect("Bad genesis");

        // Left-strand intermediate
        let mut l1 = Block::default();
        l1.header.nonce = 1;
        l1.header.ancestry = [Some(a_hash), None, None];
        let l1_hash = l1.hash().expect("Bad L1");

        // Right-strand intermediate
        let mut r1 = Block::default();
        r1.header.nonce = 2;
        let r1_hash = r1.hash().expect("Bad R1");

        // Intersection
        let mut d = Block::default();
        d.header.nonce = 3;
        d.header.ancestry = [Some(l1_hash), None, Some(r1_hash)];
        let d_hash = d.hash().expect("Bad intersection");

        let left_strand = vec![a.clone(), l1, d.clone()];
        let right_strand = vec![a.clone(), r1, d.clone()];
        let store = PartStore::new(left_strand, right_strand).expect("new() failed");

        // All blocks present
        assert!(store.left_blocks.contains_key(&a_hash));
        assert!(store.left_blocks.contains_key(&l1_hash));
        assert!(store.left_blocks.contains_key(&d_hash));
        assert!(store.right_blocks.contains_key(&a_hash));
        assert!(store.right_blocks.contains_key(&r1_hash));
        assert!(store.right_blocks.contains_key(&d_hash));

        // L1's child in the left strand points to D
        let l1_meta = store.left_blocks.get(&l1_hash).expect("L1 missing");
        assert!(l1_meta.children.contains(&d_hash));

        // Tips point to the intersection
        assert_eq!(store.tips, vec![d_hash]);
    }

    /// new() rejects strands that don't end at the same block.
    #[test]
    fn test_new_mismatch() {
        let a = Block::default();
        let mut b = Block::default();
        b.header.nonce = 1;

        assert!(PartStore::new(vec![a], vec![b]).is_err());
    }

    /// new() rejects empty strands.
    #[test]
    fn test_new_empty() {
        assert!(PartStore::new(vec![], vec![]).is_err());
    }

    // -----------------------------------------------------------------------
    // PartStore::attach — left-strand extension
    // -----------------------------------------------------------------------

    /// Extending the left (Nakamoto) strand from the intersection.
    ///
    /// A left-flowing block has its *right* parent (`ancestry[2]`) in
    /// `left_blocks` and its *left* parent (`ancestry[0]`) *not* in
    /// `right_blocks`.
    #[test]
    fn test_attach_left_extension() {
        let (a, d, mut store) = init_test_state().expect("Bad test state");
        let a_hash = a.hash().expect("Bad genesis");
        let d_hash = d.hash().expect("Bad intersection");

        // Block E extends the left strand from D.
        let mut e = Block::default();
        e.header.nonce = 2;
        e.header.height = 1;
        e.header.timestamp = 1.into();
        e.header.ancestry = [Some(WHash::default()), None, Some(d_hash)];

        assert!(store.attach(e.clone()).is_ok());
        let e_hash = e.hash().expect("Bad block E");

        // E resides in left_blocks only
        assert!(store.left_blocks.contains_key(&e_hash));
        assert!(!store.right_blocks.contains_key(&e_hash));

        // E's parent in the left strand is D (the right parent from ancestry)
        let e_meta = store.left_blocks.get(&e_hash).expect("E missing");
        assert_eq!(e_meta.parent, d_hash);

        // E inherits the last_intersection from the right parent (D)
        assert_eq!(e_meta.last_intersection, d_hash);

        // Tips updated: E replaces D
        assert!(store.tips.contains(&e_hash));
        assert!(!store.tips.contains(&d_hash));
    }

    // -----------------------------------------------------------------------
    // PartStore::attach — intersection
    // -----------------------------------------------------------------------

    /// Creating a new intersection block after extending the left strand.
    ///
    /// An intersection has its left parent (`ancestry[0]`) in `right_blocks`
    /// **and** its right parent (`ancestry[2]`) in `left_blocks`.
    #[test]
    fn test_attach_intersection() {
        let (a, d, mut store) = init_test_state().expect("Bad test state");
        let a_hash = a.hash().expect("Bad genesis");
        let d_hash = d.hash().expect("Bad intersection");

        // First extend the left strand
        let mut e = Block::default();
        e.header.nonce = 2;
        e.header.height = 1;
        e.header.timestamp = 1.into();
        e.header.ancestry = [Some(WHash::default()), None, Some(d_hash)];
        store.attach(e.clone()).expect("Left extension failed");
        let e_hash = e.hash().expect("Bad block E");

        // Intersection F joins A (right_blocks) and E (left_blocks)
        let mut f = Block::default();
        f.header.nonce = 3;
        f.header.height = 1;
        f.header.timestamp = 2.into();
        f.header.ancestry = [Some(a_hash), None, Some(e_hash)];

        assert!(store.attach(f.clone()).is_ok());
        let f_hash = f.hash().expect("Bad block F");

        // F is in left_blocks
        assert!(store.left_blocks.contains_key(&f_hash));

        // F's parent is its right parent (E)
        let f_meta = store.left_blocks.get(&f_hash).expect("F missing");
        assert_eq!(f_meta.parent, e_hash);

        // F is an intersection block → empty right_strand
        assert_eq!(f_meta.right_strand, Some(vec![]));

        // F inherits last_intersection from E (which was D)
        assert_eq!(f_meta.last_intersection, d_hash);

        // Tips updated: F replaces E
        assert!(store.tips.contains(&f_hash));
        assert!(!store.tips.contains(&e_hash));
    }

    // -----------------------------------------------------------------------
    // PartStore::attach — errors
    // -----------------------------------------------------------------------

    /// Attaching a block whose parents are entirely unknown.
    #[test]
    fn test_attach_unknown() {
        let (_a, _d, mut store) = init_test_state().expect("Bad test state");

        let mut orphan = Block::default();
        orphan.header.nonce = 99;
        orphan.header.height = 1;
        orphan.header.ancestry = [Some(WHash::default()), None, Some(WHash::default())];

        assert!(store.attach(orphan).is_err());
    }

    // -----------------------------------------------------------------------
    // walk_up_left
    // -----------------------------------------------------------------------

    /// Walking up the left strand follows the `parent` chain.
    #[test]
    fn test_walk_up_left() {
        let (a, d, store) = init_test_state().expect("Bad test state");
        let a_hash = a.hash().expect("Bad genesis");
        let d_hash = d.hash().expect("Bad intersection");

        // D's parent is A (from ancestry[0] in new())
        let ancestors: Vec<WHash> = store
            .walk_up_left(d_hash)
            .expect("walk_up_left failed")
            .collect();

        assert!(!ancestors.is_empty());
        assert_eq!(ancestors[0], a_hash);
    }

    /// Walking up from a block not in left_blocks fails.
    #[test]
    fn test_walk_up_left_unknown() {
        let (_a, _d, store) = init_test_state().expect("Bad test state");

        assert!(store.walk_up_left(WHash::default()).is_err());
    }

    /// Walking up after a left-strand extension follows the extended chain.
    #[test]
    fn test_walk_up_left_extended() {
        let (a, d, mut store) = init_test_state().expect("Bad test state");
        let a_hash = a.hash().expect("Bad genesis");
        let d_hash = d.hash().expect("Bad intersection");

        // Extend left strand
        let mut e = Block::default();
        e.header.nonce = 2;
        e.header.height = 1;
        e.header.timestamp = 1.into();
        e.header.ancestry = [Some(WHash::default()), None, Some(d_hash)];
        store.attach(e.clone()).expect("Left extension failed");
        let e_hash = e.hash().expect("Bad block E");

        // walk_up_left(E) should yield: D → A → WHash::default()
        let ancestors: Vec<WHash> = store
            .walk_up_left(e_hash)
            .expect("walk_up_left failed")
            .collect();

        assert_eq!(ancestors.len(), 3);
        assert_eq!(ancestors[0], d_hash);
        assert_eq!(ancestors[1], a_hash);
        assert_eq!(ancestors[2], WHash::default());
    }
}

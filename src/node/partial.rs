use crate::{
    block::{Aggregate, Block},
    hash::zero_hash,
};
use anyhow::{Context, Ok, Result, bail, ensure};
use blake3::Hash;
use std::collections::{HashMap, HashSet};

/// Part of the right-to-left-flowing strand,
/// with a right-hand parent part of the strand.
/// This strand is the Nakamoto chain.
struct LeftBlockMetadata {
    /// None at oldest known block.
    parent: Hash,
    block: Block,
    aggregates: Aggregate,
    children: HashSet<Hash>,
    /// None if block isn't the intersection.
    /// Some variant carries entire right strand till next intersection.
    right_strand: Option<Vec<Hash>>,
    /// Both strands last intersected here for the chain this block is in.
    last_intersection: Hash,
}

/// Part of the left-to-right-flowing strand,
/// with a left-hand parent part of the strand.
struct RightBlockMetadata {
    block: Block,
    aggregates: Aggregate,
    last_intersection: Hash,
}

struct PartStore {
    chain_start: Hash,
    left_blocks: HashMap<Hash, LeftBlockMetadata>,
    right_blocks: HashMap<Hash, RightBlockMetadata>,
    /// Sorted by height, ascending.
    tips: Vec<Hash>,
    /// Genesis doesn't start with an interection block.
    /// No LeftBlockMetaData has this in `right_strand`, it must be stored independently.
    genesis_right_segment: Vec<Hash>,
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
        let hashes: Vec<Hash> = left_strand
            .iter()
            .map(|b| b.hash())
            .collect::<Result<Vec<_>>>()?;

        let mut left_blocks = HashMap::new();

        for (i, block) in left_strand.into_iter().enumerate() {
            if i == 0 {
                left_blocks.insert(
                    hashes[0],
                    LeftBlockMetadata {
                        parent: block.header.ancestry[0],
                        aggregates: Aggregate::all(&block),
                        children: HashSet::from([hashes[0]]),
                        right_strand: None,
                        last_intersection: zero_hash(),
                        block,
                    },
                );
            } else if i == len - 1 {
                left_blocks.insert(
                    hashes[len - 1],
                    LeftBlockMetadata {
                        parent: block.header.ancestry[0],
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
                        parent: block.header.ancestry[0],
                        aggregates: Aggregate::all(&block),
                        children: HashSet::from([hashes[i + 1]]),
                        right_strand: None,
                        last_intersection: zero_hash(),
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
                    last_intersection: zero_hash(),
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
        let [l, r] = block.header.ancestry;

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

    fn walk_up_left(&self, from: Hash) -> Result<impl Iterator<Item = Hash>> {
        anyhow::Ok(std::iter::successors(
            Some(self.left_blocks.get(&from).context("Bad arguments")?.parent),
            |i| self.left_blocks.get(i).map(|block| block.parent),
        ))
    }
}

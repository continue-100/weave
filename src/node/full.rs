use crate::{
    block::{Aggregate, Block, EpochDetails, Height},
    node::Chirality,
};
use anyhow::{Context, Ok, Result, ensure};
use blake3::Hash;
use petgraph::{Direction, stable_graph::StableDiGraph, visit::EdgeRef};
use std::{
    collections::{HashMap, HashSet},
    fmt::{Debug, Formatter},
};

#[derive(Clone)]
pub struct BlockMetadata {
    pub node: petgraph::graph::NodeIndex,
    pub block: Block,
    /// Sum of Transaction Kernel's in this block
    pub aggregates: Aggregate,
}

pub fn get_block_metadata(
    set: &HashMap<Hash, BlockMetadata>,
    hash: Hash,
) -> Result<&BlockMetadata> {
    set.get(&hash).context(format!("Block {} not found.", hash))
}

impl Debug for BlockMetadata {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Metadata")
            .field("Block", &self.block.hash())
            .field("Node", &self.node)
            .finish()
    }
}

pub struct FullStore {
    start: Height,
    dag: StableDiGraph<Hash, Chirality>,
    set: HashMap<Hash, BlockMetadata>,
    current_epoch: EpochDetails,
}

/// The full node has a block store with the complete DLT DAG, ensuring any transition keeps it well-formed
impl FullStore {
    fn genesis_attach(&mut self, block: Block) -> Result<()> {
        block.verify_authority(&self.current_epoch.authority)?;
        let hash = block.hash()?;
        let node = self.dag.add_node(hash);
        let aggregates = Aggregate::all(&block);
        self.set.insert(
            hash,
            BlockMetadata {
                node,
                block,
                aggregates,
            },
        );
        Ok(())
    }

    /// To be called when a block and all its parents are discovered as part of the graph
    /// Constructs and inserts BlockMetadata for provided block.
    fn attach(&mut self, block: Block) -> Result<()> {
        block.verify_authority(&self.current_epoch.authority)?;
        let hash = block.hash()?;
        ensure!(
            !self.set.contains_key(&hash),
            "Block {} already attached.",
            hash
        );

        let [l, r] = block.header.ancestry;

        let l = get_block_metadata(&self.set, l)?.node;
        let r = get_block_metadata(&self.set, r)?.node;

        ensure!(
            (!self
                .dag
                .edges_directed(l, Direction::Outgoing)
                .any(|edge| *edge.weight() == Chirality::Right))
                && (!self
                    .dag
                    .edges_directed(r, Direction::Outgoing)
                    .any(|edge| *edge.weight() == Chirality::Left)),
            "Rival block already attached for parent ancestry"
        );

        let node = self.dag.add_node(hash);
        self.dag.add_edge(l, node, Chirality::Right);
        self.dag.add_edge(r, node, Chirality::Left);

        let aggregates = Aggregate::all(&block);
        let meta = BlockMetadata {
            node,
            block,
            aggregates,
        };
        self.set.insert(hash, meta);

        Ok(())
    }

    fn new(init_block: Block) -> Result<Self> {
        let mut dag = StableDiGraph::new();
        let hash = init_block.hash()?;
        let node = dag.add_node(hash);
        let mut set = HashMap::new();
        let current_epoch = init_block
            .header
            .epoch
            .context("`init_block` must be epochal")?;
        init_block.verify_authority(&current_epoch.authority)?;
        let start = init_block.header.height;
        let aggregates = Aggregate::all(&init_block);
        set.insert(
            hash,
            BlockMetadata {
                node,
                block: init_block,
                aggregates,
            },
        );
        Ok(Self {
            start,
            dag,
            set,
            current_epoch,
        })
    }

    fn walk<'a, F, const PARENTS: bool>(
        &'a self,
        block: Hash,
        mut update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<Hash>>> + 'a>
    where
        F: FnMut(&mut HashSet<Hash>) -> Result<()> + 'a,
    {
        let mut state = Some(HashSet::from([block]));
        Ok(std::iter::from_fn(move || match state.take() {
            Some(mut current) => {
                if let Err(e) = update_set(&mut current) {
                    return Some(Err(e));
                }

                let mut next = HashSet::new();
                for hash in &current {
                    match get_block_metadata(&self.set, *hash) {
                        Result::Ok(meta) => {
                            for edge in self.dag.edges_directed(
                                meta.node,
                                if PARENTS {
                                    Direction::Incoming
                                } else {
                                    Direction::Outgoing
                                },
                            ) {
                                next.insert(
                                    self.dag[if PARENTS {
                                        edge.source()
                                    } else {
                                        edge.target()
                                    }],
                                );
                            }
                        }

                        Err(e) => return Some(Err(e)),
                    }
                }

                if !next.is_empty() {
                    state = Some(next);
                }

                Some(Ok(current))
            }
            None => None,
        }))
    }

    /// Returns a iterator of HashSets with all parent's WHash of the block supplied.
    /// Parent set can be modified each iteration.
    //       [child]       // argument, iter 0
    //        /    \
    //       p1    p2       // iter 1: [p1, p2]
    //      /  \  /  \
    //     p3   p4   p5     // iter 2: [p3, p4, p5]
    //  ...  ...  ...  ...
    //  p(n-2) p(n-1) p(n)  // iter i
    fn walk_up<'a, F>(
        &'a self,
        block: Hash,
        update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<Hash>>> + 'a>
    where
        F: FnMut(&mut HashSet<Hash>) -> Result<()> + 'a,
    {
        self.walk::<_, true>(block, update_set)
    }

    /// Returns a iterator of HashSets with all children's WHash of the block supplied.
    /// Children can be modified each iteration.
    //       [parent]       // argument, iter 0
    //        /    \
    //       c1    c2       // iter 1: [c1, c2]
    //      /  \  /  \
    //     c3   c4   c5     // iter 2: [c3, c4, c5]
    //  ...  ...  ...  ...
    //  c(n-2) c(n-1) c(n)  // iter i
    fn walk_down<'a, F>(
        &'a self,
        block: Hash,
        update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<Hash>>> + 'a>
    where
        F: FnMut(&mut HashSet<Hash>) -> Result<()> + 'a,
    {
        self.walk::<_, false>(block, update_set)
    }
}

impl Debug for FullStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", petgraph::dot::Dot::new(&self.dag))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::block::AuthorityKey;
    use ed25519_dalek::SigningKey;

    type TestContext = Result<(
        SigningKey,
        Block,
        Block,
        Block,
        Block,
        Block,
        Block,
        FullStore,
    )>;

    fn init_test_state() -> TestContext {
        let authority = SigningKey::from_bytes(&[1u8; 32]);

        let mut a = Block::default();
        // Ensure genesis block is epochal for initialization in tests.
        a.header.epoch = Some(EpochDetails {
            authority: AuthorityKey::from(authority.verifying_key()),
            ..Default::default()
        });
        a.sign(&authority)?;

        let mut b = Block::default();
        b.header.timestamp = 1.into();
        b.sign(&authority)?;

        let mut c = Block::default();
        c.header.timestamp = 2.into();
        c.sign(&authority)?;

        let mut store = FullStore::new(a.clone()).expect("BlockStore init");

        store.genesis_attach(b.clone())?;
        store.genesis_attach(c.clone())?;

        let mut child_ab = Block::default();
        child_ab.header.height = 1;
        child_ab.header.timestamp = 1.into();
        child_ab.header.ancestry = [a.hash()?, b.hash()?];
        child_ab.sign(&authority)?;

        assert!(store.attach(child_ab.clone()).is_ok());

        let mut child_bc = Block::default();
        child_bc.header.height = 1;
        child_bc.header.timestamp = 1.into();
        child_bc.header.ancestry = [b.hash()?, c.hash()?];
        child_bc.sign(&authority)?;

        assert!(store.attach(child_bc.clone()).is_ok());

        let mut child_ca = Block::default();
        child_ca.header.height = 1;
        child_ca.header.timestamp = 1.into();
        child_ca.header.ancestry = [c.hash()?, a.hash()?];
        child_ca.sign(&authority)?;

        assert!(store.attach(child_ca.clone()).is_ok());

        Ok((authority, a, b, c, child_ab, child_bc, child_ca, store))
    }

    /// Forms DAG with one ring and rejects a competing grandchild.
    #[test]
    fn dag() {
        let (authority, _a, _b, _c, child_ab, child_bc, _child_ca, mut store) =
            init_test_state().expect("Bad test state");

        let mut grandchild = Block::default();
        grandchild.header.height = 1;
        grandchild.header.timestamp = 1.into();
        grandchild.header.ancestry = [
            child_ab.hash().expect("Wrong child_ab"),
            child_bc.hash().expect("Wrong child_bc"),
        ];
        grandchild
            .sign(&authority)
            .expect("Signing grandchild failed");
        dbg!(petgraph::dot::Dot::new(&store.dag));
        assert!(store.attach(grandchild.clone()).is_ok());

        let mut forkchild = Block::default();
        forkchild.header.height = 1;
        forkchild.header.timestamp = 2.into();
        forkchild.header.ancestry = [
            child_ab.hash().expect("Wrong child_ab"),
            child_bc.hash().expect("Wrong child_bc"),
        ];
        forkchild
            .sign(&authority)
            .expect("Signing forkchild failed");
        assert!(store.attach(forkchild).is_err());

        dbg!(
            store
                .walk_up(grandchild.hash().expect("Wrong grandchild"), |_| Ok(()))
                .expect("broken DAG")
                .collect::<Vec<_>>(),
            "--- DOT part_dag ---\n",
            &store
        );
    }

    #[test]
    fn rejects_invalid_authority() {
        let (authority, _a, _b, _c, child_ab, child_bc, _child_ca, mut store) =
            init_test_state().expect("Bad test state");
        let impostor = SigningKey::from_bytes(&[2u8; 32]);

        let mut block = Block::default();
        block.header.height = 2;
        block.header.timestamp = 3.into();
        block.header.ancestry = [
            child_ab.hash().expect("Wrong child_ab"),
            child_bc.hash().expect("Wrong child_bc"),
        ];

        // Unsigned block is rejected.
        assert!(store.attach(block.clone()).is_err());

        // Block signed by a different key is rejected.
        block.sign(&impostor).expect("Signing failed");
        assert!(store.attach(block.clone()).is_err());

        // Tampering after valid signing invalidates the signature.
        block.sign(&authority).expect("Signing failed");
        block.header.timestamp = 4.into();
        assert!(store.attach(block).is_err());
    }
}

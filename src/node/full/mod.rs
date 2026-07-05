use crate::{
    block::{Aggregate, Block, EpochDetails, Height, WHash, Work},
    node::{EData, LateralDirection},
};
use anyhow::{Context, Ok, Result, bail};
use petgraph::{Direction, stable_graph::StableDiGraph, visit::EdgeRef};
use std::{
    collections::{HashMap, HashSet},
    fmt::{Debug, Formatter},
};

#[derive(Clone)]
pub struct BlockMetadata {
    pub node: petgraph::graph::NodeIndex,
    pub block: Block,
    pub work: Work,
    /// Sum of Transaction Kernel's in this block
    pub aggregates: Aggregate,
}

pub fn get_block_metadata(
    set: &HashMap<WHash, BlockMetadata>,
    work_hash: WHash,
) -> Result<&BlockMetadata> {
    set.get(&work_hash)
        .context(format!("Block {} not found.", work_hash))
}

impl Debug for BlockMetadata {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Metadata")
            .field("Block", &WHash::new(&self.block))
            .field("Node", &self.node)
            .finish()
    }
}

pub struct FullStore {
    start: Height,
    dag: StableDiGraph<WHash, EData>,
    set: HashMap<WHash, BlockMetadata>,
    current_epoch: EpochDetails,
}

/// The full node has a block store with the complete DLT DAG, ensuring any transition keeps it well-formed
impl FullStore {
    fn genesis_attach(&mut self, block: Block) {
        let hash = block.hash().expect("Malformed Genesis");
        let node = self.dag.add_node(hash);
        let aggregates = Aggregate::all(&block);
        self.set.insert(
            hash,
            BlockMetadata {
                work: Work::MAX,
                node,
                block,
                aggregates,
            },
        );
    }

    /// To be called when a block and all its parents are discovered as part of the graph
    /// Constructs and inserts BlockMetadata for provided block.
    fn attach(&mut self, block: Block, work: Work) -> Result<()> {
        let hash = block.hash()?;
        let node = self.dag.add_node(hash);
        let aggregates = Aggregate::all(&block);

        let [Some(l), None, Some(r)] = block.header.ancestry else {
            todo!("Elasticity not supported yet")
        };

        let l_meta = get_block_metadata(&self.set, l)?;
        let r_meta = get_block_metadata(&self.set, r)?;

        macro_rules! make_edges {
            ($active:literal) => {{
                self.dag.add_edge(
                    l_meta.node,
                    node,
                    EData {
                        active: $active,
                        direction: LateralDirection::Right,
                    },
                );
                self.dag.add_edge(
                    r_meta.node,
                    node,
                    EData {
                        active: $active,
                        direction: LateralDirection::Left,
                    },
                );
            }};
        }

        match [
            self.dag
                .edges_directed(l_meta.node, Direction::Outgoing)
                .find(|edge_l| {
                    edge_l.weight().active && edge_l.weight().direction == LateralDirection::Right
                }),
            self.dag
                .edges_directed(r_meta.node, Direction::Outgoing)
                .find(|edge_r| {
                    edge_r.weight().active && edge_r.weight().direction == LateralDirection::Left
                }),
        ] {
            [Some(e_l), Some(e_r)] => {
                if e_l.target() != e_r.target() {
                    bail!(
                        "Either parent blocks of rival aren't adjacent,\
                        or there's an edge case where rival block is elastic but current block isn't"
                    )
                }

                // If there exists a losing rival, turn its children into alternates
                if get_block_metadata(&self.set, self.dag[e_l.target()])?.work < work {
                    let alt_children = self
                        .walk_down(self.dag[e_l.target()], |set| {
                            set.retain(|i| matches!(self.is_active(*i), Result::Ok(true)));
                            Ok(())
                        })?
                        .collect::<Result<Vec<_>, _>>()?;
                    for child in alt_children.iter().flatten() {
                        // Requires two loops because of ownership nongranularity
                        let mut ids = vec![];
                        for e in self.dag.edges_directed(
                            get_block_metadata(&self.set, *child)?.node,
                            Direction::Incoming,
                        ) {
                            ids.push(e.id())
                        }
                        for id in &ids {
                            self.dag[*id].active = false;
                        }
                    }

                    make_edges!(true);
                } else {
                    make_edges!(false);
                }
            }
            [None, None] => {
                make_edges!(true);
            }
            _ => panic!("Got an active edge that didn't lead to an active block"),
        }

        let meta = BlockMetadata {
            node,
            block,
            work,
            aggregates,
        };
        self.set.insert(hash, meta);

        Ok(())
    }

    /// Genesis blocks are always active since they have no edges.
    fn is_active(&self, block: WHash) -> Result<bool> {
        Ok(self
            .dag
            .edges_directed(
                get_block_metadata(&self.set, block)?.node,
                Direction::Incoming,
            )
            .all(|e| e.weight().active))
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
        let start = init_block.header.height;
        let aggregates = Aggregate::all(&init_block);
        set.insert(
            hash,
            BlockMetadata {
                node,
                block: init_block,
                work: Work::from(0u32),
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
        block: WHash,
        mut update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<WHash>>> + 'a>
    where
        F: FnMut(&mut HashSet<WHash>) -> Result<()> + 'a,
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
        block: WHash,
        update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<WHash>>> + 'a>
    where
        F: FnMut(&mut HashSet<WHash>) -> Result<()> + 'a,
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
        block: WHash,
        update_set: F,
    ) -> Result<impl Iterator<Item = Result<HashSet<WHash>>> + 'a>
    where
        F: FnMut(&mut HashSet<WHash>) -> Result<()> + 'a,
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

    type TestContext = Result<(Block, Block, Block, Block, Block, Block, FullStore)>;

    fn init_test_state() -> TestContext {
        let mut a = Block::default();
        let mut b = Block::default();
        b.header.nonce = 1;
        let mut c = Block::default();
        c.header.nonce = 2;

        // Ensure genesis block is epochal for initialization in tests.
        a.header.epoch = Some(EpochDetails::default());

        let (a_hash, b_hash, c_hash) = (a.hash()?, b.hash()?, c.hash()?);
        let mut store = FullStore::new(a.clone()).expect("BlockStore init");

        store.genesis_attach(b.clone());
        store.genesis_attach(c.clone());

        let mut child_ab = Block::default();
        child_ab.header.height = 1;
        child_ab.header.timestamp = 1.into();
        child_ab.header.ancestry = [Some(a_hash), None, Some(b_hash)];

        assert!(store.attach(child_ab.clone(), Work::from(0u32)).is_ok());

        let mut child_bc = Block::default();
        child_bc.header.height = 1;
        child_bc.header.timestamp = 1.into();
        child_bc.header.nonce = 1;
        child_bc.header.ancestry = [Some(b_hash), None, Some(c_hash)];

        assert!(store.attach(child_bc.clone(), Work::from(0u32)).is_ok());

        let mut child_ca = Block::default();
        child_ca.header.height = 1;
        child_ca.header.timestamp = 1.into();
        child_ca.header.nonce = 2;
        child_ca.header.ancestry = [Some(c_hash), None, Some(a_hash)];

        assert!(store.attach(child_ca.clone(), Work::from(0u32)).is_ok());

        Ok((a, b, c, child_ab, child_bc, child_ca, store))
    }

    /// Forms DAG with one ring and two competing grandchildren.
    #[test]
    fn dag() {
        let (_a, _b, _c, child_ab, child_bc, _child_ca, mut store) =
            init_test_state().expect("Bad test state");

        let mut grandchild = Block::default();
        grandchild.header.height = 1;
        grandchild.header.timestamp = 1.into();
        grandchild.header.ancestry = [
            Some(child_ab.hash().expect("Wrong child_ab")),
            None,
            Some(child_bc.hash().expect("Wrong child_bc")),
        ];
        dbg!(petgraph::dot::Dot::new(&store.dag));
        assert!(store.attach(grandchild.clone(), Work::from(1u32)).is_ok());

        let mut forkchild = Block::default();
        forkchild.header.height = 1;
        forkchild.header.timestamp = 1.into();
        forkchild.header.nonce = 1;
        forkchild.header.ancestry = [
            Some(child_ab.hash().expect("Wrong child_ab")),
            None,
            Some(child_bc.hash().expect("Wrong child_bc")),
        ];
        assert!(store.attach(forkchild, Work::from(0u32)).is_ok());

        dbg!(
            store
                .walk_up(grandchild.hash().expect("Wrong grandchild"), |_| Ok(()))
                .expect("broken DAG")
                .collect::<Vec<_>>(),
            "--- DOT part_dag ---\n",
            &store
        );
    }
}

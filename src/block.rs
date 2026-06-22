use crate::{
    transaction::kernel::Kernel,
    transaction::{Input, Output, Value},
};
use anyhow::{Context, Result};
use blake3::{Hash, hash};
use borsh::{BorshDeserialize, BorshSerialize};
use derive_more::Into;
use std::{
    collections::{HashMap, HashSet},
    fmt::{Debug, Display, Formatter},
};

#[derive(Debug, Clone, Default, BorshSerialize, BorshDeserialize)]
pub struct Block {
    pub header: Header,
    inputs: HashSet<Input>,
    outputs: HashSet<Output>,
    pub kernels: HashSet<Kernel>,
}

pub type Height = u32;

#[derive(Debug, Clone, BorshSerialize, BorshDeserialize)]
pub struct Header {
    // Graph
    pub ancestry: [Option<WHash>; 3],
    pub epoch: Option<EpochDetails>,
    pub elastic: Option<ElasticBlock>,

    // Proof fo Work
    pub nonce: u128,
    pub timestamp: Time,

    // Misc
    pub version: Version,
    pub height: Height,

    // MimbleWimble
    pub percolated: Kernel,
}

/// See ![Types of elastic deforms](../doc/img/elastic.webp).
#[derive(Debug, Clone, Copy, BorshSerialize, BorshDeserialize)]
pub enum ElasticBlock {
    ExpansionIgniter,
    ExpansionRatifier,
    ContractionIgniter,
    ContractionRatifier,
}

#[cfg(debug_assertions)]
impl Default for Header {
    fn default() -> Self {
        Self {
            ancestry: [None; 3],
            version: Version::default(),
            timestamp: Time::default(),
            height: 0,
            epoch: Some(EpochDetails::default()),
            elastic: None,
            nonce: 0,
            percolated: Kernel::default(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, BorshSerialize, BorshDeserialize, Hash)]
pub struct Version {
    pub major: u16,
    pub minor: u16,
    pub patch: u16,
    pub testnet: bool,
}

impl Default for Version {
    fn default() -> Self {
        Self {
            major: 0,
            minor: 0,
            patch: 1,
            testnet: cfg!(weave_testnet),
        }
    }
}

/// POSIX, as seconds.
#[derive(
    Debug,
    Clone,
    Copy,
    BorshSerialize,
    BorshDeserialize,
    PartialEq,
    Eq,
    Default,
    Into,
    derive_more::From,
)]
pub struct Time(u64);

impl Time {
    pub fn now() -> Result<Self> {
        Ok(Self(
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_secs(),
        ))
    }
}

///TODO PoW, replace with RandomX hash
#[cfg(debug_assertions)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct WHash(Hash);

impl WHash {
    /// Deterministic lightweight hash for tests
    #[cfg(debug_assertions)]
    pub fn new(block: &Block) -> Result<Self> {
        Ok(Self(hash(&borsh::to_vec(&block)?)))
    }
}

impl BorshSerialize for WHash {
    fn serialize<W: std::io::prelude::Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(self.0.as_bytes())
    }
}

impl BorshDeserialize for WHash {
    fn deserialize(buf: &mut &[u8]) -> std::io::Result<Self> {
        Ok(WHash(Hash::from(<[u8; 32]>::deserialize(buf)?)))
    }
    fn deserialize_reader<R: std::io::prelude::Read>(reader: &mut R) -> std::io::Result<Self> {
        let mut bytes = [0u8; 32];
        reader.read_exact(&mut bytes)?;
        Ok(WHash(blake3::Hash::from(bytes)))
    }
}

impl Debug for WHash {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        for b in &self.0.as_bytes()[..4] {
            write!(f, "{:02x}", b)?;
        }
        Ok(())
    }
}

impl Display for WHash {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        for b in &self.0.as_bytes()[..4] {
            write!(f, "{:02x}", b)?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, BorshSerialize, BorshDeserialize)]
pub struct EpochDetails {
    pub version: Version,
    pub epoch_ancestry: [WHash; 2],
    pub target: Target,
    pub seed: Seed,
    pub last_median_time: Time,
}

impl Default for EpochDetails {
    fn default() -> Self {
        Self {
            version: Default::default(),
            epoch_ancestry: [WHash(Hash::from_bytes([0u8; 32])); 2],
            target: Default::default(),
            seed: Default::default(),
            last_median_time: Default::default(),
        }
    }
}

//TODO PoW
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, BorshSerialize, BorshDeserialize)]
#[cfg(debug_assertions)]
pub struct Target;
#[cfg(debug_assertions)]
pub type Work = u32;

//TODO RandomX cache seed
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, BorshSerialize, BorshDeserialize)]
#[cfg(debug_assertions)]
pub struct Seed;

#[derive(Clone)]
pub struct BlockMetadata {
    pub node: petgraph::graph::NodeIndex,
    pub block: Block,
    pub work: Work,
    /// Sum of Transaction Kernel's in this block
    pub aggregates: Aggregate,
}

#[derive(Debug, Clone, Copy)]
pub struct Aggregate(pub Input, pub Output, pub Kernel);

impl Aggregate {
    pub fn new(from: &Block) -> Self {
        Self(
            from.inputs
                .iter()
                .fold(Input::default(), |acc, input| acc + *input),
            from.outputs
                .iter()
                .fold(Output::default(), |acc, output| acc + *output),
            from.kernels
                .iter()
                .fold(Kernel::default(), |acc, kernel| acc + *kernel),
        )
    }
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

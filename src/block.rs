use crate::{
    transaction::kernel::Kernel,
    transaction::{Input, Output},
};
use anyhow::Result;
use blake3::{Hash, hash};
use borsh::{BorshDeserialize, BorshSerialize};
use std::{
    collections::HashSet,
    fmt::{Debug, Display, Formatter},
};

#[derive(BorshDeserialize, BorshSerialize, Clone, Debug, Default, PartialEq)]
pub struct Block {
    pub header: Header,
    inputs: HashSet<Input>,
    outputs: HashSet<Output>,
    pub kernels: HashSet<Kernel>,
}

impl Block {
    pub fn hash(&self) -> Result<WHash> {
        WHash::new(self)
    }
}

pub type Height = u64;

#[derive(BorshDeserialize, BorshSerialize, Clone, Debug, PartialEq, Eq)]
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
#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Eq, Hash, PartialEq)]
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
    derive_more::Into,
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
#[derive(Clone, Copy, Hash, PartialEq, Eq)]
pub struct WHash(Hash);

impl WHash {
    /// Deterministic lightweight hash for tests
    #[cfg(debug_assertions)] // for now
    pub fn new(block: &Block) -> Result<Self> {
        Ok(Self(hash(&borsh::to_vec(&block)?)))
    }
}

#[cfg(debug_assertions)]
impl Default for WHash {
    /// Pre-genesis blockless hash, used as null sentinel.
    fn default() -> Self {
        Self(Hash::from_bytes([0u8; 32]))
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

#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Eq, PartialEq)]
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
#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Default, Eq, PartialEq)]
#[cfg(debug_assertions)]
pub struct Target;
#[cfg(debug_assertions)]
pub type Work = Height;

//TODO RandomX cache seed
#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Default, Eq, PartialEq)]
#[cfg(debug_assertions)]
pub struct Seed;

#[derive(Clone, Copy, Debug)]
pub struct Aggregate(pub Input, pub Output, pub Kernel);

impl Aggregate {
    pub fn all(from: &Block) -> Self {
        Self(Self::inputs(from), Self::outputs(from), Self::kernels(from))
    }

    fn inputs(from: &Block) -> Input {
        from.inputs
            .iter()
            .fold(Input::default(), |acc, input| acc + *input)
    }

    fn outputs(from: &Block) -> Output {
        from.outputs
            .iter()
            .fold(Output::default(), |acc, output| acc + *output)
    }

    fn kernels(from: &Block) -> Kernel {
        from.kernels
            .iter()
            .fold(Kernel::default(), |acc, kernel| acc + *kernel)
    }
}

use crate::hash::{borsh_hashes, zero_hash};
use crate::transaction::Transaction;
use anyhow::Result;
use blake3::Hash;
use borsh::{BorshDeserialize, BorshSerialize};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use std::collections::HashSet;

#[derive(BorshDeserialize, BorshSerialize, Clone, Debug, Default, PartialEq)]
pub struct Block {
    pub header: Header,
    pub inputs: HashSet<Transaction>,
}

crate::domain_hash!(Block);

impl Block {
    fn signing_bytes(&self) -> Result<Vec<u8>> {
        let mut unsigned_header = self.header.clone();
        unsigned_header.signature = AuthoritySignature::default();
        Ok(borsh::to_vec(&(&unsigned_header, &self.inputs))?)
    }

    /// Sign the block with the authority's signing key.
    pub fn sign(&mut self, signing_key: &SigningKey) -> Result<()> {
        let msg = self.signing_bytes()?;
        self.header.signature = AuthoritySignature(signing_key.sign(&msg));
        Ok(())
    }

    /// Verify the block's authority signature against `authority`.
    pub fn verify_authority(&self, authority: &AuthorityKey) -> Result<()> {
        let msg = self.signing_bytes()?;
        authority.0.verify_strict(&msg, &self.header.signature.0)?;
        Ok(())
    }
}

/// Placeholder for per-block transaction/state aggregate metadata.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Aggregate;

impl Aggregate {
    pub fn all(_block: &Block) -> Self {
        Self
    }
}

pub type Height = u64;

#[derive(BorshDeserialize, BorshSerialize, Clone, Debug, PartialEq, Eq)]
pub struct Header {
    // Graph
    #[borsh(
        serialize_with = "borsh_hashes::serialize",
        deserialize_with = "borsh_hashes::deserialize"
    )]
    pub ancestry: [Hash; 2],
    pub epoch: Option<EpochDetails>,
    pub elastic: Option<ElasticBlock>,

    // Proof of Authority
    pub signature: AuthoritySignature,
    pub timestamp: Time,

    // Misc
    pub version: Version,
    pub height: Height,
}

impl Default for Header {
    fn default() -> Self {
        Self {
            ancestry: [zero_hash(); 2],
            epoch: None,
            elastic: None,
            signature: AuthoritySignature::default(),
            timestamp: Time::default(),
            version: Version::default(),
            height: 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, derive_more::From)]
pub struct AuthorityKey(pub VerifyingKey);

impl Default for AuthorityKey {
    fn default() -> Self {
        Self(SigningKey::from_bytes(&[0u8; 32]).verifying_key())
    }
}

impl BorshSerialize for AuthorityKey {
    fn serialize<W: std::io::prelude::Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(&self.0.to_bytes())
    }
}

impl BorshDeserialize for AuthorityKey {
    fn deserialize(buf: &mut &[u8]) -> std::io::Result<Self> {
        let bytes = <[u8; 32]>::deserialize(buf)?;
        VerifyingKey::from_bytes(&bytes)
            .map(Self)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    }

    fn deserialize_reader<R: std::io::prelude::Read>(reader: &mut R) -> std::io::Result<Self> {
        let mut bytes = [0u8; 32];
        reader.read_exact(&mut bytes)?;
        VerifyingKey::from_bytes(&bytes)
            .map(Self)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, derive_more::From)]
pub struct AuthoritySignature(pub Signature);

impl Default for AuthoritySignature {
    fn default() -> Self {
        Self(Signature::from_bytes(&[0u8; 64]))
    }
}

impl BorshSerialize for AuthoritySignature {
    fn serialize<W: std::io::prelude::Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(&self.0.to_bytes())
    }
}

impl BorshDeserialize for AuthoritySignature {
    fn deserialize(buf: &mut &[u8]) -> std::io::Result<Self> {
        let bytes = <[u8; 64]>::deserialize(buf)?;
        Ok(Self(Signature::from_bytes(&bytes)))
    }

    fn deserialize_reader<R: std::io::prelude::Read>(reader: &mut R) -> std::io::Result<Self> {
        let mut bytes = [0u8; 64];
        reader.read_exact(&mut bytes)?;
        Ok(Self(Signature::from_bytes(&bytes)))
    }
}

/// See ![Types of elastic deforms](../doc/img/elastic.webp).
#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElasticBlock {
    ExpansionIgniter,
    ExpansionRatifier,
    ContractionIgniter,
    ContractionRatifier,
}

#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Version {
    pub number: u16,
    pub testnet: bool,
}

impl Default for Version {
    fn default() -> Self {
        Self {
            number: 0,
            testnet: cfg!(feature = "testnet"),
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

#[derive(BorshDeserialize, BorshSerialize, Clone, Copy, Debug, Eq, PartialEq)]
pub struct EpochDetails {
    pub version: Version,
    #[borsh(
        serialize_with = "borsh_hashes::serialize",
        deserialize_with = "borsh_hashes::deserialize"
    )]
    pub epoch_ancestry: [Hash; 2],
    pub authority: AuthorityKey,
    pub last_median_time: Time,
}

impl Default for EpochDetails {
    fn default() -> Self {
        Self {
            version: Default::default(),
            epoch_ancestry: [zero_hash(); 2],
            authority: Default::default(),
            last_median_time: Default::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn block_hash_is_domain_separated() -> Result<()> {
        let block = Block::default();
        let domain = format!(
            "weave::block::Block v{}",
            env!("CARGO_PKG_VERSION_MAJOR")
        );
        let mut expected_input = domain.into_bytes();
        expected_input.extend_from_slice(&borsh::to_vec(&block)?);

        assert_eq!(block.hash()?, blake3::hash(&expected_input));
        Ok(())
    }
}

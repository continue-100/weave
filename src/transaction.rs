use anyhow::{Result, ensure};
use borsh::{BorshDeserialize, BorshSerialize};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use std::cmp::Ordering;
use std::hash::{Hash as StdHash, Hasher};

pub type Amount = u64;
pub type Nonce = u64;

/// Account-based transfer transaction authenticated with an Ed25519 signature.
#[derive(
    BorshDeserialize, BorshSerialize, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash,
)]
pub struct Transaction {
    pub from: PublicKey,
    pub to: PublicKey,
    pub amount: Amount,
    pub nonce: Nonce,
    pub signature: TxSignature,
}

crate::domain_hash!(Transaction);

impl Transaction {
    pub fn new(from: PublicKey, to: PublicKey, amount: Amount, nonce: Nonce) -> Self {
        Self {
            from,
            to,
            amount,
            nonce,
            signature: TxSignature::default(),
        }
    }

    pub fn new_signed(
        signing_key: &SigningKey,
        to: PublicKey,
        amount: Amount,
        nonce: Nonce,
    ) -> Result<Self> {
        let mut tx = Self::new(PublicKey(signing_key.verifying_key()), to, amount, nonce);
        tx.sign(signing_key)?;
        Ok(tx)
    }

    /// Canonical Borsh-encoded payload covered by the transaction signature.
    pub fn signing_bytes(&self) -> Result<Vec<u8>> {
        Ok(borsh::to_vec(&(
            &self.from,
            &self.to,
            self.amount,
            self.nonce,
        ))?)
    }

    /// Sign the transaction with `signing_key`, verifying it matches `self.from`.
    pub fn sign(&mut self, signing_key: &SigningKey) -> Result<()> {
        ensure!(
            signing_key.verifying_key() == self.from.0,
            "Signing key does not match transaction sender"
        );
        let msg = self.signing_bytes()?;
        self.signature = TxSignature(signing_key.sign(&msg));
        Ok(())
    }

    /// Strictly verify the Ed25519 signature against `self.from`.
    pub fn verify(&self) -> Result<()> {
        let msg = self.signing_bytes()?;
        self.from.0.verify_strict(&msg, &self.signature.0)?;
        Ok(())
    }
}

/// Ed25519 verifying key identifying an account.
#[derive(Clone, Copy, Debug, PartialEq, Eq, derive_more::From)]
pub struct PublicKey(pub VerifyingKey);

impl PublicKey {
    pub fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }
}

impl Default for PublicKey {
    fn default() -> Self {
        Self(SigningKey::from_bytes(&[0u8; 32]).verifying_key())
    }
}

impl StdHash for PublicKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.as_bytes().hash(state);
    }
}

impl PartialOrd for PublicKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PublicKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.as_bytes().cmp(other.0.as_bytes())
    }
}

impl BorshSerialize for PublicKey {
    fn serialize<W: std::io::prelude::Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(self.0.as_bytes())
    }
}

impl BorshDeserialize for PublicKey {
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

/// Ed25519 signature authorizing a transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, derive_more::From)]
pub struct TxSignature(pub Signature);

impl Default for TxSignature {
    fn default() -> Self {
        Self(Signature::from_bytes(&[0u8; 64]))
    }
}

impl StdHash for TxSignature {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bytes().hash(state);
    }
}

impl PartialOrd for TxSignature {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for TxSignature {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.to_bytes().cmp(&other.0.to_bytes())
    }
}

impl BorshSerialize for TxSignature {
    fn serialize<W: std::io::prelude::Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(&self.0.to_bytes())
    }
}

impl BorshDeserialize for TxSignature {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn sign_and_verify_roundtrip() -> Result<()> {
        let alice = SigningKey::from_bytes(&[1u8; 32]);
        let bob = SigningKey::from_bytes(&[2u8; 32]);

        let tx = Transaction::new_signed(&alice, PublicKey(bob.verifying_key()), 500, 1)?;
        tx.verify()?;

        let bytes = borsh::to_vec(&tx)?;
        let decoded: Transaction = borsh::from_slice(&bytes)?;
        assert_eq!(tx, decoded);
        assert_eq!(tx.hash()?, decoded.hash()?);
        decoded.verify()?;

        Ok(())
    }

    #[test]
    fn hash_set_and_tx_hash() -> Result<()> {
        let alice = SigningKey::from_bytes(&[4u8; 32]);
        let bob = SigningKey::from_bytes(&[5u8; 32]);

        let tx1 = Transaction::new_signed(&alice, PublicKey(bob.verifying_key()), 42, 0)?;
        let tx2 = Transaction::new_signed(&alice, PublicKey(bob.verifying_key()), 42, 1)?;

        assert_ne!(tx1.hash()?, tx2.hash()?);

        let mut set = HashSet::new();
        assert!(set.insert(tx1.clone()));
        assert!(!set.insert(tx1));
        assert!(set.insert(tx2));
        assert_eq!(set.len(), 2);

        Ok(())
    }

    #[test]
    fn rejects_unsigned_wrong_signer_and_tampering() -> Result<()> {
        let alice = SigningKey::from_bytes(&[1u8; 32]);
        let bob = SigningKey::from_bytes(&[2u8; 32]);
        let mallory = SigningKey::from_bytes(&[3u8; 32]);

        let unsigned = Transaction::default();
        assert!(unsigned.verify().is_err());

        let mut tx = Transaction::new(
            PublicKey(alice.verifying_key()),
            PublicKey(bob.verifying_key()),
            100,
            0,
        );
        assert!(tx.verify().is_err());

        // Signing with a different key is rejected by `sign`.
        assert!(tx.sign(&mallory).is_err());

        // Valid signature becomes invalid after tampering with any signed field.
        tx.sign(&alice)?;
        tx.verify()?;

        let mut tampered_amount = tx.clone();
        tampered_amount.amount = 101;
        assert!(tampered_amount.verify().is_err());

        let mut tampered_nonce = tx.clone();
        tampered_nonce.nonce = 1;
        assert!(tampered_nonce.verify().is_err());

        let mut tampered_to = tx.clone();
        tampered_to.to = PublicKey(mallory.verifying_key());
        assert!(tampered_to.verify().is_err());

        let mut tampered_from = tx;
        tampered_from.from = PublicKey(mallory.verifying_key());
        assert!(tampered_from.verify().is_err());

        Ok(())
    }

    #[test]
    fn block_with_transactions_roundtrip() -> Result<()> {
        use crate::block::{AuthorityKey, Block};

        let authority = SigningKey::from_bytes(&[10u8; 32]);
        let alice = SigningKey::from_bytes(&[11u8; 32]);
        let bob = SigningKey::from_bytes(&[12u8; 32]);

        let tx1 = Transaction::new_signed(&alice, PublicKey(bob.verifying_key()), 10, 0)?;
        let tx2 = Transaction::new_signed(&bob, PublicKey(alice.verifying_key()), 5, 0)?;

        let mut block = Block {
            inputs: HashSet::from([tx1, tx2]),
            ..Default::default()
        };
        block.sign(&authority)?;
        block.verify_authority(&AuthorityKey(authority.verifying_key()))?;

        let bytes = borsh::to_vec(&block)?;
        let decoded: Block = borsh::from_slice(&bytes)?;
        assert_eq!(block, decoded);
        decoded.verify_authority(&AuthorityKey(authority.verifying_key()))?;
        for tx in &decoded.inputs {
            tx.verify()?;
        }

        Ok(())
    }

    #[test]
    fn tx_hash_is_domain_separated() -> Result<()> {
        let alice = SigningKey::from_bytes(&[13u8; 32]);
        let bob = SigningKey::from_bytes(&[14u8; 32]);
        let tx = Transaction::new_signed(&alice, PublicKey(bob.verifying_key()), 77, 2)?;

        let domain = format!(
            "weave::transaction::Transaction v{}",
            env!("CARGO_PKG_VERSION_MAJOR")
        );
        let mut expected_input = domain.into_bytes();
        expected_input.extend_from_slice(&borsh::to_vec(&tx)?);

        assert_eq!(tx.hash()?, blake3::hash(&expected_input));
        Ok(())
    }
}

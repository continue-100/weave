use blake3::Hash;

/// Zeroed 32-byte BLAKE3 hash used as a null/pre-genesis sentinel.
pub const fn zero_hash() -> Hash {
    Hash::from_bytes([0u8; 32])
}

/// Borsh serialization helpers for fixed-size arrays of raw [`blake3::Hash`].
pub mod borsh_hashes {
    use blake3::Hash;
    use std::io::{Read, Result, Write};

    pub fn serialize<const N: usize, W: Write>(hashes: &[Hash; N], writer: &mut W) -> Result<()> {
        for h in hashes {
            writer.write_all(h.as_bytes())?;
        }
        Ok(())
    }

    pub fn deserialize<const N: usize, R: Read>(reader: &mut R) -> Result<[Hash; N]> {
        let mut out = [Hash::from_bytes([0u8; 32]); N];
        for slot in &mut out {
            let mut bytes = [0u8; 32];
            reader.read_exact(&mut bytes)?;
            *slot = Hash::from_bytes(bytes);
        }
        Ok(out)
    }
}

/// Generate a domain-separated `pub fn hash(&self) -> anyhow::Result<blake3::Hash>` method
/// for one or more `BorshSerialize` types in the current module.
#[macro_export]
macro_rules! domain_hash {
    ($($ty:ident),+ $(,)?) => {
        $(
            impl $ty {
                /// Compute the domain-separated BLAKE3 hash of `self`.
                pub fn hash(&self) -> ::anyhow::Result<::blake3::Hash> {
                    const DOMAIN: &str = concat!(
                        module_path!(),
                        "::",
                        stringify!($ty),
                        " v",
                        env!("CARGO_PKG_VERSION_MAJOR"),
                    );
                    let mut hasher = ::blake3::Hasher::new();
                    hasher.update(DOMAIN.as_bytes());
                    ::borsh::BorshSerialize::serialize(self, &mut hasher)?;
                    Ok(hasher.finalize())
                }
            }
        )+
    };
}

#[cfg(test)]
mod tests {
    use anyhow::Result;
    use borsh::BorshSerialize;

    #[derive(BorshSerialize)]
    struct First {
        value: u64,
    }

    #[derive(BorshSerialize)]
    struct Second {
        value: u64,
    }

    crate::domain_hash!(First, Second);

    #[test]
    fn well_formedness() -> Result<()> {
        let item = First { value: 42 };
        let expected_domain = format!(
            "weave::hash::tests::First v{}",
            env!("CARGO_PKG_VERSION_MAJOR")
        );
        let mut expected_input = expected_domain.into_bytes();
        expected_input.extend_from_slice(&borsh::to_vec(&item)?);

        assert_eq!(item.hash()?, blake3::hash(&expected_input));
        Ok(())
    }

    #[test]
    fn correctness() -> Result<()> {
        let a = First { value: 7 };
        let b = Second { value: 7 };
        assert_ne!(a.hash()?, b.hash()?);
        Ok(())
    }
}

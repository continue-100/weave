use std::ops::Add;

use crate::{
    block::{Block, Version},
    transaction::{Value, point::Point},
};
use anyhow::Result;
use borsh::{BorshDeserialize, BorshSerialize};
use curve25519_dalek::Scalar;

#[derive(
    Debug,
    Clone,
    Copy,
    BorshDeserialize,
    BorshSerialize,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    Default,
)]
pub struct Kernel {
    pub fee: Value,
    /// X
    pub excess: Point,
    /// (R, s as bytes)
    pub excess_signature: (Point, [u8; 32]),
}

impl Add for Kernel {
    type Output = Self;
    fn add(self, rhs: Self) -> Self::Output {
        Self::Output {
            fee: Value(self.fee.0 + rhs.fee.0),
            excess: self.excess + rhs.excess,
            excess_signature: (
                self.excess_signature.0 + rhs.excess_signature.0,
                *(Scalar::from_bytes_mod_order(self.excess_signature.1)
                    + Scalar::from_bytes_mod_order(rhs.excess_signature.1))
                .as_bytes(),
            ),
        }
    }
}

#[derive(Debug, BorshSerialize, BorshDeserialize)]
pub struct Message {
    excess_pubkey: Point,
    nonce_pubkey: Point,
    fee: Value,
    version: Version,
}

impl Message {
    pub fn new_serialized(x: Point, r: Point, fee: Value) -> Result<Vec<u8>> {
        Ok(borsh::to_vec(&Message {
            excess_pubkey: x,
            nonce_pubkey: r,
            fee,
            version: Version::default(),
        })?)
    }
}

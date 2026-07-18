use crate::transaction::{
    kernel::{Kernel, Message},
    point::{Point, RevealedPoint, commit, random_scalar},
};
use anyhow::{Context, Result, bail, ensure};
use borsh::{BorshDeserialize, BorshSerialize};
use curve25519_dalek::{RistrettoPoint, Scalar};
use std::{
    collections::HashSet,
    ops::{Add, Sub},
};

pub(crate) mod kernel;
pub(crate) mod point;

const FEE: Value = Value(0);

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    Hash,
    BorshDeserialize,
    BorshSerialize,
    PartialOrd,
    Ord,
    derive_more::Display,
    Default,
)]
pub struct Value(u128);

impl Add for Value {
    type Output = Result<Self>;
    fn add(self, rhs: Self) -> Self::Output {
        Ok(Value(self.0.checked_add(rhs.0).context("Overflow")?))
    }
}

impl Sub for Value {
    type Output = Result<Self>;
    fn sub(self, rhs: Self) -> Self::Output {
        Ok(Value(self.0.checked_sub(rhs.0).context("Underflow")?))
    }
}

impl TryFrom<Scalar> for Value {
    type Error = anyhow::Error;

    fn try_from(s: Scalar) -> Result<Self, Self::Error> {
        let bytes = s.to_bytes();

        ensure!(bytes[16..].iter().all(|&b| b == 0));

        let mut low = [0u8; 16];
        low.copy_from_slice(&bytes[..16]);

        Ok(Self(u128::from_le_bytes(low)))
    }
}

impl Value {
    fn to_scalar(self) -> Scalar {
        Scalar::from(self.0)
    }
}

/// Basic MimbleWimble Transaction with public spends.
#[derive(BorshDeserialize, BorshSerialize, Debug)]
pub struct Transaction {
    ins: HashSet<Input>,
    outs: HashSet<Output>,
    kernel: Kernel,
}

impl Transaction {
    pub fn verify(&self) -> Result<()> {
        let mut fee_val = [0u8; 32];
        fee_val[16..].copy_from_slice(&self.kernel.fee.0.to_le_bytes());
        ensure!(
            self.outs
                .iter()
                .try_fold(RistrettoPoint::default(), |acc, o| anyhow::Ok(
                    acc + o.0.0.0
                ))?
                - self
                    .ins
                    .iter()
                    .try_fold(RistrettoPoint::default(), |acc, i| anyhow::Ok(acc + i.0.0))?
                - Scalar::from_bytes_mod_order(fee_val) * Point::h().0
                == self.kernel.excess.0,
            "Verification failed, arithmetic doesn't sum up"
        );
        // Sum of inputs - Sum of outputs - Fees != Excess

        verify_schnorr(
            &Message::new_serialized(
                self.kernel.excess,
                self.kernel.excess_signature.0,
                self.kernel.fee,
            )?,
            (
                Scalar::from_bytes_mod_order(self.kernel.excess_signature.1),
                self.kernel.excess_signature.0,
            ),
            self.kernel.excess,
        )?;

        Ok(())
    }
}

#[derive(BorshDeserialize, BorshSerialize)]
struct ReceiverSlate {
    /// Amount recipient wants
    ask: Output,
    /// (recipient's partial blinding excess)*G
    part_excess_pubkey: Point,
    /// (secret nonce)*G
    part_nonce_pubkey: Point,
    // from build_schnorr()
    // possibly make a newtype
    part_schnorr_scalar: [u8; 32],
}

/// Type for passing back and forth metadata from Sender and Receiver to eventually make a transaction.
/// Three rounds: new() [Alice] -> response() [Bob] -> confirm() [Alice]
#[derive(BorshDeserialize, BorshSerialize)]
pub struct Slate {
    ins: HashSet<Input>,
    change: Output,
    /// (sender's partial blinding excess)*G
    part_excess_pubkey: Point,
    /// (secret nonce)*G
    schnorr_nonce: Point,
    receiver_additions: Option<ReceiverSlate>,
    fee: Value,
}

const TX_SCHNORR_CHALLENGE: &[u8] = b"TX_SCHNORR_CHALLENGE";

/// Returns a tuple that is the signature (s, kG)
fn build_schnorr(message: &[u8], private_key: Scalar, nonce: Scalar) -> (Scalar, Point) {
    let nonce_pubkey = nonce * Point::g().0;
    let challenge = blake3::Hasher::new()
        .update(TX_SCHNORR_CHALLENGE)
        .update(message)
        .finalize();
    (
        nonce + Scalar::from_bytes_mod_order(*challenge.as_bytes()) * private_key,
        Point(nonce_pubkey),
    )
}

/// Verifies a message against a signature (s, kG) and pubkey xG
fn verify_schnorr(message: &[u8], signature: (Scalar, Point), pubkey: Point) -> Result<()> {
    let challenge = blake3::Hasher::new()
        .update(TX_SCHNORR_CHALLENGE)
        .update(message)
        .finalize();
    ensure!(
        signature.0 * Point::g().0
            == signature.1.0 + Scalar::from_bytes_mod_order(*challenge.as_bytes()) * pubkey.0,
        "Signature forged or arithmetic doesn't sum up"
    );
    Ok(())
}

impl Slate {
    /// Makes a new Slate from the Sender to the Recipient.
    /// `.1` being secrets: Partial blinding excess r_s, Schnorr nonce k_s, Change as OwnedOutput
    pub fn new(from_outs: Vec<OwnedOutput>, change: Value) -> (Self, SenderSecrets) {
        let blinding = random_scalar();
        let pub_out = Output::from(change, blinding);
        let change_out = OwnedOutput {
            pub_out,
            blinding,
            value: change,
        };

        let mut ins = HashSet::new();
        let mut r_s = blinding; // Secret
        for i in from_outs {
            r_s -= i.blinding;
            ins.insert(Input(i.pub_out.0.0));
        }

        let k_s = random_scalar();

        (
            Self {
                ins,
                change: pub_out,
                fee: FEE,
                part_excess_pubkey: Point(r_s * Point::g().0),
                schnorr_nonce: Point(k_s * Point::g().0),
                receiver_additions: None,
            },
            SenderSecrets {
                part_blind_excess: r_s,
                schnorr_nonce: k_s,
                change_out,
            },
        )
    }

    /// Reciever reponse Slate, to be returned to sender after filling in receiver_additions.
    pub fn response(&mut self, ask: Value) -> Result<ReceiverSecrets> {
        let blinding = random_scalar();
        let pub_out = Output::from(ask, blinding);
        let out = OwnedOutput {
            pub_out,
            blinding,
            value: ask,
        };

        let recipient_excess = Point(blinding * Point::g().0);
        let k_r = random_scalar();

        let sig = build_schnorr(
            &Message::new_serialized(
                recipient_excess + self.part_excess_pubkey,
                Point(k_r * Point::g().0) + self.schnorr_nonce,
                self.fee,
            )?,
            blinding,
            k_r,
        );

        self.receiver_additions = Some(ReceiverSlate {
            ask: pub_out,
            part_excess_pubkey: recipient_excess,
            part_nonce_pubkey: Point(k_r * Point::g().0),
            part_schnorr_scalar: *sig.0.as_bytes(),
        });

        Ok(ReceiverSecrets {
            part_blind_excess: blinding,
            schnorr_nonce: k_r,
            ask_out: out,
        })
    }

    /// Sender turns Slate with Some receiver_additions into a Transaction
    pub fn confirm(self, secrets: SenderSecrets) -> Result<Transaction> {
        let Some(recv_slate) = self.receiver_additions else {
            bail!("Receiver hasn't ran response() properly");
        };

        ensure!(
            self.change.0 == secrets.change_out.pub_out.0,
            "Change output mismatch"
        );

        verify_schnorr(
            &Message::new_serialized(
                recv_slate.part_excess_pubkey + Point(secrets.part_blind_excess * Point::g().0),
                recv_slate.part_nonce_pubkey + Point(secrets.schnorr_nonce * Point::g().0),
                self.fee,
            )?,
            (
                Scalar::from_canonical_bytes(recv_slate.part_schnorr_scalar)
                    .into_option()
                    .context("Scalar Serde")?,
                recv_slate.part_nonce_pubkey,
            ),
            recv_slate.part_excess_pubkey,
        )?;

        let (part_schnorr_scalar, nonce_pubkey) = build_schnorr(
            &Message::new_serialized(
                recv_slate.part_excess_pubkey + Point(secrets.part_blind_excess * Point::g().0),
                recv_slate.part_nonce_pubkey + Point(secrets.schnorr_nonce * Point::g().0),
                self.fee,
            )?,
            secrets.part_blind_excess,
            secrets.schnorr_nonce,
        );

        let outs = HashSet::from([recv_slate.ask, self.change]);

        Ok(Transaction {
            ins: self.ins,
            outs,
            kernel: Kernel {
                fee: self.fee,
                excess: Point(secrets.part_blind_excess * Point::g().0)
                    + recv_slate.part_excess_pubkey,
                excess_signature: (
                    nonce_pubkey + recv_slate.part_nonce_pubkey,
                    *(Scalar::from_canonical_bytes(recv_slate.part_schnorr_scalar)
                        .into_option()
                        .context("Scalar Serde")?
                        + part_schnorr_scalar)
                        .as_bytes(),
                ),
            },
        })
    }
}

pub struct SenderSecrets {
    part_blind_excess: Scalar,
    schnorr_nonce: Scalar,
    change_out: OwnedOutput,
}

pub struct ReceiverSecrets {
    part_blind_excess: Scalar,
    schnorr_nonce: Scalar,
    ask_out: OwnedOutput,
}

#[derive(
    Debug,
    Clone,
    Copy,
    Hash,
    PartialEq,
    Eq,
    BorshDeserialize,
    BorshSerialize,
    PartialOrd,
    Ord,
    Default,
    derive_more::Add,
)]
pub struct Input(Point);

#[derive(
    Debug,
    Clone,
    Copy,
    Hash,
    PartialEq,
    Eq,
    BorshDeserialize,
    BorshSerialize,
    PartialOrd,
    Ord,
    Default,
    derive_more::Add,
)]
pub struct Output(RevealedPoint);

impl Output {
    fn from(value: Value, blinding: Scalar) -> Self {
        Self(RevealedPoint(
            commit(&value.to_scalar(), &blinding),
            value.to_scalar(),
        ))
    }
}

/// Owned by wallets, state not to be transmitted
pub struct OwnedOutput {
    pub_out: Output,
    /// Amount of coins
    value: Value,
    /// Secret
    blinding: Scalar,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schnorr() {
        let private_key = random_scalar();
        let nonce = random_scalar();
        let message = b"foo";

        // Build signature
        let s = build_schnorr(message, private_key, nonce);
        let pubkey = Point(private_key * Point::g().0);

        assert!(verify_schnorr(message, s, pubkey).is_ok());
        let bad_message = b"bar";
        assert!(verify_schnorr(bad_message, s, pubkey).is_err());
        let bad_pubkey = Point(random_scalar() * Point::g().0);
        assert!(verify_schnorr(message, s, bad_pubkey).is_err());
    }

    #[test]
    fn tx_flow() {
        // Sender prepares owned outputs
        let sender_blinding = random_scalar();
        let sender_value = Value(10);
        let sender_output = Output::from(sender_value, sender_blinding);
        let sender_owned = OwnedOutput {
            pub_out: sender_output,
            blinding: sender_blinding,
            value: sender_value,
        };
        let change = Value(3);

        // Sender creates slate
        let (mut slate, sender_secrets) = Slate::new(vec![sender_owned], change);
        // Receiver responds
        let ask = Value(7);
        slate
            .response(ask)
            .expect("Receiver response should succeed");
        // Sender confirms
        let tx = slate
            .confirm(sender_secrets)
            .expect("Transaction should be confirmed");
        // Check transaction correctness
        assert!(tx.verify().is_ok());
    }

    #[test]
    fn bad_response() {
        let sender_blinding = random_scalar();
        let sender_value = Value(10);
        let sender_output = Output::from(sender_value, sender_blinding);
        let sender_owned = OwnedOutput {
            pub_out: sender_output,
            blinding: sender_blinding,
            value: sender_value,
        };
        let change = Value(3);
        let (slate, sender_secrets) = Slate::new(vec![sender_owned], change);
        // Confirm without receiver response
        let res = slate.confirm(sender_secrets);
        assert!(res.is_err());
    }

    #[test]
    fn part_excess() {
        let sender_blinding = random_scalar();
        let sender_value = Value(10);
        let sender_output = Output::from(sender_value, sender_blinding);
        let sender_owned = OwnedOutput {
            pub_out: sender_output,
            blinding: sender_blinding,
            value: sender_value,
        };
        let change = Value(3);
        let (mut slate, sender_secrets) = Slate::new(vec![sender_owned], change);
        let ask = Value(7);
        let _ = slate
            .response(ask)
            .expect("Receiver response should succeed");
        // Tamper with receiver_additions: wrong part_excess_pubkey
        if let Some(ref mut recv) = slate.receiver_additions {
            recv.part_excess_pubkey = Point(random_scalar() * Point::g().0);
        }
        let res = slate.confirm(sender_secrets);
        assert!(res.is_err());
    }

    #[test]
    fn part_nonce_pubkey() {
        let sender_blinding = random_scalar();
        let sender_value = Value(10);
        let sender_output = Output::from(sender_value, sender_blinding);
        let sender_owned = OwnedOutput {
            pub_out: sender_output,
            blinding: sender_blinding,
            value: sender_value,
        };
        let change = Value(3);
        let (mut slate, sender_secrets) = Slate::new(vec![sender_owned], change);
        let ask = Value(7);
        let _ = slate
            .response(ask)
            .expect("Receiver response should succeed");
        // Tamper with receiver_additions: wrong part_nonce_pubkey
        if let Some(ref mut recv) = slate.receiver_additions {
            recv.part_nonce_pubkey = Point(random_scalar() * Point::g().0);
        }
        let res = slate.confirm(sender_secrets);
        assert!(res.is_err());
    }
}

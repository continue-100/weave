use std::{
    collections::{HashMap, HashSet},
    hash::Hash,
    io::{Error, ErrorKind, Write},
};

use borsh::{BorshDeserialize, BorshSerialize};
use curve25519_dalek::{
    RistrettoPoint, Scalar, constants::RISTRETTO_BASEPOINT_POINT, ristretto::CompressedRistretto,
};
use derive_more::Add;
use rand::{TryRng, rngs::SysRng};

/// Serializable Ristretto Point
#[derive(Add, Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Point(pub RistrettoPoint);

impl Hash for Point {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.compress().as_bytes().hash(state);
    }
}

impl PartialOrd for Point {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Point {
    /// Compares only byte order, not to be used for cryptography
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0
            .compress()
            .as_bytes()
            .cmp(other.0.compress().as_bytes())
    }
}

impl borsh::BorshSerialize for Point {
    fn serialize<W: Write>(&self, writer: &mut W) -> std::io::Result<()> {
        writer.write_all(self.0.compress().as_bytes())
    }
}

impl borsh::BorshDeserialize for Point {
    fn deserialize(buf: &mut &[u8]) -> std::io::Result<Self> {
        if buf.len() != 32 {
            return Err(Error::new(ErrorKind::InvalidData, "Wrong length"));
        }
        Ok(Point(
            CompressedRistretto::from_slice(buf)
                .map_err(|_| Error::new(ErrorKind::InvalidData, "Invalid compressed point"))?
                .decompress()
                .ok_or_else(|| Error::new(ErrorKind::InvalidData, "Point decompression failed"))?,
        ))
    }

    fn deserialize_reader<R: std::io::Read>(reader: &mut R) -> std::io::Result<Self> {
        let mut bytes = [0u8; 32];
        reader.read_exact(&mut bytes)?;

        Ok(Point(
            CompressedRistretto::from_slice(&bytes)
                .map_err(|_| Error::new(ErrorKind::InvalidData, "Invalid compressed point"))?
                .decompress()
                .ok_or_else(|| Error::new(ErrorKind::InvalidData, "Point decompression failed"))?,
        ))
    }
}

impl Point {
    /// Generator `G` of curve25519
    pub const fn g() -> Self {
        Self(RISTRETTO_BASEPOINT_POINT)
    }

    /// Deterministic secondary generator `H`
    //TODO const fn
    pub fn h() -> Self {
        const LABEL: &[u8; 15] = b"pnyx/pedersen/h";
        let mut bytes = [0u8; 64];
        blake3::Hasher::new()
            .update(LABEL)
            .finalize_xof()
            .fill(&mut bytes);
        Self(RistrettoPoint::from_uniform_bytes(&bytes))
    }
}

/// Create a Pedersen commitment from scalar value and blinding.
pub fn commit(value: &Scalar, blinding: &Scalar) -> Point {
    Point((*blinding) * Point::g().0 + (*value) * Point::h().0)
}

/// CSRNG to give a scalar
pub fn random_scalar() -> Scalar {
    let mut bytes = [0u8; 32];
    SysRng.try_fill_bytes(&mut bytes).expect("Inaccessible RNG");
    Scalar::from_bytes_mod_order(bytes)
}

/// $(rG+vH, v)$
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, derive_more::Add, Default)]
pub struct RevealedPoint(pub Point, pub Scalar);

impl PartialOrd for RevealedPoint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RevealedPoint {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

impl BorshSerialize for RevealedPoint {
    fn serialize<W: Write>(&self, writer: &mut W) -> std::io::Result<()> {
        self.0.serialize(writer)?;
        self.1.to_bytes().serialize(writer)
    }
}

impl BorshDeserialize for RevealedPoint {
    fn deserialize(buf: &mut &[u8]) -> std::io::Result<Self> {
        let point = Point::deserialize(buf)?;
        let scalar_bytes = <[u8; 32]>::deserialize(buf)?;
        let scalar = Scalar::from_canonical_bytes(scalar_bytes)
            .into_option()
            .ok_or_else(|| Error::new(ErrorKind::InvalidData, "Invalid scalar bytes"))?;
        Ok(RevealedPoint(point, scalar))
    }

    fn deserialize_reader<R: std::io::prelude::Read>(reader: &mut R) -> std::io::Result<Self> {
        let point = Point::deserialize_reader(reader)?;
        let mut scalar_bytes = [0u8; 32];
        reader.read_exact(&mut scalar_bytes)?;
        let scalar = Scalar::from_canonical_bytes(scalar_bytes)
            .into_option()
            .ok_or_else(|| Error::new(ErrorKind::InvalidData, "Invalid scalar bytes"))?;
        Ok(RevealedPoint(point, scalar))
    }
}

/// Meant to share a set of Ristretto points by lossy compression into $2^16$ buckets.
/// In case of collisions at the recipient side, nodes request the entire Point.
/// In case of collsiions at the sender side, nodes send the entire Point.
pub struct PointShare {
    pub buckets: HashSet<u16>,
    pub colliding: HashSet<Point>,
}
pub struct Store(HashSet<Point>);

impl PointShare {
    fn new(points: impl Iterator<Item = Point>) -> Self {
        let mut buckets = HashSet::new();
        let mut seen = HashMap::<u16, Point>::new();
        let mut colliding = HashSet::new();

        for point in points {
            let [a, b, ..] = point.0.compress().to_bytes();
            let k = u16::from_le_bytes([a, b]);

            if let Some(prev) = seen.remove(&k) {
                colliding.insert(prev);
                colliding.insert(point);
            } else if colliding.iter().any(|p| {
                let [x, y, ..] = p.0.compress().to_bytes();
                u16::from_le_bytes([x, y]) == k
            }) {
                // already known collision bucket
                colliding.insert(point);
            } else {
                seen.insert(k, point);
            }

            buckets.insert(k);
        }

        Self { buckets, colliding }
    }

    pub fn recover(points: HashSet<u16>, store: Store) -> HashSet<Point> {
        let mut result = HashSet::new();
        for pt in &store.0 {
            let [a, b, ..] = pt.0.compress().to_bytes();
            if points.contains(&u16::from_le_bytes([a, b])) {
                result.insert(*pt);
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use curve25519_dalek::scalar::Scalar;

    #[test]
    fn commit_and_verify_zero_blinding() {
        let blinding = Scalar::ZERO;
        let v = Scalar::from(42u8);
        let c = commit(&v, &blinding);
        let expected = Point(v * Point::h().0);
        assert_eq!(c, expected);
        assert_eq!(c, commit(&v, &blinding));
    }

    #[test]
    fn commit_random_blinding() {
        let v = Scalar::from(100u8);
        let blinding = random_scalar();
        let c = commit(&v, &blinding);
        let blinding2 = random_scalar();
        assert!(c != commit(&v, &blinding2));
    }
}

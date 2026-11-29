//! Content addressing, framed cryptographic hashing, and deterministic utility hashers.
//!
//! All content-addressed hashes use [`FramedHasher`], which prefixes every byte
//! slice and string with its 64-bit little-endian length so distinct sequences
//! cannot collide by concatenation (`("ab", "c") != ("a", "bc")`).

use std::fmt;

/// Deterministic fast hash map alias for lookup-only sparse tables.
///
/// Never iterate over a `FastHashMap` in an order-sensitive path without
/// sorting by a canonical key first.
pub type FastHashMap<K, V> = rustc_hash::FxHashMap<K, V>;

/// Deterministic fast hash set alias for membership-only sparse tables.
///
/// Never iterate over a `FastHashSet` in an order-sensitive path without
/// sorting by a canonical key first.
pub type FastHashSet<K> = rustc_hash::FxHashSet<K>;

/// 256-bit BLAKE3 content address for units, terms, types, and ZIR graphs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentAddress(pub [u8; 32]);

impl ContentAddress {
    /// Returns the underlying 32 bytes.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Formats the address as a lowercase 64-character hexadecimal string.
    #[must_use]
    pub fn to_hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &byte in &self.0 {
            out.push(HEX[(byte >> 4) as usize] as char);
            out.push(HEX[(byte & 0x0f) as usize] as char);
        }
        out
    }
}

impl fmt::Display for ContentAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Domain-separated, length-framed BLAKE3-256 hasher.
///
/// Every variable-length item is framed by its 64-bit little-endian byte length
/// to guarantee injectivity of the encoded byte stream.
#[derive(Clone, Debug)]
pub struct FramedHasher {
    inner: blake3::Hasher,
}

impl FramedHasher {
    /// Starts a framed hash under an explicit domain separation tag.
    #[must_use]
    pub fn with_domain(domain: &str) -> Self {
        let mut hasher = Self {
            inner: blake3::Hasher::new(),
        };
        hasher.write_str(domain);
        hasher
    }

    /// Writes a single discriminant tag byte.
    pub fn write_tag(&mut self, tag: u8) {
        self.inner.update(&[tag]);
    }

    /// Writes a 32-bit unsigned integer in little-endian order.
    pub fn write_u32(&mut self, value: u32) {
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 64-bit unsigned integer in little-endian order.
    pub fn write_u64(&mut self, value: u64) {
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 64-bit signed integer in little-endian order.
    pub fn write_i64(&mut self, value: i64) {
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a length-prefixed byte slice.
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_u64(bytes.len() as u64);
        self.inner.update(bytes);
    }

    /// Writes a length-prefixed UTF-8 string.
    pub fn write_str(&mut self, text: &str) {
        self.write_bytes(text.as_bytes());
    }

    /// Writes a nested [`ContentAddress`].
    pub fn write_address(&mut self, addr: &ContentAddress) {
        self.inner.update(&addr.0);
    }

    /// Finalizes the framed digest into a [`ContentAddress`].
    #[must_use]
    pub fn finish(self) -> ContentAddress {
        ContentAddress(*self.inner.finalize().as_bytes())
    }
}

/// 64-bit FNV-1a hash (offset basis `0xcbf29ce484222325`, prime `0x100000001b3`).
///
/// Reference: Fowler, Noll, and Vo, IETF draft `draft-eastlake-fnv-21` §2.
#[must_use]
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    const OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;
    let mut hash = OFFSET_BASIS;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(PRIME);
    }
    hash
}

/// Deterministic SplitMix64 generator for seeded property tests and fixtures.
///
/// Reference: Steele, Lea, and Flood, OOPSLA 2014 (doi:10.1145/2660193.2660195).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    /// Creates a generator initialized with `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Advances the state and returns the next 64-bit output.
    pub fn next_u64(&mut self) -> u64 {
        const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
        self.state = self.state.wrapping_add(GAMMA);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn framed_hasher_prevents_concatenation_collisions() {
        let mut h1 = FramedHasher::with_domain("zed.test");
        h1.write_str("ab");
        h1.write_str("c");

        let mut h2 = FramedHasher::with_domain("zed.test");
        h2.write_str("a");
        h2.write_str("bc");

        let a1 = h1.finish();
        let a2 = h2.finish();
        assert_ne!(a1, a2);
        assert_eq!(a1.as_bytes().len(), 32);
        assert_eq!(a1.to_string().len(), 64);

        let mut h3 = FramedHasher::with_domain("zed.nested");
        h3.write_tag(7);
        h3.write_u32(11);
        h3.write_i64(-13);
        h3.write_address(&a1);
        assert_ne!(h3.finish(), a1);
    }

    #[test]
    fn fnv1a_matches_standard_vectors() {
        assert_eq!(fnv1a_64(b""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(fnv1a_64(b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fnv1a_64(b"foobar"), 0x8594_4171_f739_67e8);
    }

    #[test]
    fn splitmix64_is_deterministic() {
        let mut a = SplitMix64::new(42);
        let mut b = SplitMix64::new(42);
        for _ in 0..16 {
            assert_eq!(a.next_u64(), b.next_u64());
        }
    }
}

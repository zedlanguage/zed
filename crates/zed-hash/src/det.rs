//! Deterministic non-cryptographic hashing and lookup-only hash map/set aliases.
//!
//! # Determinism Rule
//!
//! [`FxHashMap`], [`FxHashSet`], [`FastHashMap`], and [`FastHashSet`] are
//! strictly for **lookup-only** and **membership-only** sparse tables.
//!
//! **NEVER iterate over an unordered hash map or hash set in order-sensitive
//! compiler, solver, diagnostic, or codegen paths** without sorting entries by
//! a canonical key first. For ordered iteration, prefer dense `Vec` tables
//! indexed by `Copy` `u32` IDs, `SymMap` / `SymSet`, or `BTreeMap` / `BTreeSet`.

use std::hash::{BuildHasher, Hash, Hasher as StdHasher};

/// Deterministic fast hash map alias for **lookup-only** sparse tables.
///
/// # Warning
///
/// Never iterate over an `FxHashMap` in an order-sensitive path without sorting
/// entries by a canonical key first.
pub type FxHashMap<K, V> = rustc_hash::FxHashMap<K, V>;

/// Deterministic fast hash set alias for **membership-only** sparse tables.
///
/// # Warning
///
/// Never iterate over an `FxHashSet` in an order-sensitive path without sorting
/// elements by a canonical key first.
pub type FxHashSet<K> = rustc_hash::FxHashSet<K>;

/// Backwards-compatible alias for [`FxHashMap`] (lookup-only sparse table).
///
/// # Warning
///
/// Never iterate over a `FastHashMap` in an order-sensitive path without
/// sorting entries by a canonical key first.
pub type FastHashMap<K, V> = FxHashMap<K, V>;

/// Backwards-compatible alias for [`FxHashSet`] (membership-only sparse table).
///
/// # Warning
///
/// Never iterate over a `FastHashSet` in an order-sensitive path without
/// sorting elements by a canonical key first.
pub type FastHashSet<K> = FxHashSet<K>;

/// Default fixed seed for [`DetHasher`] and [`DetBuildHasher`].
pub const DEFAULT_SEED: u64 = 0x243f_6a88_85a3_08d3;

const K1: u64 = 0x9e37_79b9_7f4a_7c15;
const K2: u64 = 0xbf58_476d_1ce4_e5b9;
const K3: u64 = 0x94d0_49bb_1331_11eb;

#[inline]
const fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(K2);
    z = (z ^ (z >> 27)).wrapping_mul(K3);
    z ^ (z >> 31)
}

/// Fixed-seed, platform-width-independent 64-bit deterministic [`std::hash::Hasher`].
///
/// Unlike `std::collections::hash_map::DefaultHasher` (which is explicitly
/// unstable across compiler versions and seeded randomly in `HashMap`),
/// `DetHasher` produces identical 64-bit hashes across runs, builds, and target
/// pointer widths. Every `write` call frames its byte length so trailing zero
/// bytes cannot collide (`b"a"` vs `b"a\0"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DetHasher {
    state: u64,
}

impl DetHasher {
    /// Creates a deterministic hasher initialized with [`DEFAULT_SEED`].
    #[must_use]
    pub const fn new() -> Self {
        Self::with_seed(DEFAULT_SEED)
    }

    /// Creates a deterministic hasher initialized with an explicit 64-bit `seed`.
    #[must_use]
    pub const fn with_seed(seed: u64) -> Self {
        Self {
            state: mix64(seed ^ K1),
        }
    }

    /// Hashes a single value deterministically using [`DEFAULT_SEED`].
    #[must_use]
    #[inline]
    pub fn hash_one<T: Hash + ?Sized>(value: &T) -> u64 {
        Self::hash_one_seeded(DEFAULT_SEED, value)
    }

    /// Hashes a single value deterministically using `seed`.
    #[must_use]
    #[inline]
    pub fn hash_one_seeded<T: Hash + ?Sized>(seed: u64, value: &T) -> u64 {
        let mut hasher = Self::with_seed(seed);
        value.hash(&mut hasher);
        hasher.finish()
    }

    #[inline]
    fn absorb(&mut self, word: u64) {
        self.state = (self.state ^ word).wrapping_mul(K1).rotate_left(27);
    }
}

impl Default for DetHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl StdHasher for DetHasher {
    #[inline]
    fn finish(&self) -> u64 {
        mix64(self.state)
    }

    fn write(&mut self, bytes: &[u8]) {
        let len64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        self.absorb(len64);

        let (chunks, rem) = bytes.as_chunks::<8>();
        for &chunk in chunks {
            self.absorb(u64::from_le_bytes(chunk));
        }

        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            self.absorb(u64::from_le_bytes(tail));
        }
    }

    fn write_u8(&mut self, i: u8) {
        self.absorb(u64::from(i));
    }

    fn write_u16(&mut self, i: u16) {
        self.absorb(u64::from(i));
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.absorb(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.absorb(i);
    }

    fn write_u128(&mut self, i: u128) {
        self.absorb(i as u64);
        self.absorb((i >> 64) as u64);
    }

    fn write_usize(&mut self, i: usize) {
        self.absorb(u64::try_from(i).unwrap_or(u64::MAX));
    }

    fn write_isize(&mut self, i: isize) {
        let signed = i64::try_from(i).unwrap_or(if i < 0 { i64::MIN } else { i64::MAX });
        self.absorb(signed as u64);
    }
}

/// Fixed-seed [`BuildHasher`] constructing [`DetHasher`] instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DetBuildHasher {
    seed: u64,
}

impl DetBuildHasher {
    /// Creates a builder using [`DEFAULT_SEED`].
    #[must_use]
    pub const fn new() -> Self {
        Self { seed: DEFAULT_SEED }
    }

    /// Creates a builder with an explicit 64-bit `seed`.
    #[must_use]
    pub const fn with_seed(seed: u64) -> Self {
        Self { seed }
    }

    /// Returns the configured seed.
    #[must_use]
    pub const fn seed(self) -> u64 {
        self.seed
    }
}

impl Default for DetBuildHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl BuildHasher for DetBuildHasher {
    type Hasher = DetHasher;

    fn build_hasher(&self) -> Self::Hasher {
        DetHasher::with_seed(self.seed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn det_hasher_is_deterministic_seeded_and_length_framed() {
        assert_eq!(DetHasher::default(), DetHasher::new());
        assert_eq!(DetBuildHasher::default(), DetBuildHasher::new());
        assert_eq!(DetBuildHasher::new().seed(), DEFAULT_SEED);

        let a = DetHasher::hash_one("compiler_symbol");
        let b = DetHasher::hash_one("compiler_symbol");
        assert_eq!(a, b);
        assert_ne!(a, DetHasher::hash_one_seeded(1, "compiler_symbol"));

        let bh = DetBuildHasher::with_seed(99);
        assert_eq!(bh.seed(), 99);
        assert_eq!(
            bh.hash_one("compiler_symbol"),
            DetHasher::hash_one_seeded(99, "compiler_symbol")
        );

        // Length framing prevents trailing-zero and split collisions.
        let mut h1 = DetHasher::new();
        h1.write(b"a");
        let mut h2 = DetHasher::new();
        h2.write(b"a\0");
        assert_ne!(h1.finish(), h2.finish());

        let mut c1 = DetHasher::new();
        c1.write(b"ab");
        c1.write(b"c");
        let mut c2 = DetHasher::new();
        c2.write(b"a");
        c2.write(b"bc");
        assert_ne!(c1.finish(), c2.finish());
    }

    #[test]
    fn det_hasher_exercises_chunks_remainder_and_all_integer_writes() {
        let mut h = DetHasher::new();
        h.write(b"0123456789abcdef_tail");
        h.write(b"");
        h.write_u8(1);
        h.write_u16(2);
        h.write_u32(3);
        h.write_u64(4);
        h.write_u128(5);
        h.write_usize(6);
        h.write_isize(-1);
        let out = h.finish();
        assert_ne!(out, 0);

        // A1-26 / C1-06: `write_isize` sign-extends canonically to 64 bits so
        // negative `isize` matches `write_i64` identically on 32-bit and 64-bit targets.
        let mut h_isize = DetHasher::new();
        h_isize.write_isize(-1);
        let mut h_i64 = DetHasher::new();
        h_i64.write_i64(-1);
        let mut h_sim32_sign_ext = DetHasher::new();
        h_sim32_sign_ext.write_i64(i64::from(-1i32));
        let mut h_sim32_zero_ext = DetHasher::new();
        h_sim32_zero_ext.write_u64(u64::from((-1i32) as u32));
        let mut h_u64_max = DetHasher::new();
        h_u64_max.write_u64(u64::MAX);
        // Pinned fixed-width 64-bit reference digests for `DetHasher::new()`.
        const PINNED_ISIZE_NEG1: u64 = 0xfb26_fe0a_5a27_ba85;
        const PINNED_ISIZE_I32_MIN: u64 = 0x3be9_61f2_d2a2_0947;
        const PINNED_ISIZE_POS42: u64 = 0x753f_4c21_2513_7c06;
        const PINNED_ZEXT32_NEG1: u64 = 0xb38d_4ef4_cd31_2a41;
        assert_eq!(h_isize.finish(), PINNED_ISIZE_NEG1);
        assert_eq!(h_isize.finish(), h_i64.finish());
        assert_eq!(h_isize.finish(), h_sim32_sign_ext.finish());
        assert_eq!(h_isize.finish(), h_u64_max.finish());
        assert_eq!(h_sim32_zero_ext.finish(), PINNED_ZEXT32_NEG1);
        assert_ne!(h_isize.finish(), h_sim32_zero_ext.finish());

        // Also pin `i32::MIN` sign-extension vs 32-bit unsigned zero-extension.
        let mut h_i32min_isize = DetHasher::new();
        h_i32min_isize.write_isize(i32::MIN as isize);
        let mut h_i32min_i64 = DetHasher::new();
        h_i32min_i64.write_i64(i64::from(i32::MIN));
        let mut h_i32min_zext = DetHasher::new();
        h_i32min_zext.write_u64(u64::from(i32::MIN as u32));
        assert_eq!(h_i32min_isize.finish(), PINNED_ISIZE_I32_MIN);
        assert_eq!(h_i32min_isize.finish(), h_i32min_i64.finish());
        assert_ne!(h_i32min_isize.finish(), h_i32min_zext.finish());

        let mut h_pos_isize = DetHasher::new();
        h_pos_isize.write_isize(42);
        let mut h_pos_i64 = DetHasher::new();
        h_pos_i64.write_i64(42);
        assert_eq!(h_pos_isize.finish(), PINNED_ISIZE_POS42);
        assert_eq!(h_pos_isize.finish(), h_pos_i64.finish());

        let mut h_same = DetHasher::new();
        h_same.write(b"0123456789abcdef_tail");
        h_same.write(b"");
        h_same.write_u8(1);
        h_same.write_u16(2);
        h_same.write_u32(3);
        h_same.write_u64(4);
        h_same.write_u128(5);
        h_same.write_usize(6);
        h_same.write_isize(-1);
        assert_eq!(out, h_same.finish());

        // Single-bit input flip changes output.
        assert_ne!(DetHasher::hash_one(&0u64), DetHasher::hash_one(&1u64));
    }

    #[test]
    fn fx_and_fast_map_aliases_work_for_lookup() {
        let mut map: FxHashMap<&str, u32> = FastHashMap::default();
        map.insert("alpha", 1);
        map.insert("beta", 2);
        assert_eq!(map.get("alpha"), Some(&1));

        let mut set: FxHashSet<u32> = FastHashSet::default();
        set.insert(42);
        assert!(set.contains(&42));
    }
}

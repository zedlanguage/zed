//! Domain-separated framed BLAKE3 structured hasher (`design/05-05 §4.1`,
//! `design/03-02 §2.2`).
//!
//! Mirrors `zed-hash`'s `KIND_*` framing tags and `zed.domain.*.v1` BLAKE3
//! key-derivation contexts byte-for-byte without depending on any compiler crate.

use crate::heap::{RtError, RtHeap};
use crate::memo::word_hash::hash_heap_word_dag;
use crate::memo::{FactAddr, KeyCoordinate, MemoCallInput, MemoContextId, MemoError};
use crate::owned::WordRef;
use crate::word::{CANON_NAN_BITS, Word, tag};

// Exact `zed-hash` framing kind tags (`crates/zed-hash/src/hasher.rs`).
pub(super) const KIND_CUSTOM_DOMAIN: u8 = 0x00;
pub(super) const KIND_TAG: u8 = 0x01;
pub(super) const KIND_BOOL: u8 = 0x02;
pub(super) const KIND_U8: u8 = 0x03;
pub(super) const KIND_U32: u8 = 0x04;
pub(super) const KIND_U64: u8 = 0x05;
pub(super) const KIND_I64: u8 = 0x06;
pub(super) const KIND_U128: u8 = 0x07;
pub(super) const KIND_I128: u8 = 0x08;
pub(super) const KIND_BYTES: u8 = 0x09;
pub(super) const KIND_STR: u8 = 0x0a;
pub(super) const KIND_DIGEST: u8 = 0x0b;
pub(super) const KIND_SLICE: u8 = 0x0c;
pub(super) const KIND_VARIANT: u8 = 0x0e;
pub(super) const KIND_END: u8 = 0x0f;

// Canonical value discriminants (unifying inline `i64`/`BigInt`, `Rope`, `Bytes`,
// `Array`/`PVec`/`PamSeq`, and `PMap`/`PSet` identically to `word_cmp.rs`).
pub(super) const VAL_UNIT: u8 = 1;
pub(super) const VAL_BOOL: u8 = 2;
pub(super) const VAL_INT: u8 = 3;
pub(super) const VAL_F64: u8 = 4;
pub(super) const VAL_ATOM: u8 = 5;
pub(super) const VAL_STR: u8 = 6;
pub(super) const VAL_BYTES: u8 = 7;
pub(super) const VAL_TUPLE: u8 = 8;
pub(super) const VAL_SEQ: u8 = 9;
pub(super) const VAL_RECORD: u8 = 10;
pub(super) const VAL_MAP: u8 = 11;
pub(super) const VAL_RANGE: u8 = 12;
pub(super) const VAL_INTERVAL_SET: u8 = 13;

// Keypath coordinate discriminants (`design/03-02 §2.2`).
const FACT_KIND_FACTORED: u8 = 1;
const FACT_KIND_KEYPATH: u8 = 2;
const COORD_VALUE: u8 = 1;
const COORD_STEP: u8 = 2;
const COORD_WAVE: u8 = 3;
const COORD_FIELD: u8 = 4;
const COORD_TUPLE_INDEX: u8 = 5;
const COORD_SEQ_ORIGIN: u8 = 6;

/// Typed domain-separation context for [`FactHasher`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FactDomain<'a> {
    /// Canonical runtime value hash (`"zed.domain.value.v1"`, matching `zed_hash::Domain::Value`).
    Value,
    /// Runtime fact address `(static_node_addr, dynamic_keypath)` (`"zed.domain.fact_addr.v1"`).
    FactAddr,
    /// SCC-invariant factored memoization context (`"zed.domain.memo_context.v1"`).
    MemoContext,
    /// Custom length-framed string domain (matching `zed_hash::Hasher::with_domain`).
    Custom(&'a str),
}

/// Canonicalizes an IEEE-754 `f64` for bit-exact memo key hashing:
/// - Any NaN payload maps to [`CANON_NAN_BITS`] (`0x7ff8_0000_0000_0000`).
/// - `-0.0` (`0x8000_0000_0000_0000`) and `+0.0` (`0x0000_0000_0000_0000`)
///   remain distinct bit keys, matching `word_cmp.rs` (`f64::total_cmp`) so
///   signed-zero-sensitive functions (`1.0 / x`) never collide in `@memoized`.
#[inline]
#[must_use]
pub fn canonical_f64_key_bits(value: f64) -> u64 {
    if value.is_nan() {
        CANON_NAN_BITS
    } else {
        value.to_bits()
    }
}

/// Domain-separated, length-framed BLAKE3-256 structured hasher for runtime facts.
#[derive(Clone, Debug)]
pub struct FactHasher {
    inner: blake3::Hasher,
}

impl FactHasher {
    /// Initializes a framed BLAKE3 hasher under `domain`.
    #[must_use]
    pub fn new(domain: FactDomain<'_>) -> Self {
        match domain {
            FactDomain::Value => Self {
                inner: blake3::Hasher::new_derive_key("zed.domain.value.v1"),
            },
            FactDomain::FactAddr => Self {
                inner: blake3::Hasher::new_derive_key("zed.domain.fact_addr.v1"),
            },
            FactDomain::MemoContext => Self {
                inner: blake3::Hasher::new_derive_key("zed.domain.memo_context.v1"),
            },
            FactDomain::Custom(tag_str) => {
                let mut h = Self {
                    inner: blake3::Hasher::new(),
                };
                h.inner.update(&[KIND_CUSTOM_DOMAIN]);
                h.write_len(tag_str.len());
                h.inner.update(tag_str.as_bytes());
                h
            }
        }
    }

    /// Writes a discriminant tag byte.
    #[inline]
    pub fn write_tag(&mut self, tag_byte: u8) {
        self.inner.update(&[KIND_TAG, tag_byte]);
    }

    /// Writes a boolean flag.
    #[inline]
    pub fn write_bool(&mut self, value: bool) {
        self.inner.update(&[KIND_BOOL, u8::from(value)]);
    }

    /// Writes a single unsigned byte.
    #[inline]
    pub fn write_u8(&mut self, value: u8) {
        self.inner.update(&[KIND_U8, value]);
    }

    /// Writes a 32-bit unsigned integer (little-endian).
    #[inline]
    pub fn write_u32(&mut self, value: u32) {
        self.inner.update(&[KIND_U32]);
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 64-bit unsigned integer (little-endian).
    #[inline]
    pub fn write_u64(&mut self, value: u64) {
        self.inner.update(&[KIND_U64]);
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 64-bit signed integer (little-endian).
    #[inline]
    pub fn write_i64(&mut self, value: i64) {
        self.inner.update(&[KIND_I64]);
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 128-bit unsigned integer (little-endian).
    #[inline]
    pub fn write_u128(&mut self, value: u128) {
        self.inner.update(&[KIND_U128]);
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a 128-bit signed integer (little-endian).
    #[inline]
    pub fn write_i128(&mut self, value: i128) {
        self.inner.update(&[KIND_I128]);
        self.inner.update(&value.to_le_bytes());
    }

    /// Writes a canonicalized IEEE-754 `f64` bit pattern.
    #[inline]
    pub fn write_f64_canonical(&mut self, value: f64) {
        self.write_u64(canonical_f64_key_bits(value));
    }

    /// Writes a length-framed byte slice.
    #[inline]
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        self.inner.update(&[KIND_BYTES]);
        self.write_len(bytes.len());
        self.inner.update(bytes);
    }

    /// Writes a length-framed UTF-8 string.
    #[inline]
    pub fn write_str(&mut self, text: &str) {
        self.inner.update(&[KIND_STR]);
        self.write_len(text.len());
        self.inner.update(text.as_bytes());
    }

    /// Writes a nested 256-bit [`FactAddr`].
    #[inline]
    pub fn write_addr(&mut self, addr: FactAddr) {
        self.inner.update(&[KIND_DIGEST]);
        self.inner.update(addr.as_bytes());
    }

    /// Writes a canonical structural digest of `word` (zero-alloc for immediate scalars).
    pub fn write_word(&mut self, heap: &RtHeap, word: WordRef<'_>) -> Result<(), MemoError> {
        let digest = Self::hash_word(heap, word)?;
        self.write_addr(digest);
        Ok(())
    }

    /// Finalizes the framed stream into a 256-bit [`FactAddr`].
    #[inline]
    #[must_use]
    pub fn finish(self) -> FactAddr {
        FactAddr::from_bytes(*self.inner.finalize().as_bytes())
    }

    /// Computes the canonical structural BLAKE3 digest of any live runtime value.
    ///
    /// - Zero heap allocation for immediate scalars (`Unit`, `Bool`, `Int`, `F64`, bare `Atom`).
    /// - Iterative `O(1)`-stack post-order Merkle-DAG traversal with `O(1)` per-node
    ///   address memoization (`O(V + E)` even on deep diamond DAGs and 100k-deep chains).
    /// - Rejects [`crate::heap::ObjTag::Closure`] with [`MemoError::ClosureNotHashable`].
    pub fn hash_word(heap: &RtHeap, word: WordRef<'_>) -> Result<FactAddr, MemoError> {
        let raw = heap.check_ref(word)?;
        if raw.is_scalar() {
            return hash_scalar_word(raw);
        }
        hash_heap_word_dag(heap, raw)
    }

    /// Computes an SCC-invariant [`MemoContextId`] by hashing `static_node_addr`
    /// together with read-only invariant parameters once for the enclosing arena frame.
    pub fn factor_context(
        heap: &RtHeap,
        static_node_addr: FactAddr,
        invariant_args: &[WordRef<'_>],
    ) -> Result<MemoContextId, MemoError> {
        let mut h = Self::new(FactDomain::MemoContext);
        h.write_addr(static_node_addr);
        h.write_raw(&[KIND_SLICE]);
        h.write_len(invariant_args.len());
        for &arg in invariant_args {
            h.write_word(heap, arg)?;
            h.write_raw(&[KIND_END]);
        }
        Ok(MemoContextId(h.finish()))
    }

    /// Derives a per-lookup [`FactAddr`] from a pre-factored [`MemoContextId`]
    /// and only the varying arguments (`O(|varying_args|)`, zero allocation when
    /// `varying_args` are immediate scalars).
    pub fn factored_key(
        heap: &RtHeap,
        context: MemoContextId,
        varying_args: &[WordRef<'_>],
    ) -> Result<FactAddr, MemoError> {
        let mut h = Self::new(FactDomain::FactAddr);
        h.write_tag(FACT_KIND_FACTORED);
        h.write_addr(context.as_addr());
        h.write_raw(&[KIND_SLICE]);
        h.write_len(varying_args.len());
        for &arg in varying_args {
            h.write_word(heap, arg)?;
            h.write_raw(&[KIND_END]);
        }
        Ok(h.finish())
    }

    /// Zero-allocation fast path deriving a [`FactAddr`] from `context` and
    /// immediate scalar [`Word`] arguments (`Unit`/`Bool`/`Int`/`F64`/`Atom`).
    pub fn factored_key_scalars(
        context: MemoContextId,
        varying_scalars: &[Word],
    ) -> Result<FactAddr, MemoError> {
        let mut h = Self::new(FactDomain::FactAddr);
        h.write_tag(FACT_KIND_FACTORED);
        h.write_addr(context.as_addr());
        h.write_raw(&[KIND_SLICE]);
        h.write_len(varying_scalars.len());
        for &w in varying_scalars {
            if w.is_heap_ptr() {
                return Err(MemoError::Heap(RtError::RefCount {
                    reason: "factored_key_scalars accepts immediate scalars only",
                }));
            }
            h.write_addr(hash_scalar_word(w)?);
            h.write_raw(&[KIND_END]);
        }
        Ok(h.finish())
    }

    /// Hashes a [`MemoCallInput`], strictly excluding diagnostic `call_location`.
    pub fn hash_call_input(
        heap: &RtHeap,
        input: &MemoCallInput<'_>,
    ) -> Result<FactAddr, MemoError> {
        let _ignored_diag = input.call_location;
        Self::factored_key(heap, input.context, input.varying_args)
    }

    /// Computes a canonical `FactAddress = (static_node_addr, dynamic_keypath)` digest.
    pub fn fact_address(
        heap: &RtHeap,
        static_node_addr: FactAddr,
        keypath: &[KeyCoordinate<'_>],
    ) -> Result<FactAddr, MemoError> {
        let mut h = Self::new(FactDomain::FactAddr);
        h.write_tag(FACT_KIND_KEYPATH);
        h.write_addr(static_node_addr);
        h.write_raw(&[KIND_SLICE]);
        h.write_len(keypath.len());
        for coord in keypath {
            write_key_coordinate(&mut h, heap, *coord)?;
            h.write_raw(&[KIND_END]);
        }
        Ok(h.finish())
    }

    /// Writes an enum variant tag paired with its framed payload and closing sentinel,
    /// matching `zed_hash::Hasher::write_variant` byte-for-byte.
    #[inline]
    pub(crate) fn write_variant(&mut self, tag: u8, encode_payload: impl FnOnce(&mut Self)) {
        self.inner.update(&[KIND_VARIANT, tag]);
        encode_payload(self);
        self.inner.update(&[KIND_END]);
    }

    #[inline]
    pub(super) fn write_raw(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    #[inline]
    pub(super) fn write_len(&mut self, len: usize) {
        let len64 = u64::try_from(len).unwrap_or(u64::MAX);
        self.inner.update(&len64.to_le_bytes());
    }
}

fn write_key_coordinate(
    h: &mut FactHasher,
    heap: &RtHeap,
    coord: KeyCoordinate<'_>,
) -> Result<(), MemoError> {
    match coord {
        KeyCoordinate::Value(w) => {
            h.write_raw(&[KIND_VARIANT, COORD_VALUE]);
            h.write_word(heap, w)?;
        }
        KeyCoordinate::Step(t) => {
            h.write_raw(&[KIND_VARIANT, COORD_STEP]);
            h.write_u64(t);
        }
        KeyCoordinate::Wave(outer, nested) => {
            h.write_raw(&[KIND_VARIANT, COORD_WAVE]);
            h.write_u64(outer);
            h.write_raw(&[KIND_SLICE]);
            h.write_len(nested.len());
            for &c in nested {
                h.write_u64(c);
                h.write_raw(&[KIND_END]);
            }
        }
        KeyCoordinate::Field(fid) => {
            h.write_raw(&[KIND_VARIANT, COORD_FIELD]);
            h.write_u32(fid);
        }
        KeyCoordinate::TupleIndex(idx) => {
            h.write_raw(&[KIND_VARIANT, COORD_TUPLE_INDEX]);
            h.write_u32(idx);
        }
        KeyCoordinate::SeqOrigin(id) => {
            h.write_raw(&[KIND_VARIANT, COORD_SEQ_ORIGIN]);
            h.write_u64(id);
        }
    }
    h.write_raw(&[KIND_END]);
    Ok(())
}

pub(super) fn hash_canonical_int(sign: i8, limbs: &[u64]) -> FactAddr {
    let mut trimmed = limbs;
    while trimmed.last() == Some(&0) {
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    let norm_sign: u8 = if trimmed.is_empty() || sign == 0 {
        0
    } else if sign > 0 {
        1
    } else {
        2
    };
    let mut h = FactHasher::new(FactDomain::Value);
    h.write_raw(&[KIND_VARIANT, VAL_INT]);
    h.write_u8(norm_sign);
    h.write_len(trimmed.len());
    for &limb in trimmed {
        h.write_u64(limb);
    }
    h.write_raw(&[KIND_END]);
    h.finish()
}

pub(super) fn hash_scalar_word(word: Word) -> Result<FactAddr, MemoError> {
    if word.is_small_str() {
        let (buf, len) = word.unpack_small_bytes();
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_raw(&[KIND_VARIANT, VAL_STR]);
        h.write_u64(len as u64);
        h.write_raw(&buf[..len]);
        h.write_raw(&[KIND_END]);
        return Ok(h.finish());
    }
    if word.is_small_bytes() {
        let (buf, len) = word.unpack_small_bytes();
        let mut h = FactHasher::new(FactDomain::Value);
        h.write_raw(&[KIND_VARIANT, VAL_BYTES]);
        h.write_bytes(&buf[..len]);
        h.write_raw(&[KIND_END]);
        return Ok(h.finish());
    }
    match word.tag() {
        tag::UNIT => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_UNIT, KIND_END]);
            Ok(h.finish())
        }
        tag::BOOL => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_BOOL]);
            h.write_bool(word.payload_bits() != 0);
            h.write_raw(&[KIND_END]);
            Ok(h.finish())
        }
        tag::INT => {
            let n = word.payload_bits().cast_signed();
            if n == 0 {
                Ok(hash_canonical_int(0, &[]))
            } else {
                let sign = if n > 0 { 1 } else { -1 };
                Ok(hash_canonical_int(sign, &[n.unsigned_abs()]))
            }
        }
        tag::F64 => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_F64]);
            h.write_f64_canonical(f64::from_bits(word.payload_bits()));
            h.write_raw(&[KIND_END]);
            Ok(h.finish())
        }
        tag::ATOM => {
            let mut h = FactHasher::new(FactDomain::Value);
            h.write_raw(&[KIND_VARIANT, VAL_ATOM]);
            h.write_u32(word.payload_bits() as u32);
            h.write_bool(false);
            h.write_raw(&[KIND_END]);
            Ok(h.finish())
        }
        other => Err(MemoError::Heap(RtError::NotHeapPtr { tag: other })),
    }
}

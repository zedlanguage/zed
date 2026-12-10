//! BLAKE3 content-addressed fact-address memoization subsystem (`R5-02b/fact-cache`,
//! `design/05-05 §4` & `§5.1`, `design/03-02 §2.2`, `design/03-05 §5.4`).
//!
//! Provides:
//! - Domain-separated framed BLAKE3-256 [`FactAddr`] digests matching `zed-hash`
//!   framing byte-for-byte, canonical bit-exact IEEE-754 float normalization,
//!   iterative `O(V + E)` Merkle-DAG structural [`Word`] hashing (`O(1)` native
//!   stack on 100k-deep chains), and `O(1)` SCC-invariant context factoring
//!   ([`MemoContextId`]).
//! - [`MemoArena`]: single-threaded sequential-downgrade `@memoizationArena`
//!   with exact [`OwnedWord`] RC ownership, Adapton/BSalaC [`CutoffResult`]
//!   early cutoff, epoch eviction, memory-budget caps ([`MemoLimits`]),
//!   optional `@cryptosafe` byte wiping ([`ArenaPolicy::CryptoWipeOnDrop`]),
//!   and deterministic single-point boundary reclamation (`live_objects() == 0`).
//! - [`ConcurrentMemoArena`]: 100% safe-Rust CAS-based growing table
//!   (`ConcurrentHashGrow`) with cooperative multi-worker migration (readers
//!   avoid read-path mutexes but may spin briefly on concurrent slot write or
//!   migration), transitive atomic RC promotion ([`PromotedWord`]), zero data
//!   races, and single-point arena teardown (`live_objects() == 0`).

#![forbid(unsafe_code)]

mod arena;
mod arena_ops;
mod concurrent;
mod concurrent_grow;
mod concurrent_table;
#[cfg(test)]
mod concurrent_tests;
mod hasher;
mod scope;
mod word_hash;

use std::fmt;
use std::sync::atomic::{Ordering, compiler_fence};

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::owned::{OwnedWord, WordRef};
use crate::word::{Word, builtin_atom, tag};

pub use self::arena::MemoArena;
pub use self::concurrent::ConcurrentMemoArena;
pub use self::concurrent_table::{ConcurrentHit, ConcurrentInsertOutcome};
pub use self::hasher::{FactDomain, FactHasher, canonical_f64_key_bits};
pub use self::scope::MemoScopeStack;

/// 256-bit domain-separated BLAKE3 content address (`FactAddress = (static_node_addr, keypath)`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct FactAddr([u8; 32]);

impl FactAddr {
    /// All-zero sentinel address.
    pub const ZERO: Self = Self([0u8; 32]);

    /// Constructs a [`FactAddr`] from raw 32-byte BLAKE3 output.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Borrows the raw 32-byte digest.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Extracts the first 64 bits (little-endian) for open-addressed table indexing.
    #[inline]
    #[must_use]
    pub const fn u64_prefix(self) -> u64 {
        u64::from_le_bytes([
            self.0[0], self.0[1], self.0[2], self.0[3], self.0[4], self.0[5], self.0[6], self.0[7],
        ])
    }

    /// Splits the 32 bytes into four little-endian `u64` lanes for atomic slot storage.
    #[inline]
    #[must_use]
    pub(crate) const fn to_u64_lanes(self) -> [u64; 4] {
        let b = self.0;
        [
            u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]),
        ]
    }

    /// Reconstructs a [`FactAddr`] from four little-endian `u64` lanes.
    #[inline]
    #[must_use]
    pub(crate) const fn from_u64_lanes(lanes: [u64; 4]) -> Self {
        let a = lanes[0].to_le_bytes();
        let b = lanes[1].to_le_bytes();
        let c = lanes[2].to_le_bytes();
        let d = lanes[3].to_le_bytes();
        Self([
            a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3], b[4], b[5],
            b[6], b[7], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], d[0], d[1], d[2], d[3],
            d[4], d[5], d[6], d[7],
        ])
    }

    /// Encodes this 32-byte digest as a 64-character lowercase hex string.
    #[must_use]
    pub fn to_hex(self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for byte in self.0 {
            out.push(HEX[(byte >> 4) as usize] as char);
            out.push(HEX[(byte & 0x0f) as usize] as char);
        }
        out
    }

    /// Decodes a 64-character hexadecimal string into a [`FactAddr`].
    pub fn from_hex(hex: &str) -> Result<Self, MemoError> {
        let bytes = hex.as_bytes();
        if bytes.len() != 64 {
            return Err(MemoError::InvalidHex);
        }
        let mut out = [0u8; 32];
        for (idx, chunk) in bytes.as_chunks::<2>().0.iter().enumerate() {
            let hi = decode_nibble(chunk[0]).ok_or(MemoError::InvalidHex)?;
            let lo = decode_nibble(chunk[1]).ok_or(MemoError::InvalidHex)?;
            out[idx] = (hi << 4) | lo;
        }
        Ok(Self(out))
    }

    /// Zeroes this digest's backing 32 bytes directly in place with a fence barrier.
    pub(crate) fn scrub_in_place(&mut self) {
        scrub_bytes(&mut self.0);
    }
}

const fn decode_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

impl fmt::Debug for FactAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FactAddr({})", self.to_hex())
    }
}

impl fmt::Display for FactAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Pre-hashed SCC-invariant memoization context handle (`design/05-05 §4.1(2)`).
///
/// Captures `(static_node_addr, invariant_args)` once into an arena frame so
/// per-lookup keys hash only the varying arguments in `O(1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MemoContextId(pub(crate) FactAddr);

impl MemoContextId {
    /// Returns the underlying 256-bit context digest.
    #[inline]
    #[must_use]
    pub const fn as_addr(self) -> FactAddr {
        self.0
    }

    /// Borrows the raw 32-byte context digest.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }
}

/// One typed coordinate along a runtime keypath (`design/03-02 §2.2`).
#[derive(Clone, Copy, Debug)]
pub enum KeyCoordinate<'a> {
    /// Collection key or function argument value.
    Value(WordRef<'a>),
    /// Generation loop step index `t`.
    Step(u64),
    /// Hierarchical stream wave stamp `(outer, nested_coords)`.
    Wave(u64, &'a [u64]),
    /// Record field identifier.
    Field(u32),
    /// Positional tuple index.
    TupleIndex(u32),
    /// Stable `Seq` element origin identifier.
    SeqOrigin(u64),
}

/// Call-site memo key input separating semantic key arguments from diagnostic
/// metadata (`call_location`) that MUST be excluded from cache keys (`design/05-05 §4.1`).
#[derive(Clone, Copy, Debug)]
pub struct MemoCallInput<'a> {
    /// Pre-factored SCC-invariant context identifier.
    pub context: MemoContextId,
    /// Varying call arguments hashed into the cache key.
    pub varying_args: &'a [WordRef<'a>],
    /// Diagnostic-only source/call-site provenance (strictly excluded from hashing).
    pub call_location: Option<&'a str>,
}

/// Storage teardown policy for `@memoizationArena` instances.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ArenaPolicy {
    /// Standard release-on-boundary policy.
    #[default]
    Standard,
    /// Zeroes key/value/metadata slabs on release and `Drop` for `@cryptosafe` compatibility.
    CryptoWipeOnDrop,
}

/// Resource budget limits enforced by [`MemoArena`] and [`ConcurrentMemoArena`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MemoLimits {
    /// Optional ceiling on total cached entries.
    pub max_entries: Option<usize>,
    /// Optional ceiling on table + entry metadata slab bytes.
    pub max_bytes: Option<usize>,
}

impl MemoLimits {
    /// Creates an unbounded limit configuration.
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            max_entries: None,
            max_bytes: None,
        }
    }

    /// Configures a maximum byte budget for arena storage.
    #[must_use]
    pub const fn with_max_bytes(mut self, max_bytes: usize) -> Self {
        self.max_bytes = Some(max_bytes);
        self
    }

    /// Configures a maximum entry count for arena storage.
    #[must_use]
    pub const fn with_max_entries(mut self, max_entries: usize) -> Self {
        self.max_entries = Some(max_entries);
        self
    }
}

/// Adapton / BSalaC early-cutoff outcome returned by [`MemoArena::cutoff_update`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CutoffResult {
    /// Recomputed value matched prior cached value (structural `==` and `FactAddr`),
    /// permitting immediate downstream propagation cutoff.
    Unchanged {
        /// Updated verification epoch.
        epoch: u64,
        /// Canonical BLAKE3 value digest.
        value_digest: FactAddr,
    },
    /// Fact was newly inserted or its cached value changed.
    Updated {
        /// Commit epoch.
        epoch: u64,
        /// Prior value digest when an existing entry changed (`None` on fresh insert).
        prev_digest: Option<FactAddr>,
        /// New canonical BLAKE3 value digest.
        new_digest: FactAddr,
    },
}

/// Immutable per-entry metadata exposed for downstream dirty-cone verification & eviction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoEntryMeta {
    /// Content-addressed lookup key.
    pub fact_addr: FactAddr,
    /// Canonical BLAKE3 digest of the cached value.
    pub value_digest: FactAddr,
    /// Epoch when the cached value was last written or verified.
    pub epoch: u64,
    /// Most recent epoch when this entry was accessed or written.
    pub last_accessed_epoch: u64,
}

/// Deterministic operational statistics for a memoization arena.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoStats {
    /// Live entries currently retained in the arena.
    pub entries: usize,
    /// Allocated open-addressed slot capacity.
    pub capacity: usize,
    /// Total cache lookup hits.
    pub hits: u64,
    /// Total cache lookup misses.
    pub misses: u64,
    /// Total fresh insertions.
    pub inserts: u64,
    /// Total `cutoff_update` early-cutoff hits (`Unchanged`).
    pub cutoff_hits: u64,
    /// Total `cutoff_update` writes (`Updated`).
    pub cutoff_updates: u64,
    /// Total entries reclaimed via epoch eviction.
    pub evictions: u64,
    /// Currently accounted table + entry slab bytes.
    pub bytes_used: usize,
    /// Total table growth resizes performed.
    pub resizes: u64,
}

/// Failure returned by memoization hashing, insertion, lookup, or teardown operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MemoError {
    /// Arena memory budget exceeded (`#outOfMemory`).
    #[error(
        "memo arena byte budget exceeded (requested {requested_bytes} bytes, limit {limit_bytes})"
    )]
    BudgetExceeded {
        /// Total bytes required after the attempted operation.
        requested_bytes: usize,
        /// Configured byte ceiling.
        limit_bytes: usize,
    },
    /// Arena entry-count limit exceeded (`#outOfMemory`).
    #[error("memo arena entry limit exceeded (limit {limit_entries})")]
    EntryLimitExceeded {
        /// Configured entry ceiling.
        limit_entries: usize,
    },
    /// Attempted to hash an opaque closure value into a memo key or value digest.
    #[error("closures cannot be hashed into canonical memo fact addresses")]
    ClosureNotHashable,
    /// Value or arena operation referenced a different [`RtHeap`] instance.
    #[error("memo arena value belongs to a different RtHeap instance")]
    HeapMismatch,
    /// Table reached its maximum representable capacity.
    #[error("memo arena exceeded maximum table capacity")]
    CapacityOverflow,
    /// Underlying [`RtHeap`] runtime error.
    #[error("runtime heap error: {0}")]
    Heap(#[from] RtError),
    /// Invalid hexadecimal encoding for [`FactAddr::from_hex`].
    #[error("invalid 64-character hex FactAddr")]
    InvalidHex,
}

impl MemoError {
    /// Maps this error to Zed's canonical runtime failure atom ID (`builtin_atom`).
    #[must_use]
    pub const fn builtin_atom_id(&self) -> u32 {
        match self {
            Self::BudgetExceeded { .. }
            | Self::EntryLimitExceeded { .. }
            | Self::CapacityOverflow => builtin_atom::OUT_OF_MEMORY,
            Self::ClosureNotHashable => builtin_atom::TYPE_MISMATCH,
            Self::HeapMismatch => builtin_atom::CONTRACT_MISMATCH,
            Self::InvalidHex => builtin_atom::INVALID_LIMIT,
            Self::Heap(err) => match err {
                RtError::OutOfMemory { .. } => builtin_atom::OUT_OF_MEMORY,
                RtError::OutOfBounds { .. } => builtin_atom::OUT_OF_BOUNDS,
                RtError::InvalidUtf8 { .. } => builtin_atom::INVALID_UTF8,
                RtError::NotHeapPtr { .. } | RtError::TagMismatch { .. } => {
                    builtin_atom::TYPE_MISMATCH
                }
                RtError::RefCount { .. } => builtin_atom::CONTRACT_MISMATCH,
                RtError::InvalidRange { .. } => builtin_atom::INVALID_LIMIT,
            },
        }
    }
}

/// Move-only, thread-safe (`Send + Sync`) owned runtime value whose heap
/// subgraph has been transitively promoted to atomic reference counting via
/// [`RtHeap::promote_rc_atomic`].
///
/// Bound to its originating [`RtHeap`] instance ID so cross-heap release or
/// insertion fails closed with [`MemoError::HeapMismatch`].
#[derive(Debug)]
pub struct PromotedWord {
    pub(crate) word: Word,
    pub(crate) heap_id: u64,
}

impl PromotedWord {
    /// Wraps an immediate scalar [`Word`] with zero RC or heap binding.
    pub fn from_scalar(word: Word) -> Result<Self, MemoError> {
        if !matches!(
            word.tag(),
            tag::UNIT | tag::BOOL | tag::INT | tag::F64 | tag::ATOM
        ) {
            return Err(MemoError::Heap(RtError::RefCount {
                reason: "cannot wrap raw heap pointer or unknown tag as scalar PromotedWord",
            }));
        }
        Ok(Self { word, heap_id: 0 })
    }

    /// Transitively promotes an [`OwnedWord`] to atomic-RC mode on `heap` and
    /// transfers ownership into a `Send + Sync` [`PromotedWord`].
    ///
    /// On failure, returns the untouched [`OwnedWord`] back to the caller so
    /// zero references are leaked.
    pub fn promote(heap: &mut RtHeap, owned: OwnedWord) -> Result<Self, (OwnedWord, MemoError)> {
        let word = match heap.check_owned(&owned) {
            Ok(w) => w,
            Err(err) => return Err((owned, MemoError::Heap(err))),
        };
        if let Err(err) = heap.promote_rc_atomic_inner(word) {
            return Err((owned, MemoError::Heap(err)));
        }
        let heap_id = if word.is_heap_ptr() {
            heap.heap_id()
        } else {
            0
        };
        Ok(Self { word, heap_id })
    }

    /// Atomically retains an independent [`PromotedWord`] handle on `heap`.
    pub fn retain_on_heap(&self, heap: &RtHeap) -> Result<Self, MemoError> {
        if self.word.is_heap_ptr() && self.heap_id != heap.heap_id() {
            return Err(MemoError::HeapMismatch);
        }
        heap.inc_rc_atomic_inner(self.word)?;
        Ok(Self {
            word: self.word,
            heap_id: self.heap_id,
        })
    }

    /// Releases this promoted value back to `heap` using atomic RC decrement.
    pub fn release(self, heap: &mut RtHeap) -> Result<(), (Self, MemoError)> {
        if self.word.is_heap_ptr() && self.heap_id != heap.heap_id() {
            return Err((self, MemoError::HeapMismatch));
        }
        if let Err(err) = heap.dec_rc_atomic_inner(self.word) {
            return Err((self, MemoError::Heap(err)));
        }
        Ok(())
    }

    /// Returns `true` iff this handle references an atomic-RC heap object on `heap`
    /// (`false` for immediate scalars).
    pub fn is_atomic_rc_on_heap(&self, heap: &RtHeap) -> Result<bool, MemoError> {
        if self.word.is_heap_ptr() && self.heap_id != heap.heap_id() {
            return Err(MemoError::HeapMismatch);
        }
        Ok(heap.is_atomic_rc_inner(self.word)?)
    }

    /// Returns the raw [`Word`] value without transferring ownership.
    #[inline]
    #[must_use]
    pub const fn as_raw_word(&self) -> Word {
        self.word
    }

    /// Returns the owning heap instance ID (`0` for immediate scalars).
    #[inline]
    #[must_use]
    pub const fn heap_id(&self) -> u64 {
        self.heap_id
    }
}

/// Safe-Rust zeroing barrier preventing dead-store elimination for `@cryptosafe`
/// arena teardown (`ArenaPolicy::CryptoWipeOnDrop`).
pub(crate) fn scrub_bytes(buf: &mut [u8]) {
    buf.fill(0);
    compiler_fence(Ordering::SeqCst);
    std::hint::black_box(&*buf);
}

/// Safe-Rust zeroing barrier for `u32` index slabs.
pub(crate) fn scrub_u32_slice(buf: &mut [u32]) {
    buf.fill(0);
    compiler_fence(Ordering::SeqCst);
    std::hint::black_box(&*buf);
}

//! Wire format definitions, deterministic `O(1)` address-to-node indexing,
//! anti-OOM limits, and contiguous [`FfiArenaBuf`] storage (`design/05-06 §9.3`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::heap::{ObjTag, RtError};

/// 8-byte magic header identifying Zed flat-arena wire format v1.
pub const ARENA_MAGIC: [u8; 8] = *b"ZEDARNA1";
/// Current flat-arena wire format version.
pub const ARENA_VERSION: u32 = 1;
/// Fixed header size in bytes (8-byte aligned, root metadata at offset `0`).
pub const ARENA_HEADER_BYTES: usize = 64;
/// Fixed node record size in bytes inside the node table.
pub const ARENA_NODE_BYTES: usize = 24;
/// Domain separation prefix for flat-arena BLAKE3 content digests.
pub const ARENA_HASH_DOMAIN: &str = "zed.rt.ffi_arena.v1";

/// Structural kind of one serialized node in [`FfiArenaBuf`].
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArenaKind {
    /// Immediate `()`.
    Unit = 0,
    /// Immediate `bool` (`flags = 0 | 1`).
    Bool = 1,
    /// Immediate `i64` (`data_a = value as u64`).
    Int = 2,
    /// Immediate canonical IEEE-754 `f64` (`data_a = f64::to_bits()`).
    F64 = 3,
    /// Immediate bare atom (`meta = atom_id`).
    Atom = 4,
    /// UTF-8 string with mandatory trailing NUL (`meta = len`, `len + 1` bytes in payload).
    Str = 5,
    /// Raw immutable byte slice (`meta = len` bytes in payload).
    Bytes = 6,
    /// Boxed arbitrary-precision integer (`flags = sign`, `meta = limb_count`).
    BigInt = 7,
    /// Exact integer range (`flags = range_flags`, 24-byte `(start, end, step)` in payload).
    Range = 8,
    /// Fixed-length tuple (`meta = len` child `u32` node IDs).
    Tuple = 9,
    /// Flat array (`meta = len` child `u32` node IDs).
    Array = 10,
    /// Persistent sequence (`meta = len` child `u32` node IDs).
    PVec = 11,
    /// Ordered set (`meta = len` strictly ascending child `u32` node IDs).
    PSet = 12,
    /// Ordered map (`meta = len` strictly ascending `(key_id, val_id)` pairs).
    PMap = 13,
    /// Sorted-field record (`meta = len` strictly ascending `(field_sym, val_id)` pairs).
    Record = 14,
    /// Tagged atom with payload (`meta = atom_id`, `data_a = payload_node_id`).
    AtomPayload = 15,
}

impl ArenaKind {
    /// Decodes a wire byte into an [`ArenaKind`], failing closed on unknown tags.
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Unit),
            1 => Some(Self::Bool),
            2 => Some(Self::Int),
            3 => Some(Self::F64),
            4 => Some(Self::Atom),
            5 => Some(Self::Str),
            6 => Some(Self::Bytes),
            7 => Some(Self::BigInt),
            8 => Some(Self::Range),
            9 => Some(Self::Tuple),
            10 => Some(Self::Array),
            11 => Some(Self::PVec),
            12 => Some(Self::PSet),
            13 => Some(Self::PMap),
            14 => Some(Self::Record),
            15 => Some(Self::AtomPayload),
            _ => None,
        }
    }
}

/// Decoded 24-byte node entry inside [`FfiArenaBuf`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaNode {
    /// Node value kind.
    pub kind: ArenaKind,
    /// Kind-specific flags (bool value, bigint sign, range flags).
    pub flags: u8,
    /// Reserved 16-bit field (must be `0`).
    pub aux: u16,
    /// Kind-specific count or atom ID.
    pub meta: u32,
    /// Primary 64-bit word (immediate value, child ID, or payload byte offset).
    pub data_a: u64,
    /// Secondary 64-bit word (reserved `0` in v1).
    pub data_b: u64,
}

impl ArenaNode {
    /// Appends this node as 24 little-endian bytes to `out`.
    #[inline]
    pub fn write_le(self, out: &mut Vec<u8>) {
        let mut buf = [0u8; ARENA_NODE_BYTES];
        buf[0] = self.kind as u8;
        buf[1] = self.flags;
        buf[2..4].copy_from_slice(&self.aux.to_le_bytes());
        buf[4..8].copy_from_slice(&self.meta.to_le_bytes());
        buf[8..16].copy_from_slice(&self.data_a.to_le_bytes());
        buf[16..24].copy_from_slice(&self.data_b.to_le_bytes());
        out.extend_from_slice(&buf);
    }

    /// Reads one 24-byte node record from `slice`, failing closed on unknown kind or non-zero reserved bits.
    #[inline]
    pub fn read_le(slice: &[u8]) -> Result<Self, FfiArenaError> {
        let Ok(raw): Result<&[u8; ARENA_NODE_BYTES], _> = slice
            .get(..ARENA_NODE_BYTES)
            .ok_or(())
            .and_then(|s| s.try_into().map_err(|_| ()))
        else {
            return Err(FfiArenaError::TruncatedBuffer {
                needed: ARENA_NODE_BYTES,
                actual: slice.len(),
            });
        };
        let kind = ArenaKind::from_u8(raw[0]).ok_or(FfiArenaError::InvalidNodeKind(raw[0]))?;
        let flags = raw[1];
        let aux = u16::from_le_bytes([raw[2], raw[3]]);
        let meta = u32::from_le_bytes([raw[4], raw[5], raw[6], raw[7]]);
        let data_a = u64::from_le_bytes([
            raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15],
        ]);
        let data_b = u64::from_le_bytes([
            raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23],
        ]);
        if aux != 0 || data_b != 0 {
            return Err(FfiArenaError::NonZeroReservedField);
        }
        Ok(Self {
            kind,
            flags,
            aux,
            meta,
            data_a,
            data_b,
        })
    }
}

/// Explicit anti-OOM and anti-DoS bounds enforced during flat-arena encoding and decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FfiArenaLimits {
    /// Maximum unique nodes allowed in one arena.
    pub max_nodes: u32,
    /// Maximum total contiguous buffer size in bytes.
    pub max_bytes: usize,
    /// Maximum direct children/entries per single container node.
    pub max_children_per_node: u32,
    /// Maximum iterative traversal stack depth.
    pub max_depth: usize,
}

impl FfiArenaLimits {
    /// Default conservative anti-OOM limits (`1M` nodes, `64 MiB`, `256K` children, depth `65_536`).
    pub const DEFAULT: Self = Self {
        max_nodes: 1_048_576,
        max_bytes: 64 * 1024 * 1024,
        max_children_per_node: 262_144,
        max_depth: 65_536,
    };
}

impl Default for FfiArenaLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Summary telemetry produced alongside an encoded [`FfiArenaBuf`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FfiArenaStats {
    /// Total serialized node records in the arena.
    pub node_count: u32,
    /// Number of deduplicated heap-allocated objects in the arena.
    pub unique_heap_nodes: u32,
    /// Number of DAG edges resolved via memoized shared node IDs (zero duplication).
    pub shared_edges: u64,
    /// Total contiguous arena byte length (`header + node_table + payload`).
    pub total_bytes: usize,
    /// Payload section byte length.
    pub payload_bytes: usize,
}

/// Fail-closed error returned by flat-arena serialization, validation, or decoding.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FfiArenaError {
    /// Buffer is shorter than required for a header, node record, or payload slice.
    #[error("truncated ffi arena buffer: needed {needed} bytes, got {actual}")]
    TruncatedBuffer {
        /// Minimum required byte count.
        needed: usize,
        /// Actual available byte count.
        actual: usize,
    },
    /// Header magic bytes do not match [`ARENA_MAGIC`].
    #[error("invalid ffi arena magic header")]
    InvalidMagic,
    /// Unsupported wire format version.
    #[error("unsupported ffi arena version {0}")]
    UnsupportedVersion(u32),
    /// Header flags contain unknown reserved bits.
    #[error("invalid ffi arena header flags {0:#x}")]
    InvalidFlags(u32),
    /// Arena contains zero nodes or an out-of-range root node ID.
    #[error("invalid root node {root_id} for arena with {node_count} nodes")]
    InvalidRoot {
        /// Declared root node index.
        root_id: u32,
        /// Declared total node count.
        node_count: u32,
    },
    /// Declared payload offset does not match the end of the node table or exceeds buffer length.
    #[error("invalid payload offset {offset} for {node_count} nodes in {buf_len}-byte buffer")]
    InvalidPayloadOffset {
        /// Declared byte offset.
        offset: u64,
        /// Declared node count.
        node_count: u32,
        /// Buffer length in bytes.
        buf_len: usize,
    },
    /// BLAKE3 digest mismatch (corrupted or tampered wire buffer).
    #[error("ffi arena content digest mismatch")]
    DigestMismatch,
    /// Unknown wire node kind discriminant.
    #[error("invalid arena node kind {0}")]
    InvalidNodeKind(u8),
    /// Reserved node header bits are non-zero.
    #[error("non-zero reserved field in arena node")]
    NonZeroReservedField,
    /// Child node reference violates strict postorder acyclicity (`child_id >= parent_id`).
    #[error("cyclic or forward node reference: child {child_id} >= parent {parent_id}")]
    CycleOrForwardRef {
        /// Referenced child node index.
        child_id: u32,
        /// Enclosing parent node index.
        parent_id: u32,
    },
    /// Payload slice offset/length overflows or falls outside the payload section.
    #[error("payload slice [{offset}..+{len}) out of bounds (payload len {payload_len})")]
    PayloadOutOfBounds {
        /// Byte offset inside payload section.
        offset: u64,
        /// Requested byte length.
        len: u64,
        /// Available payload length.
        payload_len: usize,
    },
    /// Encoded string is not valid UTF-8 or lacks its mandatory trailing NUL byte.
    #[error("invalid UTF-8 or missing trailing NUL in arena string node {0}")]
    InvalidUtf8OrNul(u32),
    /// Encoded boolean, bigint, or range carries invalid metadata or zero step.
    #[error("invalid scalar/range/bigint payload in node {node_id}: {reason}")]
    InvalidNodePayload {
        /// Offending node ID.
        node_id: u32,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Set, map, or record keys are not strictly ascending (unsorted or duplicate).
    #[error("unsorted or duplicate keys in container node {0}")]
    UnsortedOrDuplicateKey(u32),
    /// Heap object tag cannot be serialized across C FFI (e.g., `Closure`).
    #[error("unsupported runtime object tag for FFI arena export: {0:?}")]
    UnsupportedObjectTag(ObjTag),
    /// Configured node, byte, child-count, or depth limit exceeded.
    #[error("ffi arena limit exceeded ({kind}): {actual} > {limit}")]
    LimitExceeded {
        /// Name of exceeded budget.
        kind: &'static str,
        /// Observed value.
        actual: usize,
        /// Configured ceiling.
        limit: usize,
    },
    /// Underlying runtime heap error during encode or decode.
    #[error("runtime heap error during ffi arena operation: {0}")]
    Runtime(#[from] RtError),
}

/// Deterministic `O(1)` open-addressed table mapping heap pointer bits (`u64`) to arena `node_id` (`u32`).
///
/// Uses power-of-two linear probing with Fibonacci multiplicative hashing; zero `std::collections::HashMap`.
#[derive(Clone, Debug, Default)]
pub(crate) struct U64NodeMap {
    keys: Vec<u64>,
    vals: Vec<u32>,
    len: usize,
}

impl U64NodeMap {
    pub(crate) fn with_capacity(cap: usize) -> Self {
        let slots = cap.saturating_mul(2).max(16).next_power_of_two();
        Self {
            keys: vec![0; slots],
            vals: vec![0; slots],
            len: 0,
        }
    }

    #[inline]
    fn slot(key: u64, mask: usize) -> usize {
        ((key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize) & mask
    }

    pub(crate) fn get(&self, key: u64) -> Option<u32> {
        let mask = self.keys.len() - 1;
        let mut idx = Self::slot(key, mask);
        loop {
            let k = self.keys[idx];
            if k == key {
                return Some(self.vals[idx]);
            }
            if k == 0 {
                return None;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(crate) fn insert(&mut self, key: u64, val: u32) {
        if (self.len + 1) * 10 >= self.keys.len() * 7 {
            self.grow(self.keys.len() * 2);
        }
        let mask = self.keys.len() - 1;
        let mut idx = Self::slot(key, mask);
        loop {
            if self.keys[idx] == 0 {
                self.keys[idx] = key;
                self.vals[idx] = val;
                self.len += 1;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn grow(&mut self, new_cap: usize) {
        let old_keys = std::mem::replace(&mut self.keys, vec![0; new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        let mask = new_cap - 1;
        for (k, v) in old_keys.into_iter().zip(old_vals) {
            if k != 0 {
                let mut idx = Self::slot(k, mask);
                while self.keys[idx] != 0 {
                    idx = (idx + 1) & mask;
                }
                self.keys[idx] = k;
                self.vals[idx] = v;
            }
        }
    }
}

/// Computes the canonical framed BLAKE3 content digest of a flat arena buffer.
#[must_use]
pub fn compute_arena_digest(header_prefix: &[u8], body: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ARENA_HASH_DOMAIN.as_bytes());
    h.update(&[0]);
    h.update(header_prefix);
    h.update(body);
    *h.finalize().as_bytes()
}

/// Single contiguous flat-arena allocation carrying a DAG-preserving serialized Zed value.
///
/// Mirrors the single `malloc()` arena block contract (`design/05-06 §9.3`):
/// freeing the entire exported structure (regardless of nesting depth or sharing)
/// is `O(1)` via [`Self::clear_and_free`] or `Drop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiArenaBuf {
    bytes: Vec<u8>,
    stats: FfiArenaStats,
}

impl FfiArenaBuf {
    pub(crate) const fn from_parts(bytes: Vec<u8>, stats: FfiArenaStats) -> Self {
        Self { bytes, stats }
    }

    /// Returns the raw contiguous arena bytes (`len == 0` after [`Self::clear_and_free`]).
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Consumes this arena and returns its underlying contiguous byte buffer.
    #[must_use]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Returns encode telemetry for this arena.
    #[must_use]
    pub const fn stats(&self) -> FfiArenaStats {
        self.stats
    }

    /// Returns the declared root node ID, or `None` if freed/empty.
    #[must_use]
    pub fn root_id(&self) -> Option<u32> {
        if self.bytes.len() < ARENA_HEADER_BYTES {
            return None;
        }
        Some(u32::from_le_bytes([
            self.bytes[20],
            self.bytes[21],
            self.bytes[22],
            self.bytes[23],
        ]))
    }

    /// Returns the 32-byte BLAKE3 content hash stored in the header, or `None` if freed/empty.
    #[must_use]
    pub fn content_hash(&self) -> Option<[u8; 32]> {
        if self.bytes.len() < ARENA_HEADER_BYTES {
            return None;
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&self.bytes[32..64]);
        Some(out)
    }

    /// Reads node `id` directly from the contiguous node table without copying.
    pub fn node(&self, id: u32) -> Result<ArenaNode, FfiArenaError> {
        let off = ARENA_HEADER_BYTES.saturating_add((id as usize).saturating_mul(ARENA_NODE_BYTES));
        let end = off.saturating_add(ARENA_NODE_BYTES);
        let slice = self
            .bytes
            .get(off..end)
            .ok_or(FfiArenaError::TruncatedBuffer {
                needed: end,
                actual: self.bytes.len(),
            })?;
        ArenaNode::read_le(slice)
    }

    /// Idempotent `O(1)` release mirroring C `<prefix>_free(root)` (`design/05-06 §9.3(2)`):
    /// drops the single contiguous buffer and resets all counts to zero.
    pub fn clear_and_free(&mut self) {
        self.bytes.clear();
        self.bytes.shrink_to_fit();
        self.stats = FfiArenaStats::default();
    }
}

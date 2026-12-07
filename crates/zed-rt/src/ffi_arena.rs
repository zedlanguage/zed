//! Symmetric `O(N)` DAG-preserving flat-arena FFI marshaling, lent-argument
//! boundary validation, and zero-copy read-only `DLPack` v1.0 tensor capsules
//! with `held(by:)` refcount pinning (`R7-03a/dag-export`, `design/05-06 §9`).
//!
//! Strictly `#![forbid(unsafe_code)]`, strictly iterative `O(N)` DAG traversal
//! preserving shared sub-DAGs in a single contiguous arena block (`O(1)` free),
//! fail-closed cycle/bounds/UTF-8/key-order verification, and deterministic
//! `DLManagedTensorVersioned` deleter cleanup (`live_objects() == 0`).

#![forbid(unsafe_code)]

/// Flat-arena wire format header, node records, bounds, and BLAKE3 integrity.
pub mod codec;
/// Strictly iterative `O(N)` bounds-checked, cycle-rejecting arena decoder.
pub mod decode;
mod decode_keyed;
/// Safe-Rust `DLPack` v1.0 `DLManagedTensorVersioned` descriptors and geometry.
pub mod dlpack;
/// Safe-Rust `held(by:)` refcount-pin registry for `DLPack` v1.0 capsules.
pub mod dlpack_registry;
/// Strictly iterative `O(N)` DAG-preserving flat-arena serializer.
pub mod encode;
mod encode_payload;
mod holder_map;
/// Symmetric lent-argument boundary validators (`invalidArgument` diagnostics).
pub mod validate;

pub use codec::{
    ARENA_HASH_DOMAIN, ARENA_HEADER_BYTES, ARENA_MAGIC, ARENA_NODE_BYTES, ARENA_VERSION, ArenaKind,
    ArenaNode, FfiArenaBuf, FfiArenaError, FfiArenaLimits, FfiArenaStats,
};
pub use decode::decode_dag_arena;
pub use dlpack::{
    DLDataType, DLDataTypeCode, DLDevice, DLDeviceType, DLManagedTensorVersioned,
    DLPACK_FLAG_BITMASK_IS_COPIED, DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED,
    DLPACK_FLAG_BITMASK_READ_ONLY, DLPACK_MAJOR_VERSION, DLPACK_MINOR_VERSION, DLPackVersion,
    DLTensorDescriptor, DlPackError, DlPackImportMode, HeldTensorRegistry, MAX_DLPACK_RANK,
    compute_checked_tensor_span,
};
pub use encode::encode_dag_arena;
pub use validate::{
    InvalidArgReason, InvalidArgReport, LentSliceDesc, LentStrDesc, validate_ascending_keys,
    validate_lent_slice, validate_lent_str, validate_union_tag,
};

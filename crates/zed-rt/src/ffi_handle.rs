//! Safe-Rust generational FFI handle registry, linear `mustConsume(by:, else:)`
//! ownership tokens, fallible C finalizer return-code mapping, `held(by:)`
//! pinned-buffer lifecycle tracking, and zero-allocation DAG-postorder Step-2
//! stop-release unwinding (`R7-03a/foreign-call`, `design/05-06 §§3–5, 8`).
//!
//! Strictly `#![forbid(unsafe_code)]`, strictly iterative `O(V + E)` DAG walk,
//! deterministic framed BLAKE3 handle/registry digests, and direct [`crate::RtHeap`]
//! refcount pinning so every lifecycle path maintains `heap.live_objects() == 0`.

#![forbid(unsafe_code)]

mod consume;
/// Fail-closed FFI handle error definitions.
pub mod error;
/// Generational handle registry and linear consume / held-buffer operations.
pub mod registry;
/// Zero-allocation DAG-postorder Step-2 stop-release unwinding and BLAKE3 digests.
pub mod stop;
#[cfg(test)]
mod stop_tests;
/// Core FFI handle descriptors, failure atoms, return-code mappings, and reports.
pub mod types;

pub use error::FfiHandleError;
pub use registry::FfiHandleRegistry;
pub use stop::{
    FFI_HANDLE_HASH_DOMAIN, FFI_REGISTRY_HASH_DOMAIN, compute_handle_digest,
    compute_registry_digest, digest_to_hex,
};
pub use types::{
    ConsumeMode, ConsumeOutcome, FailureAtom, FinalizerReturnMapping, HandleConsumePolicy,
    HandleId, HandleKind, HandleLeakDiag, HandleSpec, HandleState, StopReleaseAction,
    StopReleaseEntry, StopReleaseReport,
};

//! Standalone minimal Zed native runtime (`R1-03a` + `R1-03b`).
//!
//! Intentionally depends on **zero compiler, kernel, or Cranelift crates** so
//! compiled Zed executables stay well under 1 MB and decoupled from the compiler.
//!
//! # Architecture
//! - [`word`]: 16-byte `#[repr(C)]` tagged [`Word`] ABI (`Unit`, `Bool`, `Int`,
//!   `F64` with canonical quiet NaN, bare `Atom`, and `HeapPtr`) plus inline scalar ops.
//! - [`heap`]: Single-allocation `[RcHeader | payload]` precise RC heap (`RtHeap`)
//!   with iterative `O(1)`-stack deallocation, Perceus uniqueness & in-place reuse,
//!   and explicit memory-budget accounting.
//! - [`rope`]: AVL-balanced immutable UTF-8 rope strings with `O(1)` amortized
//!   concatenation and `O(log N)` byte/char indexing and boundary-checked splitting.
//! - [`objects`]: Tuples, flat arrays, boxed arbitrary-precision integers, tagged
//!   failure atom payloads, and closures.
//! - [`limits`]: Checked `MainLimits` resource configuration and [`LimitTracker`].
//! - [`ports`]: Capability-based R1 ports (`stdio`, `fs`, `clock`) with [`MemoryPortHost`]
//!   and [`StdPortHost`].
//! - [`replay`]: Lossless binary [`ReplayLog`], [`RecordingHost`], and [`ReplayHost`].
//! - [`stack`]: Explicit recursion depth [`StackGuard`] and per-execution [`RtContext`].
//! - [`abi`]: Unmangled `extern "C" fn zed_rt_*` entrypoints for Cranelift JIT & AOT.

pub mod abi;
pub mod abi_objects;
pub mod abi_ports;
pub mod heap;
mod heap_raw;
pub mod limits;
pub mod objects;
mod port_cap;
pub mod ports;
pub mod record;
pub mod replay;
mod replay_codec;
pub mod rope;
mod rope_balance;
pub mod stack;
pub mod word;

pub use heap::{ObjTag, RcHeader, RopeConcatBody, RtError, RtHeap, RtStats};
pub use heap_raw::object_layout;
pub use limits::{LimitError, LimitTracker, MainLimits};
pub use ports::{
    ClockReading, MemoryPortHost, PortCaps, PortError, RtPortHost, StdPortHost, normalize_port_path,
};
pub use record::RecordField;
pub use replay::{RecordingHost, ReplayEvent, ReplayHost, ReplayLog};
pub use stack::{DEFAULT_STACK_LIMIT, RtContext, StackGuard};
pub use word::{CANON_NAN_BITS, Word, builtin_atom, tag};

/// Execution scheduler interface allowing serial execution in `R1` and
/// heartbeat work-stealing in `R3` without changing callers.
pub trait Scheduler {
    /// Runs two independent computations and returns both results.
    fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce() -> A + Send,
        FB: FnOnce() -> B + Send,
        A: Send,
        B: Send;
}

/// Deterministic single-threaded baseline scheduler.
#[derive(Clone, Copy, Debug, Default)]
pub struct SerialScheduler;

impl Scheduler for SerialScheduler {
    fn join<A, B, FA, FB>(&self, fa: FA, fb: FB) -> (A, B)
    where
        FA: FnOnce() -> A + Send,
        FB: FnOnce() -> B + Send,
        A: Send,
        B: Send,
    {
        (fa(), fb())
    }
}

//! Core types, failure-atom mappings, consume contracts, and error diagnostics
//! for [`super`].

#![forbid(unsafe_code)]

use std::fmt;

use crate::port_types::ResourceConsumeContract;
use crate::word::{Word, builtin_atom};

pub use super::error::FfiHandleError;

/// Generational handle token uniquely identifying a live foreign resource.
///
/// Pairing a dense slot index with a monotonically increasing non-zero
/// generation counter prevents use-after-consume and ABA aliasing across slot
/// reuse in `O(1)` time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HandleId {
    /// Zero-based slot index inside [`super::FfiHandleRegistry`].
    pub slot: u32,
    /// Non-zero generation counter assigned when the slot was allocated.
    pub generation: u32,
}

impl HandleId {
    /// Constructs a [`HandleId`] from raw slot and generation counters.
    #[must_use]
    pub const fn new(slot: u32, generation: u32) -> Self {
        Self { slot, generation }
    }
}

impl fmt::Display for HandleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "h{}@g{}", self.slot, self.generation)
    }
}

/// Classification of a managed foreign handle or resource token (`design/05-06 §§2–4, 8`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum HandleKind {
    /// Non-null foreign opaque pointer validated for target alignment (`Ptr(T)`).
    OpaquePtr {
        /// Raw non-zero pointer address.
        raw_addr: u64,
        /// Nominal foreign type label (e.g. `"sqlite3"`, `"Ring"`).
        type_tag: String,
        /// Required byte alignment (power of two `>= 1`).
        required_align: u32,
    },
    /// Domain-refined integer handle (`@foreign type Fd = i32[0..]`).
    IntegerFd {
        /// Raw integer descriptor value (must satisfy `raw_fd >= min_valid`).
        raw_fd: i64,
        /// Inclusive lower bound excluding sentinel error values (e.g. `0`).
        min_valid: i64,
    },
    /// Pinned buffer temporarily held by a foreign holder (`with held(by:, aligned:)`).
    HeldBuffer {
        /// Raw non-zero aligned buffer address.
        raw_addr: u64,
        /// Buffer byte length.
        byte_len: u64,
        /// Required alignment in bytes (power of two `>= 1`).
        align: u32,
        /// Owning foreign holder handle (e.g. `io_uring` `Ring`).
        holder: HandleId,
    },
    /// Global library-state token or disjoint sub-state token (`design/05-06 §4.2`).
    LibraryState {
        /// Foreign library name (e.g. `"curl"`, `"openssl"`).
        library: String,
        /// Optional disjoint subsystem identifier for sub-state splitting.
        sub_state: Option<String>,
    },
}

impl HandleKind {
    /// Stable discriminant tag for framed BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::OpaquePtr { .. } => 1,
            Self::IntegerFd { .. } => 2,
            Self::HeldBuffer { .. } => 3,
            Self::LibraryState { .. } => 4,
        }
    }

    /// Validates kind-specific structural invariants (`null`, alignment, domain lower bound).
    pub fn validate(&self) -> Result<(), FfiHandleError> {
        match self {
            Self::OpaquePtr {
                raw_addr,
                type_tag,
                required_align,
            } => {
                if type_tag.trim().is_empty() {
                    return Err(FfiHandleError::EmptyIdentifier { field: "type_tag" });
                }
                validate_aligned_addr(*raw_addr, *required_align)
            }
            Self::IntegerFd { raw_fd, min_valid } => {
                if *raw_fd < *min_valid {
                    return Err(FfiHandleError::InvalidIntegerHandle {
                        raw_fd: *raw_fd,
                        min_valid: *min_valid,
                    });
                }
                Ok(())
            }
            Self::HeldBuffer {
                raw_addr, align, ..
            } => validate_aligned_addr(*raw_addr, *align),
            Self::LibraryState { library, sub_state } => {
                if library.trim().is_empty() {
                    return Err(FfiHandleError::EmptyIdentifier { field: "library" });
                }
                if let Some(sub) = sub_state
                    && sub.trim().is_empty()
                {
                    return Err(FfiHandleError::EmptyIdentifier { field: "sub_state" });
                }
                Ok(())
            }
        }
    }
}

fn validate_aligned_addr(raw_addr: u64, align: u32) -> Result<(), FfiHandleError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(FfiHandleError::InvalidAlignment { align });
    }
    if raw_addr == 0 {
        return Err(FfiHandleError::NullHandle);
    }
    let mask = u64::from(align) - 1;
    if (raw_addr & mask) != 0 {
        return Err(FfiHandleError::MisalignedPointer {
            addr: raw_addr,
            required_align: align,
        });
    }
    Ok(())
}

/// Lifecycle state of an allocated handle slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HandleState {
    /// Active and eligible for use or consumption.
    Live,
    /// Consumed cleanly via an authorized consumer or automatic release.
    ConsumedOk,
    /// Consumed via a fallible C finalizer that reported a failure atom.
    ConsumedWithFailure,
    /// Pinned `held(by:)` buffer returned to Zed ownership via `handedBack()` / `dropsHeld()`.
    HandedBack,
    /// Invalidated because the remote/isolated boundary died (`#lost`).
    Lost,
    /// Released during Step-2 abnormal DAG-postorder stop-release unwinding.
    StopReleased,
}

impl HandleState {
    /// Stable discriminant tag for framed BLAKE3 digests.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Live => 1,
            Self::ConsumedOk => 2,
            Self::ConsumedWithFailure => 3,
            Self::HandedBack => 4,
            Self::Lost => 5,
            Self::StopReleased => 6,
        }
    }
}

/// Failure or status atom produced by a fallible C finalizer or FFI boundary.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FailureAtom {
    /// Canonical success atom (`#ok`).
    Ok,
    /// Fallible C close/finalizer failure (`#closeFailed`).
    CloseFailed,
    /// Foreign handle or isolated boundary lost (`#lost`).
    Lost,
    /// OS / stream I/O failure (`#ioError`).
    IoError,
    /// Resource temporarily busy (`#busy`, e.g. `SQLITE_BUSY`).
    Busy,
    /// Invalid or stale handle error (`#invalidHandle`).
    InvalidHandle,
    /// Isolated foreign child terminated by an OS signal (`#signal`, e.g. `SIGSEGV`/`SIGABRT`).
    Signal,
    /// Isolated foreign child exited with a non-zero exit code (`#exit`).
    Exit,
    /// Custom user-declared failure atom (`#<name>`).
    Custom(String),
}

impl FailureAtom {
    /// Returns the surface atom name without the leading `#`.
    #[must_use]
    pub fn atom_name(&self) -> &str {
        match self {
            Self::Ok => "ok",
            Self::CloseFailed => "closeFailed",
            Self::Lost => "lost",
            Self::IoError => "ioError",
            Self::Busy => "busy",
            Self::InvalidHandle => "invalidHandle",
            Self::Signal => "signal",
            Self::Exit => "exit",
            Self::Custom(name) => name.as_str(),
        }
    }

    /// Stable discriminant tag for framed BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::Ok => 1,
            Self::CloseFailed => 2,
            Self::Lost => 3,
            Self::IoError => 4,
            Self::Busy => 5,
            Self::InvalidHandle => 6,
            Self::Custom(_) => 7,
            Self::Signal => 8,
            Self::Exit => 9,
        }
    }

    /// Maps built-in runtime failure atoms into their runtime [`Word::atom`] encoding.
    ///
    /// Returns `None` for FFI-domain or custom atoms whose runtime atom IDs are
    /// interned by the compiler's module `AtomTable`.
    #[must_use]
    pub const fn builtin_word(&self) -> Option<Word> {
        match self {
            Self::Ok => Some(Word::atom(builtin_atom::OK)),
            Self::IoError => Some(Word::atom(builtin_atom::IO_ERROR)),
            Self::CloseFailed
            | Self::Lost
            | Self::Busy
            | Self::InvalidHandle
            | Self::Signal
            | Self::Exit
            | Self::Custom(_) => None,
        }
    }
}

/// Maps raw integer return codes from a fallible C finalizer to a [`FailureAtom`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FinalizerReturnMapping {
    /// `0` maps to `#ok`; explicit overrides checked first, otherwise `nonzero_atom`.
    ZeroIsOk {
        /// Default failure atom for unmapped non-zero return codes.
        nonzero_atom: FailureAtom,
        /// Explicit `(raw_code, atom)` overrides (e.g. `(5, FailureAtom::Busy)`).
        overrides: Vec<(i64, FailureAtom)>,
    },
    /// Any `code >= 0` maps to `#ok`; negative codes check overrides then `negative_atom`.
    NonNegativeIsOk {
        /// Default failure atom for unmapped negative return codes.
        negative_atom: FailureAtom,
        /// Explicit `(raw_code, atom)` overrides (e.g. `(-1, FailureAtom::IoError)`).
        overrides: Vec<(i64, FailureAtom)>,
    },
    /// Explicit set of success codes, per-code overrides, and fallback failure atom.
    Custom {
        /// Return codes treated as `#ok`.
        ok_codes: Vec<i64>,
        /// Explicit `(raw_code, atom)` overrides.
        overrides: Vec<(i64, FailureAtom)>,
        /// Fallback atom when `code` matches neither `ok_codes` nor `overrides`.
        default_failure: FailureAtom,
    },
}

impl FinalizerReturnMapping {
    /// Standard C convention: `0 -> #ok`, any non-zero `-> #closeFailed`.
    #[must_use]
    pub fn zero_is_ok_close_failed() -> Self {
        Self::ZeroIsOk {
            nonzero_atom: FailureAtom::CloseFailed,
            overrides: Vec::new(),
        }
    }

    /// Evaluates the raw C return code into a deterministic [`FailureAtom`].
    #[must_use]
    pub fn map_code(&self, raw_code: i64) -> FailureAtom {
        match self {
            Self::ZeroIsOk {
                nonzero_atom,
                overrides,
            } => {
                if raw_code == 0 {
                    return FailureAtom::Ok;
                }
                for (code, atom) in overrides {
                    if *code == raw_code {
                        return atom.clone();
                    }
                }
                nonzero_atom.clone()
            }
            Self::NonNegativeIsOk {
                negative_atom,
                overrides,
            } => {
                if raw_code >= 0 {
                    return FailureAtom::Ok;
                }
                for (code, atom) in overrides {
                    if *code == raw_code {
                        return atom.clone();
                    }
                }
                negative_atom.clone()
            }
            Self::Custom {
                ok_codes,
                overrides,
                default_failure,
            } => {
                if ok_codes.contains(&raw_code) {
                    return FailureAtom::Ok;
                }
                for (code, atom) in overrides {
                    if *code == raw_code {
                        return atom.clone();
                    }
                }
                default_failure.clone()
            }
        }
    }
}

/// Consumption transition rule at a foreign call site (`design/05-06 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConsumeMode {
    /// `with consumes()`: always consumes handle regardless of finalizer return code.
    Unconditional,
    /// `with consumes(unless: code)`: retains handle ownership when finalizer returns `code`.
    UnlessCode(i64),
}

/// Ownership release policy attached to a registered handle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HandleConsumePolicy {
    /// Automatic release function `with release(fn)` invoked at last use or stop.
    AutoRelease {
        /// Release symbol or lambda name.
        release_fn: String,
    },
    /// Linear `with mustConsume(by: [...], else: "...")` contract with optional `with onAbort(fn)`.
    MustConsume {
        /// Validated linear consumption contract from [`crate::port_types`].
        contract: ResourceConsumeContract,
    },
}

/// Registration specification for a handle entering [`super::FfiHandleRegistry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleSpec {
    /// Typed handle representation and address/domain invariants.
    pub kind: HandleKind,
    /// Automatic release vs linear `mustConsume` policy.
    pub policy: HandleConsumePolicy,
    /// Live dependencies kept alive until after this handle releases (`with keeps(...)`).
    pub keeps: Vec<HandleId>,
    /// `true` iff annotated `with notPassed(duringStop: #release)` (`design/05-06 §4.1`).
    pub not_passed_during_stop: bool,
}

/// Outcome of invoking a fallible consumer transition on a live handle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConsumeOutcome {
    /// Finalizer succeeded (`#ok`) and the handle was consumed cleanly.
    ConsumedOk {
        /// Raw C return status code.
        raw_code: i64,
    },
    /// Finalizer returned a mapped failure atom; `retained` is `true` iff
    /// `ConsumeMode::UnlessCode` matched and the caller still owns the live handle.
    FailedAtom {
        /// Mapped Zed failure atom (e.g. `#closeFailed`, `#busy`, `#ioError`).
        atom: FailureAtom,
        /// Raw C return status code.
        raw_code: i64,
        /// `true` iff handle remains live and MUST still be consumed later.
        retained: bool,
    },
}

/// Diagnostic record for one unconsumed handle detected at scope exit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleLeakDiag {
    /// Handle identifier that remained live.
    pub id: HandleId,
    /// Type/resource label.
    pub label: String,
    /// `true` iff the handle carried a linear `mustConsume` contract.
    pub is_must_consume: bool,
    /// Authorized consumer transitions (empty for `AutoRelease` handles).
    pub consumers: Vec<String>,
    /// Author remediation message (`else:` text for `mustConsume`).
    pub else_msg: String,
    /// Framed BLAKE3 handle fingerprint.
    pub digest: [u8; 32],
}

/// Action taken for one handle during Step-2 DAG-postorder stop-release.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopReleaseAction {
    /// Released via `with release(fn)` auto-release hook.
    AutoReleased,
    /// Released via `with onAbort(fn)` abnormal teardown hook on a `mustConsume` handle.
    AbortedWithHook,
    /// `mustConsume` handle had no `onAbort` hook; recorded as leaked while freeing pinned heap `Word`s.
    UnabortableMustConsumeLeak,
    /// Pinned `held(by:)` buffer released during holder teardown.
    HeldBufferDropped,
}

/// Single entry emitted during Step-2 DAG-postorder stop-release (zero heap allocation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopReleaseEntry {
    /// Released handle identifier in exact execution order.
    pub id: HandleId,
    /// Action performed during stop-release.
    pub action: StopReleaseAction,
    /// Raw finalizer return code if a hook ran (`None` for unabortable leaks).
    pub raw_code: Option<i64>,
    /// `true` iff `notPassed(duringStop: #release)` permitted immediate release.
    pub not_passed_during_stop: bool,
}

/// Summary report filled by [`super::FfiHandleRegistry::stop_release_into`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StopReleaseReport {
    /// Ordered postorder trace of every handle processed during stop-release.
    pub entries: Vec<StopReleaseEntry>,
    /// Count of `mustConsume` handles lacking an `onAbort` hook.
    pub unabortable_leaks: usize,
    /// Count of pinned `RtHeap` words decremented during stop-release.
    pub pinned_words_released: usize,
}

impl StopReleaseReport {
    /// Creates a report pre-allocated for `capacity` entries so Step-2 stop-release
    /// performs zero heap allocations.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            unabortable_leaks: 0,
            pinned_words_released: 0,
        }
    }

    /// Resets counters and clears entries while preserving allocated capacity.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.unabortable_leaks = 0;
        self.pinned_words_released = 0;
    }
}

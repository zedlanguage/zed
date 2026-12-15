//! Data model for `@foreign` import declarations, execution placement,
//! marshaling operations, FP control-word isolation, and lowered call plans
//! (`design/05-06 §§1, 2.2, 3, 6, 8`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use zed_hash::Digest;

use crate::c_abi::{CAbiTarget, CFnPtrSig, CallAbiPlan};

/// Execution placement of a `@foreign` call (`design/05-06 §§1.1, 6, 7`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ForeignExecutionModel {
    /// Runs directly on the calling worker thread (`with commutes(#all)` / `anyThread()`).
    CallerThread,
    /// Dispatched onto a dedicated stateful OS thread (`@thread(#t)` or library default).
    DedicatedThread {
        /// Logical thread affinity identifier.
        thread_tag: String,
    },
    /// Dispatched onto the process's initial OS thread (`#main`, e.g. GUI event loops).
    MainThread,
    /// Dispatched across the process-isolated child worker boundary (`isolate: true`).
    IsolatedChild,
}

impl ForeignExecutionModel {
    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::CallerThread => 1,
            Self::DedicatedThread { .. } => 2,
            Self::MainThread => 3,
            Self::IsolatedChild => 4,
        }
    }
}

/// Per-parameter ownership and marshaling specification at a `@foreign` boundary.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ForeignParamMarshaling {
    /// Plain pass-by-value C scalar/struct/enum argument.
    ByValue,
    /// Temporarily loaned pointer (`@borrowed`, validated for `required_align`).
    BorrowedPtr {
        /// Required byte alignment (power of two `>= 1`).
        required_align: u32,
        /// `true` iff `Ptr(T) | #none` allows null pointers.
        nullable: bool,
    },
    /// Consuming handle transfer (`with consumes()` or `with consumes(unless: code)`).
    ConsumesHandle {
        /// Optional C return code that retains caller ownership (`unless:`).
        unless_return_code: Option<i64>,
        /// `true` iff handle satisfies a linear `mustConsume(by:)` transition.
        is_must_consume: bool,
    },
    /// Buffer pinned at `aligned` and held by parameter `holder_param_idx` (`with held(by:, aligned:)`).
    HeldByParam {
        /// Zero-based index of the owning holder parameter in the same signature.
        holder_param_idx: usize,
        /// Required buffer alignment in bytes (power of two `>= 1`).
        aligned: u32,
    },
    /// Parameter whose call unregisters every buffer held by it (`with dropsHeld()`).
    DropsHeld,
    /// Ownership transfer into foreign allocator/arena `arena_name` (`with transfer(a)`).
    TransferArena {
        /// Target foreign allocator/arena identifier.
        arena_name: String,
    },
    /// Logical ordering token not physically dereferenced during Step-2 stop (`with notPassed(duringStop: #release)`).
    NotPassedDuringStop,
}

impl ForeignParamMarshaling {
    /// Returns `true` iff this parameter transfers or pins a foreign handle/resource.
    #[must_use]
    pub const fn involves_handle(&self) -> bool {
        matches!(
            self,
            Self::ConsumesHandle { .. }
                | Self::HeldByParam { .. }
                | Self::DropsHeld
                | Self::TransferArena { .. }
        )
    }

    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::ByValue => 1,
            Self::BorrowedPtr { .. } => 2,
            Self::ConsumesHandle { .. } => 3,
            Self::HeldByParam { .. } => 4,
            Self::DropsHeld => 5,
            Self::TransferArena { .. } => 6,
            Self::NotPassedDuringStop => 7,
        }
    }
}

/// Return-value marshaling specification at a `@foreign` boundary.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ForeignReturnMarshaling {
    /// Plain C scalar/struct/void return value.
    PlainValue,
    /// Newly created foreign handle with `with release(fn)` or linear `with mustConsume(by:)`.
    OwnedHandle {
        /// Optional automatic release symbol (`with release(fn)`).
        release_fn: Option<String>,
        /// Closed list of authorized linear consumers (`with mustConsume(by: [...])`).
        must_consume_by: Vec<String>,
        /// Optional Step-2 abnormal teardown hook (`with onAbort(fn)`).
        on_abort: Option<String>,
        /// Parameter indices kept alive until after this handle releases (`with keeps(...)`).
        keeps_param_indices: Vec<usize>,
        /// Required pointer alignment (`1` for integer fd handles, `>= 1` power of two).
        required_align: u32,
    },
    /// Fallible integer status return mapped to `#ok` or failure atom (`#closeFailed`, `#ioError`, etc.).
    FallibleStatus {
        /// Integer status codes treated as `#ok`.
        ok_codes: Vec<i64>,
        /// Surface failure atom name without leading `#`.
        failure_atom: String,
    },
    /// Returns a previously `held(by:)` buffer back to Zed (`with arg(k) with handedBack()`).
    HandedBackFromArg {
        /// Zero-based parameter index of the owning holder (`arg(k)`).
        arg_index: usize,
    },
}

impl ForeignReturnMarshaling {
    /// Returns `true` iff this return crosses a handle ownership boundary.
    #[must_use]
    pub const fn involves_handle(&self) -> bool {
        matches!(
            self,
            Self::OwnedHandle { .. } | Self::HandedBackFromArg { .. }
        )
    }

    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::PlainValue => 1,
            Self::OwnedHandle { .. } => 2,
            Self::FallibleStatus { .. } => 3,
            Self::HandedBackFromArg { .. } => 4,
        }
    }
}

/// Complete `@foreign("library", "symbol")` import declaration lowered by [`super::lower_foreign_call`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForeignImportDecl {
    /// Foreign library identifier (e.g. `"sqlite3"`, `"c"`, `"uringshim"`).
    pub library: String,
    /// Raw C linker symbol name (e.g. `"sqlite3_open"`).
    pub symbol: String,
    /// Target C function signature in [`crate::c_abi::CTypeArena`].
    pub sig: CFnPtrSig,
    /// Thread/process execution placement model.
    pub execution: ForeignExecutionModel,
    /// `true` iff marked `with commutes(#all)` (stateless pure C helper).
    pub commutes_all: bool,
    /// Per-parameter ownership/alignment marshaling descriptors (`len == sig.params.len()`).
    pub param_marshaling: Vec<ForeignParamMarshaling>,
    /// Return-value marshaling and handle registration descriptor.
    pub return_marshaling: ForeignReturnMarshaling,
    /// `true` iff the Zed surface return union includes `#lost` (`design/05-06 §1.1(3)`).
    pub includes_lost_atom: bool,
    /// `true` iff FP control-word save/restore isolation is emitted (`design/05-06 §8(3)`).
    pub requires_fp_isolation: bool,
}

/// Target hardware floating-point control register saved/restored across FFI (`design/05-06 §8(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FpControlReg {
    /// x86-64 SSE/AVX control-status register (`MXCSR`).
    Mxcsr,
    /// AArch64 floating-point control register (`FPCR`).
    Fpcr,
    /// RISC-V floating-point control and status register (`fcsr`).
    Fcsr,
    /// ARM Cortex-M floating-point status and control register (`FPSCR`).
    Fpscr,
    /// WebAssembly canonical IEEE-754 environment (no mutable rounding-mode register).
    CanonicalNone,
}

impl FpControlReg {
    /// Maps a [`CAbiTarget`] to its target FP control register.
    #[must_use]
    pub const fn for_target(target: CAbiTarget) -> Self {
        match target {
            CAbiTarget::SysVAmd64 | CAbiTarget::Win64 => Self::Mxcsr,
            CAbiTarget::Aarch64Aapcs64 | CAbiTarget::Aarch64Apple | CAbiTarget::Aarch64Windows => {
                Self::Fpcr
            }
            CAbiTarget::Rv32Im => Self::Fcsr,
            CAbiTarget::CortexM => Self::Fpscr,
            CAbiTarget::Wasm32 => Self::CanonicalNone,
        }
    }

    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Mxcsr => 1,
            Self::Fpcr => 2,
            Self::Fcsr => 3,
            Self::Fpscr => 4,
            Self::CanonicalNone => 5,
        }
    }
}

/// Concrete call dispatch mechanism emitted in the lowered trampoline plan.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallDispatchKind {
    /// Direct native psABI call on the current worker thread.
    DirectNativeCall,
    /// Enqueue call frame onto the library's dedicated OS thread.
    DedicatedThreadDispatch {
        /// Logical thread tag.
        thread_tag: String,
    },
    /// Enqueue call frame onto the process's initial `#main` thread.
    MainThreadDispatch,
    /// Serialize call arguments across the `isolate: true` child-process boundary.
    IsolatedChildRpc,
}

/// Prologue operation emitted before invoking the foreign C symbol.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallPrologueOp {
    /// Verifies pointer parameter `param_idx` is aligned to `align` (skipping null if `nullable`).
    CheckPtrAligned {
        /// Parameter index.
        param_idx: usize,
        /// Required byte alignment.
        align: u32,
        /// `true` iff null is permitted.
        nullable: bool,
    },
    /// Verifies handle parameter `param_idx` is live in `FfiHandleRegistry`.
    ValidateLiveHandle {
        /// Parameter index.
        param_idx: usize,
        /// `true` iff transition requires an authorized `mustConsume` consumer.
        is_must_consume: bool,
    },
    /// Pins buffer parameter `param_idx` to holder `holder_param_idx` at alignment `aligned`.
    PinHeldBuffer {
        /// Buffer parameter index.
        param_idx: usize,
        /// Owning holder parameter index.
        holder_param_idx: usize,
        /// Required buffer alignment.
        aligned: u32,
    },
    /// Transfers ownership of parameter `param_idx` into foreign arena `arena_name`.
    TransferToForeignArena {
        /// Parameter index.
        param_idx: usize,
        /// Arena identifier.
        arena_name: String,
    },
    /// Saves Zed's canonical FP control word before calling foreign C code.
    SaveZedFpEnv(FpControlReg),
}

/// Epilogue operation emitted immediately after the foreign C symbol returns.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallEpilogueOp {
    /// Restores Zed's canonical IEEE-754 round-to-nearest-even no-FTZ FP control word.
    RestoreZedFpEnv(FpControlReg),
    /// Commits consumption of handle `param_idx` (retaining ownership if return equals `unless_return_code`).
    CommitConsumeHandle {
        /// Parameter index.
        param_idx: usize,
        /// Optional return code that preserves caller ownership.
        unless_return_code: Option<i64>,
        /// `true` iff linear `mustConsume`.
        is_must_consume: bool,
    },
    /// Unregisters every buffer held by holder parameter `param_idx` (`with dropsHeld()`).
    DropHeldForHolder {
        /// Holder parameter index.
        param_idx: usize,
    },
    /// Registers newly returned handle with release/mustConsume policy and `keeps` edges.
    RegisterReturnedHandle {
        /// Optional automatic release function.
        release_fn: Option<String>,
        /// Linear `mustConsume(by:)` consumer list.
        must_consume_by: Vec<String>,
        /// Optional Step-2 `onAbort` hook.
        on_abort: Option<String>,
        /// Deduplicated parameter indices kept alive.
        keeps_param_indices: Vec<usize>,
        /// Required alignment for the returned pointer.
        required_align: u32,
    },
    /// Maps fallible integer return status against `ok_codes` into `#ok | #<failure_atom>`.
    MapFallibleReturnStatus {
        /// Return codes mapped to `#ok`.
        ok_codes: Vec<i64>,
        /// Failure atom name without leading `#`.
        failure_atom: String,
    },
    /// Hands back a previously pinned `held(by: arg_index)` buffer to Zed ownership.
    HandBackHeldBuffer {
        /// Holder parameter index.
        arg_index: usize,
    },
    /// Propagates `#lost` if an isolated worker or remote handle boundary failed.
    PropagateLostAtom,
}

/// Verified lowering plan for a `@foreign` import call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForeignCallLoweringPlan {
    /// Foreign library identifier.
    pub library: String,
    /// Foreign C symbol name.
    pub symbol: String,
    /// Underlying psABI parameter/return classification from [`crate::c_abi`].
    pub abi: CallAbiPlan,
    /// Canonical BLAKE3 digest of the underlying [`CallAbiPlan`].
    pub abi_digest: Digest,
    /// Execution dispatch channel.
    pub dispatch: CallDispatchKind,
    /// `true` iff stateless `with commutes(#all)`.
    pub commutes_all: bool,
    /// `true` iff `#lost` is part of the surface return type.
    pub includes_lost_atom: bool,
    /// Target FP control register saved/restored around this call (`None` if disabled).
    pub fp_isolation_reg: Option<FpControlReg>,
    /// Ordered prologue operations emitted before the call.
    pub prologue: Vec<CallPrologueOp>,
    /// Ordered epilogue operations emitted after the call.
    pub epilogue: Vec<CallEpilogueOp>,
    /// Canonical framed BLAKE3 digest of this complete lowering plan.
    pub plan_digest: Digest,
}

//! Configuration, report, and fail-closed error types for [`super::LspWorkspaceSession`].

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_syntax::SyntaxMode;

use crate::DriverError;
use crate::live_eval::{
    ExecutionTier, LiveEvalError, LivePatchCap as ExecPatchCap, LiveTableConfig, LiveTableStats,
};
use crate::live_patch::{ChangeCheckpoint, LivePatchCap, LivePatchError};
use crate::middle_end::MiddleEndLevel;

use super::unit_image::{RelocKind, RelocTarget, UnitPatchResult};

/// Canonical 20-symbol `libzed_rt` prelinked host runtime manifest (`0` compiler symbols).
pub const HOST_RT_MANIFEST: &[&str] = &[
    "zed_rt_inc_rc",
    "zed_rt_dec_rc",
    "zed_rt_promote_rc_atomic",
    "zed_rt_inc_rc_atomic",
    "zed_rt_dec_rc_atomic",
    "zed_rt_stack_enter",
    "zed_rt_stack_leave",
    "zed_rt_fuel_enter",
    "zed_rt_fuel_exit",
    "zed_rt_str_new",
    "zed_rt_str_concat",
    "zed_rt_closure_fn_ptr",
    "zed_rt_closure_capture",
    "zed_rt_port_stdout_write",
    "zed_rt_port_stderr_write",
    "zed_rt_port_stdin_read_line",
    "zed_rt_port_clock_monotonic_ns",
    "zed_rt_par_bool_run",
    "zed_rt_par_bool_combine_full_scan",
    "zed_rt_ctx_is_cancelled",
];

/// Prelinked host base image anchored to `libzed_rt` (`compiler_sym_count == 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrelinkedHostImage {
    /// Virtual base address of the prelinked runtime jump table.
    pub base_addr: u64,
    /// Reserved executable code region size in bytes.
    pub code_region_size: u64,
    /// Reserved read-write data region size in bytes.
    pub data_region_size: u64,
    /// Number of runtime symbols exported by the host base image.
    pub rt_sym_count: usize,
    /// Must always remain `0` (zero compiler symbols linked into dev host).
    pub compiler_sym_count: usize,
}

impl Default for PrelinkedHostImage {
    fn default() -> Self {
        Self {
            base_addr: 0x0040_0000,
            code_region_size: 16 * 1024 * 1024,
            data_region_size: 4 * 1024 * 1024,
            rt_sym_count: HOST_RT_MANIFEST.len(),
            compiler_sym_count: 0,
        }
    }
}

impl PrelinkedHostImage {
    /// Resolves host runtime symbol `sym_id` to its prelinked address in `O(1)`.
    #[inline]
    #[must_use]
    pub const fn rt_sym_addr(self, sym_id: usize) -> Option<u64> {
        if sym_id >= self.rt_sym_count {
            None
        } else {
            Some(self.base_addr + (sym_id as u64) * 64)
        }
    }

    /// Validates that the prelinked host carries zero compiler symbols and valid geometry.
    pub const fn validate(self) -> Result<(), UnitImageError> {
        if self.compiler_sym_count != 0 {
            return Err(UnitImageError::CompilerSymbolLeak {
                count: self.compiler_sym_count,
            });
        }
        if self.code_region_size < 4096 || self.rt_sym_count == 0 {
            return Err(UnitImageError::InvalidHostImage);
        }
        Ok(())
    }
}

/// Fail-closed validation and hot-patch errors for [`super::unit_image::PatchableUnitImage`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum UnitImageError {
    /// Prelinked host image reported non-zero compiler symbols.
    #[error("prelinked host image leaked {count} compiler symbol(s)")]
    CompilerSymbolLeak {
        /// Number of leaked compiler symbols.
        count: usize,
    },
    /// Prelinked host geometry or manifest is invalid.
    #[error("invalid prelinked host base image")]
    InvalidHostImage,
    /// Referenced atom name does not exist in this unit image.
    #[error("unknown unit image atom `{name}`")]
    UnknownAtom {
        /// Missing atom symbol name.
        name: String,
    },
    /// Hot-patched code size exceeded the atom's reserved patchable slot capacity.
    #[error("atom `{name}` patch size {size} exceeds reserved capacity {capacity}")]
    SlotOverflow {
        /// Overflowing atom name.
        name: String,
        /// New code byte size.
        size: usize,
        /// Reserved slot capacity.
        capacity: usize,
    },
    /// Relocation offset/width fell outside the atom's current size.
    #[error("relocation offset {offset}+{width} out of bounds for atom size {size}")]
    RelocOutOfBounds {
        /// Relocation byte offset.
        offset: usize,
        /// Patch byte width.
        width: usize,
        /// Current atom byte size.
        size: usize,
    },
    /// Relocation referenced an unknown local atom or host runtime symbol.
    #[error("invalid relocation target {target:?}")]
    InvalidRelocTarget {
        /// Offending relocation target.
        target: RelocTarget,
    },
    /// Signed displacement exceeded target ISA relocation range or alignment.
    #[error("relocation displacement {disp} out of range for {kind:?}")]
    RelocRangeOverflow {
        /// Encoding kind.
        kind: RelocKind,
        /// Computed displacement.
        disp: i128,
    },
}

/// Configuration for [`super::LspWorkspaceSession`].
#[derive(Clone, Debug)]
pub struct LspSessionConfig {
    /// Active surface syntax mode (`Legacy` or `DotAssign`).
    pub syntax_mode: SyntaxMode,
    /// Middle-end level used during incremental workspace checking.
    pub middle_end: MiddleEndLevel,
    /// Optional capability granting `LivePatchEngine` diff & reconciliation patching.
    pub live_patch_cap: Option<LivePatchCap>,
    /// Optional capability granting executable W^X `LiveCodeTable` hot-swapping.
    pub live_eval_cap: Option<ExecPatchCap>,
    /// Table configuration for the executable W^X `LiveCodeTable`.
    pub live_table_config: LiveTableConfig,
}

impl Default for LspSessionConfig {
    fn default() -> Self {
        Self {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Debug,
            live_patch_cap: None,
            live_eval_cap: None,
            live_table_config: LiveTableConfig::default(),
        }
    }
}

/// Which incremental early-cutoff tier governed an edit in [`super::LspWorkspaceSession`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EditCutoffKind {
    /// Initial unit open & compile.
    InitialOpen,
    /// Identical source digest: `0` units recompiled, `0` LLD invocations.
    SourceIdentical,
    /// Exported interface fingerprint unchanged: only the edited unit recompiled (`O(1)` in workspace `N`).
    InterfaceEarlyCutoff,
    /// Exported interface changed: only the reverse-dependency dirty cone recompiled (`O(c log c)`).
    DirtyConePropagated,
}

/// Deterministic report produced by [`super::LspWorkspaceSession::open_unit`] or
/// [`super::LspWorkspaceSession::apply_unit_edit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspEditReport {
    /// Edited unit URI.
    pub uri: String,
    /// Monotonic workspace epoch after this edit.
    pub epoch: u64,
    /// Early-cutoff vs dirty-cone propagation outcome.
    pub cutoff: EditCutoffKind,
    /// Number of units actually recompiled (strictly `1` for unrelated-unit body edits).
    pub units_recompiled: usize,
    /// URIs of downstream units recompiled via dirty-cone propagation.
    pub downstream_recompiled: Vec<String>,
    /// Number of error diagnostics on the edited unit.
    pub error_count: usize,
    /// Number of warning diagnostics on the edited unit.
    pub warning_count: usize,
    /// Single-atom hot-patch result when an in-place unit-image patch succeeded.
    pub unit_patch: Option<UnitPatchResult>,
    /// LLD invocations triggered by this edit (strictly `0` on incremental/single-fn edits).
    pub lld_invocations: usize,
    /// Updated alpha-normalized interface fingerprint of the edited unit.
    pub interface_fingerprint: String,
}

/// Deterministic report produced by [`super::LspWorkspaceSession::live_patch_function`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveFunctionPatchReport {
    /// Unit URI containing the hot-patched function.
    pub uri: String,
    /// Patched function symbol name.
    pub fn_name: String,
    /// Reactive diff checkpoint (`AlphaCutoff`, `BodyOnlyCutoff`, or `InterfaceDirtyCone`).
    pub checkpoint: ChangeCheckpoint,
    /// Number of functions recompiled in `LivePatchEngine`.
    pub recompiled_count: usize,
    /// Active W^X slot version in `ExecCodeTable`.
    pub exec_version: u64,
    /// Active execution tier (`InterpretedZir` or `NativeCodePage`).
    pub exec_tier: ExecutionTier,
    /// Superseded W^X code pages reclaimed immediately on epoch drain.
    pub reclaimed_code_pages: usize,
    /// Remaining retired W^X code pages awaiting drain (`0` when unpinned).
    pub retired_code_pages: usize,
    /// LLD invocations performed (guaranteed `0`).
    pub lld_invocations: usize,
    /// Optional Patchable `UnitImage` hot-patch summary.
    pub unit_patch: Option<UnitPatchResult>,
}

/// Aggregate live-evolution status returned by `zed/liveStatus`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspLiveStatus {
    /// Total open units tracked by the incremental `CompileDag`.
    pub open_units: usize,
    /// Current workspace epoch.
    pub epoch: u64,
    /// Whether live W^X hot-patching capabilities are active.
    pub live_patch_enabled: bool,
    /// Total LLD invocations performed across the session (`0` for dev fast-link).
    pub total_lld_invocations: usize,
    /// Executable W^X table statistics.
    pub exec_stats: LiveTableStats,
    /// Tracked slot count in `LivePatchEngine`.
    pub engine_slots: usize,
    /// Active retired code pages in `LivePatchEngine`.
    pub engine_retired_pages: usize,
}

/// Fail-closed errors returned by [`super::LspWorkspaceSession`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LspSessionError {
    /// Requested URI is not currently open in this workspace session.
    #[error("unknown LSP document uri `{uri}`")]
    UnknownUri {
        /// Missing URI.
        uri: String,
    },
    /// Live patching or invocation lacked required capability authority.
    #[error("live patch capability denied: {reason}")]
    CapabilityDenied {
        /// Denial explanation.
        reason: String,
    },
    /// Requested function does not exist in the executable W^X table.
    #[error("live function `{name}` is not registered")]
    UnknownLiveFunction {
        /// Missing function symbol name.
        name: String,
    },
    /// Underlying compiler driver error.
    #[error("compiler driver error: {0}")]
    Driver(#[from] DriverError),
    /// Patchable `UnitImage` validation or relocation error.
    #[error("unit image error: {0}")]
    UnitImage(#[from] UnitImageError),
    /// `LivePatchEngine` error.
    #[error("live patch engine error: {0}")]
    LivePatch(#[from] LivePatchError),
    /// Executable W^X `LiveCodeTable` error.
    #[error("live eval W^X error: {0}")]
    LiveEval(#[from] LiveEvalError),
}

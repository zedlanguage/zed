//! Core domain types, BLAKE3 digest helpers, capability tokens, errors, and
//! structured telemetry for `live_patch` (`design/05-08 §§2-4`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use thiserror::Error;
use zed_hash::Digest;
use zed_rt::{MemoryPortHost, PortCaps, RecordingHost, RtPortHost};
use zed_stage::rt_compile::InputTaint;

use crate::live_eval::{EvalCap, LivePatchCap as EvalLivePatchCap};

pub use crate::live_patch::digest::{
    compute_body_alpha_hash, compute_code_page_digest, compute_sig_hash, compute_word_digest,
};

/// Stable logical identifier for a live-evolvable function slot (`FnSlotId`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnSlotId(pub u32);

/// Monotonic QSBR code-page reclamation epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Epoch(pub u64);

/// Unique identifier for a cached memo / reactive value cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValId(pub u64);

/// Unique identifier for a linear capability or external `RetainedHandle`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HandleId(pub u64);

/// Execution tier of a live function slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodeTier {
    /// Verified canonical ZIR evaluated directly by the ZIR interpreter.
    InterpretedZir,
    /// Sealed immutable RX native code page (`WxCodePage`).
    NativeCodePage,
}

/// Explicit capability token authorizing runtime code splicing and patching.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivePatchCap {
    /// Allowed port capabilities that patched functions must stay within.
    pub granted_caps: PortCaps,
    /// Whether this capability authorizes splicing/mutating live function slots.
    pub allow_splice: bool,
    /// Whether this capability authorizes compiling/splicing `#secret` / `@cryptosafe` code.
    pub allow_secret_access: bool,
    /// Security taint classification inherited by code compiled/patched under this token.
    pub source_taint: InputTaint,
}

impl LivePatchCap {
    /// Constructs a live-patch capability with explicit port capability grants.
    #[must_use]
    pub const fn new(granted_caps: PortCaps, allow_splice: bool) -> Self {
        Self {
            granted_caps,
            allow_splice,
            allow_secret_access: false,
            source_taint: InputTaint::Clean,
        }
    }

    /// Configures whether `#secret` / `@cryptosafe` functions may be compiled and spliced.
    #[must_use]
    pub const fn with_secret_access(mut self, allow: bool) -> Self {
        self.allow_secret_access = allow;
        self
    }

    /// Sets the security taint classification inherited by code patched under this token.
    #[must_use]
    pub const fn with_source_taint(mut self, taint: InputTaint) -> Self {
        self.source_taint = taint;
        self
    }

    /// Projects this capability into the corresponding [`crate::live_eval::LivePatchCap`]
    /// governing W^X `LiveCodeTable` compilation, verification, and splicing.
    #[must_use]
    pub fn to_eval_patch_cap(&self) -> EvalLivePatchCap {
        let mut eval_cap = EvalCap::pure(1, "live_patch")
            .with_secret_access(self.allow_secret_access)
            .with_source_taint(self.source_taint);
        if self.granted_caps.stdin {
            eval_cap = eval_cap.with_port("stdin");
        }
        if self.granted_caps.stdout {
            eval_cap = eval_cap.with_port("stdout");
        }
        if self.granted_caps.stderr {
            eval_cap = eval_cap.with_port("stderr");
        }
        if self.granted_caps.clock {
            eval_cap = eval_cap.with_port("clock");
        }
        if self.granted_caps.log {
            eval_cap = eval_cap.with_port("log");
        }
        EvalLivePatchCap::new(1, "live_patch")
            .with_eval_cap(eval_cap)
            .with_native_codegen(self.allow_splice)
            .with_table_mutation(self.allow_splice)
    }

    /// Returns `true` iff `required` port capabilities are contained in `self`.
    #[must_use]
    pub fn contains_caps(&self, required: &PortCaps) -> bool {
        let flags_ok = (!required.stdin || self.granted_caps.stdin)
            && (!required.stdout || self.granted_caps.stdout)
            && (!required.stderr || self.granted_caps.stderr)
            && (!required.clock || self.granted_caps.clock)
            && (!required.log || self.granted_caps.log)
            && (!required.pmu || self.granted_caps.pmu);
        flags_ok
            && required.read_paths.is_subset(&self.granted_caps.read_paths)
            && required
                .write_paths
                .is_subset(&self.granted_caps.write_paths)
            && required
                .net_connect
                .is_subset(&self.granted_caps.net_connect)
            && required.net_listen.is_subset(&self.granted_caps.net_listen)
            && required.proc_spawn.is_subset(&self.granted_caps.proc_spawn)
            && required.env_vars.is_subset(&self.granted_caps.env_vars)
    }
}

/// Which of the three reactive `Source -> ZIR -> Native` early-cutoff checkpoints fired.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChangeCheckpoint {
    /// Checkpoint 1: formatting/comment/alpha-rename only (`0` compiles, `0` swaps).
    AlphaCutoff,
    /// Checkpoint 2: body changed with identical signature (`O(|f|)` single-slot swap).
    BodyOnlyCutoff,
    /// Checkpoint 3: interface/layout/effect changed (reverse-dependency dirty cone).
    InterfaceDirtyCone,
}

/// Which tier of the 4-tier deterministic stack recovery ladder was selected.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryTier {
    /// Tier 0: no active stack frame overlapped changed slots/schemas.
    Tier0ZeroRewind,
    /// Tier 1: in-place OSR preserving loop/execution progress.
    Tier1StructuralOsr,
    /// Tier 2: pure/transactional unwind to `k*` entry + replay-then-live wind-forward.
    Tier2PureRewindReplay,
    /// Tier 3 Policy A: pin old epoch for in-flight irreversible frame, swap slot for new calls.
    Tier3DeferToBoundary,
    /// Tier 3 Policy B: sandboxed rollback to wave checkpoint + deterministic replay.
    Tier3WaveCheckpoint,
}

/// Policy applied when Tier 3 detects a committed irreversible external write.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IrreversibleEffectPolicy {
    /// Policy A (default for live services): defer reclamation until in-flight return.
    DeferToSafepointBoundary,
    /// Policy B (interactive IDE / sandboxed debugger): roll back to wave checkpoint.
    ReplayFromWaveCheckpoint,
}

/// Capability witness proving Tier-3 Policy-B wave-checkpoint replay executes against
/// a sandboxed deterministic host (`MemoryPortHost` or `RecordingHost`, `design/05-08 §4.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SandboxedReplayHost {
    _private: (),
}

impl SandboxedReplayHost {
    /// Constructs a sandbox witness backed by a deterministic in-memory [`MemoryPortHost`].
    #[must_use]
    pub const fn from_memory_host(_host: &MemoryPortHost) -> Self {
        Self { _private: () }
    }

    /// Constructs a sandbox witness backed by a deterministic [`RecordingHost`].
    #[must_use]
    pub const fn from_recording_host<H: RtPortHost>(_host: &RecordingHost<H>) -> Self {
        Self { _private: () }
    }
}

/// Semantic structural type tag used for sound schema migration & OSR checks.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FieldTypeTag {
    /// Bottom type (`never`), subtype of all types.
    Never,
    /// Integer scalar (`int`).
    Int,
    /// Boolean scalar (`bool`).
    Bool,
    /// IEEE-754 float (`f64`).
    Float,
    /// UTF-8 string (`Utf8String`).
    Str,
    /// Structural record identified by its canonical schema digest.
    Record(Digest),
    /// Closed tagged union with explicit sorted active variant tags.
    Union(BTreeSet<String>),
    /// Top type (`any`), supertype of all types.
    Any,
}

impl FieldTypeTag {
    /// Semantic subtype relation `self <: target` (strictly fail-closed on narrowing).
    #[must_use]
    pub fn is_subtype_of(&self, target: &Self) -> bool {
        if self == target || matches!(self, Self::Never) || matches!(target, Self::Any) {
            return true;
        }
        match (self, target) {
            (Self::Union(old_tags), Self::Union(new_tags)) => old_tags.is_subset(new_tags),
            _ => false,
        }
    }
}

/// Errors emitted by `live_patch` operations (all fail-closed, zero panics).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LivePatchError {
    /// Caller lacked splice authority or attempted to escalate capability grants.
    #[error("live patch capability denied: {reason}")]
    CapabilityDenied {
        /// Human-readable denial reason.
        reason: String,
    },
    /// Candidate ZIR failed validation, verification, or integrity checks.
    #[error("invalid or unverified ZIR for `{name}`: {reason}")]
    InvalidZir {
        /// Function name.
        name: String,
        /// Verification failure reason.
        reason: String,
    },
    /// Function slot or name already registered.
    #[error("duplicate function slot `{name}`")]
    DuplicateSlot {
        /// Function name.
        name: String,
    },
    /// Referenced function slot does not exist.
    #[error("unknown function slot {0:?}")]
    UnknownSlot(FnSlotId),
    /// Dynamic call targeted a tombstoned/removed function slot (`#fnRemoved`).
    #[error("function slot {0:?} was removed (#fnRemoved)")]
    FunctionRemoved(FnSlotId),
    /// Structural migration failed closed due to incompatible type or missing variant.
    #[error("incompatible schema migration for field `{field}`: {reason}")]
    IncompatibleMigration {
        /// Offending field name.
        field: String,
        /// Incompatibility explanation.
        reason: String,
    },
    /// Runtime heap error during Perceus RC retain/release or inspection.
    #[error("runtime heap error: {0}")]
    HeapError(String),
    /// Compilation failed while extracting Zed source ZIR.
    #[error("source compilation failed: {0}")]
    CompileError(String),
    /// Policy B checkpoint replay requested without a matching wave checkpoint.
    #[error("no wave checkpoint available for epoch {wave_epoch}")]
    NoWaveCheckpoint {
        /// Requested wave epoch.
        wave_epoch: u64,
    },
    /// Conservation check or tamper check detected a digest or object mismatch.
    #[error("integrity/conservation violation: {reason}")]
    IntegrityViolation {
        /// Detailed mismatch description.
        reason: String,
    },
    /// Native W^X compilation or execution failed in `live_eval::LiveCodeTable`.
    #[error("native W^X execution error: {0}")]
    NativeExecution(String),
}

/// Structured post-patch telemetry and conservation proof (`design/05-08 §4.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivePatchReport {
    /// Highest reactive checkpoint triggered during diff planning.
    pub checkpoint: ChangeCheckpoint,
    /// Selected stack recovery tier.
    pub selected_tier: RecoveryTier,
    /// Functions cut off at Checkpoint 1 (identical α-hash & signature).
    pub alpha_cutoff_count: usize,
    /// Functions whose callers were cut off at Checkpoint 2 (body-only change).
    pub sig_cutoff_count: usize,
    /// Functions actually recompiled into fresh sealed `WxCodePage`s and swapped.
    pub recompiled_count: usize,
    /// Number of old code pages immediately retired and reclaimed after epoch drain.
    pub reclaimed_code_pages: usize,
    /// Superseded code versions still retained (must be `0` once epochs drain).
    pub old_versions_retained: usize,
    /// Dependent `PeSpecialize`/`MixResidual` entries invalidated.
    pub invalidated_specializations: usize,
    /// Dependent `RetainedPort` descriptors invalidated.
    pub invalidated_retained_ports: usize,
    /// Clean cached heap values reused in place in `O(1)` (`0` RC churn).
    pub values_reused_o1: usize,
    /// Dirty cached values whose re-evaluation cut off on identical content digest.
    pub values_early_cutoff: usize,
    /// Cached values updated or schema-migrated in place.
    pub values_migrated: usize,
    /// Stale/orphan values and dropped fields released via Perceus RC.
    pub values_dropped_perceus: usize,
    /// Live closures transparently upgraded in place (`0` capture RC churn).
    pub closures_upgraded_in_place: usize,
    /// Stale/capture-changed closures dropped via Perceus RC.
    pub closures_stale_dropped: usize,
    /// External `RetainedHandle`s diff-patched in place.
    pub retained_handles_patched: usize,
    /// External `RetainedHandle`s explicitly released.
    pub retained_handles_released: usize,
    /// Speculative `ParFork` lanes cancelled via `CancelGroup` during safepoint pause.
    pub cancelled_speculative_lanes: usize,
    /// Stack frames unwound during Tier 2 / Tier 3 Policy B recovery.
    pub frames_unwound: usize,
    /// Stack frames migrated in place via Tier 1 OSR.
    pub osr_migrated_frames: usize,
    /// Recorded port reads replayed deterministically before switching to live ports.
    pub port_replays_served: usize,
    /// Live `RtHeap` objects after patch and reconciliation.
    pub live_objects_after: u64,
    /// Heap objects leaked relative to exact new-version reachability (must be `0`).
    pub leaked_objects: u64,
    /// External handles leaked relative to active handles (must be `0`).
    pub leaked_handles: usize,
    /// Code pages leaked after full epoch drain (must be `0`).
    pub leaked_code_pages: usize,
    /// Duplicated irreversible external writes (must ALWAYS be `0`).
    pub duplicated_external_writes: usize,
    /// Active frames with committed `idempotentWrite` calls safely promoted to Tier 2 (`design/05-09 §4(3)`).
    pub idempotent_tier2_promotions: usize,
}

impl LivePatchReport {
    /// Creates a zeroed baseline report for a given checkpoint and tier.
    #[must_use]
    pub const fn new(checkpoint: ChangeCheckpoint, selected_tier: RecoveryTier) -> Self {
        Self {
            checkpoint,
            selected_tier,
            alpha_cutoff_count: 0,
            sig_cutoff_count: 0,
            recompiled_count: 0,
            reclaimed_code_pages: 0,
            old_versions_retained: 0,
            invalidated_specializations: 0,
            invalidated_retained_ports: 0,
            values_reused_o1: 0,
            values_early_cutoff: 0,
            values_migrated: 0,
            values_dropped_perceus: 0,
            closures_upgraded_in_place: 0,
            closures_stale_dropped: 0,
            retained_handles_patched: 0,
            retained_handles_released: 0,
            cancelled_speculative_lanes: 0,
            frames_unwound: 0,
            osr_migrated_frames: 0,
            port_replays_served: 0,
            live_objects_after: 0,
            leaked_objects: 0,
            leaked_handles: 0,
            leaked_code_pages: 0,
            duplicated_external_writes: 0,
            idempotent_tier2_promotions: 0,
        }
    }
}

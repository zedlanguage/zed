//! Reactive `Source -> ZIR -> Native` per-function early-cutoff live patching,
//! provenance-coned Perceus RC value/schema/closure/handle reconciliation, and
//! cooperative safepoint 4-tier stack wind-back / wind-forward recovery
//! (`design/05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md`).

#![forbid(unsafe_code)]

mod code_table;
mod diff;
mod digest;
mod engine;
mod live_exec;
mod live_resume;
mod migrate;
mod reconcile;
mod reconcile_handles;
mod recovery;
mod stack_osr;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_a15;
#[cfg(test)]
mod tests_a15_edges;
#[cfg(test)]
mod tests_r2;
#[cfg(test)]
mod tests_wx;
mod txn;
mod types;
mod wx_bridge;
#[cfg(test)]
mod wx_cov_tests;
mod wx_invoke;
mod wx_page;
mod zir_extract;
mod zir_hash;

pub use code_table::{FnPatchSpec, LiveCodeTable, LiveFnSlot, WxCodePage, WxPageBacking};
pub use diff::ReactiveDiffPlan;
pub use engine::{LivePatchEngine, PatchRequest};
pub use live_exec::CooperativeFrameState;
pub use live_resume::{LiveSourcePatchOptions, NativeResumeOutcome};
pub use migrate::{LiveRecordValue, MigrateOutcome, SchemaFieldSpec, SchemaMigratePlan};
pub use reconcile::{LiveClosure, LiveValueStore, MemoCell, RetainedHandleEntry, ValuePartition};
pub use recovery::{RecoveryContext, recover_paused_stack};
pub use stack_osr::{
    ExternalWriteRecord, LiveFrame, LiveStackSnapshot, LocalBinding, OsrLocalSpec, OsrTargetSpec,
    PortReplayEntry, PreservedIdempotentWrites, SafepointBarrier, WaveCheckpoint,
    find_outermost_overlap,
};
pub use types::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnSlotId, HandleId, IrreversibleEffectPolicy,
    LivePatchCap, LivePatchError, LivePatchReport, RecoveryTier, SandboxedReplayHost, ValId,
    compute_body_alpha_hash, compute_code_page_digest, compute_sig_hash, compute_word_digest,
};
pub use zir_extract::{extract_zed_module_fn_specs, extract_zed_module_fn_specs_with_mode};
pub use zir_hash::compute_local_func_alpha_hash;

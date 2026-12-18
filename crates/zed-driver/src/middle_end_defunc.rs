//! Release middle-end bridge for certified closure defunctionalization and
//! known-closure devirtualization (`zed_opt::closure_defunc`) paired with
//! small-helper inlining (`zed_opt::inline_small_helpers`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::closure_defunc::{
    ClosureDefuncConfig, ClosureDefuncError, ClosureDefuncResult, defunctionalize_known_closures,
};
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_zir::{ApplyTarget, NodeKind, ZirModule};

use super::MiddleEndReport;
use crate::DriverError;

/// Injectable closure-defunctionalization hook (used by fail-closed tests).
pub type ClosureDefuncFn = fn(
    &mut ZirModule,
    &Interner,
    &ClosureDefuncConfig,
) -> Result<ClosureDefuncResult, ClosureDefuncError>;

/// Returns `true` iff `module` contains at least one `ApplyTarget::Indirect` node.
#[must_use]
pub fn has_indirect_apply(module: &ZirModule) -> bool {
    module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
                ..
            }
        )
    })
}

/// Runs certified closure defunctionalization paired with small-helper inlining
/// (when `allow_inline` is `true`).
///
/// Order:
/// 1. Defunctionalize known closures (factories, intraprocedural lambdas,
///    region-forwarded captures, and small closed-set `Gamma` joins).
/// 2. Inline small pure helpers (inlining newly specialized unboxed lambdas and
///    exposing closures passed through small higher-order functions).
/// 3. If inlining exposed new `ApplyTarget::Indirect` sites, run a second
///    certified defunctionalization pass and inline any newly specialized lambdas.
pub(super) fn run_closure_defunc_and_inline_phase(
    opt: &mut ZirModule,
    interner: &Interner,
    allow_inline: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    run_closure_defunc_and_inline_phase_with(
        opt,
        interner,
        allow_inline,
        report,
        defunctionalize_known_closures,
    )
}

/// Injectable variant of the closure-defunctionalization + small-helper inlining
/// phase (used by fail-closed tests to exercise both passes and error propagation).
///
/// # Errors
/// Propagates any [`DriverError`] returned by [`run_closure_defunc_pass_with`].
pub fn run_closure_defunc_and_inline_phase_with(
    opt: &mut ZirModule,
    interner: &Interner,
    allow_inline: bool,
    report: &mut MiddleEndReport,
    defunc_fn: ClosureDefuncFn,
) -> Result<bool, DriverError> {
    let mut changed = run_closure_defunc_pass_with(opt, interner, report, defunc_fn)?;
    if !allow_inline {
        return Ok(changed);
    }
    let first_inl = run_inline_small(opt, report);
    changed |= first_inl;
    if first_inl && has_indirect_apply(opt) {
        let second_defunc = run_closure_defunc_pass_with(opt, interner, report, defunc_fn)?;
        changed |= second_defunc;
        if second_defunc {
            changed |= run_inline_small(opt, report);
        }
    }
    Ok(changed)
}

/// Runs one certified closure-defunctionalization pass using `defunc_fn`,
/// failing closed on pass error or missing independent audit report.
///
/// # Errors
/// Returns [`DriverError::Runtime`] if `defunc_fn` fails or omits its
/// independent [`zed_opt::closure_defunc::ClosureDefuncAuditReport`], or if
/// DDG rank re-emission fails when pre-existing DDG ranks were present.
pub fn run_closure_defunc_pass_with(
    opt: &mut ZirModule,
    interner: &Interner,
    report: &mut MiddleEndReport,
    defunc_fn: ClosureDefuncFn,
) -> Result<bool, DriverError> {
    if !has_indirect_apply(opt) {
        return Ok(false);
    }
    let had_ddg = !opt.ddg_ranks.is_empty();
    let res = defunc_fn(opt, interner, &ClosureDefuncConfig::release())
        .map_err(|e| DriverError::Runtime(format!("closure_defunc failed: {e}")))?;
    if res.audit.is_none() {
        return Err(DriverError::Runtime(
            "closure_defunc rejected: missing independent certification audit".to_string(),
        ));
    }
    if !res.stats.changed() {
        return Ok(false);
    }
    report.closures_devirtualized += res.stats.total_devirtualized();
    report.closure_allocs_eliminated += res.stats.total_eliminated();
    report.cert_steps += 1;
    if had_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    Ok(true)
}

fn run_inline_small(opt: &mut ZirModule, report: &mut MiddleEndReport) -> bool {
    let inl = inline_small_helpers(opt, &InlineSmallConfig::default());
    report.inlined_small_helpers += inl.inlined_calls;
    report.folded_small_projections += inl.folded_tuple_gets + inl.folded_record_gets;
    inl.inlined_calls > 0
}

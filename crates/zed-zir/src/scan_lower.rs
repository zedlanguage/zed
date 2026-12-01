//! RVSDG ZIR lowering for canonical [`ScanPlan`]s (`lift_fn`, `combine_fn`,
//! `project_fn`, and `driver_fn` with structured `Gamma`/`Theta` control flow
//! and α-invariant BLAKE3 certification).

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, ZirType};
use crate::hash::alpha_hash_module;
use crate::ir::{FuncId, PrimOp, ZirModule};
use crate::scan::{AssociativeCombiner, ScanExecutionStrategy, ScanPlan};
use crate::scan_hash::compute_scan_lowered_digest;
use crate::scan_lower_driver::{ScanEmitter, build_driver_fn, pure_fact};
use crate::scan_lower_ext::{
    atomic_lifted_type, atomic_state_type, combiner_lifted_type, combiner_state_type,
};
use crate::scan_lower_ops::{emit_atomic_combine, emit_atomic_lift, emit_atomic_project};
use crate::scan_validate::{ScanError, validate_scan_plan};
use crate::validate::validate_module;

/// Ordered execution phase emitted by Blelloch / canonical-tree / sequential lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BlellochPhase {
    /// Elementwise map lifting each element `x_i` into the monoid carrier.
    Lift,
    /// Parallel Blelloch up-sweep reduction pass (`O(n)` work, `O(log n)` span).
    Upsweep,
    /// Parallel Blelloch down-sweep prefix distribution pass (`O(n)` work, `O(log n)` span).
    Downsweep,
    /// Elementwise projection applying each lifted prefix to the initial seed.
    Project,
    /// Deterministic balanced binary-decomposition canonical prefix tree.
    TreeReduce,
    /// Strict left-to-right sequential recurrence loop.
    SequentialStep,
}

impl BlellochPhase {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Lift => 1,
            Self::Upsweep => 2,
            Self::Downsweep => 3,
            Self::Project => 4,
            Self::TreeReduce => 5,
            Self::SequentialStep => 6,
        }
    }
}

/// Complete lowered RVSDG ZIR bundle for a validated [`ScanPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScanLoweredIr {
    /// Original validated scan plan.
    pub plan: ScanPlan,
    /// Ordered lowered execution phases corresponding to [`ScanPlan::strategy`].
    pub phases: Vec<BlellochPhase>,
    /// Validated flat-arena RVSDG [`ZirModule`] containing all four scan kernels.
    pub module: ZirModule,
    /// Element-lifting kernel `lift(elem) -> lifted`.
    pub lift_fn: FuncId,
    /// Associative combiner kernel `combine(lhs, rhs) -> lifted`.
    pub combine_fn: FuncId,
    /// Seed-projection kernel `project(seed, lifted) -> state`.
    pub project_fn: FuncId,
    /// Top-level scan driver `driver(xs, seed) -> [state]`.
    pub driver_fn: FuncId,
    /// Framed BLAKE3-256 digest over `(plan.digest, phases, alpha_hash_module(module))`.
    pub digest: Digest,
}

impl ScanLoweredIr {
    /// Returns `true` iff [`Self::plan`] and [`Self::digest`] both match recomputed digests.
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.plan.verify_digest()
            && alpha_hash_module(&self.module, interner).is_ok_and(|h| {
                self.digest
                    == compute_scan_lowered_digest(
                        self.plan.digest,
                        &self.phases,
                        [
                            self.lift_fn,
                            self.combine_fn,
                            self.project_fn,
                            self.driver_fn,
                        ],
                        h,
                    )
            })
    }
}

/// Validates `plan` and lowers it into a self-contained, structurally valid RVSDG
/// [`ScanLoweredIr`] bundle containing `lift_fn`, `combine_fn`, `project_fn`, and `driver_fn`.
pub fn lower_scan_plan_to_zir(
    plan: &ScanPlan,
    interner: &mut Interner,
) -> Result<ScanLoweredIr, ScanError> {
    validate_scan_plan(plan)?;

    let phases = phases_for_strategy(plan.strategy);
    let span = Span::synthetic();
    let state_ty = combiner_state_type(&plan.combiner);
    let lifted_ty = combiner_lifted_type(&plan.combiner);

    let mut e = ScanEmitter::new();
    let lift_fn = build_lift_fn(&mut e, plan, &state_ty, interner, span);
    let combine_fn = build_combine_fn(&mut e, plan, &lifted_ty, interner, span);
    let project_fn = build_project_fn(&mut e, plan, &state_ty, &lifted_ty, interner, span);
    let driver_fn = build_driver_fn(
        &mut e,
        plan,
        &state_ty,
        &lifted_ty,
        (lift_fn, combine_fn, project_fn),
        interner,
        span,
    );
    e.set_entry(driver_fn);

    let module = e.finish()?;
    validate_module(&module)?;
    let mod_hash = alpha_hash_module(&module, interner)?;
    let digest = compute_scan_lowered_digest(
        plan.digest,
        &phases,
        [lift_fn, combine_fn, project_fn, driver_fn],
        mod_hash,
    );

    Ok(ScanLoweredIr {
        plan: plan.clone(),
        phases,
        module,
        lift_fn,
        combine_fn,
        project_fn,
        driver_fn,
        digest,
    })
}

fn phases_for_strategy(strategy: ScanExecutionStrategy) -> Vec<BlellochPhase> {
    match strategy {
        ScanExecutionStrategy::BlellochParallel => vec![
            BlellochPhase::Lift,
            BlellochPhase::Upsweep,
            BlellochPhase::Downsweep,
            BlellochPhase::Project,
        ],
        ScanExecutionStrategy::CanonicalTreeScan => vec![
            BlellochPhase::Lift,
            BlellochPhase::TreeReduce,
            BlellochPhase::Project,
        ],
        ScanExecutionStrategy::SequentialLeftToRight => vec![BlellochPhase::SequentialStep],
    }
}

fn build_lift_fn(
    e: &mut ScanEmitter,
    plan: &ScanPlan,
    state_ty: &ZirType,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let name = interner.intern("__zed_scan_lift");
    let elem_name = interner.intern("elem");
    let params = [ParamSpec::named(
        elem_name,
        pure_fact(state_ty.clone(), CostHint::Constant(1)),
    )];
    let (fid, body, pvals) = e.begin_function(name, &params, false, span);
    let out = match &plan.combiner {
        AssociativeCombiner::Single(atom) => emit_atomic_lift(e, body, *atom, pvals[0], span),
        AssociativeCombiner::Tupled(slots) => {
            let lifted_slots: Vec<_> = slots
                .iter()
                .map(|slot| {
                    let sf = EdgeFact::typed(atomic_state_type(slot.combiner));
                    let sv = e.emit_prim(
                        body,
                        PrimOp::TupleGet(slot.slot_index),
                        &[pvals[0]],
                        sf,
                        span,
                    );
                    emit_atomic_lift(e, body, slot.combiner, sv, span)
                })
                .collect();
            let tf = pure_fact(combiner_lifted_type(&plan.combiner), CostHint::Constant(1));
            e.emit_prim(body, PrimOp::TupleMake, &lifted_slots, tf, span)
        }
    };
    e.set_region_results(body, &[out]);
    fid
}

fn build_combine_fn(
    e: &mut ScanEmitter,
    plan: &ScanPlan,
    lifted_ty: &ZirType,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let name = interner.intern("__zed_scan_combine");
    let lhs_name = interner.intern("lhs");
    let rhs_name = interner.intern("rhs");
    let params = [
        ParamSpec::named(
            lhs_name,
            pure_fact(lifted_ty.clone(), CostHint::Constant(1)),
        ),
        ParamSpec::named(
            rhs_name,
            pure_fact(lifted_ty.clone(), CostHint::Constant(1)),
        ),
    ];
    let (fid, body, pvals) = e.begin_function(name, &params, false, span);
    let out = match &plan.combiner {
        AssociativeCombiner::Single(atom) => {
            emit_atomic_combine(e, body, *atom, pvals[0], pvals[1], span)
        }
        AssociativeCombiner::Tupled(slots) => {
            let merged: Vec<_> = slots
                .iter()
                .map(|slot| {
                    let lf = EdgeFact::typed(atomic_lifted_type(slot.combiner));
                    let lv = e.emit_prim(
                        body,
                        PrimOp::TupleGet(slot.slot_index),
                        &[pvals[0]],
                        lf.clone(),
                        span,
                    );
                    let rv = e.emit_prim(
                        body,
                        PrimOp::TupleGet(slot.slot_index),
                        &[pvals[1]],
                        lf,
                        span,
                    );
                    emit_atomic_combine(e, body, slot.combiner, lv, rv, span)
                })
                .collect();
            let tf = pure_fact(lifted_ty.clone(), CostHint::Constant(1));
            e.emit_prim(body, PrimOp::TupleMake, &merged, tf, span)
        }
    };
    e.set_region_results(body, &[out]);
    fid
}

fn build_project_fn(
    e: &mut ScanEmitter,
    plan: &ScanPlan,
    state_ty: &ZirType,
    lifted_ty: &ZirType,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let name = interner.intern("__zed_scan_project");
    let seed_name = interner.intern("seed");
    let acc_name = interner.intern("lifted");
    let params = [
        ParamSpec::named(
            seed_name,
            pure_fact(state_ty.clone(), CostHint::Constant(1)),
        ),
        ParamSpec::named(
            acc_name,
            pure_fact(lifted_ty.clone(), CostHint::Constant(1)),
        ),
    ];
    let (fid, body, pvals) = e.begin_function(name, &params, false, span);
    let out = match &plan.combiner {
        AssociativeCombiner::Single(atom) => {
            emit_atomic_project(e, body, *atom, pvals[0], pvals[1], span)
        }
        AssociativeCombiner::Tupled(slots) => {
            let projected: Vec<_> = slots
                .iter()
                .map(|slot| {
                    let sf = EdgeFact::typed(atomic_state_type(slot.combiner));
                    let lf = EdgeFact::typed(atomic_lifted_type(slot.combiner));
                    let sv = e.emit_prim(
                        body,
                        PrimOp::TupleGet(slot.slot_index),
                        &[pvals[0]],
                        sf,
                        span,
                    );
                    let lv = e.emit_prim(
                        body,
                        PrimOp::TupleGet(slot.slot_index),
                        &[pvals[1]],
                        lf,
                        span,
                    );
                    emit_atomic_project(e, body, slot.combiner, sv, lv, span)
                })
                .collect();
            let tf = pure_fact(state_ty.clone(), CostHint::Constant(1));
            e.emit_prim(body, PrimOp::TupleMake, &projected, tf, span)
        }
    };
    e.set_region_results(body, &[out]);
    fid
}

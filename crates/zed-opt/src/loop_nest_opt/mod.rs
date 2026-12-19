//! General nested-loop optimizations (`Wave O23`, `100% #![forbid(unsafe_code)]`,
//! strictly `O(|V| + |E|)`):
//! - [`iv_mod_sr`]: unit-stride induction modulo strength reduction (`(base + j) mod u`
//!   -> loop-carried wraparound `rem` register with zero `idiv`/`srem` in the hot loop),
//! - [`nested_licm`]: nested-`Theta` loop-invariant exact-integer reduction hoisting
//!   with associative `init_i + sum_j f(j)` splitting and 0-trip `#divByZero` safety,
//! - [`par_vec_plan`]: general independent data-parallel (`D = empty`) and SIMD reduction
//!   auto-vectorization / multi-core parallelization planner.

#![forbid(unsafe_code)]

/// General unit-stride induction modulo strength reduction (`(base + j) mod u`).
pub mod iv_mod_sr;
/// General nested-`Theta` loop-invariant exact-integer reduction hoisting.
pub mod nested_licm;
/// General independent-loop auto-vectorization and multi-core parallelization planner.
pub mod par_vec_plan;
mod signs;
/// Cache-friendly 2D and 3D `Theta` loop-nest tiling and interchange planner.
pub mod tile_interchange;
/// Deterministic 4x inner-`Theta` unrolling / blocking for dense numeric and array loops.
pub mod unroll_tile;
mod util;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_cov_a;
#[cfg(test)]
mod tests_cov_b;
#[cfg(test)]
mod tests_cov_c;
#[cfg(test)]
mod tests_cov_d;
#[cfg(test)]
mod tile_interchange_tests;
#[cfg(test)]
mod unroll_tile_tests;

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, ZirType, validate_module,
};

use crate::laws::OptLevel;
use crate::laws::clone::set_region_results;
use crate::laws::index::RewriteBatch;
use crate::vectorize::SimdTargetSpec;
use crate::wave_o8_util::{alloc_value, push_value_pool};

pub use self::iv_mod_sr::{strength_reduce_affine_ivs, strength_reduce_unit_stride_mods};
pub use self::nested_licm::{hoist_inner_loop_invariants, hoist_nested_invariant_reductions};
pub use self::par_vec_plan::{
    LoopParVecPlan, ParVecRejectReason, ThetaLoopPlanEntry, plan_loop_nest_par_vec,
};
use self::signs::{const_int_i64, int_interval_fact, is_float_carrier};
pub use self::tile_interchange::{
    DEFAULT_L1_TILE_BYTES, InterchangeDecision, TileFactors, TileInterchangePlan, TileRejectReason,
    compute_l1_tile_factors, plan_loop_nest_tile_interchange,
};
pub use self::unroll_tile::{INNER_UNROLL_FACTOR, unroll_inner_counted_thetas};

/// Default minimum work quantum (`65_536` scalar steps) required before multi-core dispatch.
pub const DEFAULT_MIN_WORK_QUANTUM: usize = 65_536;

/// Configuration governing [`optimize_loop_nests_with_config`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopNestOptConfig {
    /// Middle-end optimization level (`Fast` skips structural loop-nest rewrites).
    pub opt_level: OptLevel,
    /// Target SIMD hardware descriptor governing vector lane width (`I64X2` / `I32X4` / AVX2).
    pub target: SimdTargetSpec,
    /// Configured multi-core worker count (`>= 1`).
    pub parallel_workers: usize,
    /// S0 partial-evaluation `--no-threads` / single-core flag stripping parallel chunks to `1`.
    pub no_threads: bool,
    /// Explicit `@approx` opt-in permitting non-associative IEEE `f64`/`f32` sum reassociation.
    pub approx_float: bool,
    /// Minimum work quantum (`>= 1`, default `65_536`) required for multi-core chunking.
    pub min_work_quantum: usize,
}

impl Default for LoopNestOptConfig {
    fn default() -> Self {
        Self::for_level(OptLevel::Release)
    }
}

impl LoopNestOptConfig {
    /// Constructs the default 128-bit baseline (`I64X2` / `I32X4`, 4-worker) config at `opt_level`.
    #[must_use]
    pub const fn for_level(opt_level: OptLevel) -> Self {
        Self {
            opt_level,
            target: SimdTargetSpec::neon(),
            parallel_workers: 4,
            no_threads: false,
            approx_float: false,
            min_work_quantum: DEFAULT_MIN_WORK_QUANTUM,
        }
    }

    /// Effective multi-core parallel chunk count after S0 PE `no_threads` stripping.
    #[inline]
    #[must_use]
    pub const fn effective_parallel_chunks(self) -> usize {
        if self.no_threads || self.parallel_workers <= 1 {
            1
        } else {
            self.parallel_workers
        }
    }
}

/// Telemetry counters produced by [`optimize_loop_nests`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoopNestOptReport {
    /// Total non-`@cryptosafe` `Theta` loops inspected across the module.
    pub thetas_inspected: usize,
    /// Total `Theta` loops skipped due to `@cryptosafe` constant-time isolation.
    pub cryptosafe_skipped: usize,
    /// Unit-stride `PrimOp::Mod` sites strength-reduced to wraparound `rem` counters.
    pub iv_mod_strength_reduced: usize,
    /// Affine IV `k * stride [+ base]` sites strength-reduced to `aff' = aff + stride`.
    pub iv_affine_strength_reduced: usize,
    /// Inner-`Theta` and `ElseHandle`-interior invariant prims and guarded loads hoisted.
    pub inner_invariants_hoisted: usize,
    /// `Theta` loops unswitched under a runtime `u > 0` `#divByZero` guard.
    pub iv_mod_guarded_unswitched: usize,
    /// Invariant inner `Theta` reductions hoisted out of outer `Theta` bodies.
    pub nested_reductions_hoisted: usize,
    /// Hoisted inner loops protected by an outer `trips > 0` guard against spurious traps.
    pub nested_zero_trip_guarded: usize,
    /// `Theta` loops classified as `LoopParVecPlan::DataParallel` (`D = empty`).
    pub data_parallel_loops: usize,
    /// `Theta` loops classified as `LoopParVecPlan::SimdReduction`.
    pub simd_reduction_loops: usize,
    /// Innermost counted numeric/array `Theta` loops unrolled by 4x.
    pub inner_loops_unrolled: usize,
    /// `true` iff at least one structural ZIR transformation was committed.
    pub changed: bool,
}

/// Complete output bundle returned by [`optimize_loop_nests`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopNestOptResult {
    /// Optimized (or fail-closed unchanged) ZIR module passing [`validate_module`].
    pub module: ZirModule,
    /// Aggregate pass counters across `nested_licm`, `iv_mod_sr`, and `par_vec_plan`.
    pub report: LoopNestOptReport,
    /// Per-`Theta` auto-vectorization and multi-core parallelization plans.
    pub plans: Vec<ThetaLoopPlanEntry>,
}

/// Runs nested-`Theta` invariant reduction hoisting, unit-stride induction modulo
/// strength reduction, and loop vectorization/parallelization planning over `module`
/// in strictly `O(|V| + |E|)` time.
#[must_use]
pub fn optimize_loop_nests(module: &ZirModule, opt_level: OptLevel) -> LoopNestOptResult {
    optimize_loop_nests_with_config(module, &LoopNestOptConfig::for_level(opt_level))
}

/// Runs [`optimize_loop_nests`] under an explicit [`LoopNestOptConfig`].
#[must_use]
pub fn optimize_loop_nests_with_config(
    module: &ZirModule,
    cfg: &LoopNestOptConfig,
) -> LoopNestOptResult {
    let mut report = LoopNestOptReport::default();
    if cfg.opt_level != OptLevel::Release || validate_module(module).is_err() {
        return LoopNestOptResult {
            module: module.clone(),
            report,
            plans: Vec::new(),
        };
    }
    let mut work = module.clone();
    run_checked(&mut work, &mut report, |w, r| {
        nested_licm::inner::hoist_inner_invariants_in_place(w, r);
        r.inner_invariants_hoisted > 0
    });
    run_checked(&mut work, &mut report, |w, r| {
        nested_licm::hoist_nested_in_place(w, cfg, r);
        r.nested_reductions_hoisted > 0
    });
    run_checked(&mut work, &mut report, |w, r| {
        iv_mod_sr::strength_reduce_in_place(w, r);
        r.iv_mod_strength_reduced > 0
    });
    run_checked(&mut work, &mut report, |w, r| {
        iv_mod_sr::affine::strength_reduce_affine_in_place(w, r);
        r.iv_affine_strength_reduced > 0
    });
    let plans = par_vec_plan::plan_in_place(&work, cfg, &mut report);
    run_checked(&mut work, &mut report, |w, r| {
        unroll_tile::unroll_inner_in_place(w, r);
        r.inner_loops_unrolled > 0
    });
    report.changed = report.inner_invariants_hoisted > 0
        || report.nested_reductions_hoisted > 0
        || report.iv_mod_strength_reduced > 0
        || report.iv_affine_strength_reduced > 0
        || report.inner_loops_unrolled > 0;
    LoopNestOptResult {
        module: work,
        report,
        plans,
    }
}

fn run_checked(
    work: &mut ZirModule,
    report: &mut LoopNestOptReport,
    f: impl FnOnce(&mut ZirModule, &mut LoopNestOptReport) -> bool,
) {
    let before = work.clone();
    let prev = *report;
    let changed = f(work, report);
    if !commit_or_rollback(work, before, changed) {
        *report = prev;
    }
}

pub(super) fn commit_or_rollback(work: &mut ZirModule, before: ZirModule, changed: bool) -> bool {
    if !changed {
        return true;
    }
    let rc_ok = zed_zir::plan_module_rc(work)
        .and_then(|plan| zed_zir::verify_rc_balance(work, &plan))
        .is_ok();
    if validate_module(work).is_err() || !rc_ok {
        *work = before;
        return false;
    }
    true
}

pub(crate) struct LoopEmit<'a> {
    pub(crate) m: &'a mut ZirModule,
    pub(crate) b: &'a mut RewriteBatch,
    pub(crate) sp: Span,
}

impl<'a> LoopEmit<'a> {
    pub(crate) fn new(m: &'a mut ZirModule, b: &'a mut RewriteBatch, sp: Span) -> Self {
        Self { m, b, sp }
    }

    pub(crate) fn c_int(&mut self, r: RegionId, anc: Option<NodeId>, v: i64) -> ValueId {
        let fact = int_interval_fact(v, Some(v));
        self.b
            .emit_const(self.m, r, anc, ConstVal::Int(Int::from(v)), fact, self.sp)
            .1
    }

    pub(crate) fn prim(
        &mut self,
        r: RegionId,
        anc: Option<NodeId>,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
    ) -> ValueId {
        self.b.emit_prim(self.m, r, anc, op, ins, fact, self.sp).1
    }

    pub(crate) fn gamma2(
        &mut self,
        r: RegionId,
        anc: Option<NodeId>,
        (br_f, br_t): (RegionId, RegionId),
        ins: &[ValueId],
        out_facts: &[EdgeFact],
    ) -> Vec<ValueId> {
        let start = self.m.region_pool.len() as u32;
        self.m.region_pool.extend_from_slice(&[br_f, br_t]);
        let kind = NodeKind::Gamma {
            branches: IdSpan::new(start, 2),
        };
        self.b
            .emit_node(self.m, r, anc, kind, ins, out_facts, self.sp)
            .1
    }

    pub(crate) fn theta(
        &mut self,
        r: RegionId,
        anc: Option<NodeId>,
        body: RegionId,
        ins: &[ValueId],
        out_facts: &[EdgeFact],
    ) -> Vec<ValueId> {
        let kind = NodeKind::Theta { body };
        self.b
            .emit_node(self.m, r, anc, kind, ins, out_facts, self.sp)
            .1
    }
}

pub(crate) fn append_theta_slot(
    module: &mut ZirModule,
    (parent_rid, theta_nid, body_rid): (RegionId, NodeId, RegionId),
    init_v: ValueId,
    fact: &EdgeFact,
    (theta_ins, theta_outs): (&mut Vec<ValueId>, &mut Vec<ValueId>),
) -> ValueId {
    let slot = theta_ins.len() as u32;
    theta_ins.push(init_v);
    let out_origin = ValueOrigin::NodeOutput {
        node: theta_nid,
        index: slot,
    };
    theta_outs.push(alloc_value(module, parent_rid, out_origin, fact.clone()));
    let param_origin = ValueOrigin::RegionParam {
        region: body_rid,
        index: slot,
    };
    let param = alloc_value(module, body_rid, param_origin, fact.clone());
    if let Some(breg) = module.regions.get_mut(body_rid) {
        breg.params.push(param);
    }
    param
}

pub(crate) fn emit_wraparound_step(
    em: &mut LoopEmit<'_>,
    body_rid: RegionId,
    anc: Option<NodeId>,
    (rem_param, u_val): (ValueId, ValueId),
    (rem_fact, next_r_fact): (&EdgeFact, &EdgeFact),
) -> ValueId {
    let one = em.c_int(body_rid, anc, 1);
    let next_r = em.prim(
        body_rid,
        anc,
        PrimOp::Add,
        &[rem_param, one],
        next_r_fact.clone(),
    );
    let is_wrap = em.prim(
        body_rid,
        anc,
        PrimOp::Eq,
        &[next_r, u_val],
        EdgeFact::typed(ZirType::Bool),
    );
    let nrf = std::slice::from_ref(next_r_fact);
    let (br_keep, pk) = em.b.create_region(em.m, RegionKind::GammaBranch, nrf);
    set_region_results(em.m, br_keep, vec![pk[0]]);
    let (br_zero, _) = em.b.create_region(em.m, RegionKind::GammaBranch, nrf);
    let z_val = em.c_int(br_zero, None, 0);
    set_region_results(em.m, br_zero, vec![z_val]);
    let rf = std::slice::from_ref(rem_fact);
    em.gamma2(body_rid, anc, (br_keep, br_zero), &[is_wrap, next_r], rf)[0]
}

pub(crate) fn emit_const_before(
    module: &mut ZirModule,
    rid: RegionId,
    anchor: NodeId,
    val: ConstVal,
    fact: EdgeFact,
) -> ValueId {
    let cid = module.consts.push(val);
    let nid = NodeId(module.nodes.len() as u32);
    let out_v = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        fact,
    );
    let out_span = push_value_pool(module, &[out_v]);
    let pushed = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: out_span,
    });
    module
        .node_spans
        .push(module.node_span(anchor).unwrap_or_else(Span::synthetic));
    if let Some(reg) = module.regions.get_mut(rid) {
        let pos = reg
            .nodes
            .iter()
            .position(|&n| n == anchor)
            .unwrap_or(reg.nodes.len());
        reg.nodes.insert(pos, pushed);
    }
    out_v
}

pub(crate) fn node_output_facts(module: &ZirModule, nid: NodeId) -> Vec<EdgeFact> {
    module
        .node_outputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect()
}

pub(crate) fn set_node_io(module: &mut ZirModule, nid: NodeId, ins: &[ValueId], outs: &[ValueId]) {
    let (in_sp, out_sp) = (push_value_pool(module, ins), push_value_pool(module, outs));
    if let Some(tn) = module.nodes.get_mut(nid) {
        tn.inputs = in_sp;
        tn.outputs = out_sp;
    }
}

pub(crate) fn finish_reassociated_slot(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    ctx: (RegionId, NodeId, RegionId),
    (cur_ins, cur_outs): (&mut Vec<ValueId>, &mut Vec<ValueId>),
    (site_reg, site_nid, init_i, acc_out, h_sum): (RegionId, NodeId, ValueId, ValueId, ValueId),
) {
    let sp = module.node_span(ctx.1).unwrap_or_else(Span::synthetic);
    let sum_f = module.edge_fact(acc_out).cloned().unwrap_or_default();
    let sum_p = append_theta_slot(module, ctx, h_sum, &sum_f, (cur_ins, cur_outs));
    if let Some(ob) = module.regions.get_mut(ctx.2) {
        ob.results.push(sum_p);
    }
    if batch.subst.len() < module.values.len() {
        batch.subst.resize(module.values.len(), None);
    }
    let combined = if !is_float_carrier(&sum_f.ty) && const_int_i64(module, init_i) == Some(0) {
        sum_p
    } else {
        LoopEmit::new(module, batch, sp).prim(
            site_reg,
            Some(site_nid),
            PrimOp::Add,
            &[init_i, sum_p],
            sum_f,
        )
    };
    batch.substitute(acc_out, combined);
    batch.mark_dead(site_nid);
}

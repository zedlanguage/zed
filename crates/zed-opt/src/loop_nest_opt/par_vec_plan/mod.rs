//! General independent-loop auto-vectorization and multi-core parallelization planner
//! (`Wave O23`, building on [`crate::vectorize::loop_plan`], strictly `O(|V| + |E|)`).
//!
//! Classifies `Theta` loops across a [`ZirModule`] into [`LoopParVecPlan::DataParallel`]
//! (`D = empty`, supporting both 1D `a[i]` and 2D/3D row-major `c[row_base + j]` updates
//! while rejecting cross-iteration `a[i - 1]` reads), [`LoopParVecPlan::SimdReduction`]
//! (exact integer or `@approx` float, including wraparound `rem` and affine IV counters),
//! or [`LoopParVecPlan::Rejected`], respecting `@cryptosafe`, IEEE floats, and `no_threads`.

#![forbid(unsafe_code)]

mod affine;
use affine::{is_affine_iv_slot, match_disjoint_update, reads_are_local};

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::vectorize::SimdElemKind;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::signs::{
    array_elem_type, elem_kind_of_type, is_exact_int_carrier, is_float_carrier,
    is_int_or_atom_carrier, is_trivial_slot, is_unit_increment_of, peel_load_param,
};
use super::util::{
    is_additive_acc, is_wrap_rem_slot, push_owned_child_regions, region_subtree_is_pure,
};
use super::{LoopNestOptConfig, LoopNestOptReport};

/// Deterministic fail-closed rejection reason produced by [`plan_loop_nest_par_vec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParVecRejectReason {
    /// Enclosing function or region is tagged `@cryptosafe` (constant-time isolation).
    CryptosafeRegion,
    /// `Theta` loop lacks a unit-stride integer induction variable `i' = i + 1`.
    MissingUnitStrideIv,
    /// `Theta` body performs impure port/call effects or unsupported control flow.
    ImpureOrUnsupportedControl,
    /// Cross-iteration loop-carried dependence (`D != empty`, e.g. `a[i] = a[i - 1] + ...`).
    CrossIterationDependence,
    /// Non-associative IEEE `f64`/`f32` reduction without explicit `approx_float` opt-in.
    StrictIeeeFloatReduction,
    /// Reduction step uses an operation without a direct SIMD vector lowering (e.g. `Mod`/`Div`).
    UnsupportedSimdStepOp,
    /// Target is scalar-only (`lanes == 1`) with single-worker execution (`parallel_chunks == 1`).
    ScalarOnlyTarget,
}

/// Auto-vectorization and multi-core parallelization classification for one `Theta` loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopParVecPlan {
    /// Disjoint-slot (`D = empty`) data-parallel map / array-update loop.
    DataParallel {
        /// Native SIMD vector width (`>= 1`).
        lanes: usize,
        /// Multi-core parallel worker chunks (`1` when `no_threads` / single-core S0 PE).
        parallel_chunks: usize,
        /// Minimum total scalar work quantum (`>= 1`, default `65_536`) before thread dispatch.
        min_work_quantum: usize,
    },
    /// Exact integer (or `@approx` float) SIMD horizontal reduction loop.
    SimdReduction {
        /// Native SIMD vector width (`>= 2`).
        lanes: usize,
        /// `true` when the loop carries a strength-reduced unit-stride wraparound `rem` slot.
        has_wrap_rem: bool,
        /// Multi-core parallel worker chunks (`1` when `no_threads` / single-core / float).
        parallel_chunks: usize,
    },
    /// Loop failed closed to scalar sequential lowering.
    Rejected {
        /// Exact deterministic rejection reason.
        reason: ParVecRejectReason,
    },
}

/// Per-`Theta` plan record emitted by [`plan_loop_nest_par_vec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ThetaLoopPlanEntry {
    /// `NodeKind::Theta` handle inside the module.
    pub theta_node: NodeId,
    /// Owned `RegionKind::ThetaBody` handle.
    pub body_region: RegionId,
    /// Vectorizable scalar element carrier (`I64`, `I32`, `F64`, `F32`).
    pub elem: SimdElemKind,
    /// Selected [`LoopParVecPlan`] or fail-closed [`ParVecRejectReason`].
    pub plan: LoopParVecPlan,
}

const fn rej(elem: SimdElemKind, reason: ParVecRejectReason) -> (SimdElemKind, LoopParVecPlan) {
    (elem, LoopParVecPlan::Rejected { reason })
}

/// Plans data-parallel and SIMD reduction execution across all `Theta` loops in `module`.
#[must_use]
pub fn plan_loop_nest_par_vec(
    module: &ZirModule,
    cfg: &LoopNestOptConfig,
) -> Vec<ThetaLoopPlanEntry> {
    let mut rep = LoopNestOptReport::default();
    plan_in_place(module, cfg, &mut rep)
}

pub(crate) fn plan_in_place(
    module: &ZirModule,
    cfg: &LoopNestOptConfig,
    report: &mut LoopNestOptReport,
) -> Vec<ThetaLoopPlanEntry> {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut out = Vec::new();
    for parent_rid in preorder {
        let Some(reg) = module.regions.get(parent_rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(NodeKind::Theta { body }) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let is_crypto = in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                || in_crypto.get(body.index()).copied().unwrap_or(false);
            let (elem, plan) = if is_crypto {
                report.cryptosafe_skipped += 1;
                rej(SimdElemKind::I64, ParVecRejectReason::CryptosafeRegion)
            } else {
                report.thetas_inspected += 1;
                classify_theta(module, body, cfg)
            };
            match plan {
                LoopParVecPlan::DataParallel { .. } => report.data_parallel_loops += 1,
                LoopParVecPlan::SimdReduction { .. } => report.simd_reduction_loops += 1,
                LoopParVecPlan::Rejected { .. } => {}
            }
            out.push(ThetaLoopPlanEntry {
                theta_node: nid,
                body_region: body,
                elem,
                plan,
            });
        }
    }
    out
}

fn classify_theta(
    module: &ZirModule,
    body_rid: RegionId,
    cfg: &LoopNestOptConfig,
) -> (SimdElemKind, LoopParVecPlan) {
    let Some(breg) = module.regions.get(body_rid) else {
        return rej(
            SimdElemKind::I64,
            ParVecRejectReason::ImpureOrUnsupportedControl,
        );
    };
    let mut inv_params = FastHashSet::default();
    for (&bp, &next_v) in breg.params.iter().zip(breg.results.iter().skip(1)) {
        if peel_load_param(module, next_v) == bp {
            inv_params.insert(bp);
        }
    }
    let (mut iv_params, mut mutated_slots) = (FastHashSet::default(), Vec::new());
    for (&bp, &next_v) in breg.params.iter().zip(breg.results.iter().skip(1)) {
        if inv_params.contains(&bp) {
            continue;
        }
        if module
            .edge_fact(bp)
            .is_some_and(|f| is_exact_int_carrier(&f.ty))
            && is_unit_increment_of(module, body_rid, bp, next_v)
        {
            iv_params.insert(bp);
        } else if is_affine_iv_slot(module, body_rid, &inv_params, bp, next_v) {
            continue;
        } else if !is_trivial_slot(module, bp, next_v) {
            mutated_slots.push((bp, next_v));
        }
    }
    if iv_params.is_empty() {
        return rej(SimdElemKind::I64, ParVecRejectReason::MissingUnitStrideIv);
    }
    if !region_subtree_is_pure(module, body_rid) {
        return rej(
            SimdElemKind::I64,
            ParVecRejectReason::ImpureOrUnsupportedControl,
        );
    }
    if let &[(arr_p, arr_next)] = mutated_slots.as_slice()
        && let Some(res) = try_data_parallel(
            module,
            body_rid,
            (&inv_params, &iv_params),
            (arr_p, arr_next),
            cfg,
        )
    {
        return res;
    }
    classify_simd_reduction(module, body_rid, &mutated_slots, cfg)
}

fn try_data_parallel(
    module: &ZirModule,
    body_rid: RegionId,
    (inv_params, iv_params): (&FastHashSet<ValueId>, &FastHashSet<ValueId>),
    (arr_p, arr_next): (ValueId, ValueId),
    cfg: &LoopNestOptConfig,
) -> Option<(SimdElemKind, LoopParVecPlan)> {
    let elem = elem_kind_of_type(array_elem_type(&module.edge_fact(arr_p)?.ty)?);
    let Some(upd) = match_disjoint_update(module, body_rid, arr_p, arr_next, inv_params, iv_params)
    else {
        return Some(rej(elem, ParVecRejectReason::CrossIterationDependence));
    };
    if !reads_are_local(module, body_rid, arr_p, upd) {
        return Some(rej(elem, ParVecRejectReason::CrossIterationDependence));
    }
    let (lanes, parallel_chunks) = (cfg.target.lanes_for(elem), cfg.effective_parallel_chunks());
    if lanes <= 1 && parallel_chunks <= 1 {
        return Some(rej(elem, ParVecRejectReason::ScalarOnlyTarget));
    }
    Some((
        elem,
        LoopParVecPlan::DataParallel {
            lanes,
            parallel_chunks,
            min_work_quantum: cfg.min_work_quantum.max(1),
        },
    ))
}

fn classify_simd_reduction(
    module: &ZirModule,
    body_rid: RegionId,
    mutated_slots: &[(ValueId, ValueId)],
    cfg: &LoopNestOptConfig,
) -> (SimdElemKind, LoopParVecPlan) {
    let (mut acc_cand, mut has_wrap_rem) = (None, false);
    for &(bp, next_v) in mutated_slots {
        if is_wrap_rem_slot(module, body_rid, bp, next_v) {
            has_wrap_rem = true;
            continue;
        }
        let Some(fact) = module.edge_fact(bp) else {
            return rej(
                SimdElemKind::I64,
                ParVecRejectReason::CrossIterationDependence,
            );
        };
        let (is_flt, elem) = (is_float_carrier(&fact.ty), elem_kind_of_type(&fact.ty));
        if is_flt && !cfg.approx_float {
            return rej(elem, ParVecRejectReason::StrictIeeeFloatReduction);
        }
        if (!is_int_or_atom_carrier(&fact.ty) && !is_flt)
            || acc_cand.is_some()
            || !is_additive_acc(module, body_rid, bp, next_v)
        {
            return rej(elem, ParVecRejectReason::CrossIterationDependence);
        }
        acc_cand = Some((elem, is_flt));
    }
    let Some((elem, is_flt)) = acc_cand else {
        return rej(
            SimdElemKind::I64,
            ParVecRejectReason::CrossIterationDependence,
        );
    };
    if !body_is_simd_lowerable(module, body_rid) {
        return rej(elem, ParVecRejectReason::UnsupportedSimdStepOp);
    }
    let lanes = cfg.target.lanes_for(elem);
    if lanes <= 1 {
        return rej(elem, ParVecRejectReason::ScalarOnlyTarget);
    }
    let parallel_chunks = if is_flt {
        1
    } else {
        cfg.effective_parallel_chunks()
    };
    (
        elem,
        LoopParVecPlan::SimdReduction {
            lanes,
            has_wrap_rem,
            parallel_chunks,
        },
    )
}

fn body_is_simd_lowerable(module: &ZirModule, body_rid: RegionId) -> bool {
    use PrimOp as P;
    let mut stack = vec![body_rid];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                return false;
            };
            match node.kind {
                NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => {}
                NodeKind::Prim(
                    P::Add
                    | P::Sub
                    | P::Mul
                    | P::Neg
                    | P::Abs
                    | P::BitAnd
                    | P::BitOr
                    | P::BitXor
                    | P::BitNot
                    | P::Shl
                    | P::Shr
                    | P::Eq
                    | P::Ne
                    | P::Lt
                    | P::Le
                    | P::Gt
                    | P::Ge
                    | P::And
                    | P::Or
                    | P::Not
                    | P::Xor
                    | P::ArrayGet
                    | P::ArrayLen
                    | P::BytesGet
                    | P::StrByteAt,
                ) => {}
                NodeKind::Gamma { branches } => {
                    let brs = module.gamma_branches(branches).unwrap_or(&[]);
                    if brs.len() != 2 {
                        return false;
                    }
                    stack.extend_from_slice(brs);
                }
                NodeKind::ElseHandle { .. } => {
                    push_owned_child_regions(module, node.kind, &mut stack);
                }
                _ => return false,
            }
        }
    }
    true
}

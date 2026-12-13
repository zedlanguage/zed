//! Strictly iterative `O(V + E)` analysis, bilinear candidate detection,
//! tier-aware vectorization, and `ParBool -> ParFork` promotion helpers for
//! [`super`].

#![forbid(unsafe_code)]

use zed_codegen::ssa_vec_backends::active_x86_isa_tier;
use zed_hash::FastHashSet;
use zed_opt::bilinear_lower::{AlgebraicCarrier, BilinearSchemeKind};
use zed_opt::intrinsic_vec::{
    TierVectorPlan, plan_multi_tier_vectorization, plan_tier_vectorization,
};
use zed_opt::par_fork_plan::{
    CoarsenedDagSchedule, DagTaskGraph, DagTaskNode, ForkPlanConfig, ForkPlanReport,
    MIN_TAU_FORK_US, coarsen_and_schedule_dag, plan_module_par_forks,
};
use zed_opt::slp_vec::{SlpConfig, plan_strict_ieee_slp};
use zed_opt::vectorize::SimdElemKind;
use zed_rt::active_cpu_feature_mask;
use zed_verify::verify_par_fork_module;
use zed_zir::{
    CpuTierSpec, ForkMode, JoinMode, NodeKind, ParBoolOp, ParForkPlan, PrimOp, RegionId,
    RegionKind, ShareRoots, TargetArch, WorkQuantum, ZirModule, ZirType, cpu_feat, validate_module,
};

use super::VectorParConfig;
use crate::{DriverError, rt_err};

const DEFAULT_WORK_QUANTUM: WorkQuantum = WorkQuantum::constant(MIN_TAU_FORK_US, 60, 0);

pub(super) fn collect_cryptosafe_regions(module: &ZirModule) -> FastHashSet<RegionId> {
    let mut out = FastHashSet::default();
    let mut stack = Vec::new();
    for &fid in &module.cryptosafe_funcs {
        if let Some(fdef) = module.funcs.get(fid) {
            stack.push(fdef.body);
        }
    }
    while let Some(rid) = stack.pop() {
        if out.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    out
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(d) = default_arm {
                out.push(d);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

pub(super) fn detect_simd_elem_kind(module: &ZirModule, is_cryptosafe: bool) -> SimdElemKind {
    if is_cryptosafe {
        return SimdElemKind::I64;
    }
    for (_, reg) in module.regions.iter_enumerated() {
        if reg.kind == RegionKind::ThetaBody {
            for &nid in &reg.nodes {
                if let Some(outs) = module.node_outputs(nid)
                    && outs
                        .iter()
                        .any(|&v| module.edge_fact(v).is_some_and(|f| f.ty == ZirType::F64))
                {
                    return SimdElemKind::F64;
                }
            }
        }
    }
    SimdElemKind::I64
}

pub(super) fn detect_bilinear_candidates(
    module: &ZirModule,
    cfg: &VectorParConfig,
) -> Vec<(BilinearSchemeKind, AlgebraicCarrier, u64)> {
    let mut cands = Vec::new();
    for (_, fdef) in module.funcs.iter_enumerated() {
        let Some(reg) = module.regions.get(fdef.body) else {
            continue;
        };
        let (mut int_muls, mut float_muls) = (0usize, 0usize);
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid)
                && node.kind == NodeKind::Prim(PrimOp::Mul)
                && let Some(&out) = module.node_outputs(nid).and_then(|o| o.first())
                && let Some(fact) = module.edge_fact(out)
            {
                match fact.ty {
                    ZirType::Int => int_muls += 1,
                    ZirType::F64 | ZirType::F32 => float_muls += 1,
                    _ => {}
                }
            }
        }
        let out_tuple_arity = reg
            .results
            .first()
            .and_then(|&v| module.edge_fact(v))
            .map_or(0, |f| match &f.ty {
                ZirType::Tuple(xs) => xs.len(),
                _ => 0,
            });
        if int_muls >= 16 {
            cands.push((
                BilinearSchemeKind::DeGrooteQuat8Mul,
                AlgebraicCarrier::ExactInt,
                4,
            ));
        } else if int_muls >= 8 {
            cands.push((
                BilinearSchemeKind::StrassenWinograd2x2,
                AlgebraicCarrier::ExactInt,
                cfg.strassen_crossover_n.max(2),
            ));
        } else if int_muls >= 4 && out_tuple_arity == 3 {
            cands.push((
                BilinearSchemeKind::Karatsuba2Limb,
                AlgebraicCarrier::ExactInt,
                2,
            ));
        } else if int_muls >= 4 {
            cands.push((
                BilinearSchemeKind::GaussComplex3Mul,
                AlgebraicCarrier::ExactInt,
                2,
            ));
        }
        if float_muls >= 8
            && let Some(spec) = &cfg.approx_float_strassen
        {
            cands.push((
                BilinearSchemeKind::StrassenWinograd2x2,
                AlgebraicCarrier::ApproxFloat(spec.clone()),
                cfg.strassen_crossover_n.max(2),
            ));
        }
    }
    cands
}

pub(super) struct TierVectorSummary {
    pub(super) plans: Vec<TierVectorPlan>,
    pub(super) vectorized_loops: usize,
    pub(super) intrinsic_vec_rewrites: usize,
}

pub(super) struct ParForkPlanSummary {
    pub(super) report: ForkPlanReport,
    pub(super) dag_schedule: Option<CoarsenedDagSchedule>,
    pub(super) chunks: usize,
}

pub(super) fn plan_tier_vectors(
    module: &ZirModule,
    cert: Option<&zed_verify::TraceOrderCert>,
    elem: SimdElemKind,
    is_cryptosafe: bool,
) -> Result<TierVectorSummary, DriverError> {
    let plans = if !module.cpu_tiers.is_empty() {
        plan_multi_tier_vectorization(module, cert, elem, is_cryptosafe).map_err(rt_err)?
    } else {
        let mask = active_cpu_feature_mask();
        let tier = if TargetArch::host() == TargetArch::X86_64 {
            active_x86_isa_tier(mask).to_cpu_tier_spec((mask & cpu_feat::DIT_DOIT) != 0)
        } else {
            CpuTierSpec::from_host_mask(TargetArch::host(), mask)
        };
        vec![plan_tier_vectorization(module, &tier, cert, elem, is_cryptosafe).map_err(rt_err)?]
    };

    let (mut vectorized_loops, intrinsic_vec_rewrites) = summarize_tier_plans(module, &plans);
    if let Some(primary) = plans.first() {
        let mut slp_cfg = SlpConfig::for_target(primary.target_spec);
        slp_cfg.is_cryptosafe = is_cryptosafe;
        if let Ok(strict_slp) = plan_strict_ieee_slp(module, &slp_cfg) {
            vectorized_loops = vectorized_loops.max(strict_slp.packs.len());
        }
    }
    Ok(TierVectorSummary {
        plans,
        vectorized_loops,
        intrinsic_vec_rewrites,
    })
}

pub(super) fn summarize_tier_plans(module: &ZirModule, plans: &[TierVectorPlan]) -> (usize, usize) {
    let primary_vec = plans.first().map_or(0, |p| {
        p.loop_plan
            .as_ref()
            .map_or(0, |lp| lp.vectorized_loops.len())
            + p.slp_plan.as_ref().map_or(0, |sp| sp.packs.len())
    });
    let target_queries = module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::TargetHasIntrinsic(_))))
        .count();
    let mut intr_rewrites = 0usize;
    for plan in plans {
        let mut active_bits = 0u64;
        for &id in &plan.active_intrinsics {
            active_bits |= 1u64 << id.to_u16();
        }
        for tag in &module.intrinsics {
            if (active_bits & (1u64 << tag.id.to_u16())) != 0 {
                intr_rewrites += 1;
            }
        }
        let tier_vec = plan
            .loop_plan
            .as_ref()
            .map_or(0, |lp| lp.vectorized_loops.len())
            + plan.slp_plan.as_ref().map_or(0, |sp| sp.packs.len());
        if plan.tile_bytes >= 16 && tier_vec > 0 {
            intr_rewrites += tier_vec;
        }
    }
    intr_rewrites += target_queries.saturating_mul(plans.len());
    (primary_vec, intr_rewrites)
}

pub(super) fn plan_par_forks_and_dag(
    module: &ZirModule,
    base_cfg: &ForkPlanConfig,
    cs_regions: FastHashSet<RegionId>,
) -> Result<ParForkPlanSummary, DriverError> {
    let mut cfg = base_cfg.clone();
    cfg.cryptosafe_regions.extend(cs_regions);
    let fork_report = plan_module_par_forks(module, &cfg).map_err(rt_err)?;

    let mut parallel_tasks = Vec::new();
    let mut chunks = 0usize;
    for dec in &fork_report.decisions {
        if dec.fork_mode.is_parallel() {
            chunks += 1;
            let q = module
                .nodes
                .get(dec.node)
                .and_then(|n| fork_report.region_quanta.get(n.region.0 as usize).copied())
                .unwrap_or(DEFAULT_WORK_QUANTUM);
            parallel_tasks.push(DagTaskNode {
                id: dec.node.0,
                quantum: q,
                comm_cost_us: 2,
            });
        }
    }
    for sched in &module.dag_schedules {
        chunks += sched.chunks.len();
    }
    let dag_schedule = if parallel_tasks.len() >= 2 {
        let graph = DagTaskGraph {
            tasks: parallel_tasks,
            edges: Vec::new(),
        };
        let sched = coarsen_and_schedule_dag(
            &graph,
            cfg.target.tau_fork_us,
            cfg.target.worker_count,
            cfg.target.max_dag_chunks,
        )
        .map_err(rt_err)?;
        chunks += sched.chunks.len();
        Some(sched)
    } else {
        None
    };
    Ok(ParForkPlanSummary {
        report: fork_report,
        dag_schedule,
        chunks,
    })
}

/// Promotes non-cryptosafe `NodeKind::ParBool` nodes admitted at
/// `ForkMode::Always` (`work_lb_us >= tau_fork_us`) directly into
/// `NodeKind::ParFork` with attached [`ParForkPlan`]s, re-verifying structural
/// ZIR and [`verify_par_fork_module`] invariants fail-closed.
pub fn promote_admitted_par_forks(
    module: &mut ZirModule,
    cfg: &ForkPlanConfig,
) -> Result<usize, DriverError> {
    let mut eff_cfg = cfg.clone();
    eff_cfg
        .cryptosafe_regions
        .extend(collect_cryptosafe_regions(module));
    let report = plan_module_par_forks(module, &eff_cfg).map_err(rt_err)?;
    let mut promoted = 0usize;
    for dec in &report.decisions {
        if dec.fork_mode != ForkMode::Always {
            continue;
        }
        let Some(node_copy) = module.nodes.get(dec.node).copied() else {
            continue;
        };
        let NodeKind::ParBool {
            op,
            full_scan: false,
            branches,
        } = node_copy.kind
        else {
            continue;
        };
        if eff_cfg.cryptosafe_regions.contains(&node_copy.region) {
            continue;
        }
        let brs = module.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        if brs.len() < 2 {
            continue;
        }
        let branch_quanta: Vec<WorkQuantum> = brs
            .iter()
            .map(|&r| {
                report
                    .region_quanta
                    .get(r.0 as usize)
                    .copied()
                    .unwrap_or(DEFAULT_WORK_QUANTUM)
            })
            .collect();
        for &br in &brs {
            if let Some(reg) = module.regions.get_mut(br) {
                reg.kind = RegionKind::ParForkBranch;
            }
        }
        let join_mode = match op {
            ParBoolOp::And => JoinMode::CancelOnFalse,
            ParBoolOp::Or => JoinMode::CancelOnTrue,
        };
        if let Some(node) = module.nodes.get_mut(dec.node) {
            node.kind = NodeKind::ParFork {
                join_mode,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                branches,
            };
        }
        module.par_fork_plans.push(ParForkPlan {
            node: dec.node,
            branch_quanta,
            guard: None,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        });
        promoted += 1;
    }
    if promoted > 0 {
        validate_module(module).map_err(zed_opt::OptError::from)?;
        verify_par_fork_module(module, &ShareRoots::default()).map_err(rt_err)?;
    }
    Ok(promoted)
}

#[cfg(test)]
#[path = "vector_par_helpers_tests.rs"]
mod tests;

//! Strictly iterative `O(V + E)` RVSDG loop auto-vectorization and EVL
//! predicated-tail planner consuming [`crate::proof_catalog::analyze_ddg_proof_unlocks`]
//! (`R7-02b/simd-vec`, `design/05-03 §4.3, §6.4`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_verify::TraceOrderCert;
use zed_zir::{NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule, validate_module};

use crate::proof_catalog::{HyperplaneWavefrontUnlock, analyze_ddg_proof_unlocks};

pub use super::types::{
    LoopVecPlan, LoopVecRejectReason, RejectedLoopEntry, SimdElemKind, SimdTargetSpec, TailMode,
    VECTORIZE_PLAN_DOMAIN, VecError, VecProofBasis, VectorizedLoopEntry,
};

#[derive(Clone, Copy, Default)]
struct RegionSummary {
    has_non_affine: bool,
    has_impure: bool,
    has_unsupported_ctrl: bool,
    has_uncertified_ddg: bool,
    arith_ops: usize,
}

impl RegionSummary {
    fn merge(&mut self, child: Self) {
        self.has_non_affine |= child.has_non_affine;
        self.has_impure |= child.has_impure;
        self.has_unsupported_ctrl |= child.has_unsupported_ctrl;
        self.has_uncertified_ddg |= child.has_uncertified_ddg;
        self.arith_ops = self.arith_ops.saturating_add(child.arith_ops);
    }
}

struct LoopScanTables {
    non_affine_nodes: FastHashSet<NodeId>,
    vec_vals: FastHashSet<ValueId>,
    hyperplanes: FastHashMap<ValueId, HyperplaneWavefrontUnlock>,
    ddg_ranked_vals: FastHashSet<ValueId>,
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(bs) = module.gamma_branches(branches) {
                for &b in bs.iter().rev() {
                    out.push(b);
                }
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(d) = default_arm {
                out.push(d);
            }
            if let Some(arm_slice) = module.else_arms(arms) {
                for arm in arm_slice.iter().rev() {
                    out.push(arm.handler);
                }
            }
            out.push(body);
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

fn check_vals_for_region(
    module: &ZirModule,
    vals: &[ValueId],
    tables: &LoopScanTables,
    sum: &mut RegionSummary,
) {
    for &v in vals {
        if module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Impure)
        {
            sum.has_impure = true;
        }
        if tables.ddg_ranked_vals.contains(&v)
            && !tables.vec_vals.contains(&v)
            && !tables.hyperplanes.contains_key(&v)
        {
            sum.has_uncertified_ddg = true;
        }
    }
}

const fn is_unsupported_vec_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Div
            | PrimOp::Mod
            | PrimOp::StoreOp
            | PrimOp::RtCompile
            | PrimOp::CodecApply
            | PrimOp::DbspApply
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::BoxAllocZeroed
            | PrimOp::WriteHoleSlot
            | PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::Classes
            | PrimOp::SeqSort
            | PrimOp::SeqSliceByKey
            | PrimOp::SeqChunkBy
            | PrimOp::PrefixScan
            | PrimOp::Join3
            | PrimOp::JoinDiff
            | PrimOp::JoinNWay
            | PrimOp::CollPartWin
            | PrimOp::ParFold
            | PrimOp::CollPatch
    )
}

fn summarize_region_local(
    module: &ZirModule,
    rid: RegionId,
    tables: &LoopScanTables,
    summaries: &[RegionSummary],
) -> RegionSummary {
    let mut sum = RegionSummary::default();
    if let Some(reg) = module.regions.get(rid) {
        check_vals_for_region(module, &reg.params, tables, &mut sum);
        let mut children = Vec::new();
        for &nid in &reg.nodes {
            if tables.non_affine_nodes.contains(&nid) {
                sum.has_non_affine = true;
            }
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Prim(
                        PrimOp::Add
                        | PrimOp::Sub
                        | PrimOp::Mul
                        | PrimOp::BitAnd
                        | PrimOp::BitOr
                        | PrimOp::BitXor,
                    ) => sum.arith_ops += 1,
                    NodeKind::Prim(op) if is_unsupported_vec_prim(op) => {
                        sum.has_unsupported_ctrl = true;
                    }
                    NodeKind::PortCall { .. } => {
                        sum.has_impure = true;
                        sum.has_unsupported_ctrl = true;
                    }
                    NodeKind::ElseHandle { .. }
                        if super::types::is_guarded_array_access_else(module, nid) => {}
                    NodeKind::Apply { .. }
                    | NodeKind::ElseHandle { .. }
                    | NodeKind::Lambda { .. }
                    | NodeKind::ParBool { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. } => sum.has_unsupported_ctrl = true,
                    NodeKind::Const(_)
                    | NodeKind::Prim(_)
                    | NodeKind::Gamma { .. }
                    | NodeKind::Theta { .. }
                    | NodeKind::LoadParam { .. }
                    | NodeKind::Return => {}
                }
                children.clear();
                push_child_regions(module, node.kind, &mut children);
                for &crid in &children {
                    sum.merge(summaries.get(crid.0 as usize).copied().unwrap_or_default());
                }
            }
            check_vals_for_region(
                module,
                module.node_outputs(nid).unwrap_or(&[]),
                tables,
                &mut sum,
            );
        }
    }
    sum
}

/// Computes bottom-up summaries across all reachable regions in ONE strictly
/// iterative `O(V + E)` post-order pass (zero recursion, zero `O(depth * N)` rescans).
fn compute_region_summaries(module: &ZirModule, tables: &LoopScanTables) -> Vec<RegionSummary> {
    let total = module.regions.len();
    let mut summaries = vec![RegionSummary::default(); total];
    let mut state = vec![0u8; total]; // 0 = unseen, 1 = expanded, 2 = finalized
    let mut stack: Vec<(RegionId, bool)> = module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| (f.body, false))
        .collect();
    let mut children = Vec::new();

    while let Some((rid, post)) = stack.pop() {
        let idx = rid.0 as usize;
        if post {
            summaries[idx] = summarize_region_local(module, rid, tables, &summaries);
            state[idx] = 2;
        } else if state.get(idx).copied() == Some(0) {
            state[idx] = 1;
            stack.push((rid, true));
            for &nid in module
                .regions
                .get(rid)
                .map_or(&[][..], |r| r.nodes.as_slice())
            {
                if let Some(node) = module.nodes.get(nid) {
                    children.clear();
                    push_child_regions(module, node.kind, &mut children);
                    for &crid in &children {
                        stack.push((crid, false));
                    }
                }
            }
        }
    }
    summaries
}

fn certify_theta_outputs(
    module: &ZirModule,
    theta_node: NodeId,
    tables: &LoopScanTables,
    has_impure: &mut bool,
) -> Option<VecProofBasis> {
    let outs = module.node_outputs(theta_node).unwrap_or(&[]);
    let mut basis: Option<VecProofBasis> = None;
    let mut all_certified = true;
    for &v in outs {
        if module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Impure)
        {
            *has_impure = true;
        }
        if let Some(hp) = tables.hyperplanes.get(&v) {
            if !matches!(basis, Some(VecProofBasis::HyperplaneWavefront { .. })) {
                basis = Some(VecProofBasis::HyperplaneWavefront {
                    schedule_id: hp.schedule_id,
                    min_wave_step: hp.min_wave_step,
                });
            }
        } else if tables.vec_vals.contains(&v) {
            if basis.is_none() {
                basis = Some(VecProofBasis::AliasFreeDdg(v));
            }
        } else {
            all_certified = false;
        }
    }
    all_certified.then_some(basis).flatten()
}

fn compute_loop_plan_digest(
    target: SimdTargetSpec,
    elem: SimdElemKind,
    is_cryptosafe: bool,
    ddg_digest: &[u8; 32],
    vectorized: &[VectorizedLoopEntry],
    rejected: &[RejectedLoopEntry],
) -> [u8; 32] {
    let mut h = Hasher::with_domain(VECTORIZE_PLAN_DOMAIN);
    h.write_bytes(&[
        target.isa.tag(),
        elem.tag(),
        u8::from(is_cryptosafe),
        target.preferred_tail_mode().tag(),
    ]);
    h.write_u32(u32::from(target.vector_bits));
    h.write_bytes(ddg_digest);
    h.write_u64(vectorized.len() as u64);
    for e in vectorized {
        h.write_u32(e.theta_node.0);
        h.write_u32(e.body_region.0);
        h.write_u64(e.vector_factor as u64);
        h.write_u8(e.tail_mode.tag());
        h.write_bool(e.canonical_tree_order_required);
        h.write_u64(e.body_arith_ops as u64);
        match e.proof_basis {
            VecProofBasis::AliasFreeDdg(v) => {
                h.write_u8(1);
                h.write_u32(v.0);
            }
            VecProofBasis::HyperplaneWavefront {
                schedule_id,
                min_wave_step,
            } => {
                h.write_u8(2);
                h.write_u32(schedule_id);
                h.write_bytes(&min_wave_step.to_le_bytes());
            }
        }
    }
    h.write_u64(rejected.len() as u64);
    for r in rejected {
        h.write_u32(r.theta_node.0);
        h.write_u32(r.body_region.0);
        h.write_u8(r.reason.tag());
    }
    *h.finish().as_bytes()
}

#[derive(Clone, Copy)]
struct LoopVecCfg {
    vf: usize,
    elem: SimdElemKind,
    tail_mode: TailMode,
}

fn record_theta_decision(
    theta_node: NodeId,
    body_region: RegionId,
    body_sum: RegionSummary,
    certified_basis: Option<VecProofBasis>,
    cfg: LoopVecCfg,
    vectorized: &mut Vec<VectorizedLoopEntry>,
    rejected: &mut Vec<RejectedLoopEntry>,
) {
    if body_sum.has_non_affine {
        rejected.push(RejectedLoopEntry {
            theta_node,
            body_region,
            reason: LoopVecRejectReason::NonAffineSwizzleGuard,
        });
    } else if body_sum.has_impure {
        rejected.push(RejectedLoopEntry {
            theta_node,
            body_region,
            reason: LoopVecRejectReason::ImpureLoopBody,
        });
    } else if body_sum.has_unsupported_ctrl {
        rejected.push(RejectedLoopEntry {
            theta_node,
            body_region,
            reason: LoopVecRejectReason::UnsupportedControlOp,
        });
    } else if !body_sum.has_uncertified_ddg
        && let Some(basis) = certified_basis
    {
        vectorized.push(VectorizedLoopEntry {
            theta_node,
            body_region,
            vector_factor: cfg.vf,
            elem: cfg.elem,
            tail_mode: cfg.tail_mode,
            canonical_tree_order_required: cfg.elem.is_float(),
            body_arith_ops: body_sum.arith_ops,
            proof_basis: basis,
        });
    } else {
        rejected.push(RejectedLoopEntry {
            theta_node,
            body_region,
            reason: LoopVecRejectReason::UnprovenDependenceOrAlias,
        });
    }
}

fn walk_module_theta_loops(
    module: &ZirModule,
    tables: &LoopScanTables,
    summaries: &[RegionSummary],
    cfg: LoopVecCfg,
) -> (Vec<VectorizedLoopEntry>, Vec<RejectedLoopEntry>) {
    let mut vectorized_loops = Vec::new();
    let mut rejected_loops = Vec::new();
    let mut visited_regions: FastHashSet<RegionId> = FastHashSet::default();
    let mut stack: Vec<RegionId> = module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| f.body)
        .collect();

    while let Some(rid) = stack.pop() {
        if visited_regions.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    if let NodeKind::Theta { body } = node.kind {
                        let mut sum = summaries.get(body.0 as usize).copied().unwrap_or_default();
                        sum.has_non_affine |= tables.non_affine_nodes.contains(&nid);
                        let basis = certify_theta_outputs(module, nid, tables, &mut sum.has_impure);
                        record_theta_decision(
                            nid,
                            body,
                            sum,
                            basis,
                            cfg,
                            &mut vectorized_loops,
                            &mut rejected_loops,
                        );
                    }
                    push_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    (vectorized_loops, rejected_loops)
}

/// Strictly iterative `O(V + E)` RVSDG loop auto-vectorization planner.
///
/// Consumes [`analyze_ddg_proof_unlocks`] so only loops whose EVERY output is
/// certified by an alias-free acyclic DDG rank, grounded `DisjointWriteWitness`,
/// or `Tier3Hyperplane` (with zero uncertified DDG ranks, non-affine swizzles,
/// impure operations, or unsupported control ops anywhere in nested child
/// regions) vectorize, enforcing strict IEEE canonical-tree reduction ordering
/// and `@cryptosafe` float prohibitions.
pub fn plan_module_loop_vectorization(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
    target: SimdTargetSpec,
    elem: SimdElemKind,
    is_cryptosafe: bool,
) -> Result<LoopVecPlan, VecError> {
    let eff_crypto = is_cryptosafe || !module.cryptosafe_funcs.is_empty();
    if (eff_crypto || target.is_cryptosafe_target) && elem.is_float() {
        return Err(VecError::CryptosafeFloatForbidden { elem });
    }
    if elem == SimdElemKind::F64 && !target.supports_f64 {
        return Err(VecError::UnsupportedF64Target { isa: target.isa });
    }
    let vf = target.lanes_for(elem);
    if vf < 2 {
        return Err(VecError::ScalarTargetUnsupported { isa: target.isa });
    }
    validate_module(module)?;
    let ddg = analyze_ddg_proof_unlocks(module, cert)?;

    let mut non_affine_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine_nodes.insert(r.node);
        }
    }
    let vec_vals: FastHashSet<ValueId> = ddg.vectorizable_values.iter().copied().collect();
    let mut hyperplanes: FastHashMap<ValueId, HyperplaneWavefrontUnlock> = FastHashMap::default();
    hyperplanes.reserve(ddg.hyperplane_unlocks.len());
    for &hp in &ddg.hyperplane_unlocks {
        hyperplanes.insert(hp.target_value, hp);
    }
    let mut ddg_ranked_vals: FastHashSet<ValueId> = FastHashSet::default();
    ddg_ranked_vals.reserve(module.ddg_ranks.len());
    for r in &module.ddg_ranks {
        ddg_ranked_vals.insert(r.value);
    }
    let tables = LoopScanTables {
        non_affine_nodes,
        vec_vals,
        hyperplanes,
        ddg_ranked_vals,
    };
    let summaries = compute_region_summaries(module, &tables);

    let cfg = LoopVecCfg {
        vf,
        elem,
        tail_mode: target.preferred_tail_mode(),
    };
    let (vectorized_loops, rejected_loops) =
        walk_module_theta_loops(module, &tables, &summaries, cfg);
    let plan_digest = compute_loop_plan_digest(
        target,
        elem,
        eff_crypto,
        &ddg.report_digest,
        &vectorized_loops,
        &rejected_loops,
    );
    Ok(LoopVecPlan {
        target,
        elem,
        is_cryptosafe: eff_crypto,
        ddg_report_digest: ddg.report_digest,
        vectorized_loops,
        rejected_loops,
        non_affine_swizzle_guards: ddg.non_affine_swizzle_guards,
        plan_digest,
    })
}

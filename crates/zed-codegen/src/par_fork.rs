//! Native Cranelift JIT and standalone AOT ELF lowering for [`NodeKind::ParFork`]
//! and [`NodeKind::DagSchedule`], bridged directly to `R7-00`
//! [`crate::strategy::spec_policy`] (`R7-02b/par-fork-plan`,
//! `design/05-05 §3.4–§3.5`).

#![forbid(unsafe_code)]

mod admit;
mod dag;
mod dag_inline;
mod inline;
mod lower;

use cranelift_codegen::ir::types;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_hash::FastHashMap;
use zed_zir::{
    ForkMode, IdSpan, JoinMode, NodeId, NodeKind, ParForkPlan, RegionId, ValueId, ZirModule,
    ZirType, collect_branch_outer_captures,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, make_sig};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::strategy::ParLowering;
use crate::strategy::spec_policy::{
    SpeculativeRejectReason, SpeculativeSelectCandidate, evaluate_speculative_select,
};
use crate::strategy::target_profile;
use crate::strategy::targets::{TargetKind, TargetProfile};

pub use admit::count_admitted_par_forks;

/// Target-checked speculative-select lowering verdict bridged from `R7-00`
/// [`evaluate_speculative_select`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParForkTargetDecision {
    /// `true` when codegen MUST downgrade `SpeculativeSelect` to sequential condition-then-arm.
    pub downgrade_to_sequential: bool,
    /// Rejection reason reported by `R7-00` `spec_policy`, if downgraded.
    pub reject_reason: Option<SpeculativeRejectReason>,
}

/// Invokes `f` on every `DagSchedule` chunk result whose static type is untyped,
/// an atom, or a union containing an atom (so `proof_taint` propagates boxing to
/// downstream chunk params even when a consumer carries a narrower scalar hint).
pub(crate) fn for_each_tainted_dag_result(
    module: &ZirModule,
    chunks: IdSpan,
    mut f: impl FnMut(ValueId),
) {
    for &ch in module.dag_schedule_chunks(chunks).unwrap_or(&[]) {
        if let Some(reg) = module.regions.get(ch) {
            for &rvid in &reg.results {
                let tainted = match module.edge_fact(rvid).map(|ef| &ef.ty) {
                    None | Some(ZirType::Unknown | ZirType::Atom(_)) => true,
                    Some(ZirType::Union(arms)) => {
                        let mut stack: Vec<&ZirType> = arms.iter().collect();
                        let mut has_taint = false;
                        while let Some(t) = stack.pop() {
                            match t {
                                ZirType::Unknown | ZirType::Atom(_) => {
                                    has_taint = true;
                                    break;
                                }
                                ZirType::Union(nested) => stack.extend(nested.iter()),
                                _ => {}
                            }
                        }
                        has_taint
                    }
                    _ => false,
                };
                if tainted {
                    f(rvid);
                }
            }
        }
    }
}

/// Validates a `ParFork` (`JoinMode::SpeculativeSelect`) plan against `R7-00`
/// [`evaluate_speculative_select`] for `profile`.
#[must_use]
pub fn validate_speculative_select_for_target(
    profile: &TargetProfile,
    plan: &ParForkPlan,
    spec_arm_mask: u32,
    arm_count: usize,
    no_speculate: bool,
) -> ParForkTargetDecision {
    let cond_est_us = plan.branch_quanta.first().map_or(0, |q| q.work_ub_us);
    let arm_est_us = plan
        .branch_quanta
        .iter()
        .skip(1)
        .enumerate()
        .filter(|&(i, _)| i < 32 && (spec_arm_mask & (1u32 << i)) != 0)
        .map(|(_, q)| q.work_ub_us)
        .max()
        .unwrap_or(0);
    let cand = SpeculativeSelectCandidate {
        is_cryptosafe_or_secret: plan.cryptosafe,
        has_external_side_effect: false,
        guard_independent_trap_free: true,
        disabled_by_flag: no_speculate || spec_arm_mask == 0,
        cond_est_us,
        arm_est_us,
        arm_count: u8::try_from(arm_count).unwrap_or(u8::MAX),
        mem_headroom_pct_needed: plan.spec_mem_headroom_pct,
    };
    match evaluate_speculative_select(profile, cand) {
        Ok(()) => ParForkTargetDecision {
            downgrade_to_sequential: false,
            reject_reason: None,
        },
        Err(reason) => ParForkTargetDecision {
            downgrade_to_sequential: true,
            reject_reason: Some(reason),
        },
    }
}

/// Audits every `NodeKind::ParFork` (`JoinMode::SpeculativeSelect`) node in
/// `module` against `R7-00` `target_profile(target)` + `evaluate_speculative_select`.
#[must_use]
pub fn validate_module_par_fork_policy(
    module: &ZirModule,
    target: TargetKind,
    no_speculate: bool,
) -> Vec<(NodeId, ParForkTargetDecision)> {
    let profile = target_profile(target);
    let mut plan_by_node: FastHashMap<NodeId, &ParForkPlan> = FastHashMap::default();
    for plan in &module.par_fork_plans {
        plan_by_node.insert(plan.node, plan);
    }
    let mut out = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::ParFork {
            join_mode: JoinMode::SpeculativeSelect,
            spec_arm_mask,
            branches,
            ..
        } = node.kind
            && let Some(&plan) = plan_by_node.get(&nid)
        {
            let arm_count = module
                .par_fork_branches(branches)
                .map_or(0, |b| b.len().saturating_sub(1));
            let dec = validate_speculative_select_for_target(
                &profile,
                plan,
                spec_arm_mask,
                arm_count,
                no_speculate,
            );
            out.push((nid, dec));
        }
    }
    out
}

#[derive(Clone, Debug)]
pub(crate) struct ParForkLaneMeta {
    pub(crate) branch: RegionId,
    pub(crate) clif_id: ClifFuncId,
    pub(crate) outer_bindings: Vec<(usize, ValueId)>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParForkMeta {
    pub(crate) node: NodeId,
    pub(crate) lanes: Vec<ParForkLaneMeta>,
    pub(crate) env_values: Vec<ValueId>,
    pub(crate) fwd_len: usize,
    pub(crate) headroom_pct: u8,
}

#[derive(Clone, Debug)]
pub(crate) struct DagChunkThunkMeta {
    pub(crate) region: RegionId,
    pub(crate) clif_id: ClifFuncId,
    pub(crate) outer_bindings: Vec<(usize, ValueId)>,
}

#[derive(Clone, Debug)]
pub(crate) struct DagScheduleMeta {
    pub(crate) node: NodeId,
    pub(crate) chunks: Vec<DagChunkThunkMeta>,
    pub(crate) env_values: Vec<ValueId>,
}

/// Module-wide declared `ParFork` and `DagSchedule` thunk tables.
#[derive(Default)]
pub(crate) struct ParForkLowerState {
    pub(crate) forks: Vec<ParForkMeta>,
    pub(crate) fork_by_node: FastHashMap<NodeId, usize>,
    pub(crate) dags: Vec<DagScheduleMeta>,
    pub(crate) dag_by_node: FastHashMap<NodeId, usize>,
}

/// Declares local Cranelift thunks for every [`NodeKind::ParFork`] and
/// [`NodeKind::DagSchedule`] in `zir` that `policy` admits onto the parallel
/// scheduler; every other fork lowers inline with zero thunks or runtime calls.
pub(crate) fn declare_par_fork_thunks<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
    policy: ParLowering,
) -> Result<ParForkLowerState, CodegenError> {
    let fork_sig = make_sig(
        clif,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );
    let chunk_sig = make_sig(
        clif,
        &[types::I64, types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );
    let mut plans: FastHashMap<NodeId, &ParForkPlan> = FastHashMap::default();
    for p in &zir.par_fork_plans {
        plans.insert(p.node, p);
    }

    let mut state = ParForkLowerState::default();
    for (nid, node) in zir.nodes.iter_enumerated() {
        if !admit::admit_par_node(zir, nid, node.kind, policy, &plans) {
            continue;
        }
        declare_one_par_node(
            zir,
            clif,
            nid,
            node.kind,
            (&fork_sig, &chunk_sig),
            &plans,
            &mut state,
        )?;
    }
    Ok(state)
}

fn declare_one_par_node<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
    nid: NodeId,
    kind: NodeKind,
    (fork_sig, chunk_sig): (
        &cranelift_codegen::ir::Signature,
        &cranelift_codegen::ir::Signature,
    ),
    plans: &FastHashMap<NodeId, &ParForkPlan>,
    state: &mut ParForkLowerState,
) -> Result<(), CodegenError> {
    match kind {
        NodeKind::ParFork {
            fork_mode: mode @ (ForkMode::Always | ForkMode::Guarded),
            branches,
            ..
        } => {
            let all_ins = zir.node_inputs(nid).unwrap_or(&[]);
            let fwd_ins = if matches!(mode, ForkMode::Guarded) {
                all_ins.get(1..).unwrap_or(&[])
            } else {
                all_ins
            };
            let br_ids = zir.par_fork_branches(branches).unwrap_or(&[]);
            let (env_values, lanes) =
                declare_fork_lanes(zir, clif, nid, fwd_ins, br_ids, fork_sig)?;
            let idx = state.forks.len();
            state.fork_by_node.insert(nid, idx);
            state.forks.push(ParForkMeta {
                node: nid,
                lanes,
                env_values,
                fwd_len: fwd_ins.len(),
                headroom_pct: plans.get(&nid).map_or(25, |p| p.spec_mem_headroom_pct),
            });
        }
        NodeKind::DagSchedule {
            fork_mode: mode @ (ForkMode::Always | ForkMode::Guarded),
            chunks,
            ..
        } => {
            let all_ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outer_ins = if matches!(mode, ForkMode::Guarded) {
                all_ins.get(1..).unwrap_or(&[])
            } else {
                all_ins
            };
            let ch_ids = zir.dag_schedule_chunks(chunks).unwrap_or(&[]);
            let (env_values, chunk_metas) =
                declare_dag_chunks(zir, clif, nid, outer_ins, ch_ids, chunk_sig)?;
            let idx = state.dags.len();
            state.dag_by_node.insert(nid, idx);
            state.dags.push(DagScheduleMeta {
                node: nid,
                chunks: chunk_metas,
                env_values,
            });
        }
        _ => {}
    }
    Ok(())
}

fn declare_fork_lanes<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
    nid: NodeId,
    fwd_ins: &[ValueId],
    br_ids: &[RegionId],
    sig: &cranelift_codegen::ir::Signature,
) -> Result<(Vec<ValueId>, Vec<ParForkLaneMeta>), CodegenError> {
    let mut env_values: Vec<ValueId> = fwd_ins.to_vec();
    let mut slot_of: FastHashMap<ValueId, usize> = FastHashMap::default();
    for (idx, &vid) in env_values.iter().enumerate() {
        slot_of.entry(vid).or_insert(idx);
    }
    let mut lanes = Vec::with_capacity(br_ids.len());
    for (lane_idx, &br_rid) in br_ids.iter().enumerate() {
        let outer = collect_branch_outer_captures(zir, br_rid);
        let mut outer_bindings = Vec::with_capacity(outer.len());
        for vid in outer {
            let slot = *slot_of.entry(vid).or_insert_with(|| {
                let next = env_values.len();
                env_values.push(vid);
                next
            });
            outer_bindings.push((slot, vid));
        }
        let name = format!("zed_par_fork_{}_{}", nid.0, lane_idx);
        let clif_id = clif.declare_function(&name, Linkage::Local, sig)?;
        lanes.push(ParForkLaneMeta {
            branch: br_rid,
            clif_id,
            outer_bindings,
        });
    }
    Ok((env_values, lanes))
}

fn declare_dag_chunks<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
    nid: NodeId,
    outer_ins: &[ValueId],
    ch_ids: &[RegionId],
    sig: &cranelift_codegen::ir::Signature,
) -> Result<(Vec<ValueId>, Vec<DagChunkThunkMeta>), CodegenError> {
    let mut env_values: Vec<ValueId> = outer_ins.to_vec();
    let mut slot_of: FastHashMap<ValueId, usize> = FastHashMap::default();
    for (idx, &vid) in env_values.iter().enumerate() {
        slot_of.entry(vid).or_insert(idx);
    }
    let mut chunks = Vec::with_capacity(ch_ids.len());
    for (ci, &ch_rid) in ch_ids.iter().enumerate() {
        let outer = collect_branch_outer_captures(zir, ch_rid);
        let mut outer_bindings = Vec::with_capacity(outer.len());
        for vid in outer {
            let slot = *slot_of.entry(vid).or_insert_with(|| {
                let next = env_values.len();
                env_values.push(vid);
                next
            });
            outer_bindings.push((slot, vid));
        }
        let name = format!("zed_dag_chunk_{}_{}", nid.0, ci);
        let clif_id = clif.declare_function(&name, Linkage::Local, sig)?;
        chunks.push(DagChunkThunkMeta {
            region: ch_rid,
            clif_id,
            outer_bindings,
        });
    }
    Ok((env_values, chunks))
}

/// Defines every declared `ParFork` and `DagSchedule` thunk in `mctx`.
pub(crate) fn define_par_fork_thunks<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let forks = mctx.par_bool.par_fork.forks.clone();
    for meta in &forks {
        for (lane_idx, lane) in meta.lanes.iter().enumerate() {
            mctx.ext.clear_func();
            lower::define_one_par_fork_thunk(mctx, meta, lane_idx, lane, fb_ctx)?;
        }
    }
    let dags = mctx.par_bool.par_fork.dags.clone();
    for meta in &dags {
        for (ci, ch) in meta.chunks.iter().enumerate() {
            mctx.ext.clear_func();
            dag::define_one_dag_chunk_thunk(mctx, meta.node, ci, ch, fb_ctx)?;
        }
    }
    Ok(())
}

/// Lowers [`NodeKind::ParFork`] and [`NodeKind::DagSchedule`] (`Inline`,
/// `Always`, or `Guarded`) inside an active Cranelift function builder.
pub(crate) fn emit_par_fork_or_dag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => lower::emit_par_fork(
            fl,
            nid,
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
            inputs,
            outputs,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => dag::emit_dag_schedule(fl, nid, fork_mode, chunks, schedule_idx, inputs, outputs),
        _ => Err(CodegenError::Backend("unexpected non-fork node".to_owned())),
    }
}

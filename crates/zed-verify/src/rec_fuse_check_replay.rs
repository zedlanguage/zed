//! Independent incremental `O(|patch| + log F)` TCB structural replay driver
//! for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{FuncId, NodeId, ParamSpec, PrimOp, RegionId, ZirModule};

use super::emit::{
    VerifyCloneScratch, VerifyEmitter, check_single_func_signature, clone_node_iterative,
    finalize_func_patch, topo_nodes,
};
use super::emit_deforest::emit_deforested_theta;
use super::emit_rec::emit_fused_trmc_stage;
use super::emit_stream::emit_fused_stream_theta;
use super::hash::RecFuseModuleHasher;
use super::precond::{
    DeforestPlan, PrecondCtx, TrmcStagePlan, compute_func_impure_mask, compute_metadata_indices,
    compute_value_use_counts,
};
use super::precond_rec::verify_deforest_precond;
use super::precond_reindex::{ReindexMapPlan, verify_reindex_map_precond};
use super::precond_stream::{ThetaStreamPlan, verify_theta_stream_precond};
use super::precond_trmc::verify_trmc_stage_precond;
use super::splice::{
    FuncNodeFenwick, SpliceIndexState, compute_func_node_counts, compute_module_region_orders,
    splice_func_patch,
};
use super::{ContainerFuseSubKind, RecFuseCheckError, RecFuseStep, RecFuseWitness};

/// Persistent incremental replay state executing `k` steps in `O((V + E) log F)` total time.
pub(crate) struct VerifyReplayState {
    current: ZirModule,
    region_orders: Vec<Vec<NodeId>>,
    use_counts: Vec<u32>,
    remap_index: Vec<Option<usize>>,
    keypath_index: Vec<Option<usize>>,
    keypath_regions: Vec<bool>,
    func_impure: Vec<bool>,
    fenwick: FuncNodeFenwick,
    hasher: RecFuseModuleHasher,
    scratch: VerifyCloneScratch,
}

impl VerifyReplayState {
    /// Initializes replay indices, Fenwick tree, and incremental α-hasher in `O(V + E)` once.
    pub(crate) fn new(
        before: &ZirModule,
        before_digest: Digest,
        interner: &Interner,
    ) -> Result<Self, RecFuseCheckError> {
        let region_orders = compute_module_region_orders(before)?;
        let use_counts = compute_value_use_counts(before);
        let (remap_index, keypath_index, keypath_regions) = compute_metadata_indices(before);
        let func_impure = compute_func_impure_mask(before);
        let fenwick = FuncNodeFenwick::new(compute_func_node_counts(before));
        let hasher = RecFuseModuleHasher::new(
            before,
            &region_orders,
            &remap_index,
            &keypath_index,
            before_digest,
            interner,
        )?;
        Ok(Self {
            current: before.clone(),
            region_orders,
            use_counts,
            remap_index,
            keypath_index,
            keypath_regions,
            func_impure,
            fenwick,
            hasher,
            scratch: VerifyCloneScratch::new(),
        })
    }

    /// Independently verifies preconditions, replays `step` on the single affected
    /// function in `O(|patch|)`, splices into `self.current`, and returns the updated
    /// α-invariant module digest in `O(|patch| + log F)`.
    pub(crate) fn replay_step(
        &mut self,
        step: &RecFuseStep,
        step_index: usize,
        interner: &Interner,
    ) -> Result<Digest, RecFuseCheckError> {
        if step.kind != step.witness.kind() {
            return Err(RecFuseCheckError::InvalidStepWitness {
                step_index,
                reason: "RecFuseStep.kind disagrees with RecFuseWitness variant",
            });
        }
        let BuiltStepPatch {
            caller_func,
            old_body,
            patch,
            emitted_local,
            expected_handle,
            mismatch_reason,
        } = self.build_step_patch(step.witness, step_index, interner)?;
        let canonical_handle = NodeId(
            (self.fenwick.prefix_sum(caller_func.index()) as u32).wrapping_add(emitted_local.0),
        );
        if canonical_handle != expected_handle {
            return Err(RecFuseCheckError::InvalidStepWitness {
                step_index,
                reason: mismatch_reason,
            });
        }
        check_single_func_signature(&self.current, old_body, &patch, caller_func, step_index)?;
        let mut sidx = SpliceIndexState {
            region_orders: &mut self.region_orders,
            use_counts: &mut self.use_counts,
            remap_index: &mut self.remap_index,
            keypath_index: &mut self.keypath_index,
            keypath_regions: &mut self.keypath_regions,
        };
        let new_nodes =
            splice_func_patch(&mut self.current, caller_func, old_body, patch, &mut sidx)?;
        self.fenwick.set(caller_func.index(), new_nodes);
        Ok(self.hasher.update_func(
            &self.current,
            &self.region_orders,
            &self.remap_index,
            &self.keypath_index,
            caller_func,
            interner,
        )?)
    }

    fn build_step_patch(
        &mut self,
        witness: RecFuseWitness,
        step_index: usize,
        interner: &Interner,
    ) -> Result<BuiltStepPatch, RecFuseCheckError> {
        let ctx = PrecondCtx {
            module: &self.current,
            region_orders: &self.region_orders,
            use_counts: &self.use_counts,
            remap_index: &self.remap_index,
            keypath_regions: &self.keypath_regions,
            func_impure: &self.func_impure,
            interner,
        };
        match witness {
            RecFuseWitness::RecDeforest { fused_theta, .. } => {
                let plan = verify_deforest_precond(ctx, witness, step_index)?;
                let (patch, emitted_local) = build_deforest_patch(
                    &self.current,
                    &self.region_orders,
                    &self.remap_index,
                    &self.keypath_index,
                    plan,
                    &mut self.scratch,
                )?;
                Ok(BuiltStepPatch {
                    caller_func: plan.caller_func,
                    old_body: plan.caller_region,
                    patch,
                    emitted_local,
                    expected_handle: fused_theta,
                    mismatch_reason: "witness fused_theta does not match replayed Theta handle",
                })
            }
            RecFuseWitness::TrmcStageFuse { fused_theta, .. } => {
                let plan = verify_trmc_stage_precond(ctx, witness, step_index)?;
                let (patch, emitted_local) = build_trmc_patch(
                    &self.current,
                    &self.region_orders,
                    &self.remap_index,
                    &self.keypath_index,
                    &plan,
                    &mut self.scratch,
                )?;
                Ok(BuiltStepPatch {
                    caller_func: plan.caller_func,
                    old_body: plan.caller_region,
                    patch,
                    emitted_local,
                    expected_handle: fused_theta,
                    mismatch_reason: "witness fused_theta does not match replayed TRMC Theta handle",
                })
            }
            RecFuseWitness::RecContainerFuse {
                sub_kind,
                fused_node,
                ..
            } => {
                let (caller_func, old_body, patch, emitted_local) = build_container_patch(
                    ctx,
                    witness,
                    sub_kind,
                    step_index,
                    &self.keypath_index,
                    &mut self.scratch,
                )?;
                Ok(BuiltStepPatch {
                    caller_func,
                    old_body,
                    patch,
                    emitted_local,
                    expected_handle: fused_node,
                    mismatch_reason: "witness fused_node does not match replayed node handle",
                })
            }
        }
    }
}

struct BuiltStepPatch {
    caller_func: FuncId,
    old_body: RegionId,
    patch: ZirModule,
    emitted_local: NodeId,
    expected_handle: NodeId,
    mismatch_reason: &'static str,
}

fn build_container_patch(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    sub_kind: ContainerFuseSubKind,
    step_index: usize,
    keypath_index: &[Option<usize>],
    scratch: &mut VerifyCloneScratch,
) -> Result<(FuncId, RegionId, ZirModule, NodeId), RecFuseCheckError> {
    match sub_kind {
        ContainerFuseSubKind::ThetaStreamToFold => {
            let plan = verify_theta_stream_precond(ctx, witness, step_index)?;
            let (patch, local) = build_stream_patch(
                ctx.module,
                ctx.region_orders,
                ctx.remap_index,
                keypath_index,
                plan,
                scratch,
            )?;
            Ok((plan.caller_func, plan.caller_region, patch, local))
        }
        ContainerFuseSubKind::ReindexMapFold => {
            let plan = verify_reindex_map_precond(ctx, witness, step_index)?;
            let (patch, local) = build_reindex_patch(
                ctx.module,
                ctx.region_orders,
                ctx.remap_index,
                keypath_index,
                plan,
                scratch,
            )?;
            Ok((plan.caller_func, plan.caller_region, patch, local))
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rebuilds single caller function into isolated O(|func|) patch"
)]
fn rewrite_single_func_patch<F>(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    caller_func: FuncId,
    caller_region: RegionId,
    dropped_remap: Option<NodeId>,
    scratch: &mut VerifyCloneScratch,
    mut rewrite_region: F,
) -> Result<(ZirModule, NodeId), RecFuseCheckError>
where
    F: FnMut(
        &ZirModule,
        &[Vec<NodeId>],
        &mut VerifyEmitter,
        RegionId,
        RegionId,
        &mut VerifyCloneScratch,
    ) -> NodeId,
{
    scratch.clear();
    let mut e = VerifyEmitter::new();
    let func = &module.funcs.as_slice()[caller_func.index()];
    let orig_reg = &module.regions.as_slice()[caller_region.index()];
    let specs: Vec<ParamSpec> = orig_reg
        .params
        .iter()
        .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (_, new_body, new_params) = e.begin_function(func.name, &specs, func.exported, func.span);
    scratch.rmap.insert(caller_region, new_body);
    for (&op, &np) in orig_reg.params.iter().zip(new_params.iter()) {
        scratch.vmap.insert(op, np);
    }
    let emitted = rewrite_region(
        module,
        region_orders,
        &mut e,
        caller_region,
        new_body,
        scratch,
    );
    let res: Vec<_> = orig_reg
        .results
        .iter()
        .map(|&rv| e.map_val(&scratch.vmap, rv))
        .collect();
    e.set_region_results(new_body, &res);
    let patch = finalize_func_patch(
        module,
        caller_region,
        e,
        scratch,
        remap_index,
        keypath_index,
        dropped_remap,
    )?;
    Ok((patch, emitted))
}

fn build_deforest_patch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    plan: DeforestPlan,
    scratch: &mut VerifyCloneScratch,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    rewrite_single_func_patch(
        module,
        region_orders,
        remap_index,
        keypath_index,
        plan.caller_func,
        plan.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut fused = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == plan.prod_call {
                    continue;
                }
                if nid == plan.cons_call {
                    fused = emit_deforested_theta(m, orders, e, dst_r, plan, sc);
                } else {
                    clone_node_iterative(m, orders, e, dst_r, nid, sc);
                }
            }
            fused
        },
    )
}

fn build_trmc_patch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    plan: &TrmcStagePlan,
    scratch: &mut VerifyCloneScratch,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    rewrite_single_func_patch(
        module,
        region_orders,
        remap_index,
        keypath_index,
        plan.caller_func,
        plan.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut fused = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == plan.stage1_call {
                    continue;
                }
                if nid == plan.stage2_call {
                    fused = emit_fused_trmc_stage(m, orders, e, dst_r, plan, sc);
                } else {
                    clone_node_iterative(m, orders, e, dst_r, nid, sc);
                }
            }
            fused
        },
    )
}

fn build_stream_patch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    plan: ThetaStreamPlan,
    scratch: &mut VerifyCloneScratch,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    rewrite_single_func_patch(
        module,
        region_orders,
        remap_index,
        keypath_index,
        plan.caller_func,
        plan.caller_region,
        None,
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut fused = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == plan.arr_init_node
                    || nid == plan.prod_theta
                    || nid == plan.len_node
                    || nid == plan.guard_cmp_node
                {
                    continue;
                }
                if nid == plan.cons_gamma {
                    fused = emit_fused_stream_theta(m, orders, e, dst_r, plan, sc);
                } else {
                    clone_node_iterative(m, orders, e, dst_r, nid, sc);
                }
            }
            fused
        },
    )
}

fn build_reindex_patch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    plan: ReindexMapPlan,
    scratch: &mut VerifyCloneScratch,
) -> Result<(ZirModule, NodeId), RecFuseCheckError> {
    rewrite_single_func_patch(
        module,
        region_orders,
        remap_index,
        keypath_index,
        plan.caller_func,
        plan.caller_region,
        Some(plan.reindex_node),
        scratch,
        |m, orders, e, src_r, dst_r, sc| {
            let mut fused = NodeId(0);
            for &nid in topo_nodes(orders, src_r) {
                if nid == plan.reindex_node || plan.drop_key_fn_node == Some(nid) {
                    continue;
                }
                if nid == plan.map_vals_node {
                    let src_mapped = e.map_val(&sc.vmap, plan.src_map_val);
                    let orig_out = m.node_outputs(nid).and_then(|o| o.first()).copied();
                    let out_fact = orig_out
                        .and_then(|v| m.edge_fact(v))
                        .cloned()
                        .unwrap_or_default();
                    let sp = m
                        .node_spans
                        .get(nid.index())
                        .copied()
                        .unwrap_or_else(Span::synthetic);
                    let (nn, nv) =
                        e.emit_prim(dst_r, PrimOp::MapValues, &[src_mapped], out_fact, sp);
                    sc.nmap.insert(nid, nn);
                    if let Some(ov) = orig_out {
                        sc.vmap.insert(ov, nv);
                    }
                    fused = nn;
                } else {
                    clone_node_iterative(m, orders, e, dst_r, nid, sc);
                }
            }
            fused
        },
    )
}

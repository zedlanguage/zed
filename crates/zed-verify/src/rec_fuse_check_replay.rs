//! Independent incremental `O(|patch| + log F)` TCB structural replay driver
//! (with single-pass `O(|caller| + log F)` same-caller batching) for
//! `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_hash::{Digest, FastHashSet, FxHashMap};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{FuncId, NodeId, ParamSpec, PrimOp, RegionId, ZirModule, ZirType};

use super::emit::{
    VerifyCloneScratch, VerifyEmitter, check_single_func_signature, clone_node_iterative,
    finalize_func_patch, topo_nodes,
};
use super::emit_deforest::emit_deforested_theta;
use super::emit_rec::emit_fused_trmc_stage;
use super::emit_stream::emit_fused_stream_theta;
use super::hash::RecFuseModuleHasher;
use super::precond::{
    CallerOrder, DeforestPlan, EffectKind, PrecondCtx, TrmcStagePlan, classify_node_subtree_effect,
    compute_func_impure_mask, compute_metadata_indices, compute_value_use_counts,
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

enum SiteKind {
    Deforest(DeforestPlan),
    TrmcStage(Box<TrmcStagePlan>),
    ThetaStream(ThetaStreamPlan),
    ReindexMap(ReindexMapPlan),
}

struct SiteEntry {
    caller_func: FuncId,
    caller_region: RegionId,
    kind: SiteKind,
    replace_node: NodeId,
    expected_handle: NodeId,
    mismatch_reason: &'static str,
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

    /// Independently verifies preconditions and replays a non-empty same-caller
    /// `batch` in ONE `O(|caller|)` rewrite/splice and ONE `O(|caller| + log F)`
    /// incremental α-hash update.
    pub(crate) fn replay_batch(
        &mut self,
        batch: &[RecFuseStep],
        start_idx: usize,
        interner: &Interner,
    ) -> Result<Digest, RecFuseCheckError> {
        let (_, batch_region) = batch[0].witness.caller();
        let batch_order = (batch.len() > 1 && batch_region.index() < self.region_orders.len())
            .then(|| {
                build_caller_order(
                    &self.current,
                    &self.region_orders,
                    &self.func_impure,
                    batch_region,
                )
            });
        let caller_order = batch_order.as_ref().map(|(pos, pref)| CallerOrder {
            pos,
            non_total_prefix: pref,
        });
        let ctx = PrecondCtx {
            module: &self.current,
            region_orders: &self.region_orders,
            use_counts: &self.use_counts,
            remap_index: &self.remap_index,
            keypath_regions: &self.keypath_regions,
            func_impure: &self.func_impure,
            interner,
            caller_order,
        };
        let (sites, skip_nodes, replace_map, dropped_remaps) =
            verify_batch_plans(ctx, batch, start_idx)?;
        let (caller_func, caller_region) = (sites[0].caller_func, sites[0].caller_region);
        let (patch, emitted_locals) = rewrite_caller_batch_patch(
            &self.current,
            &self.region_orders,
            &self.remap_index,
            &self.keypath_index,
            caller_func,
            caller_region,
            &sites,
            &skip_nodes,
            &replace_map,
            &dropped_remaps,
            &mut self.scratch,
        )?;
        let base = self.fenwick.prefix_sum(caller_func.index()) as u32;
        for (j, site) in sites.iter().enumerate() {
            if NodeId(base.wrapping_add(emitted_locals[j].0)) != site.expected_handle {
                return Err(RecFuseCheckError::InvalidStepWitness {
                    step_index: start_idx + j,
                    reason: site.mismatch_reason,
                });
            }
        }
        check_single_func_signature(&self.current, caller_region, &patch, caller_func, start_idx)?;
        let mut sidx = SpliceIndexState {
            region_orders: &mut self.region_orders,
            use_counts: &mut self.use_counts,
            remap_index: &mut self.remap_index,
            keypath_index: &mut self.keypath_index,
            keypath_regions: &mut self.keypath_regions,
        };
        let new_nodes = splice_func_patch(
            &mut self.current,
            caller_func,
            caller_region,
            patch,
            &mut sidx,
        )?;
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
}

fn build_caller_order(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    func_impure: &[bool],
    caller_region: RegionId,
) -> (FxHashMap<NodeId, usize>, Vec<u32>) {
    let order = topo_nodes(region_orders, caller_region);
    let mut pos = FxHashMap::default();
    pos.reserve(order.len());
    let mut prefix = Vec::with_capacity(order.len() + 1);
    prefix.push(0u32);
    let mut non_total = 0u32;
    for (i, &nid) in order.iter().enumerate() {
        pos.insert(nid, i);
        if classify_node_subtree_effect(module, func_impure, nid, None, &[])
            != Ok(EffectKind::TotalPure)
        {
            non_total = non_total.saturating_add(1);
        }
        prefix.push(non_total);
    }
    (pos, prefix)
}

#[expect(
    clippy::type_complexity,
    reason = "returns verified batch site plans, skip set, replace map, and dropped remaps"
)]
fn verify_batch_plans(
    ctx: PrecondCtx<'_>,
    batch: &[RecFuseStep],
    start_idx: usize,
) -> Result<
    (
        Vec<SiteEntry>,
        FastHashSet<NodeId>,
        FxHashMap<NodeId, usize>,
        Vec<NodeId>,
    ),
    RecFuseCheckError,
> {
    let mut sites = Vec::with_capacity(batch.len());
    let mut skip_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut replace_map: FxHashMap<NodeId, usize> = FxHashMap::default();
    let mut dropped_remaps: Vec<NodeId> = Vec::new();
    let mut skip_buf: Vec<NodeId> = Vec::with_capacity(4);
    for (j, step) in batch.iter().enumerate() {
        let step_index = start_idx + j;
        if step.kind != step.witness.kind() {
            return Err(RecFuseCheckError::InvalidStepWitness {
                step_index,
                reason: "RecFuseStep.kind disagrees with RecFuseWitness variant",
            });
        }
        skip_buf.clear();
        let (entry, drop_remap) = verify_one_site(ctx, step.witness, step_index, &mut skip_buf)?;
        for &sn in &skip_buf {
            if !skip_nodes.insert(sn) || replace_map.contains_key(&sn) {
                return Err(RecFuseCheckError::InvalidStepWitness {
                    step_index,
                    reason: "overlapping rewrite nodes within same-caller batch",
                });
            }
        }
        if skip_nodes.contains(&entry.replace_node)
            || replace_map.insert(entry.replace_node, j).is_some()
        {
            return Err(RecFuseCheckError::InvalidStepWitness {
                step_index,
                reason: "overlapping rewrite nodes within same-caller batch",
            });
        }
        if let Some(dr) = drop_remap {
            dropped_remaps.push(dr);
        }
        sites.push(entry);
    }
    Ok((sites, skip_nodes, replace_map, dropped_remaps))
}

fn verify_one_site(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    step_index: usize,
    skip_buf: &mut Vec<NodeId>,
) -> Result<(SiteEntry, Option<NodeId>), RecFuseCheckError> {
    match witness {
        RecFuseWitness::RecDeforest { fused_theta, .. } => {
            let plan = verify_deforest_precond(ctx, witness, step_index)?;
            skip_buf.push(plan.prod_call);
            Ok((
                SiteEntry {
                    caller_func: plan.caller_func,
                    caller_region: plan.caller_region,
                    replace_node: plan.cons_call,
                    kind: SiteKind::Deforest(plan),
                    expected_handle: fused_theta,
                    mismatch_reason: "witness fused_theta does not match replayed Theta handle",
                },
                None,
            ))
        }
        RecFuseWitness::TrmcStageFuse { fused_theta, .. } => {
            let plan = verify_trmc_stage_precond(ctx, witness, step_index)?;
            skip_buf.push(plan.stage1_call);
            Ok((
                SiteEntry {
                    caller_func: plan.caller_func,
                    caller_region: plan.caller_region,
                    replace_node: plan.stage2_call,
                    kind: SiteKind::TrmcStage(Box::new(plan)),
                    expected_handle: fused_theta,
                    mismatch_reason: "witness fused_theta does not match replayed TRMC Theta handle",
                },
                None,
            ))
        }
        RecFuseWitness::RecContainerFuse {
            sub_kind,
            fused_node,
            ..
        } => verify_container_site(ctx, witness, sub_kind, fused_node, step_index, skip_buf),
    }
}

fn verify_container_site(
    ctx: PrecondCtx<'_>,
    witness: RecFuseWitness,
    sub_kind: ContainerFuseSubKind,
    fused_node: NodeId,
    step_index: usize,
    skip_buf: &mut Vec<NodeId>,
) -> Result<(SiteEntry, Option<NodeId>), RecFuseCheckError> {
    match sub_kind {
        ContainerFuseSubKind::ThetaStreamToFold => {
            let plan = verify_theta_stream_precond(ctx, witness, step_index)?;
            skip_buf.extend_from_slice(&[
                plan.arr_init_node,
                plan.prod_theta,
                plan.len_node,
                plan.guard_cmp_node,
            ]);
            Ok((
                SiteEntry {
                    caller_func: plan.caller_func,
                    caller_region: plan.caller_region,
                    replace_node: plan.cons_gamma,
                    kind: SiteKind::ThetaStream(plan),
                    expected_handle: fused_node,
                    mismatch_reason: "witness fused_node does not match replayed node handle",
                },
                None,
            ))
        }
        ContainerFuseSubKind::ReindexMapFold => {
            let plan = verify_reindex_map_precond(ctx, witness, step_index)?;
            skip_buf.push(plan.reindex_node);
            if let Some(kf) = plan.drop_key_fn_node {
                skip_buf.push(kf);
            }
            Ok((
                SiteEntry {
                    caller_func: plan.caller_func,
                    caller_region: plan.caller_region,
                    replace_node: plan.map_vals_node,
                    kind: SiteKind::ReindexMap(plan),
                    expected_handle: fused_node,
                    mismatch_reason: "witness fused_node does not match replayed node handle",
                },
                Some(plan.reindex_node),
            ))
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rebuilds single caller function with all batched sites in one O(|caller|) pass"
)]
fn rewrite_caller_batch_patch(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    caller_func: FuncId,
    caller_region: RegionId,
    sites: &[SiteEntry],
    skip_nodes: &FastHashSet<NodeId>,
    replace_map: &FxHashMap<NodeId, usize>,
    dropped_remaps: &[NodeId],
    scratch: &mut VerifyCloneScratch,
) -> Result<(ZirModule, Vec<NodeId>), RecFuseCheckError> {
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
    let mut emitted = vec![NodeId(0); sites.len()];
    for &nid in topo_nodes(region_orders, caller_region) {
        if skip_nodes.contains(&nid) {
            continue;
        }
        if let Some(&j) = replace_map.get(&nid) {
            emitted[j] = emit_site(
                module,
                region_orders,
                &mut e,
                new_body,
                &sites[j].kind,
                scratch,
            );
        } else {
            clone_node_iterative(module, region_orders, &mut e, new_body, nid, scratch);
        }
    }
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
        dropped_remaps,
    )?;
    Ok((patch, emitted))
}

fn emit_site(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    kind: &SiteKind,
    sc: &mut VerifyCloneScratch,
) -> NodeId {
    match kind {
        SiteKind::Deforest(plan) => {
            emit_deforested_theta(module, region_orders, e, dst_r, *plan, sc)
        }
        SiteKind::TrmcStage(plan) => {
            emit_fused_trmc_stage(module, region_orders, e, dst_r, plan, sc)
        }
        SiteKind::ThetaStream(plan) => {
            emit_fused_stream_theta(module, region_orders, e, dst_r, *plan, sc)
        }
        SiteKind::ReindexMap(plan) => {
            let nid = plan.map_vals_node;
            let src_mapped = e.map_val(&sc.vmap, plan.src_map_val);
            let orig_out = module.node_outputs(nid).and_then(|o| o.first()).copied();
            let out_fact = orig_out
                .and_then(|v| module.edge_fact(v))
                .cloned()
                .unwrap_or_default();
            let sp = module
                .node_spans
                .get(nid.index())
                .copied()
                .unwrap_or_else(Span::synthetic);
            let (nn, nv) = e.emit_prim(dst_r, PrimOp::MapValues, &[src_mapped], out_fact, sp);
            sc.nmap.insert(nid, nn);
            if let Some(ov) = orig_out {
                sc.vmap.insert(ov, nv);
            }
            nn
        }
    }
}

/// Iteratively checks whether `root` contains any `ZirType::State(_)` at any depth.
pub(crate) fn type_contains_state(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::State(_) => return true,
            ZirType::Tuple(ts) | ZirType::Union(ts) => stack.extend(ts.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}

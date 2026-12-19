//! Strictly `O(|caller|)` same-caller multi-site candidate batch discovery and
//! `O(1)` caller-region order/effect indexing for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_hash::{FastHashSet, FxHashMap};
use zed_intern::Interner;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueOrigin, ZirModule};

use super::RecFuseConfig;
use super::analyze::{
    AnalyzeIdx, DeforestCand, FusionCandidate, OptEffect, TrmcStageCand,
    is_strictly_forced_in_region, node_subtree_effect, topo_nodes,
};
use super::analyze_reindex::match_reindex_map_at;
use super::analyze_stream::match_theta_stream_at;

/// Precomputed `O(1)` node-position and lazy non-`TotalPure` prefix-sum index for one caller region.
pub(crate) struct OptCallerOrder {
    pos: FxHashMap<NodeId, usize>,
    non_total_prefix: Option<Vec<u32>>,
}

impl OptCallerOrder {
    pub(crate) fn new(order: &[NodeId]) -> Self {
        let mut pos = FxHashMap::default();
        pos.reserve(order.len());
        for (i, &nid) in order.iter().enumerate() {
            pos.insert(nid, i);
        }
        Self {
            pos,
            non_total_prefix: None,
        }
    }

    pub(crate) fn intervening_order_ok(
        &mut self,
        module: &ZirModule,
        func_impure: &[bool],
        order: &[NodeId],
        first: NodeId,
        second: NodeId,
        first_eff: OptEffect,
    ) -> bool {
        let Some((a, b)) = self
            .pos
            .get(&first)
            .copied()
            .zip(self.pos.get(&second).copied())
            .filter(|&(a, b)| a < b)
        else {
            return false;
        };
        if first_eff == OptEffect::TotalPure || a + 1 == b {
            return true;
        }
        let pref = self.non_total_prefix.get_or_insert_with(|| {
            let mut p = Vec::with_capacity(order.len() + 1);
            p.push(0u32);
            let mut acc = 0u32;
            for &nid in order {
                if node_subtree_effect(module, func_impure, nid, None, &[]) != OptEffect::TotalPure
                {
                    acc = acc.saturating_add(1);
                }
                p.push(acc);
            }
            p
        });
        pref[b] == pref[a + 1]
    }
}

/// Collects up to `max_batch` pairwise-disjoint sound fusion candidates in `fid`
/// in strictly `O(|fid|)` time.
pub(crate) fn collect_caller_batch(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    interner: &Interner,
    config: &RecFuseConfig,
    fid: FuncId,
    max_batch: usize,
) -> Vec<FusionCandidate> {
    if module.is_cryptosafe_func(fid) {
        return Vec::new();
    }
    let rid = module.funcs.as_slice()[fid.index()].body;
    let order = topo_nodes(&idx.region_orders, rid);
    if max_batch == 0 || order.len() < 2 {
        return Vec::new();
    }
    let mut co = OptCallerOrder::new(order);
    let mut claimed: FastHashSet<NodeId> = FastHashSet::default();
    let mut out: Vec<FusionCandidate> = Vec::new();

    if config.enable_deforest {
        collect_deforests(
            module,
            idx,
            order,
            &mut co,
            fid,
            rid,
            max_batch,
            &mut claimed,
            &mut out,
        );
    }
    if config.enable_trmc_stage_fuse && out.len() < max_batch {
        collect_trmc_stages(
            module,
            idx,
            order,
            &mut co,
            fid,
            rid,
            max_batch,
            &mut claimed,
            &mut out,
        );
    }
    if config.enable_container_fuse && out.len() < max_batch {
        collect_containers(
            module,
            idx,
            interner,
            order,
            &mut co,
            fid,
            rid,
            max_batch,
            &mut claimed,
            &mut out,
        );
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects disjoint Deforest sites in one caller pass"
)]
fn collect_deforests(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    max_batch: usize,
    claimed: &mut FastHashSet<NodeId>,
    out: &mut Vec<FusionCandidate>,
) {
    for &cons_call in order {
        if out.len() >= max_batch || claimed.contains(&cons_call) {
            continue;
        }
        let Some(c) = match_deforest_at(
            module,
            idx,
            order,
            co,
            caller_func,
            caller_region,
            cons_call,
        ) else {
            continue;
        };
        if claimed.contains(&c.prod_call) {
            continue;
        }
        claimed.insert(c.prod_call);
        claimed.insert(c.cons_call);
        out.push(FusionCandidate::Deforest(c));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects disjoint TrmcStage sites in one caller pass"
)]
fn collect_trmc_stages(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    max_batch: usize,
    claimed: &mut FastHashSet<NodeId>,
    out: &mut Vec<FusionCandidate>,
) {
    for &s2_call in order {
        if out.len() >= max_batch || claimed.contains(&s2_call) {
            continue;
        }
        let Some(c) =
            match_trmc_stage_at(module, idx, order, co, caller_func, caller_region, s2_call)
        else {
            continue;
        };
        if claimed.contains(&c.stage1_call) {
            continue;
        }
        claimed.insert(c.stage1_call);
        claimed.insert(c.stage2_call);
        out.push(FusionCandidate::TrmcStage(c));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects disjoint container fusion sites in one caller pass"
)]
fn collect_containers(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    interner: &Interner,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    max_batch: usize,
    claimed: &mut FastHashSet<NodeId>,
    out: &mut Vec<FusionCandidate>,
) {
    for &nid in order {
        if out.len() >= max_batch || claimed.contains(&nid) {
            continue;
        }
        if let Some(c) =
            match_theta_stream_at(module, idx, order, co, caller_func, caller_region, nid)
        {
            let nodes = [
                c.arr_init_node,
                c.prod_theta,
                c.len_node,
                c.guard_cmp_node,
                c.cons_gamma,
            ];
            if nodes.iter().all(|n| !claimed.contains(n)) {
                claimed.extend(nodes);
                out.push(FusionCandidate::ThetaStream(c));
            }
        }
    }
    for &nid in order {
        if out.len() >= max_batch || claimed.contains(&nid) {
            continue;
        }
        if let Some(c) =
            match_reindex_map_at(module, idx, interner, caller_func, caller_region, nid)
        {
            let drop_ok = c.drop_key_fn_node.is_none_or(|kf| !claimed.contains(&kf));
            if !claimed.contains(&c.reindex_node) && !claimed.contains(&c.map_vals_node) && drop_ok
            {
                claimed.insert(c.reindex_node);
                claimed.insert(c.map_vals_node);
                if let Some(kf) = c.drop_key_fn_node {
                    claimed.insert(kf);
                }
                out.push(FusionCandidate::ReindexMap(c));
            }
        }
    }
}

fn match_deforest_at(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    cons_call: NodeId,
) -> Option<DeforestCand> {
    let NodeKind::Apply {
        target: ApplyTarget::Direct(cons_fid),
    } = module.nodes.as_slice()[cons_call.index()].kind
    else {
        return None;
    };
    let cons = idx.folds[cons_fid.index()].as_ref()?;
    let mid_val = module.node_inputs(cons_call).unwrap_or(&[])[cons.list_slot];
    let ValueOrigin::NodeOutput {
        node: prod_call,
        index: 0,
    } = module.values.as_slice()[mid_val.index()].origin
    else {
        return None;
    };
    let pnode = &module.nodes.as_slice()[prod_call.index()];
    let NodeKind::Apply {
        target: ApplyTarget::Direct(prod_fid),
    } = pnode.kind
    else {
        return None;
    };
    let prod = idx.trmcs[prod_fid.index()]?;
    let next_acc = module.node_inputs(cons.tail_call).unwrap_or(&[])[cons.acc_slot];
    let ok = idx.use_counts[mid_val.index()] == 1
        && pnode.region == caller_region
        && prod_fid != cons_fid
        && prod.nil_tag == cons.nil_tag
        && !(prod.effect == OptEffect::MayFailPure && cons.effect == OptEffect::MayFailPure)
        && (prod.effect == OptEffect::TotalPure
            || cons.hd_val.is_some_and(|hv| {
                is_strictly_forced_in_region(module, &idx.region_orders, cons.rec_br, hv, next_acc)
            }))
        && co.intervening_order_ok(
            module,
            &idx.func_impure,
            order,
            prod_call,
            cons_call,
            prod.effect,
        );
    ok.then_some(DeforestCand {
        caller_func,
        caller_region,
        producer_func: prod_fid,
        consumer_func: cons_fid,
        prod_call,
        cons_call,
        mid_val,
        prod,
        cons: cons.clone(),
    })
}

fn match_trmc_stage_at(
    module: &ZirModule,
    idx: &AnalyzeIdx,
    order: &[NodeId],
    co: &mut OptCallerOrder,
    caller_func: FuncId,
    caller_region: RegionId,
    s2_call: NodeId,
) -> Option<TrmcStageCand> {
    let NodeKind::Apply {
        target: ApplyTarget::Direct(s2_fid),
    } = module.nodes.as_slice()[s2_call.index()].kind
    else {
        return None;
    };
    let s2 = idx.stage2s[s2_fid.index()].as_ref()?;
    let mid_val = module.node_inputs(s2_call).unwrap_or(&[])[0];
    let ValueOrigin::NodeOutput {
        node: s1_call,
        index: 0,
    } = module.values.as_slice()[mid_val.index()].origin
    else {
        return None;
    };
    let pnode = &module.nodes.as_slice()[s1_call.index()];
    let NodeKind::Apply {
        target: ApplyTarget::Direct(s1_fid),
    } = pnode.kind
    else {
        return None;
    };
    let s1 = idx.trmcs[s1_fid.index()]?;
    let s2_new_hd = module.node_inputs(s2.trmc.ctor_node).unwrap_or(&[])[0];
    let self_capture_conflict = s1_fid == s2_fid
        && !s2.base_extra_params.is_empty()
        && module.node_inputs(s2.trmc.gamma_node).unwrap_or(&[]).len() == 1;
    let ok = idx.use_counts[mid_val.index()] == 1
        && !self_capture_conflict
        && pnode.region == caller_region
        && s1.nil_tag == s2.trmc.nil_tag
        && !(s1.effect == OptEffect::MayFailPure && s2.trmc.effect == OptEffect::MayFailPure)
        && (s1.effect == OptEffect::TotalPure
            || s2.hd_val.is_some_and(|hv| {
                is_strictly_forced_in_region(
                    module,
                    &idx.region_orders,
                    s2.trmc.rec_br,
                    hv,
                    s2_new_hd,
                )
            }))
        && co.intervening_order_ok(module, &idx.func_impure, order, s1_call, s2_call, s1.effect);
    ok.then(|| TrmcStageCand {
        caller_func,
        caller_region,
        stage1_func: s1_fid,
        stage2_func: s2_fid,
        stage1_call: s1_call,
        stage2_call: s2_call,
        mid_val,
        stage1: s1,
        stage2: s2.clone(),
    })
}

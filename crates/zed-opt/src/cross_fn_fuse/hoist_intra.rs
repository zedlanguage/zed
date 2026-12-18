//! Intra-procedural Map/Set hoisting driver, `ElseHandle`-wrapped `ParFold`
//! fusion, and shared consumer-region setup helpers for [`super`] (`Phase UMP-4`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{
    EdgeFact, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use super::analyze::{FuncAnalysis, refresh_func_summary};
use super::clone::{clone_func_body_detached, collect_subtree_regions};
use super::hoist::{GuardedOuter, hoist_stream_producers_in_tree_with_sym};
use super::hoist_emit::{
    rewrite_guarded_outer, splice_node_inputs, splice_node_outputs, splice_one_for_many,
    splice_region_params,
};
use super::hoist_map::{MapFuseOutcome, clone_flat_node};
use super::hoist_map_emit::{CollBuilderProducer, finalize_coll_rewrite};
use super::hoist_map_entries::MapEntriesFoldPlan;
use super::hoist_map_match::find_captured_coll_in_branches;
use super::hoist_set::{decode_parfold_op, fuse_projected_parfold};
use super::lower::count_collection_producers;
use super::map_key_injective::prove_theta_keys_injective;
use super::{CrossFnFuseConfig, CrossFnFuseStats};

/// Finds the sole `Theta` node in `rid` when all sibling nodes in `rid` are
/// pure LICM setup (`Const` or `Prim(ArrayLen)`).
pub(super) fn find_sole_theta_with_pure_setup(
    module: &ZirModule,
    rid: RegionId,
) -> Option<(NodeId, RegionId)> {
    let reg = &module.regions.as_slice()[rid.0 as usize];
    let mut found = None;
    for &nid in &reg.nodes {
        match module.nodes.as_slice()[nid.0 as usize].kind {
            NodeKind::Theta { body } => {
                if found.is_some() {
                    return None;
                }
                found = Some((nid, body));
            }
            NodeKind::Const(_) | NodeKind::Prim(PrimOp::ArrayLen) => {}
            _ => return None,
        }
    }
    found
}

/// Returns `true` if `target` is read by any node input or region result inside
/// `root`'s region subtree.
pub(super) fn val_used_in_subtree(module: &ZirModule, root: RegionId, target: ValueId) -> bool {
    for rid in collect_subtree_regions(module, root) {
        let reg = &module.regions.as_slice()[rid.0 as usize];
        if reg.results.contains(&target)
            || reg
                .nodes
                .iter()
                .any(|&nid| module.node_inputs(nid).unwrap_or(&[]).contains(&target))
        {
            return true;
        }
    }
    false
}

/// Attempts intra-procedural Map/Set hoisting on `caller_fid` when the function
/// directly builds and consumes a non-escaping `Map` or `Set` without a callee
/// boundary. Rolls back atomically on miss.
pub(super) fn try_hoist_intra_proc_maps_sets(
    work: &mut ZirModule,
    interner: &Interner,
    caller_fid: FuncId,
    fa: &mut FuncAnalysis,
    cfg: &CrossFnFuseConfig,
    stats: &mut CrossFnFuseStats,
) {
    let c_idx = caller_fid.index();
    if c_idx >= fa.roles.len()
        || fa.recursive[c_idx]
        || fa.cryptosafe[c_idx]
        || fa.special_caller[c_idx]
    {
        return;
    }
    let cur_body = work.funcs.as_slice()[caller_fid.0 as usize].body;
    let regs = collect_subtree_regions(work, cur_body);
    let has_crypto = regs.iter().any(|r| {
        fa.cryptosafe_regions
            .get(r.index())
            .copied()
            .unwrap_or(false)
    });
    let has_coll = !has_crypto
        && regs.iter().any(|&r| {
            work.regions.as_slice()[r.0 as usize]
                .nodes
                .iter()
                .any(|&n| {
                    matches!(
                        work.nodes.as_slice()[n.0 as usize].kind,
                        NodeKind::Prim(PrimOp::MapMake | PrimOp::SetMake)
                    )
                })
        });
    if !has_coll {
        return;
    }
    let Some(cand_body) = clone_func_body_detached(work, cur_body) else {
        return;
    };
    let pre_builders = count_collection_producers(work, cand_body);
    let hs = hoist_stream_producers_in_tree_with_sym(
        work,
        cand_body,
        cfg.enable_horizontal,
        cfg.enable_range_hoist,
        &fa.pure_body,
        (interner.get("notFound"), interner.get("empty")),
    );
    if hs.maps_eliminated + hs.sets_eliminated == 0 {
        return;
    }
    let post = count_collection_producers(work, cand_body);
    if let Some(f) = work.funcs.get_mut(caller_fid) {
        f.body = cand_body;
    }
    hs.record_into(stats, pre_builders, post, 0, false);
    refresh_func_summary(work, caller_fid, cfg, fa);
}

/// Fuses `ElseHandle { body: [MapKeys|MapValues|SeqOrderedValues(mid), Const, ParFold], arms }`
/// when `mid` is built in an outer region before the `ElseHandle`.
pub(super) fn try_fuse_else_wrapped_parfold(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    else_nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    is_set: bool,
) -> Option<MapFuseOutcome> {
    if prod.has_remove {
        return None;
    }
    let &[arm] = module.else_arms(arms)? else {
        return None;
    };
    let breg = &module.regions.as_slice()[body.0 as usize];
    if breg.results.len() != 1 {
        return None;
    }
    let ValueOrigin::NodeOutput {
        node: pf_nid,
        index: 0,
    } = module.values.as_slice()[breg.results[0].0 as usize].origin
    else {
        return None;
    };
    let pf_node = module.nodes.as_slice()[pf_nid.0 as usize];
    if pf_node.region != body || pf_node.kind != NodeKind::Prim(PrimOp::ParFold) {
        return None;
    }
    let pf_ins = module.node_inputs(pf_nid)?;
    let use_val = if is_set && pf_ins[0] == prod.mid_val {
        false
    } else {
        let ValueOrigin::NodeOutput {
            node: proj_nid,
            index: 0,
        } = module.values.as_slice()[pf_ins[0].0 as usize].origin
        else {
            return None;
        };
        let proj_node = module.nodes.as_slice()[proj_nid.0 as usize];
        if proj_node.region != body || module.node_inputs(proj_nid) != Some(&[prod.mid_val]) {
            return None;
        }
        match (is_set, proj_node.kind) {
            (false, NodeKind::Prim(PrimOp::MapValues)) => true,
            (false, NodeKind::Prim(PrimOp::MapKeys | PrimOp::SeqOrderedValues))
            | (true, NodeKind::Prim(PrimOp::SeqOrderedValues | PrimOp::MapKeys)) => false,
            _ => return None,
        }
    };
    let op_flag = decode_parfold_op(module, pf_ins[1])?;
    let out_v = *module.node_outputs(else_nid)?.first()?;
    let elem_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let injective = prove_theta_keys_injective(
        module,
        prod.prod_body,
        &prod.insert_keys,
        prod.max_inserts_per_iter,
    )
    .is_proven();
    fuse_projected_parfold(
        module,
        root,
        prod,
        else_nid,
        else_nid,
        op_flag,
        arm.handler,
        out_v,
        elem_fact,
        use_val,
        injective,
    )
}

pub(super) fn emit_entries_fold_fusion(
    module: &mut ZirModule,
    root: RegionId,
    prod: &CollBuilderProducer,
    plan: &MapEntriesFoldPlan,
) -> bool {
    let r = &module.regions.as_slice()[prod.prod_body.0 as usize];
    let (old_p, old_out) = (
        r.params[prod.theta_coll_slot],
        r.results[1 + prod.theta_coll_slot],
    );
    let facts = [plan.acc_fact.clone()];
    let Some(body_accs) =
        splice_region_params(module, prod.prod_body, prod.theta_coll_slot, &facts)
    else {
        return false;
    };
    let body_next = rewrite_entries_tree(
        module,
        prod.prod_body,
        (old_p, old_out),
        body_accs[0],
        &facts,
        plan,
    );
    if let Some(breg) = module.regions.get_mut(prod.prod_body) {
        breg.results = splice_one_for_many(&breg.results, 1 + prod.theta_coll_slot, &[body_next]);
    }
    let final_outs = match &prod.guarded {
        Some(g) => rewrite_guarded_outer(
            module,
            prod.region,
            prod.prod_theta,
            prod.theta_coll_slot,
            GuardedOuter { ..*g },
            &[plan.acc_init],
            &facts,
        )
        .unwrap_or_default(),
        None => {
            splice_node_inputs(
                module,
                prod.prod_theta,
                prod.theta_coll_slot,
                &[plan.acc_init],
            );
            splice_node_outputs(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_coll_slot,
                &facts,
            )
        }
    };
    if final_outs.is_empty() {
        return false;
    }
    let dead: FastHashSet<NodeId> = [
        prod.init_make_node,
        plan.keys_nid,
        plan.pre_len_nid,
        plan.pre_cmp_nid,
        plan.gamma_nid,
    ]
    .into_iter()
    .collect();
    let subst: FastHashMap<ValueId, ValueId> =
        [(plan.acc_out, final_outs[0])].into_iter().collect();
    finalize_coll_rewrite(
        module,
        (root, prod.region),
        prod.outer_node,
        &[],
        &[],
        &dead,
        &subst,
    );
    true
}

fn rewrite_entries_tree(
    module: &mut ZirModule,
    rid: RegionId,
    (cur_m, target): (ValueId, ValueId),
    cur_acc: ValueId,
    facts: &[EdgeFact],
    plan: &MapEntriesFoldPlan,
) -> ValueId {
    if target == cur_m {
        return cur_acc;
    }
    let ValueOrigin::NodeOutput { node, index } =
        module.values.as_slice()[target.0 as usize].origin
    else {
        return cur_acc;
    };
    let n = module.nodes.as_slice()[node.0 as usize];
    match n.kind {
        NodeKind::Prim(PrimOp::MapSet) if n.region == rid => {
            let ins = module.node_inputs(node).unwrap_or(&[]).to_vec();
            let prev = rewrite_entries_tree(module, rid, (cur_m, ins[0]), cur_acc, facts, plan);
            let mut vmap = plan.invariant_map.clone();
            vmap.insert(plan.acc_param, prev);
            plan.k_vals.iter().for_each(|&kv| {
                vmap.insert(kv, ins[1]);
            });
            plan.v_vals.iter().for_each(|&vv| {
                vmap.insert(vv, ins[2]);
            });
            let mut inserted = Vec::with_capacity(plan.slice_nodes.len());
            for &sn in &plan.slice_nodes {
                inserted.extend(clone_flat_node(module, sn, rid, &mut vmap));
            }
            let next_acc = vmap.get(&plan.acc_next).copied().unwrap_or(prev);
            if let Some(reg) = module.regions.get_mut(rid)
                && let Some(pos) = reg.nodes.iter().position(|&x| x == node)
            {
                reg.nodes.splice(pos..=pos, inserted);
            }
            next_acc
        }
        NodeKind::Gamma { branches } if n.region == rid => rewrite_entries_gamma(
            module,
            rid,
            node,
            branches,
            index as usize,
            (cur_m, cur_acc),
            facts,
            plan,
        ),
        _ => cur_acc,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rewrites Gamma branch MapSet chain into entry fold"
)]
fn rewrite_entries_gamma(
    module: &mut ZirModule,
    rid: RegionId,
    node: NodeId,
    branches: zed_zir::IdSpan,
    idx: usize,
    (cur_m, cur_acc): (ValueId, ValueId),
    facts: &[EdgeFact],
    plan: &MapEntriesFoldPlan,
) -> ValueId {
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let (b0, b1) = (brs[0], brs[1]);
    let ins = module.node_inputs(node).unwrap_or(&[]).to_vec();
    let is_map = |v: ValueId| {
        v == cur_m || matches!(module.edge_fact(v).map(|f| &f.ty), Some(ZirType::Map(_, _)))
    };
    let (n0, n1) = if let Some(fwd) = ins[1..].iter().position(|&v| is_map(v)) {
        let pre = rewrite_entries_tree(module, rid, (cur_m, ins[1 + fwd]), cur_acc, facts, plan);
        let (p0, r0) = (
            module.regions.as_slice()[b0.0 as usize].params[fwd],
            module.regions.as_slice()[b0.0 as usize].results[idx],
        );
        let (p1, r1) = (
            module.regions.as_slice()[b1.0 as usize].params[fwd],
            module.regions.as_slice()[b1.0 as usize].results[idx],
        );
        let np0 = splice_region_params(module, b0, fwd, facts).unwrap_or_default()[0];
        let np1 = splice_region_params(module, b1, fwd, facts).unwrap_or_default()[0];
        splice_node_inputs(module, node, 1 + fwd, &[pre]);
        (
            rewrite_entries_tree(module, b0, (p0, r0), np0, facts, plan),
            rewrite_entries_tree(module, b1, (p1, r1), np1, facts, plan),
        )
    } else {
        let cap = find_captured_coll_in_branches(module, b0, b1, cur_m).unwrap_or(cur_m);
        let pre = rewrite_entries_tree(module, rid, (cur_m, cap), cur_acc, facts, plan);
        let (r0, r1) = (
            module.regions.as_slice()[b0.0 as usize].results[idx],
            module.regions.as_slice()[b1.0 as usize].results[idx],
        );
        (
            rewrite_entries_tree(module, b0, (cap, r0), pre, facts, plan),
            rewrite_entries_tree(module, b1, (cap, r1), pre, facts, plan),
        )
    };
    let r0_new = splice_one_for_many(
        &module.regions.as_slice()[b0.0 as usize].results,
        idx,
        &[n0],
    );
    let r1_new = splice_one_for_many(
        &module.regions.as_slice()[b1.0 as usize].results,
        idx,
        &[n1],
    );
    if let Some(reg) = module.regions.get_mut(b0) {
        reg.results = r0_new;
    }
    if let Some(reg) = module.regions.get_mut(b1) {
        reg.results = r1_new;
    }
    splice_node_outputs(module, rid, node, idx, facts)[0]
}

//! Producer matching and escape/dominance helpers for Algebraic Map & Set
//! cross-function fusion (`Phase UMP-4`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{
    IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{
    GuardedOuter, find_sole_theta_only, region_has_only_consts, subtree_is_pure_no_load_param,
};
use super::hoist_map_emit::CollBuilderProducer;

/// Maximum recursion depth for linear `MapSet`/`SetInsert` tree verification.
const MAX_TREE_DEPTH: usize = 10;

#[derive(Default)]
struct TreeSummary {
    inserts_total: usize,
    max_inserts_per_path: usize,
    has_remove: bool,
    keys: Vec<ValueId>,
}

/// Returns `true` when `ElseHandle(body, arms)` wraps a single `MapGet(mid, _)`.
pub(super) fn is_else_map_get_use(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    mid: ValueId,
) -> bool {
    module.else_arms(arms).is_some_and(|a| a.len() == 1)
        && module.regions.get(body).is_some_and(|breg| {
            breg.results.len() == 1
                && breg.nodes.iter().any(|&n| {
                    module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(PrimOp::MapGet))
                        && module.node_inputs(n).and_then(|i| i.first()) == Some(&mid)
                })
        })
}

/// Matches a bare or `Gamma`-guarded `MapMake` (`is_set = false`) or `SetMake`
/// (`is_set = true`) `Theta` builder in `rid`.
pub(super) fn match_coll_builder_producer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    nid: NodeId,
    pure_funcs: &[bool],
    is_set: bool,
) -> Option<CollBuilderProducer> {
    match module.nodes.get(nid)?.kind {
        NodeKind::Gamma { branches } => {
            let &[b0, b1] = module.gamma_branches(branches).unwrap_or(&[]) else {
                return None;
            };
            match_guarded_coll(module, uses, rid, nid, b0, b1, pure_funcs, is_set)
                .or_else(|| match_guarded_coll(module, uses, rid, nid, b1, b0, pure_funcs, is_set))
        }
        NodeKind::Theta { body } => {
            match_bare_coll(module, uses, rid, nid, body, pure_funcs, is_set)
        }
        _ => None,
    }
}

fn is_matching_coll_ty(module: &ZirModule, vid: ValueId, is_set: bool) -> bool {
    match module.edge_fact(vid).map(|f| &f.ty) {
        Some(ZirType::Set(_)) => is_set,
        Some(ZirType::Map(_, _)) => !is_set,
        _ => false,
    }
}

fn match_empty_make_in(
    module: &ZirModule,
    rid: RegionId,
    v: ValueId,
    is_set: bool,
) -> Option<NodeId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.as_slice()[v.0 as usize].origin
    else {
        return None;
    };
    let n = &module.nodes.as_slice()[node.0 as usize];
    let want = if is_set {
        PrimOp::SetMake
    } else {
        PrimOp::MapMake
    };
    (n.region == rid
        && n.kind == NodeKind::Prim(want)
        && module.node_inputs(node).unwrap_or(&[]).is_empty())
    .then_some(node)
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches Gamma-guarded empty-vs-Theta Map/Set builder"
)]
fn match_guarded_coll(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    gamma_nid: NodeId,
    br_zero: RegionId,
    br_run: RegionId,
    pure_funcs: &[bool],
    is_set: bool,
) -> Option<CollBuilderProducer> {
    if !region_has_only_consts(module, br_zero) {
        return None;
    }
    let (prod_theta, prod_body) = find_sole_theta_only(module, br_run)?;
    let g_fwd = &module.node_inputs(gamma_nid).unwrap_or(&[])[1..];
    let g_outs = module.node_outputs(gamma_nid).unwrap_or(&[]);
    let (zreg, rreg) = (
        &module.regions.as_slice()[br_zero.0 as usize],
        &module.regions.as_slice()[br_run.0 as usize],
    );
    let (t_ins, t_outs) = (
        module.node_inputs(prod_theta).unwrap_or(&[]),
        module.node_outputs(prod_theta).unwrap_or(&[]),
    );
    for (g_slot, &mid_val) in g_outs.iter().enumerate() {
        if uses.get(&mid_val).copied().unwrap_or(0) == 0
            || !is_matching_coll_ty(module, mid_val, is_set)
        {
            continue;
        }
        let zv = zreg.results[g_slot];
        let (init_val, fwd_idx) = match zreg.params.iter().position(|&p| p == zv) {
            Some(fi) if uses.get(&zv).copied() == Some(1) => (g_fwd[fi], Some(fi)),
            None => (zv, None),
            Some(_) => continue,
        };
        let Some(init_make_node) = match_empty_make_in(module, rid, init_val, is_set) else {
            continue;
        };
        let rv = rreg.results[g_slot];
        let Some(t_slot) = t_outs.iter().position(|&o| o == rv) else {
            continue;
        };
        if uses.get(&rv).copied() != Some(1) {
            continue;
        }
        let init_ok = match fwd_idx {
            Some(fi) => {
                let pr = rreg.params[fi];
                t_ins.get(t_slot) == Some(&pr)
                    && uses.get(&pr).copied() == Some(1)
                    && uses.get(&init_val).copied() == Some(1)
            }
            None => t_ins.get(t_slot) == Some(&init_val) && uses.get(&init_val).copied() == Some(2),
        };
        if !init_ok {
            continue;
        }
        if let Some(sum) = validate_coll_body(module, uses, prod_body, t_slot, pure_funcs, is_set) {
            return Some(CollBuilderProducer {
                region: rid,
                outer_node: gamma_nid,
                init_make_node,
                guarded: Some(GuardedOuter {
                    gamma_nid,
                    gamma_out_slot: g_slot,
                    br_zero,
                    br_run,
                    fwd_arr_idx: fwd_idx,
                }),
                prod_theta,
                prod_body,
                theta_coll_slot: t_slot,
                mid_val,
                has_remove: sum.has_remove,
                max_inserts_per_iter: sum.max_inserts_per_path,
                insert_keys: sum.keys,
            });
        }
    }
    None
}

fn match_bare_coll(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    prod_theta: NodeId,
    prod_body: RegionId,
    pure_funcs: &[bool],
    is_set: bool,
) -> Option<CollBuilderProducer> {
    let (t_ins, t_outs) = (
        module.node_inputs(prod_theta).unwrap_or(&[]),
        module.node_outputs(prod_theta).unwrap_or(&[]),
    );
    for (t_slot, &mid_val) in t_outs.iter().enumerate() {
        if uses.get(&mid_val).copied().unwrap_or(0) == 0
            || !is_matching_coll_ty(module, mid_val, is_set)
        {
            continue;
        }
        let init_val = t_ins[t_slot];
        if uses.get(&init_val).copied() != Some(1) {
            continue;
        }
        let Some(init_make_node) = match_empty_make_in(module, rid, init_val, is_set) else {
            continue;
        };
        if let Some(sum) = validate_coll_body(module, uses, prod_body, t_slot, pure_funcs, is_set) {
            return Some(CollBuilderProducer {
                region: rid,
                outer_node: prod_theta,
                init_make_node,
                guarded: None,
                prod_theta,
                prod_body,
                theta_coll_slot: t_slot,
                mid_val,
                has_remove: sum.has_remove,
                max_inserts_per_iter: sum.max_inserts_per_path,
                insert_keys: sum.keys,
            });
        }
    }
    None
}

fn validate_coll_body(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    prod_body: RegionId,
    coll_slot: usize,
    pure_funcs: &[bool],
    is_set: bool,
) -> Option<TreeSummary> {
    if !subtree_is_pure_no_load_param(module, prod_body, pure_funcs) {
        return None;
    }
    let reg = &module.regions.as_slice()[prod_body.0 as usize];
    let (cp, cout) = (reg.params[coll_slot], reg.results[1 + coll_slot]);
    let sum = verify_linear_coll_tree(module, uses, prod_body, cp, cout, is_set, 0)?;
    (sum.inserts_total >= 1).then_some(sum)
}

fn verify_linear_coll_tree(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    cur_coll: ValueId,
    expected_out: ValueId,
    is_set: bool,
    depth: usize,
) -> Option<TreeSummary> {
    if depth > MAX_TREE_DEPTH {
        return None;
    }
    if cur_coll == expected_out {
        return (uses.get(&cur_coll).copied() == Some(1)).then(TreeSummary::default);
    }
    let ValueOrigin::NodeOutput { node, index } =
        module.values.as_slice()[expected_out.0 as usize].origin
    else {
        return None;
    };
    if module.nodes.as_slice()[node.0 as usize].region != rid
        || uses.get(&expected_out).copied() != Some(1)
    {
        return None;
    }
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let (ins_op, rem_op, ins_arity) = if is_set {
        (PrimOp::SetInsert, PrimOp::SetRemove, 2usize)
    } else {
        (PrimOp::MapSet, PrimOp::MapRemove, 3usize)
    };
    match module.nodes.as_slice()[node.0 as usize].kind {
        NodeKind::Prim(op) if index == 0 && op == ins_op && ins.len() == ins_arity => {
            let mut prev =
                verify_linear_coll_tree(module, uses, rid, cur_coll, ins[0], is_set, depth + 1)?;
            prev.inserts_total += 1;
            prev.max_inserts_per_path += 1;
            prev.keys.push(ins[1]);
            Some(prev)
        }
        NodeKind::Prim(op) if index == 0 && op == rem_op && ins.len() == 2 => {
            let mut prev =
                verify_linear_coll_tree(module, uses, rid, cur_coll, ins[0], is_set, depth + 1)?;
            prev.has_remove = true;
            Some(prev)
        }
        NodeKind::Gamma { branches } => verify_gamma_coll_tree(
            module, uses, rid, branches, ins, cur_coll, index, is_set, depth,
        ),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies 2-branch Gamma linear collection tree"
)]
fn verify_gamma_coll_tree(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    branches: IdSpan,
    ins: &[ValueId],
    cur_coll: ValueId,
    index: u32,
    is_set: bool,
    depth: usize,
) -> Option<TreeSummary> {
    let &[b0, b1] = module.gamma_branches(branches).unwrap_or(&[]) else {
        return None;
    };
    let idx = index as usize;
    let fwd = &ins[1..];
    if let Some(fi) = fwd
        .iter()
        .position(|&v| v == cur_coll || is_matching_coll_ty(module, v, is_set))
    {
        let mid_v = fwd[fi];
        let pre = if mid_v == cur_coll {
            TreeSummary::default()
        } else {
            verify_linear_coll_tree(module, uses, rid, cur_coll, mid_v, is_set, depth + 1)?
        };
        let (p0, r0) = (
            module.regions.as_slice()[b0.0 as usize].params[fi],
            module.regions.as_slice()[b0.0 as usize].results[idx],
        );
        let (p1, r1) = (
            module.regions.as_slice()[b1.0 as usize].params[fi],
            module.regions.as_slice()[b1.0 as usize].results[idx],
        );
        let (s0, s1) = (
            verify_linear_coll_tree(module, uses, b0, p0, r0, is_set, depth + 1)?,
            verify_linear_coll_tree(module, uses, b1, p1, r1, is_set, depth + 1)?,
        );
        return Some(chain_branch_summaries(pre, merge_branch_summaries(s0, s1)));
    }
    let u0 = compute_subtree_uses(module, &collect_subtree_regions(module, b0));
    let u1 = compute_subtree_uses(module, &collect_subtree_regions(module, b1));
    let cap_v = find_captured_coll_from_uses(module, &u0, &u1, cur_coll, Some(is_set))?;
    let (c0, c1) = (
        u0.get(&cap_v).copied().unwrap_or(0),
        u1.get(&cap_v).copied().unwrap_or(0),
    );
    if c0 == 0 || c1 == 0 || uses.get(&cap_v).copied() != Some(c0 + c1) {
        return None;
    }
    let pre = if cap_v == cur_coll {
        TreeSummary::default()
    } else {
        let mut fake = uses.clone();
        fake.insert(cap_v, 1);
        verify_linear_coll_tree(module, &fake, rid, cur_coll, cap_v, is_set, depth + 1)?
    };
    let s0 = verify_linear_coll_tree(
        module,
        &u0,
        b0,
        cap_v,
        module.regions.as_slice()[b0.0 as usize].results[idx],
        is_set,
        depth + 1,
    )?;
    let s1 = verify_linear_coll_tree(
        module,
        &u1,
        b1,
        cap_v,
        module.regions.as_slice()[b1.0 as usize].results[idx],
        is_set,
        depth + 1,
    )?;
    Some(chain_branch_summaries(pre, merge_branch_summaries(s0, s1)))
}

fn chain_branch_summaries(mut pre: TreeSummary, br: TreeSummary) -> TreeSummary {
    pre.inserts_total += br.inserts_total;
    pre.max_inserts_per_path += br.max_inserts_per_path;
    pre.has_remove |= br.has_remove;
    pre.keys.extend(br.keys);
    pre
}

fn merge_branch_summaries(mut a: TreeSummary, b: TreeSummary) -> TreeSummary {
    a.inserts_total += b.inserts_total;
    a.max_inserts_per_path = a.max_inserts_per_path.max(b.max_inserts_per_path);
    a.has_remove |= b.has_remove;
    a.keys.extend(b.keys);
    a
}

pub(super) use super::map_key_injective::{
    collect_direct_uses_in_region, mid_escapes_region, value_available_before,
};

pub(super) fn find_captured_coll_in_branches(
    module: &ZirModule,
    b0: RegionId,
    b1: RegionId,
    cur_coll: ValueId,
) -> Option<ValueId> {
    let u0 = compute_subtree_uses(module, &collect_subtree_regions(module, b0));
    let u1 = compute_subtree_uses(module, &collect_subtree_regions(module, b1));
    find_captured_coll_from_uses(module, &u0, &u1, cur_coll, None)
}

fn find_captured_coll_from_uses(
    module: &ZirModule,
    u0: &FastHashMap<ValueId, u32>,
    u1: &FastHashMap<ValueId, u32>,
    cur_coll: ValueId,
    want_set: Option<bool>,
) -> Option<ValueId> {
    if u0.contains_key(&cur_coll) && u1.contains_key(&cur_coll) {
        return Some(cur_coll);
    }
    u0.keys().copied().find(|&v| {
        u1.contains_key(&v)
            && match want_set {
                Some(is_set) => is_matching_coll_ty(module, v, is_set),
                None => matches!(
                    module.edge_fact(v).map(|f| &f.ty),
                    Some(ZirType::Map(_, _) | ZirType::Set(_))
                ),
            }
    })
}

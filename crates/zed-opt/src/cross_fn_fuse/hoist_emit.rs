//! In-place $K$-way accumulator splicer hoisting 1 or more [`CountedStreamConsumer`]s
//! directly into an [`ArrayPushProducer`]'s `ArrayPush` tree (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use crate::inline_small_clone::{alloc_value_pub, apply_subst_in_region_tree};

use super::clone::{collect_subtree_regions, compute_subtree_uses, push_value_slice};
use super::hoist::{ArrayPushProducer, CountedStreamConsumer, GuardedOuter};
use super::hoist_parfold_emit::{emit_binop_in, emit_const_in};
use super::hoist_slice::clone_consumer_step_slice;

struct ConsumerLayout {
    acc_start: usize,
    acc_len: usize,
    idx_slot: Option<usize>,
}

pub(super) fn splice_one_for_many<T: Clone>(slice: &[T], slot: usize, rep: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(slice.len().saturating_sub(1) + rep.len());
    out.extend_from_slice(&slice[..slot]);
    out.extend_from_slice(rep);
    out.extend_from_slice(&slice[slot + 1..]);
    out
}

fn alloc_fresh_params(module: &mut ZirModule, rid: RegionId, facts: &[EdgeFact]) -> Vec<ValueId> {
    facts
        .iter()
        .enumerate()
        .map(|(i, f)| {
            alloc_value_pub(
                module,
                rid,
                ValueOrigin::RegionParam {
                    region: rid,
                    index: u32::try_from(i).unwrap_or(0),
                },
                None,
                f.clone(),
            )
        })
        .collect()
}

pub(super) fn splice_region_params(
    module: &mut ZirModule,
    rid: RegionId,
    slot: usize,
    facts: &[EdgeFact],
) -> Option<Vec<ValueId>> {
    let fresh = alloc_fresh_params(module, rid, facts);
    let spliced = {
        let reg = module.regions.get_mut(rid)?;
        reg.params = splice_one_for_many(&reg.params, slot, &fresh);
        reg.params.clone()
    };
    for (idx, &pv) in spliced.iter().enumerate() {
        if let Some(vd) = module.values.get_mut(pv) {
            vd.origin = ValueOrigin::RegionParam {
                region: rid,
                index: u32::try_from(idx).unwrap_or(0),
            };
        }
    }
    Some(fresh)
}

pub(super) fn splice_node_inputs(
    module: &mut ZirModule,
    nid: NodeId,
    slot: usize,
    rep: &[ValueId],
) {
    let old = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let spliced = splice_one_for_many(&old, slot, rep);
    let span = push_value_slice(module, &spliced);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.inputs = span;
    }
}

pub(super) fn splice_node_outputs(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    slot: usize,
    facts: &[EdgeFact],
) -> Vec<ValueId> {
    let fresh: Vec<ValueId> = facts
        .iter()
        .enumerate()
        .map(|(i, f)| {
            alloc_value_pub(
                module,
                rid,
                ValueOrigin::NodeOutput {
                    node: nid,
                    index: u32::try_from(i).unwrap_or(0),
                },
                None,
                f.clone(),
            )
        })
        .collect();
    let old = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let spliced = splice_one_for_many(&old, slot, &fresh);
    for (idx, &ov) in spliced.iter().enumerate() {
        if let Some(vd) = module.values.get_mut(ov) {
            vd.origin = ValueOrigin::NodeOutput {
                node: nid,
                index: u32::try_from(idx).unwrap_or(0),
            };
        }
    }
    let span = push_value_slice(module, &spliced);
    if let Some(n) = module.nodes.get_mut(nid) {
        n.outputs = span;
    }
    fresh
}

fn build_consumer_layouts(
    module: &mut ZirModule,
    prod_region: RegionId,
    consumers: &[CountedStreamConsumer],
) -> (Vec<ValueId>, Vec<EdgeFact>, Vec<ConsumerLayout>) {
    let mut new_inits = Vec::new();
    let mut new_facts = Vec::new();
    let mut layouts = Vec::with_capacity(consumers.len());
    let mut pre_nodes = Vec::new();
    for c in consumers {
        let acc_start = new_inits.len();
        for slot in &c.acc_slots {
            new_inits.push(slot.init_val);
            new_facts.push(slot.fact.clone());
        }
        let idx_slot = c.uses_idx.then(|| {
            let (z_nid, z_vid) = emit_const_in(
                module,
                prod_region,
                ConstVal::Int(Int::from(0)),
                ZirType::Int,
            );
            pre_nodes.push(z_nid);
            let pos = new_inits.len();
            new_inits.push(z_vid);
            new_facts.push(EdgeFact::typed(ZirType::Int));
            pos
        });
        layouts.push(ConsumerLayout {
            acc_start,
            acc_len: c.acc_slots.len(),
            idx_slot,
        });
    }
    if !pre_nodes.is_empty()
        && let Some(reg) = module.regions.get_mut(prod_region)
    {
        for &pn in pre_nodes.iter().rev() {
            reg.nodes.insert(0, pn);
        }
    }
    (new_inits, new_facts, layouts)
}

pub(super) fn rewrite_producer_with_consumers(
    module: &mut ZirModule,
    root: RegionId,
    prod: ArrayPushProducer,
    consumers: &[CountedStreamConsumer],
) -> bool {
    let (new_inits, new_facts, layouts) = build_consumer_layouts(module, prod.region, consumers);
    let Some((old_arr_p, old_arr_out)) = module.regions.get(prod.prod_body).and_then(|r| {
        Some((
            *r.params.get(prod.theta_arr_slot)?,
            *r.results.get(1 + prod.theta_arr_slot)?,
        ))
    }) else {
        return false;
    };
    let Some(body_accs) =
        splice_region_params(module, prod.prod_body, prod.theta_arr_slot, &new_facts)
    else {
        return false;
    };
    let Some(body_nexts) = rewrite_push_tree_region(
        module,
        prod.prod_body,
        (old_arr_p, old_arr_out),
        &body_accs,
        &new_facts,
        consumers,
        &layouts,
    ) else {
        return false;
    };
    if let Some(breg) = module.regions.get_mut(prod.prod_body) {
        breg.results = splice_one_for_many(&breg.results, 1 + prod.theta_arr_slot, &body_nexts);
    }
    let final_outs = match prod.guarded {
        Some(g) => {
            let Some(outs) = rewrite_guarded_outer(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_arr_slot,
                g,
                &new_inits,
                &new_facts,
            ) else {
                return false;
            };
            outs
        }
        None => {
            splice_node_inputs(module, prod.prod_theta, prod.theta_arr_slot, &new_inits);
            splice_node_outputs(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_arr_slot,
                &new_facts,
            )
        }
    };
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_nodes: FastHashSet<NodeId> = [prod.init_arr_node].into_iter().collect();
    for (c, lay) in consumers.iter().zip(layouts.iter()) {
        dead_nodes.insert(c.outer_node);
        for (j, slot) in c.acc_slots.iter().enumerate() {
            if let Some(caller_out) = slot.caller_out {
                subst.insert(caller_out, final_outs[lay.acc_start + j]);
            }
        }
    }
    if let Some(reg) = module.regions.get_mut(prod.region) {
        reg.nodes.retain(|n| !dead_nodes.contains(n));
    }
    apply_subst_in_region_tree(module, root, &subst);
    true
}

pub(super) fn rewrite_guarded_outer(
    module: &mut ZirModule,
    rid: RegionId,
    prod_theta: NodeId,
    theta_arr_slot: usize,
    g: GuardedOuter,
    new_inits: &[ValueId],
    new_facts: &[EdgeFact],
) -> Option<Vec<ValueId>> {
    let t_outs = splice_node_outputs(module, g.br_run, prod_theta, theta_arr_slot, new_facts);
    if let Some(fi) = g.fwd_arr_idx {
        splice_node_inputs(module, g.gamma_nid, 1 + fi, new_inits);
        let pz_accs = splice_region_params(module, g.br_zero, fi, new_facts)?;
        if let Some(zreg) = module.regions.get_mut(g.br_zero) {
            zreg.results = splice_one_for_many(&zreg.results, g.gamma_out_slot, &pz_accs);
        }
        let pr_accs = splice_region_params(module, g.br_run, fi, new_facts)?;
        splice_node_inputs(module, prod_theta, theta_arr_slot, &pr_accs);
    } else {
        if let Some(zreg) = module.regions.get_mut(g.br_zero) {
            zreg.results = splice_one_for_many(&zreg.results, g.gamma_out_slot, new_inits);
        }
        splice_node_inputs(module, prod_theta, theta_arr_slot, new_inits);
    }
    if let Some(rreg) = module.regions.get_mut(g.br_run) {
        rreg.results = splice_one_for_many(&rreg.results, g.gamma_out_slot, &t_outs);
    }
    Some(splice_node_outputs(
        module,
        rid,
        g.gamma_nid,
        g.gamma_out_slot,
        new_facts,
    ))
}

fn splice_push_leaf(
    module: &mut ZirModule,
    cur_rid: RegionId,
    push_nid: NodeId,
    cur_accs: &[ValueId],
    consumers: &[CountedStreamConsumer],
    layouts: &[ConsumerLayout],
) -> Option<Vec<ValueId>> {
    let yielded_elem = *module.node_inputs(push_nid)?.get(1)?;
    let orig_nodes = module.regions.get(cur_rid)?.nodes.clone();
    let mut rebuilt = Vec::with_capacity(orig_nodes.len() + 8);
    let mut out_nexts = Vec::with_capacity(cur_accs.len());
    for nid in orig_nodes {
        if nid != push_nid {
            rebuilt.push(nid);
            continue;
        }
        for (c, lay) in consumers.iter().zip(layouts.iter()) {
            let c_cur = &cur_accs[lay.acc_start..lay.acc_start + lay.acc_len];
            let c_idx = lay.idx_slot.map(|p| cur_accs[p]);
            let (step_nodes, c_next) =
                clone_consumer_step_slice(module, cur_rid, c, yielded_elem, c_cur, c_idx)?;
            rebuilt.extend(step_nodes);
            out_nexts.extend(c_next);
            if let Some(iv) = c_idx {
                let (one_n, one_v) =
                    emit_const_in(module, cur_rid, ConstVal::Int(Int::from(1)), ZirType::Int);
                let (add_n, next_iv) =
                    emit_binop_in(module, cur_rid, PrimOp::Add, iv, one_v, ZirType::Int);
                rebuilt.extend([one_n, add_n]);
                out_nexts.push(next_iv);
            }
        }
    }
    if let Some(reg) = module.regions.get_mut(cur_rid) {
        reg.nodes = rebuilt;
    }
    Some(out_nexts)
}

fn rewrite_push_tree_region(
    module: &mut ZirModule,
    cur_rid: RegionId,
    (old_arr_in, old_arr_out): (ValueId, ValueId),
    cur_accs: &[ValueId],
    new_facts: &[EdgeFact],
    consumers: &[CountedStreamConsumer],
    layouts: &[ConsumerLayout],
) -> Option<Vec<ValueId>> {
    if old_arr_in == old_arr_out {
        return Some(cur_accs.to_vec());
    }
    let ValueOrigin::NodeOutput { node, index } = module.values.get(old_arr_out)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::ArrayPush) => {
            splice_push_leaf(module, cur_rid, node, cur_accs, consumers, layouts)
        }
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches)?.to_vec();
            let fwd_idx = module
                .node_inputs(node)?
                .get(1..)?
                .iter()
                .position(|&v| v == old_arr_in);
            let g_out_idx = index as usize;
            for br in brs {
                let (b_old_in, b_old_out, br_accs) = if let Some(fi) = fwd_idx {
                    let breg = module.regions.get(br)?;
                    let pair = (*breg.params.get(fi)?, *breg.results.get(g_out_idx)?);
                    (
                        pair.0,
                        pair.1,
                        splice_region_params(module, br, fi, new_facts)?,
                    )
                } else {
                    let b_out = *module.regions.get(br)?.results.get(g_out_idx)?;
                    (old_arr_in, b_out, cur_accs.to_vec())
                };
                let br_nexts = rewrite_push_tree_region(
                    module,
                    br,
                    (b_old_in, b_old_out),
                    &br_accs,
                    new_facts,
                    consumers,
                    layouts,
                )?;
                if let Some(breg) = module.regions.get_mut(br) {
                    breg.results = splice_one_for_many(&breg.results, g_out_idx, &br_nexts);
                }
            }
            if let Some(fi) = fwd_idx {
                splice_node_inputs(module, node, 1 + fi, cur_accs);
            }
            Some(splice_node_outputs(
                module, cur_rid, node, g_out_idx, new_facts,
            ))
        }
        _ => None,
    }
}

pub(super) fn verify_linear_push_tree(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    cur_arr: ValueId,
    expected_out: ValueId,
    depth: usize,
) -> Option<usize> {
    if depth > 6 {
        return None;
    }
    if cur_arr == expected_out {
        return (uses.get(&cur_arr).copied() == Some(1)).then_some(0);
    }
    let ValueOrigin::NodeOutput { node, index } = module.values.get(expected_out)?.origin else {
        return None;
    };
    if module.nodes.get(node)?.region != rid || uses.get(&expected_out).copied() != Some(1) {
        return None;
    }
    let ins = module.node_inputs(node)?;
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::ArrayPush)
            if index == 0
                && ins.len() == 2
                && ins[0] == cur_arr
                && uses.get(&cur_arr).copied() == Some(1) =>
        {
            Some(1)
        }
        NodeKind::Gamma { branches } => {
            let &[b0, b1] = module.gamma_branches(branches)? else {
                return None;
            };
            if let Some(fi) = ins.get(1..)?.iter().position(|&v| v == cur_arr) {
                if uses.get(&cur_arr).copied() != Some(1) {
                    return None;
                }
                let mut total = 0usize;
                for br in [b0, b1] {
                    let breg = module.regions.get(br)?;
                    total += verify_linear_push_tree(
                        module,
                        uses,
                        br,
                        *breg.params.get(fi)?,
                        *breg.results.get(index as usize)?,
                        depth + 1,
                    )?;
                }
                return Some(total);
            }
            let u0 = compute_subtree_uses(module, &collect_subtree_regions(module, b0));
            let u1 = compute_subtree_uses(module, &collect_subtree_regions(module, b1));
            let c0 = u0.get(&cur_arr).copied().unwrap_or(0);
            let c1 = u1.get(&cur_arr).copied().unwrap_or(0);
            if c0 == 0 || c1 == 0 || uses.get(&cur_arr).copied() != Some(c0 + c1) {
                return None;
            }
            let mut total = 0usize;
            for (br, sub_u) in [(b0, &u0), (b1, &u1)] {
                let b_out = *module.regions.get(br)?.results.get(index as usize)?;
                total += verify_linear_push_tree(module, sub_u, br, cur_arr, b_out, depth + 1)?;
            }
            Some(total)
        }
        _ => None,
    }
}

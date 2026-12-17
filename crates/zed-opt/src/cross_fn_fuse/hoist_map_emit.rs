//! ZIR rewriters for Algebraic Map & Set cross-function fusion (`Phase UMP-4`:
//! Laws M1, M2a, M2b, M2c, and M3).
//!
//! Splices scalar accumulators (`found`, `(found, val)`, `count`, fold
//! accumulators, or transformed map builders) directly into the producer's
//! linear `MapSet`/`MapRemove`/`SetInsert`/`SetRemove` tree and deletes the
//! intermediate `MapMake`/`SetMake`.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::apply_subst_in_region_tree;

use super::clone::clone_region_nodes_full;
use super::hoist::{CountedStreamConsumer, GuardedOuter};
use super::hoist_emit::{
    rewrite_guarded_outer, splice_node_inputs, splice_node_outputs, splice_one_for_many,
    splice_region_params,
};
use super::hoist_map_match::find_captured_coll_in_branches;
use super::hoist_parfold_emit::{
    alloc_passthrough_branch, emit_binop_in, emit_const_in, emit_gamma_2way,
};
use super::hoist_set::unwrap_fallible_scalar_ty;
use super::hoist_slice::clone_consumer_step_slice;

/// Matched `MapMake`/`SetMake` + `Theta` (bare or `Gamma`-guarded) producer.
pub(super) struct CollBuilderProducer {
    pub(super) region: RegionId,
    pub(super) outer_node: NodeId,
    pub(super) init_make_node: NodeId,
    pub(super) guarded: Option<GuardedOuter>,
    pub(super) prod_theta: NodeId,
    pub(super) prod_body: RegionId,
    pub(super) theta_coll_slot: usize,
    pub(super) mid_val: ValueId,
    pub(super) has_remove: bool,
    pub(super) max_inserts_per_iter: usize,
    pub(super) insert_keys: Vec<ValueId>,
}

/// Specifies what accumulator update to emit at each `MapSet`/`MapRemove` or
/// `SetInsert`/`SetRemove` leaf.
pub(super) enum CollEmitKind<'a> {
    /// M1a / M3a: `MapContains(m, q)` or `SetContains(s, q)` -> single `found: bool`.
    Contains { query: ValueId },
    /// M1b: `MapGet(m, q)` (bare or `ElseHandle`) -> `(found: bool, val: V)`.
    MapGet { query: ValueId, val_fact: EdgeFact },
    /// M2a / M3b: `MapLen(m)` or `SetLen(s)` -> `count: int`.
    CountLen,
    /// M2a / M2b / M3b / M3c: counted stream consumer over keys (`use_val = false`)
    /// or values (`use_val = true`).
    StreamFold {
        consumer: &'a CountedStreamConsumer,
        use_val: bool,
    },
    /// M2a / M2b / M3b / M3c: `ParFold` (`>< op`) over keys or values.
    ParFold {
        op_flag: u8,
        use_val: bool,
        elem_fact: EdgeFact,
    },
}

/// Rewrites `prod` to carry the accumulator(s) required by `kind`, returning the
/// final post-loop accumulator value(s) in `prod.region`.
pub(super) fn rewrite_coll_producer(
    module: &mut ZirModule,
    prod: &CollBuilderProducer,
    kind: &CollEmitKind<'_>,
    new_inits: &[ValueId],
    new_facts: &[EdgeFact],
) -> Option<Vec<ValueId>> {
    let r = &module.regions.as_slice()[prod.prod_body.0 as usize];
    let (old_p, old_out) = (
        r.params[prod.theta_coll_slot],
        r.results[1 + prod.theta_coll_slot],
    );
    let body_accs = splice_region_params(module, prod.prod_body, prod.theta_coll_slot, new_facts)?;
    let body_nexts = rewrite_coll_tree_region(
        module,
        prod.prod_body,
        (old_p, old_out),
        &body_accs,
        new_facts,
        kind,
    )?;
    if let Some(breg) = module.regions.get_mut(prod.prod_body) {
        breg.results = splice_one_for_many(&breg.results, 1 + prod.theta_coll_slot, &body_nexts);
    }
    match prod.guarded {
        Some(ref g) => rewrite_guarded_outer(
            module,
            prod.region,
            prod.prod_theta,
            prod.theta_coll_slot,
            GuardedOuter { ..*g },
            new_inits,
            new_facts,
        ),
        None => {
            splice_node_inputs(module, prod.prod_theta, prod.theta_coll_slot, new_inits);
            Some(splice_node_outputs(
                module,
                prod.region,
                prod.prod_theta,
                prod.theta_coll_slot,
                new_facts,
            ))
        }
    }
}

fn rewrite_coll_tree_region(
    module: &mut ZirModule,
    cur_rid: RegionId,
    (old_in, old_out): (ValueId, ValueId),
    cur_accs: &[ValueId],
    new_facts: &[EdgeFact],
    kind: &CollEmitKind<'_>,
) -> Option<Vec<ValueId>> {
    if old_in == old_out {
        return Some(cur_accs.to_vec());
    }
    let ValueOrigin::NodeOutput { node, index } = module.values.get(old_out)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(
            op @ (PrimOp::MapSet | PrimOp::MapRemove | PrimOp::SetInsert | PrimOp::SetRemove),
        ) => {
            let ins = module.node_inputs(node).unwrap_or(&[]).to_vec();
            let prev_accs = rewrite_coll_tree_region(
                module,
                cur_rid,
                (old_in, ins[0]),
                cur_accs,
                new_facts,
                kind,
            )?;
            splice_coll_op_node(module, cur_rid, node, op, &ins, &prev_accs, kind)
        }
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let fwd = module.node_inputs(node).unwrap_or(&[])[1..].to_vec();
            let is_coll = |v: ValueId| {
                matches!(
                    module.edge_fact(v).map(|f| &f.ty),
                    Some(ZirType::Map(_, _) | ZirType::Set(_))
                )
            };
            let fwd_idx = fwd.iter().position(|&v| v == old_in || is_coll(v));
            let base_in = match fwd_idx {
                Some(fi) => fwd[fi],
                None => find_captured_coll_in_branches(module, brs[0], brs[1], old_in)?,
            };
            let base_accs = if base_in == old_in {
                cur_accs.to_vec()
            } else {
                rewrite_coll_tree_region(
                    module,
                    cur_rid,
                    (old_in, base_in),
                    cur_accs,
                    new_facts,
                    kind,
                )?
            };
            let g_out_idx = index as usize;
            for br in brs {
                let (b_old_in, b_old_out, br_accs) = if let Some(fi) = fwd_idx {
                    let breg = &module.regions.as_slice()[br.0 as usize];
                    let pair = (breg.params[fi], breg.results[g_out_idx]);
                    (
                        pair.0,
                        pair.1,
                        splice_region_params(module, br, fi, new_facts)?,
                    )
                } else {
                    let b_out = module.regions.as_slice()[br.0 as usize].results[g_out_idx];
                    (base_in, b_out, base_accs.clone())
                };
                let br_nexts = rewrite_coll_tree_region(
                    module,
                    br,
                    (b_old_in, b_old_out),
                    &br_accs,
                    new_facts,
                    kind,
                )?;
                if let Some(breg) = module.regions.get_mut(br) {
                    breg.results = splice_one_for_many(&breg.results, g_out_idx, &br_nexts);
                }
            }
            if let Some(fi) = fwd_idx {
                splice_node_inputs(module, node, 1 + fi, &base_accs);
            }
            Some(splice_node_outputs(
                module, cur_rid, node, g_out_idx, new_facts,
            ))
        }
        _ => None,
    }
}

fn splice_coll_op_node(
    module: &mut ZirModule,
    cur_rid: RegionId,
    op_nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    prev_accs: &[ValueId],
    kind: &CollEmitKind<'_>,
) -> Option<Vec<ValueId>> {
    let orig_nodes = module
        .regions
        .get(cur_rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut rebuilt = Vec::with_capacity(orig_nodes.len() + 6);
    let mut out_nexts = Vec::new();
    for nid in orig_nodes {
        if nid != op_nid {
            rebuilt.push(nid);
            continue;
        }
        let (step_nodes, next_vals) = emit_coll_step(module, cur_rid, op, ins, prev_accs, kind)?;
        rebuilt.extend(step_nodes);
        out_nexts = next_vals;
    }
    if let Some(reg) = module.regions.get_mut(cur_rid) {
        reg.nodes = rebuilt;
    }
    Some(out_nexts)
}

fn emit_coll_step(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    prev: &[ValueId],
    kind: &CollEmitKind<'_>,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let key = ins[1];
    let is_remove = matches!(op, PrimOp::MapRemove | PrimOp::SetRemove);
    match kind {
        CollEmitKind::Contains { query } => {
            let found = prev[0];
            if is_remove {
                let (n1, neq) = emit_binop_in(module, rid, PrimOp::Ne, key, *query, ZirType::Bool);
                let (n2, nf) = emit_binop_in(module, rid, PrimOp::And, found, neq, ZirType::Bool);
                Some((vec![n1, n2], vec![nf]))
            } else {
                let (n1, eq) = emit_binop_in(module, rid, PrimOp::Eq, key, *query, ZirType::Bool);
                let (n2, nf) = emit_binop_in(module, rid, PrimOp::Or, found, eq, ZirType::Bool);
                Some((vec![n1, n2], vec![nf]))
            }
        }
        CollEmitKind::MapGet { query, val_fact } => {
            let (found, cur_val) = (prev[0], prev[1]);
            if is_remove {
                let (n1, neq) = emit_binop_in(module, rid, PrimOp::Ne, key, *query, ZirType::Bool);
                let (n2, nf) = emit_binop_in(module, rid, PrimOp::And, found, neq, ZirType::Bool);
                Some((vec![n1, n2], vec![nf, cur_val]))
            } else {
                let val = ins[2];
                let (n1, eq) = emit_binop_in(module, rid, PrimOp::Eq, key, *query, ZirType::Bool);
                let (n2, nf) = emit_binop_in(module, rid, PrimOp::Or, found, eq, ZirType::Bool);
                let br_f = alloc_passthrough_branch(module, &[cur_val]);
                let br_t = alloc_passthrough_branch(module, &[val]);
                let (g_nid, gouts) = emit_gamma_2way(
                    module,
                    rid,
                    eq,
                    &[],
                    br_f,
                    br_t,
                    std::slice::from_ref(val_fact),
                );
                Some((vec![n1, n2, g_nid], vec![nf, gouts[0]]))
            }
        }
        CollEmitKind::CountLen => {
            let cnt = prev[0];
            let (c1_n, c1_v) =
                emit_const_in(module, rid, ConstVal::Int(Int::from(1)), ZirType::Int);
            let (add_n, nc) = emit_binop_in(module, rid, PrimOp::Add, cnt, c1_v, ZirType::Int);
            Some((vec![c1_n, add_n], vec![nc]))
        }
        CollEmitKind::StreamFold { consumer, use_val } => {
            let elem = if *use_val { ins[2] } else { key };
            clone_consumer_step_slice(module, rid, consumer, elem, prev, None)
        }
        CollEmitKind::ParFold {
            op_flag,
            use_val,
            elem_fact,
        } => {
            let elem = if *use_val { ins[2] } else { key };
            emit_parfold_step(module, rid, *op_flag, elem, prev, elem_fact)
        }
    }
}

fn emit_parfold_step(
    module: &mut ZirModule,
    rid: RegionId,
    op_flag: u8,
    elem: ValueId,
    prev: &[ValueId],
    elem_fact: &EdgeFact,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let (has_any, cur_acc) = (prev[0], prev[1]);
    let mut nodes = Vec::with_capacity(4);
    let combined = match op_flag {
        pf_op::ADD
        | pf_op::MUL
        | pf_op::BIT_AND
        | pf_op::BIT_OR
        | pf_op::BIT_XOR
        | pf_op::AND
        | pf_op::OR => {
            let prim = match op_flag {
                pf_op::ADD => PrimOp::Add,
                pf_op::MUL => PrimOp::Mul,
                pf_op::BIT_AND => PrimOp::BitAnd,
                pf_op::BIT_OR => PrimOp::BitOr,
                pf_op::BIT_XOR => PrimOp::BitXor,
                pf_op::AND => PrimOp::And,
                _ => PrimOp::Or,
            };
            let sty = unwrap_fallible_scalar_ty(&elem_fact.ty).clone();
            let (n, v) = emit_binop_in(module, rid, prim, cur_acc, elem, sty);
            nodes.push(n);
            v
        }
        pf_op::MIN | pf_op::MAX => {
            let cmp = if op_flag == pf_op::MIN {
                PrimOp::Lt
            } else {
                PrimOp::Gt
            };
            let (cn, cv) = emit_binop_in(module, rid, cmp, cur_acc, elem, ZirType::Bool);
            nodes.push(cn);
            let br_f = alloc_passthrough_branch(module, &[elem]);
            let br_t = alloc_passthrough_branch(module, &[cur_acc]);
            let (gn, gouts) = emit_gamma_2way(
                module,
                rid,
                cv,
                &[],
                br_f,
                br_t,
                std::slice::from_ref(elem_fact),
            );
            nodes.push(gn);
            gouts[0]
        }
        _ => return None,
    };
    let (tr_n, tr_v) = emit_const_in(module, rid, ConstVal::Bool(true), ZirType::Bool);
    let br_f = alloc_passthrough_branch(module, &[elem]);
    let br_t = alloc_passthrough_branch(module, &[combined]);
    let (sel_n, sel_outs) = emit_gamma_2way(
        module,
        rid,
        has_any,
        &[],
        br_f,
        br_t,
        std::slice::from_ref(elem_fact),
    );
    nodes.extend([tr_n, sel_n]);
    Some((nodes, vec![tr_v, sel_outs[0]]))
}

/// Emits `Gamma(found, [br_false -> cloned(handler_reg), br_true -> final_val])`.
pub(super) fn emit_post_else_gamma(
    module: &mut ZirModule,
    rid: RegionId,
    found: ValueId,
    final_val: ValueId,
    handler_reg: RegionId,
    out_fact: EdgeFact,
) -> Option<(NodeId, ValueId)> {
    let br_f = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let (cloned_nodes, h_results) =
        clone_region_nodes_full(module, handler_reg, br_f, false, &[], &mut val_map)?;
    let fallback_v = h_results[0];
    if let Some(r) = module.regions.get_mut(br_f) {
        r.nodes = cloned_nodes;
        r.results = vec![fallback_v];
    }
    let br_t = alloc_passthrough_branch(module, &[final_val]);
    let (nid, outs) = emit_gamma_2way(module, rid, found, &[], br_f, br_t, &[out_fact]);
    Some((nid, outs[0]))
}

/// Emits `Gamma(found, [br_false -> Const(Atom(nf)), br_true -> final_val])`
/// for bare `MapGet` without `ElseHandle`.
pub(super) fn emit_post_atom_gamma(
    module: &mut ZirModule,
    rid: RegionId,
    found: ValueId,
    final_val: ValueId,
    not_found_sym: SymId,
    out_fact: EdgeFact,
) -> (NodeId, ValueId) {
    let br_f = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let (atom_n, atom_v) = emit_const_in(
        module,
        br_f,
        ConstVal::Atom(not_found_sym),
        ZirType::Atom(Some(not_found_sym)),
    );
    if let Some(r) = module.regions.get_mut(br_f) {
        r.nodes.push(atom_n);
        r.results.push(atom_v);
    }
    let br_t = alloc_passthrough_branch(module, &[final_val]);
    let (nid, outs) = emit_gamma_2way(module, rid, found, &[], br_f, br_t, &[out_fact]);
    (nid, outs[0])
}

/// Emits a typed zero constant in `rid` for scalar types (`Int`, `F64`, `Bool`).
/// Inserts `pre_nodes` at the start of `rid`, deletes `dead_nodes`, appends
/// `post_nodes` right after `after_node`, and applies `subst` across `root`.
pub(super) fn finalize_coll_rewrite(
    module: &mut ZirModule,
    regs: (RegionId, RegionId),
    after_node: NodeId,
    pre_nodes: &[NodeId],
    post_nodes: &[NodeId],
    dead_nodes: &FastHashSet<NodeId>,
    subst: &FastHashMap<ValueId, ValueId>,
) {
    let (root, rid) = regs;
    if let Some(reg) = module.regions.get_mut(rid) {
        let mut rebuilt = Vec::with_capacity(reg.nodes.len() + pre_nodes.len() + post_nodes.len());
        rebuilt.extend_from_slice(pre_nodes);
        for &n in &reg.nodes {
            if dead_nodes.contains(&n) {
                continue;
            }
            rebuilt.push(n);
            if n == after_node {
                rebuilt.extend_from_slice(post_nodes);
            }
        }
        reg.nodes = rebuilt;
    }
    apply_subst_in_region_tree(module, root, subst);
}

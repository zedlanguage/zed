//! Shared RVSDG node emitters and `ParFold` + `Discard`/`Reindex` push-tree
//! splicer backing [`super::hoist_parfold`] and [`super::hoist_zip`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::{alloc_value_pub, apply_subst_in_region_tree};

use super::clone::{
    clone_region_nodes_full, const_bool_of, push_value_slice, sanitize_cloned_fact,
};
use super::hoist::ArrayPushProducer;
use super::hoist_emit::{
    rewrite_guarded_outer, splice_node_inputs, splice_node_outputs, splice_one_for_many,
    splice_region_params,
};
use super::hoist_parfold::{ChainStage, ParFoldChain};

pub(super) fn emit_const_in(
    module: &mut ZirModule,
    rid: RegionId,
    cv: ConstVal,
    ty: ZirType,
) -> (NodeId, ValueId) {
    let cid = module.consts.push(cv);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value_pub(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: next_nid,
            index: 0,
        },
        None,
        EdgeFact::typed(ty),
    );
    let out_span = push_value_slice(module, &[vid]);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: out_span,
    });
    module.node_spans.push(Span::synthetic());
    (nid, vid)
}

pub(super) fn emit_binop_in(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
    ty: ZirType,
) -> (NodeId, ValueId) {
    let in_span = push_value_slice(module, &[lhs, rhs]);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value_pub(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: next_nid,
            index: 0,
        },
        None,
        EdgeFact::typed(ty),
    );
    let out_span = push_value_slice(module, &[vid]);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Prim(op),
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(Span::synthetic());
    (nid, vid)
}

pub(super) fn emit_gamma_2way(
    module: &mut ZirModule,
    rid: RegionId,
    pred: ValueId,
    fwds: &[ValueId],
    br_false: RegionId,
    br_true: RegionId,
    out_facts: &[EdgeFact],
) -> (NodeId, Vec<ValueId>) {
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(&[br_false, br_true]);
    let mut g_ins = Vec::with_capacity(1 + fwds.len());
    g_ins.push(pred);
    g_ins.extend_from_slice(fwds);
    let in_span = push_value_slice(module, &g_ins);
    let next_nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let outs: Vec<ValueId> = out_facts
        .iter()
        .enumerate()
        .map(|(i, f)| {
            alloc_value_pub(
                module,
                rid,
                ValueOrigin::NodeOutput {
                    node: next_nid,
                    index: u32::try_from(i).unwrap_or(0),
                },
                None,
                f.clone(),
            )
        })
        .collect();
    let out_span = push_value_slice(module, &outs);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Gamma {
            branches: IdSpan::new(br_start, 2),
        },
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(Span::synthetic());
    (nid, outs)
}

pub(super) fn alloc_passthrough_branch(module: &mut ZirModule, results: &[ValueId]) -> RegionId {
    module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: results.to_vec(),
    })
}

fn emit_combine_step(
    module: &mut ZirModule,
    rid: RegionId,
    chain: &ParFoldChain,
    cur_accs: &[ValueId],
    elem: ValueId,
    out_nodes: &mut Vec<NodeId>,
) -> Option<Vec<ValueId>> {
    let acc = cur_accs[0];
    let combined = match chain.op {
        pf_op::ADD
        | pf_op::MUL
        | pf_op::BIT_AND
        | pf_op::BIT_OR
        | pf_op::BIT_XOR
        | pf_op::AND
        | pf_op::OR => {
            let prim = match chain.op {
                pf_op::ADD => PrimOp::Add,
                pf_op::MUL => PrimOp::Mul,
                pf_op::BIT_AND => PrimOp::BitAnd,
                pf_op::BIT_OR => PrimOp::BitOr,
                pf_op::BIT_XOR => PrimOp::BitXor,
                pf_op::AND => PrimOp::And,
                _ => PrimOp::Or,
            };
            let (n, v) = emit_binop_in(module, rid, prim, acc, elem, chain.elem_ty.clone());
            out_nodes.push(n);
            v
        }
        pf_op::MIN | pf_op::MAX => {
            let cmp = if chain.op == pf_op::MIN {
                PrimOp::Lt
            } else {
                PrimOp::Gt
            };
            let (cn, cv) = emit_binop_in(module, rid, cmp, acc, elem, ZirType::Bool);
            out_nodes.push(cn);
            let br_f = alloc_passthrough_branch(module, &[elem]);
            let br_t = alloc_passthrough_branch(module, &[acc]);
            let (gn, gouts) = emit_gamma_2way(
                module,
                rid,
                cv,
                &[],
                br_f,
                br_t,
                &[EdgeFact::typed(chain.elem_ty.clone())],
            );
            out_nodes.push(gn);
            gouts[0]
        }
        _ => return None,
    };
    if !chain.needs_seen {
        return Some(vec![combined]);
    }
    let seen = cur_accs[1];
    let br_f = alloc_passthrough_branch(module, &[elem]);
    let br_t = alloc_passthrough_branch(module, &[combined]);
    let (gn, gouts) = emit_gamma_2way(
        module,
        rid,
        seen,
        &[],
        br_f,
        br_t,
        &[EdgeFact::typed(chain.elem_ty.clone())],
    );
    let (tn, tv) = emit_const_in(module, rid, ConstVal::Bool(true), ZirType::Bool);
    out_nodes.extend([gn, tn]);
    Some(vec![gouts[0], tv])
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursively emits chained Discard/Reindex stages ending in ParFold accumulator update"
)]
fn emit_stage_chain_step(
    module: &mut ZirModule,
    rid: RegionId,
    stages: &[ChainStage],
    chain: &ParFoldChain,
    elem: ValueId,
    cur_accs: &[ValueId],
    new_facts: &[EdgeFact],
    out_nodes: &mut Vec<NodeId>,
) -> Option<Vec<ValueId>> {
    let Some((&first, rest)) = stages.split_first() else {
        return emit_combine_step(module, rid, chain, cur_accs, elem, out_nodes);
    };
    let (lam_body, is_filter) = match first {
        ChainStage::Map(b) => (b, false),
        ChainStage::Filter(b) => (b, true),
    };
    let (nodes, out_v) = module
        .regions
        .get(lam_body)
        .and_then(|r| r.params.first().copied())
        .and_then(|p0| {
            let mut vmap: FastHashMap<ValueId, ValueId> = [(p0, elem)].into_iter().collect();
            clone_region_nodes_full(module, lam_body, rid, false, &[], &mut vmap)
                .and_then(|(ns, rs)| rs.first().copied().map(|v| (ns, v)))
        })?;
    out_nodes.extend(nodes);
    if !is_filter {
        return emit_stage_chain_step(
            module, rid, rest, chain, out_v, cur_accs, new_facts, out_nodes,
        );
    }
    if let Some(b) = const_bool_of(module, out_v) {
        return if b {
            emit_stage_chain_step(
                module, rid, rest, chain, elem, cur_accs, new_facts, out_nodes,
            )
        } else {
            Some(cur_accs.to_vec())
        };
    }
    let br_f = alloc_passthrough_branch(module, cur_accs);
    let br_t = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut t_nodes = Vec::new();
    let t_next = emit_stage_chain_step(
        module,
        br_t,
        rest,
        chain,
        elem,
        cur_accs,
        new_facts,
        &mut t_nodes,
    )?;
    if let Some(tr) = module.regions.get_mut(br_t) {
        tr.nodes = t_nodes;
        tr.results = t_next;
    }
    let (gn, gouts) = emit_gamma_2way(module, rid, out_v, &[], br_f, br_t, new_facts);
    out_nodes.push(gn);
    Some(gouts)
}

fn rewrite_parfold_push_node(
    module: &mut ZirModule,
    cur_rid: RegionId,
    node: NodeId,
    cur_accs: &[ValueId],
    new_facts: &[EdgeFact],
    chain: &ParFoldChain,
) -> Option<Vec<ValueId>> {
    let elem = module.node_inputs(node).and_then(|i| i.get(1).copied())?;
    let orig = module.regions.get(cur_rid)?.nodes.clone();
    let mut rebuilt = Vec::with_capacity(orig.len() + 8);
    let mut next_accs = None;
    for nid in orig {
        if nid != node {
            rebuilt.push(nid);
        } else {
            next_accs = emit_stage_chain_step(
                module,
                cur_rid,
                &chain.stages,
                chain,
                elem,
                cur_accs,
                new_facts,
                &mut rebuilt,
            );
        }
    }
    if let Some(reg) = module.regions.get_mut(cur_rid) {
        reg.nodes = rebuilt;
    }
    next_accs
}

fn rewrite_parfold_push_tree(
    module: &mut ZirModule,
    cur_rid: RegionId,
    (old_arr_in, old_arr_out): (ValueId, ValueId),
    cur_accs: &[ValueId],
    new_facts: &[EdgeFact],
    chain: &ParFoldChain,
) -> Option<Vec<ValueId>> {
    if old_arr_in == old_arr_out {
        return Some(cur_accs.to_vec());
    }
    let Some(ValueOrigin::NodeOutput { node, index }) =
        module.values.get(old_arr_out).map(|d| d.origin)
    else {
        return None;
    };
    match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArrayPush)) => {
            rewrite_parfold_push_node(module, cur_rid, node, cur_accs, new_facts, chain)
        }
        Some(NodeKind::Gamma { branches }) => {
            let brs: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let fwd_idx = module
                .node_inputs(node)
                .and_then(|i| i.get(1..))
                .and_then(|s| s.iter().position(|&v| v == old_arr_in));
            let g_out_idx = index as usize;
            for br in brs {
                let (b_in, b_out, br_accs) = if let Some(fi) = fwd_idx {
                    let (p, o) = module
                        .regions
                        .get(br)
                        .and_then(|r| r.params.get(fi).zip(r.results.get(g_out_idx)))
                        .map(|(&p, &o)| (p, o))?;
                    (p, o, splice_region_params(module, br, fi, new_facts)?)
                } else {
                    let o = *module.regions.get(br)?.results.get(g_out_idx)?;
                    (old_arr_in, o, cur_accs.to_vec())
                };
                let br_nexts = rewrite_parfold_push_tree(
                    module,
                    br,
                    (b_in, b_out),
                    &br_accs,
                    new_facts,
                    chain,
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

fn build_parfold_inits(
    module: &mut ZirModule,
    prod_region: RegionId,
    chain: &ParFoldChain,
) -> (Vec<ValueId>, Vec<EdgeFact>) {
    let acc_fact = sanitize_cloned_fact(Some(&EdgeFact::typed(chain.elem_ty.clone())));
    let (init_n, init_v) = emit_const_in(
        module,
        prod_region,
        chain.empty_const.clone(),
        chain.elem_ty.clone(),
    );
    let (mut inits, mut facts, mut pre) = (vec![init_v], vec![acc_fact], vec![init_n]);
    if chain.needs_seen {
        let (sn, sv) = emit_const_in(module, prod_region, ConstVal::Bool(false), ZirType::Bool);
        inits.push(sv);
        facts.push(EdgeFact::typed(ZirType::Bool));
        pre.push(sn);
    }
    if let Some(reg) = module.regions.get_mut(prod_region) {
        for &pn in pre.iter().rev() {
            reg.nodes.insert(0, pn);
        }
    }
    (inits, facts)
}

pub(super) fn rewrite_producer_with_parfold(
    module: &mut ZirModule,
    root: RegionId,
    prod: ArrayPushProducer,
    chain: &ParFoldChain,
) -> bool {
    try_rewrite_parfold(module, root, prod, chain).is_some()
}

fn try_rewrite_parfold(
    module: &mut ZirModule,
    root: RegionId,
    prod: ArrayPushProducer,
    chain: &ParFoldChain,
) -> Option<()> {
    let (new_inits, new_facts) = build_parfold_inits(module, prod.region, chain);
    let (old_arr_p, old_arr_out) = module
        .regions
        .get(prod.prod_body)
        .and_then(|r| {
            r.params
                .get(prod.theta_arr_slot)
                .zip(r.results.get(1 + prod.theta_arr_slot))
        })
        .map(|(&p, &o)| (p, o))?;
    let body_nexts = splice_region_params(module, prod.prod_body, prod.theta_arr_slot, &new_facts)
        .and_then(|body_accs| {
            rewrite_parfold_push_tree(
                module,
                prod.prod_body,
                (old_arr_p, old_arr_out),
                &body_accs,
                &new_facts,
                chain,
            )
        })?;
    if let Some(breg_mut) = module.regions.get_mut(prod.prod_body) {
        breg_mut.results =
            splice_one_for_many(&breg_mut.results, 1 + prod.theta_arr_slot, &body_nexts);
    }
    let final_outs = match prod.guarded {
        Some(g) => rewrite_guarded_outer(
            module,
            prod.region,
            prod.prod_theta,
            prod.theta_arr_slot,
            g,
            &new_inits,
            &new_facts,
        )?,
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
    let mut dead = chain.dead_nodes.clone();
    dead.insert(prod.init_arr_node);
    if let Some(reg) = module.regions.get_mut(prod.region) {
        reg.nodes.retain(|n| !dead.contains(n));
    }
    let subst: FastHashMap<ValueId, ValueId> =
        [(chain.terminal_out, final_outs[0])].into_iter().collect();
    apply_subst_in_region_tree(module, root, &subst);
    Some(())
}

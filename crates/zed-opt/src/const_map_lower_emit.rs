//! Zero-allocation constant-map `Gamma` decision-chain emission and dead constant-map
//! producer elimination helpers for [`crate::const_map_lower`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, RegionKind, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::const_map_lower::{
    ConstMapLowerReport, extract_map_make_entries, replace_node_with_const,
};
use crate::wave_o8_util::{alloc_value, collect_used_values_in_region_tree, push_value_pool};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ConstKey {
    Int(Int),
    Bool(bool),
    Atom(SymId),
    Str(String),
}

impl ConstKey {
    pub(crate) fn from_const_val(val: &ConstVal) -> Option<Self> {
        match val {
            ConstVal::Int(n) => Some(Self::Int(n.clone())),
            ConstVal::Bool(b) => Some(Self::Bool(*b)),
            ConstVal::Atom(sym) => Some(Self::Atom(*sym)),
            ConstVal::Str(s) => Some(Self::Str(s.clone())),
            ConstVal::Unit
            | ConstVal::Rat(_)
            | ConstVal::F64(_)
            | ConstVal::F32(_)
            | ConstVal::Bytes(_) => None,
        }
    }
}

pub(crate) type ConstMapEntries = Vec<(ConstKey, ConstId)>;

fn push_node_with_span(module: &mut ZirModule, node: Node, span: Span) -> NodeId {
    let nid = module.nodes.push(node);
    module.node_spans.push(span);
    nid
}

fn emit_const_node(
    module: &mut ZirModule,
    rid: RegionId,
    cid: ConstId,
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        fact,
    );
    let outputs = push_value_pool(module, &[vid]);
    let actual_nid = push_node_with_span(
        module,
        Node {
            region: rid,
            kind: NodeKind::Const(cid),
            inputs: IdSpan::EMPTY,
            outputs,
        },
        span,
    );
    (actual_nid, vid)
}

fn emit_key_pred(
    module: &mut ZirModule,
    rid: RegionId,
    key_vid: ValueId,
    key: &ConstKey,
    span: Span,
) -> (Vec<NodeId>, ValueId) {
    match key {
        ConstKey::Atom(sym) => {
            let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
            let cond_vid = alloc_value(
                module,
                rid,
                ValueOrigin::NodeOutput {
                    node: nid,
                    index: 0,
                },
                EdgeFact::typed(ZirType::Bool),
            );
            let inputs = push_value_pool(module, &[key_vid]);
            let outputs = push_value_pool(module, &[cond_vid]);
            let actual = push_node_with_span(
                module,
                Node {
                    region: rid,
                    kind: NodeKind::Prim(PrimOp::AtomIs(*sym)),
                    inputs,
                    outputs,
                },
                span,
            );
            (vec![actual], cond_vid)
        }
        ConstKey::Int(_) | ConstKey::Bool(_) | ConstKey::Str(_) => {
            let (cval, cty) = if let ConstKey::Int(n) = key {
                (ConstVal::Int(n.clone()), ZirType::Int)
            } else if let ConstKey::Bool(b) = key {
                (ConstVal::Bool(*b), ZirType::Bool)
            } else if let ConstKey::Str(s) = key {
                (ConstVal::Str(s.clone()), ZirType::Str)
            } else {
                (ConstVal::Unit, ZirType::Unit)
            };
            let k_cid = module.consts.push(cval);
            let (kc_nid, kc_vid) = emit_const_node(module, rid, k_cid, EdgeFact::typed(cty), span);
            let eq_nid_est = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
            let cond_vid = alloc_value(
                module,
                rid,
                ValueOrigin::NodeOutput {
                    node: eq_nid_est,
                    index: 0,
                },
                EdgeFact::typed(ZirType::Bool),
            );
            let inputs = push_value_pool(module, &[key_vid, kc_vid]);
            let outputs = push_value_pool(module, &[cond_vid]);
            let eq_nid = push_node_with_span(
                module,
                Node {
                    region: rid,
                    kind: NodeKind::Prim(PrimOp::Eq),
                    inputs,
                    outputs,
                },
                span,
            );
            (vec![kc_nid, eq_nid], cond_vid)
        }
    }
}

fn push_region_pool(module: &mut ZirModule, regs: &[RegionId]) -> IdSpan {
    let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(regs.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(regs);
    IdSpan::new(start, len)
}

fn make_const_branch_region(
    module: &mut ZirModule,
    key_fact: Option<&EdgeFact>,
    val_cid: ConstId,
    out_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let rid = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    if let Some(kf) = key_fact {
        let p = alloc_value(
            module,
            rid,
            ValueOrigin::RegionParam {
                region: rid,
                index: 0,
            },
            kf.clone(),
        );
        if let Some(reg) = module.regions.get_mut(rid) {
            reg.params.push(p);
        }
    }
    let (cnid, cvid) = emit_const_node(module, rid, val_cid, out_fact.clone(), span);
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes.push(cnid);
        reg.results.push(cvid);
    }
    rid
}

#[expect(
    clippy::too_many_arguments,
    reason = "pass state and region lowering context"
)]
pub(crate) fn lower_to_gamma_chain(
    module: &mut ZirModule,
    root_rid: RegionId,
    root_nid: NodeId,
    root_key_vid: ValueId,
    out_fact: &EdgeFact,
    steps: &[(ConstKey, ConstId)],
    default_cid: ConstId,
    root_prefix_nodes: &mut Vec<NodeId>,
) {
    let span = module
        .node_spans
        .get(root_nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let key_fact = module
        .edge_fact(root_key_vid)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let mut cur_rid = root_rid;
    let mut cur_key_vid = root_key_vid;

    for (idx, (key, val_cid)) in steps.iter().enumerate() {
        let is_last = idx + 1 == steps.len();
        let (pred_nids, cond_vid) = emit_key_pred(module, cur_rid, cur_key_vid, key, span);
        let fwd_fact = (!is_last).then_some(&key_fact);
        let then_rid = make_const_branch_region(module, fwd_fact, *val_cid, out_fact, span);
        let (else_rid, next_key_vid) = make_else_branch_region(
            module,
            is_last,
            default_cid,
            &key_fact,
            out_fact,
            cur_key_vid,
            span,
        );
        let branches = push_region_pool(module, &[else_rid, then_rid]);
        let g_inputs = if is_last {
            push_value_pool(module, &[cond_vid])
        } else {
            push_value_pool(module, &[cond_vid, cur_key_vid])
        };
        if idx == 0 {
            root_prefix_nodes.extend(pred_nids);
            if let Some(node) = module.nodes.get_mut(root_nid) {
                node.kind = NodeKind::Gamma { branches };
                node.inputs = g_inputs;
            }
        } else {
            emit_nested_gamma(
                module, cur_rid, pred_nids, branches, g_inputs, out_fact, span,
            );
        }
        cur_rid = else_rid;
        cur_key_vid = next_key_vid;
    }
}

fn make_else_branch_region(
    module: &mut ZirModule,
    is_last: bool,
    default_cid: ConstId,
    key_fact: &EdgeFact,
    out_fact: &EdgeFact,
    cur_key_vid: ValueId,
    span: Span,
) -> (RegionId, ValueId) {
    if is_last {
        let er = make_const_branch_region(module, None, default_cid, out_fact, span);
        return (er, cur_key_vid);
    }
    let er = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let nk = alloc_value(
        module,
        er,
        ValueOrigin::RegionParam {
            region: er,
            index: 0,
        },
        key_fact.clone(),
    );
    if let Some(reg) = module.regions.get_mut(er) {
        reg.params.push(nk);
    }
    (er, nk)
}

fn emit_nested_gamma(
    module: &mut ZirModule,
    cur_rid: RegionId,
    pred_nids: Vec<NodeId>,
    branches: IdSpan,
    g_inputs: IdSpan,
    out_fact: &EdgeFact,
    span: Span,
) {
    let g_nid_est = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let g_out = alloc_value(
        module,
        cur_rid,
        ValueOrigin::NodeOutput {
            node: g_nid_est,
            index: 0,
        },
        out_fact.clone(),
    );
    let g_outputs = push_value_pool(module, &[g_out]);
    let g_nid = push_node_with_span(
        module,
        Node {
            region: cur_rid,
            kind: NodeKind::Gamma { branches },
            inputs: g_inputs,
            outputs: g_outputs,
        },
        span,
    );
    if let Some(reg) = module.regions.get_mut(cur_rid) {
        reg.nodes.extend(pred_nids);
        reg.nodes.push(g_nid);
        reg.results.push(g_out);
    }
}

fn is_const_map_producer(
    module: &ZirModule,
    nid: NodeId,
    const_map_funcs: &[Option<ConstMapEntries>],
) -> bool {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::MapMake)) => extract_map_make_entries(module, nid).is_some(),
        Some(NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        }) => {
            module.node_inputs(nid).is_some_and(<[ValueId]>::is_empty)
                && const_map_funcs
                    .get(fid.index())
                    .is_some_and(Option::is_some)
        }
        _ => false,
    }
}

pub(crate) fn eliminate_dead_const_maps_in_region(
    module: &mut ZirModule,
    rid: RegionId,
    const_map_funcs: &[Option<ConstMapEntries>],
    report: &mut ConstMapLowerReport,
) {
    let orig_nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let used = collect_used_values_in_region_tree(module, rid);
    let mut unit_cid: Option<ConstId> = None;
    for nid in orig_nodes {
        let dead_out = if is_const_map_producer(module, nid, const_map_funcs) {
            module
                .node_outputs(nid)
                .and_then(|outs| outs.first().copied())
                .filter(|m_vid| !used.contains(m_vid))
        } else {
            None
        };
        if let Some(m_vid) = dead_out {
            let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
            replace_node_with_const(module, nid, cid);
            module.edge_facts[m_vid.index()] = EdgeFact::typed(ZirType::Unit);
            report.dead_maps_eliminated += 1;
        }
    }
}

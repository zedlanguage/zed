//! ZIR node emission, tag-test folding, and guarded-use rewriting for [`super`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::{
    alloc_value, push_value_pool, rewrite_uses_in_region_tree, rewrite_uses_map_in_region_tree,
    value_used_in_region_tree,
};

use super::analyze::{
    ScalarAtomUnion, TagTestKind, UnionUsePlan, const_or_typed_atom, is_known_scalar,
};

/// Emits a new node in `region` reusing an existing output [`ValueId`].
pub(crate) fn emit_node_with_existing_output(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_v: ValueId,
    span: Span,
) -> NodeId {
    let (in_span, out_span) = (
        push_value_pool(module, inputs),
        push_value_pool(module, &[out_v]),
    );
    let pushed = module.nodes.push(Node {
        region,
        kind,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    if let Some(def) = module.values.get_mut(out_v) {
        def.region = region;
        def.origin = ValueOrigin::NodeOutput {
            node: pushed,
            index: 0,
        };
    }
    pushed
}

/// Emits a fresh single-output node in `region`, returning `(NodeId, ValueId)`.
pub(crate) fn emit_single_output_node(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let out_v = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        out_fact,
    );
    (
        emit_node_with_existing_output(module, region, kind, inputs, out_v, span),
        out_v,
    )
}

/// Emits a constant node in `region` and appends it to `out_nodes`.
pub(crate) fn emit_const(
    module: &mut ZirModule,
    region: RegionId,
    val: ConstVal,
    fact: EdgeFact,
    span: Span,
    out_nodes: &mut Vec<NodeId>,
) -> ValueId {
    let cid = module.consts.push(val);
    let (nid, vid) = emit_single_output_node(module, region, NodeKind::Const(cid), &[], fact, span);
    out_nodes.push(nid);
    vid
}

fn create_const_gamma_branch(
    module: &mut ZirModule,
    val: ConstVal,
    fact: EdgeFact,
    span: Span,
) -> RegionId {
    let rid = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut nodes = Vec::new();
    let v = emit_const(module, rid, val, fact, span, &mut nodes);
    if let Some(r) = module.regions.get_mut(rid) {
        r.nodes = nodes;
        r.results = vec![v];
    }
    rid
}

fn create_fwd_gamma_branch(module: &mut ZirModule, val: ValueId) -> RegionId {
    module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: vec![val],
    })
}

fn push_region_pool(module: &mut ZirModule, brs: &[RegionId]) -> IdSpan {
    let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(brs);
    IdSpan {
        start,
        len: u32::try_from(brs.len()).unwrap_or(u32::MAX),
    }
}

/// Decomposes an entry value `init_val` into `(has_val: bool, payload: scalar)`
/// in `region`, returning `(has_val, payload, emitted_nodes)`.
pub(crate) fn emit_decompose_entry(
    module: &mut ZirModule,
    region: RegionId,
    init_val: ValueId,
    union: ScalarAtomUnion,
    scalar_fact: &EdgeFact,
    span: Span,
) -> (ValueId, ValueId, Vec<NodeId>) {
    let mut nodes = Vec::new();
    if const_or_typed_atom(module, unwrap_gamma_const_param(module, init_val)) == Some(union.atom) {
        let has_v = emit_const(
            module,
            region,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            span,
            &mut nodes,
        );
        let (dc, _) = union.scalar.dummy_const();
        let pay_v = emit_const(module, region, dc, scalar_fact.clone(), span, &mut nodes);
        return (has_v, pay_v, nodes);
    }
    if is_known_scalar(module, init_val, union.scalar) {
        let has_v = emit_const(
            module,
            region,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            span,
            &mut nodes,
        );
        return (has_v, init_val, nodes);
    }
    let (is_nid, is_v) = emit_single_output_node(
        module,
        region,
        NodeKind::Prim(PrimOp::AtomIs(union.atom)),
        &[init_val],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    nodes.push(is_nid);
    let (has_nid, has_v) = emit_single_output_node(
        module,
        region,
        NodeKind::Prim(PrimOp::Not),
        &[is_v],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    nodes.push(has_nid);
    let (dc, _) = union.scalar.dummy_const();
    let br_f = create_const_gamma_branch(module, dc, scalar_fact.clone(), span);
    let br_t = create_fwd_gamma_branch(module, init_val);
    let branches = push_region_pool(module, &[br_f, br_t]);
    let (g_nid, pay_v) = emit_single_output_node(
        module,
        region,
        NodeKind::Gamma { branches },
        &[has_v],
        scalar_fact.clone(),
        span,
    );
    nodes.push(g_nid);
    (has_v, pay_v, nodes)
}

fn unwrap_gamma_const_param(module: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            module.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let Some(outer) = module.nodes.iter_enumerated().find_map(|(nid, node)| {
            if let NodeKind::Gamma { branches } = node.kind
                && module
                    .gamma_branches(branches)
                    .is_some_and(|brs| brs.contains(&region))
            {
                module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1 + index as usize))
                    .copied()
            } else {
                None
            }
        }) else {
            break;
        };
        vid = outer;
    }
    vid
}

/// Emits a 2-branch `Gamma(has_val)` reconstructing `out_val: Scalar | #atom`
/// once at loop exit.
pub(crate) fn emit_materialize_union(
    module: &mut ZirModule,
    region: RegionId,
    has_val: ValueId,
    payload: ValueId,
    union: ScalarAtomUnion,
    out_val: ValueId,
    span: Span,
) -> NodeId {
    let br_f = create_const_gamma_branch(
        module,
        ConstVal::Atom(union.atom),
        EdgeFact::typed(ZirType::Atom(Some(union.atom))),
        span,
    );
    let br_t = create_fwd_gamma_branch(module, payload);
    let branches = push_region_pool(module, &[br_f, br_t]);
    emit_node_with_existing_output(
        module,
        region,
        NodeKind::Gamma { branches },
        &[has_val],
        out_val,
        span,
    )
}

/// Rewrites all verified tag tests, `Gamma` forwards, and guarded scalar/atom
/// uses of a split union inside `scope_rid` onto `(has_val, payload_val)`.
#[expect(clippy::too_many_arguments, reason = "Union use-site rewrite inputs")]
pub(crate) fn apply_union_use_rewrites(
    module: &mut ZirModule,
    scope_rid: RegionId,
    plan: &UnionUsePlan,
    union: ScalarAtomUnion,
    has_val: ValueId,
    payload_val: ValueId,
    scalar_fact: &EdgeFact,
    exempt_brs: &FastHashSet<RegionId>,
    span: Span,
) -> usize {
    let unit_cid = module.consts.push(ConstVal::Unit);
    for &(nid, out_v, kind) in &plan.tag_tests {
        match kind {
            TagTestKind::IsAtom => {
                let in_span = push_value_pool(module, &[has_val]);
                if let Some(node) = module.nodes.get_mut(nid) {
                    node.kind = NodeKind::Prim(PrimOp::Not);
                    node.inputs = in_span;
                }
            }
            TagTestKind::IsScalar => {
                rewrite_uses_in_region_tree(module, scope_rid, out_v, has_val);
                if let Some(node) = module.nodes.get_mut(nid) {
                    node.kind = NodeKind::Const(unit_cid);
                    node.inputs = IdSpan { start: 0, len: 0 };
                }
                if let Some(ef) = module.edge_facts.get_mut(out_v.index()) {
                    *ef = EdgeFact::typed(ZirType::Unit);
                }
            }
        }
    }
    let mut scalar_repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &al in &plan.aliases {
        scalar_repl.insert(al, payload_val);
    }
    for &srid in &plan.scalar_regions {
        rewrite_uses_map_in_region_tree(module, srid, &scalar_repl);
        sync_gamma_capture_facts_in_subtree(module, srid, payload_val, scalar_fact);
    }
    for &arid in &plan.atom_regions {
        if exempt_brs.contains(&arid)
            || !plan
                .aliases
                .iter()
                .any(|&al| value_used_in_region_tree(module, arid, al))
        {
            continue;
        }
        let mut atom_nodes = Vec::new();
        let atom_v = emit_const(
            module,
            arid,
            ConstVal::Atom(union.atom),
            EdgeFact::typed(ZirType::Atom(Some(union.atom))),
            span,
            &mut atom_nodes,
        );
        let mut atom_repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
        for &al in &plan.aliases {
            atom_repl.insert(al, atom_v);
        }
        rewrite_uses_map_in_region_tree(module, arid, &atom_repl);
        if let Some(r) = module.regions.get_mut(arid) {
            atom_nodes.extend_from_slice(&r.nodes);
            r.nodes = atom_nodes;
        }
    }
    rewrite_gamma_forwards(module, &plan.gamma_forwards, payload_val, scalar_fact);
    plan.tag_tests.len()
}

fn rewrite_gamma_forwards(
    module: &mut ZirModule,
    forwards: &[(NodeId, usize, Vec<ValueId>)],
    payload_val: ValueId,
    scalar_fact: &EdgeFact,
) {
    for (g_nid, slot, bparams) in forwards {
        if let Some(node) = module.nodes.get(*g_nid)
            && let Some(range) = node.inputs.checked_range(module.value_pool.len())
            && let Some(cell) = module.value_pool[range].get_mut(*slot)
        {
            *cell = payload_val;
        }
        for &bp in bparams {
            if let Some(ef) = module.edge_facts.get_mut(bp.index()) {
                *ef = scalar_fact.clone();
            }
        }
    }
}

fn sync_gamma_capture_facts_in_subtree(
    module: &mut ZirModule,
    root: RegionId,
    payload_val: ValueId,
    scalar_fact: &EdgeFact,
) {
    let mut tracked = FastHashSet::default();
    tracked.insert(payload_val);
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let nodes = module
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if let NodeKind::Gamma { branches } = kind {
                let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
                let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                for (cap_i, &iv) in ins.iter().skip(1).enumerate() {
                    if tracked.contains(&iv) {
                        for &br in &brs {
                            if let Some(&bp) =
                                module.regions.get(br).and_then(|r| r.params.get(cap_i))
                            {
                                if let Some(ef) = module.edge_facts.get_mut(bp.index()) {
                                    *ef = scalar_fact.clone();
                                }
                                tracked.insert(bp);
                            }
                        }
                    }
                }
                stack.extend(brs);
            } else {
                let mut kids = Vec::new();
                crate::wave_o8_util::push_child_regions(module, kind, false, &mut kids);
                stack.extend(kids.into_iter().map(|(r, _)| r));
            }
        }
    }
}

/// Inserts `pre` immediately before `anchor` and `post` immediately after `anchor`
/// in `region.nodes`.
pub(crate) fn splice_around_node(
    module: &mut ZirModule,
    region: RegionId,
    anchor: NodeId,
    pre: &[NodeId],
    post: &[NodeId],
) {
    if pre.is_empty() && post.is_empty() {
        return;
    }
    if let Some(reg) = module.regions.get_mut(region)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == anchor)
    {
        let mut out = Vec::with_capacity(reg.nodes.len() + pre.len() + post.len());
        out.extend_from_slice(&reg.nodes[..pos]);
        out.extend_from_slice(pre);
        out.push(anchor);
        out.extend_from_slice(post);
        out.extend_from_slice(&reg.nodes[pos + 1..]);
        reg.nodes = out;
    }
}

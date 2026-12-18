//! Zero-allocation constant-map `Gamma` decision-chain, `O(1)` integer range /
//! affine emission, `MapInverse` inversion, and dead constant-map producer
//! elimination helpers for [`crate::const_map_lower`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, RegionKind, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::const_map_lower::{ConstMapLowerReport, replace_node_with_const, resolve_const_map};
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConstMapEntry {
    pub(crate) key: ConstKey,
    pub(crate) key_cid: ConstId,
    pub(crate) val_cid: ConstId,
}

pub(crate) type ConstMapEntries = Vec<ConstMapEntry>;

pub(crate) fn value_const_id(module: &ZirModule, vid: ValueId) -> Option<ConstId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Const(cid) => Some(cid),
        _ => None,
    }
}

pub(crate) fn value_const_key(module: &ZirModule, vid: ValueId) -> Option<(ConstKey, ConstId)> {
    let cid = value_const_id(module, vid)?;
    Some((ConstKey::from_const_val(module.consts.get(cid)?)?, cid))
}

pub(crate) fn extract_map_make_entries(module: &ZirModule, nid: NodeId) -> Option<ConstMapEntries> {
    if module.nodes.get(nid)?.kind != NodeKind::Prim(PrimOp::MapMake) {
        return None;
    }
    let inputs = module.node_inputs(nid)?;
    if !inputs.len().is_multiple_of(2) {
        return None;
    }
    let cap = inputs.len() / 2;
    let mut entries: ConstMapEntries = Vec::with_capacity(cap);
    let mut seen: FastHashMap<ConstKey, usize> =
        FastHashMap::with_capacity_and_hasher(cap, Default::default());
    for pair in inputs.as_chunks::<2>().0 {
        let (key, key_cid) = value_const_key(module, pair[0])?;
        let val_cid = value_const_id(module, pair[1])?;
        if let Some(&idx) = seen.get(&key) {
            entries[idx].key_cid = key_cid;
            entries[idx].val_cid = val_cid;
        } else {
            seen.insert(key.clone(), entries.len());
            entries.push(ConstMapEntry {
                key,
                key_cid,
                val_cid,
            });
        }
    }
    Some(entries)
}

/// Inverts `(k, v) -> (v, k)` on a constant map, returning `None` if any value
/// is unsupported or duplicated (preserving runtime `#collision` semantics).
pub(crate) fn invert_const_entries(
    module: &ZirModule,
    entries: &[ConstMapEntry],
) -> Option<ConstMapEntries> {
    let mut out = Vec::with_capacity(entries.len());
    let mut seen: FastHashSet<ConstKey> =
        FastHashSet::with_capacity_and_hasher(entries.len(), Default::default());
    for e in entries {
        let inv_key = ConstKey::from_const_val(module.consts.get(e.val_cid)?)?;
        if !seen.insert(inv_key.clone()) {
            return None;
        }
        out.push(ConstMapEntry {
            key: inv_key,
            key_cid: e.val_cid,
            val_cid: e.key_cid,
        });
    }
    Some(out)
}

/// Returns `Some((lo, hi))` when `entries` (`len >= 2`) covers every integer
/// in the closed range `lo..=hi` with zero gaps.
pub(crate) fn contiguous_int_range(entries: &[ConstMapEntry]) -> Option<(i64, i64)> {
    if entries.len() < 2 {
        return None;
    }
    let (mut lo, mut hi) = (i64::MAX, i64::MIN);
    for e in entries {
        let ConstKey::Int(n) = &e.key else {
            return None;
        };
        let v = n.to_i64()?;
        lo = lo.min(v);
        hi = hi.max(v);
    }
    (i128::from(hi) - i128::from(lo) + 1 == entries.len() as i128).then_some((lo, hi))
}

/// Returns `Some(delta)` when every entry (`len >= 2`) maps `i64` key `k` to
/// `i64` value `k + delta` without overflow.
pub(crate) fn affine_int_offset(module: &ZirModule, entries: &[ConstMapEntry]) -> Option<i64> {
    if entries.len() < 2 {
        return None;
    }
    let mut delta: Option<i64> = None;
    for e in entries {
        let ConstKey::Int(kn) = &e.key else {
            return None;
        };
        let ConstVal::Int(vn) = module.consts.get(e.val_cid)? else {
            return None;
        };
        let d = vn.to_i64()?.checked_sub(kn.to_i64()?)?;
        match delta {
            None => delta = Some(d),
            Some(prev) if prev == d => {}
            Some(_) => return None,
        }
    }
    delta
}

/// Sorts all-`i64` entries ascending by key so auto-total lowering pops an
/// endpoint key and minimizes the downstream `.rodata` LUT span.
pub(crate) fn sort_int_steps_for_lut(entries: &mut [ConstMapEntry]) {
    if entries
        .iter()
        .all(|e| matches!(&e.key, ConstKey::Int(n) if n.to_i64().is_some()))
    {
        entries.sort_by_key(|e| match &e.key {
            ConstKey::Int(n) => n.to_i64().unwrap_or(0),
            _ => 0,
        });
    }
}

fn emit_single_out_node(
    module: &mut ZirModule,
    rid: RegionId,
    kind: NodeKind,
    inputs: IdSpan,
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let est = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let vid = alloc_value(
        module,
        rid,
        ValueOrigin::NodeOutput {
            node: est,
            index: 0,
        },
        fact,
    );
    let outputs = push_value_pool(module, &[vid]);
    let nid = module.nodes.push(Node {
        region: rid,
        kind,
        inputs,
        outputs,
    });
    module.node_spans.push(span);
    (nid, vid)
}

fn emit_const_node(
    module: &mut ZirModule,
    rid: RegionId,
    cid: ConstId,
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    emit_single_out_node(module, rid, NodeKind::Const(cid), IdSpan::EMPTY, fact, span)
}

fn emit_prim_node(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    args: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let inputs = push_value_pool(module, args);
    emit_single_out_node(module, rid, NodeKind::Prim(op), inputs, fact, span)
}

fn node_span_or_synth(module: &ZirModule, nid: NodeId) -> Span {
    module
        .node_spans
        .get(nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic)
}

/// Lowers `MapContains(map, key)` on a contiguous `i64` range `lo..=hi` into
/// branchless `O(1)` `(key >= lo) && (key <= hi)`.
pub(crate) fn emit_int_range_contains(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    key_vid: ValueId,
    lo: i64,
    hi: i64,
    prefix_nodes: &mut Vec<NodeId>,
) {
    let span = node_span_or_synth(module, nid);
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let lo_cid = module.consts.push(ConstVal::Int(Int::from(lo)));
    let (lo_nid, lo_vid) = emit_const_node(module, rid, lo_cid, fi.clone(), span);
    let (ge_nid, ge_vid) = emit_prim_node(
        module,
        rid,
        PrimOp::Ge,
        &[key_vid, lo_vid],
        fb.clone(),
        span,
    );
    let hi_cid = module.consts.push(ConstVal::Int(Int::from(hi)));
    let (hi_nid, hi_vid) = emit_const_node(module, rid, hi_cid, fi, span);
    let (le_nid, le_vid) = emit_prim_node(module, rid, PrimOp::Le, &[key_vid, hi_vid], fb, span);
    let and_in = push_value_pool(module, &[ge_vid, le_vid]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Prim(PrimOp::And);
        node.inputs = and_in;
    }
    prefix_nodes.extend([lo_nid, ge_nid, hi_nid, le_nid]);
}

/// Lowers total `MapGet(map, key)` on an affine `Int -> Int` map (`v = k + delta`)
/// into a single `O(1)` `PrimOp::Add(key, delta)`.
pub(crate) fn emit_affine_int_get(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    key_vid: ValueId,
    delta: i64,
    prefix_nodes: &mut Vec<NodeId>,
) {
    let span = node_span_or_synth(module, nid);
    let d_cid = module.consts.push(ConstVal::Int(Int::from(delta)));
    let (d_nid, d_vid) = emit_const_node(module, rid, d_cid, EdgeFact::typed(ZirType::Int), span);
    let add_in = push_value_pool(module, &[key_vid, d_vid]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Prim(PrimOp::Add);
        node.inputs = add_in;
    }
    prefix_nodes.push(d_nid);
}

fn emit_key_pred(
    module: &mut ZirModule,
    rid: RegionId,
    key_vid: ValueId,
    key: &ConstKey,
    span: Span,
) -> (Vec<NodeId>, ValueId) {
    let fb = EdgeFact::typed(ZirType::Bool);
    if let ConstKey::Atom(sym) = key {
        let (nid, cond) = emit_prim_node(module, rid, PrimOp::AtomIs(*sym), &[key_vid], fb, span);
        return (vec![nid], cond);
    }
    let (cval, cty) = match key {
        ConstKey::Int(n) => (ConstVal::Int(n.clone()), ZirType::Int),
        ConstKey::Bool(b) => (ConstVal::Bool(*b), ZirType::Bool),
        ConstKey::Str(s) => (ConstVal::Str(s.clone()), ZirType::Str),
        ConstKey::Atom(_) => (ConstVal::Unit, ZirType::Unit),
    };
    let k_cid = module.consts.push(cval);
    let (kc_nid, kc_vid) = emit_const_node(module, rid, k_cid, EdgeFact::typed(cty), span);
    let (eq_nid, cond) = emit_prim_node(module, rid, PrimOp::Eq, &[key_vid, kc_vid], fb, span);
    (vec![kc_nid, eq_nid], cond)
}

fn push_region_pool(module: &mut ZirModule, regs: &[RegionId]) -> IdSpan {
    let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(regs.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(regs);
    IdSpan::new(start, len)
}

fn push_empty_gamma_branch(
    module: &mut ZirModule,
    key_fact: Option<&EdgeFact>,
) -> (RegionId, Option<ValueId>) {
    let rid = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let param = key_fact.map(|kf| {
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
        p
    });
    (rid, param)
}

fn make_const_branch_region(
    module: &mut ZirModule,
    key_fact: Option<&EdgeFact>,
    val_cid: ConstId,
    out_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let (rid, _) = push_empty_gamma_branch(module, key_fact);
    let (cnid, cvid) = emit_const_node(module, rid, val_cid, out_fact.clone(), span);
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes.push(cnid);
        reg.results.push(cvid);
    }
    rid
}

#[expect(clippy::too_many_arguments, reason = "gamma-chain lowering context")]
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
    let span = node_span_or_synth(module, root_nid);
    let key_fact = module
        .edge_fact(root_key_vid)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let (mut cur_rid, mut cur_key_vid) = (root_rid, root_key_vid);

    for (idx, (key, val_cid)) in steps.iter().enumerate() {
        let is_last = idx + 1 == steps.len();
        let (pred_nids, cond_vid) = emit_key_pred(module, cur_rid, cur_key_vid, key, span);
        let then_rid = make_const_branch_region(
            module,
            (!is_last).then_some(&key_fact),
            *val_cid,
            out_fact,
            span,
        );
        let (else_rid, next_key_vid) = if is_last {
            (
                make_const_branch_region(module, None, default_cid, out_fact, span),
                cur_key_vid,
            )
        } else {
            let (er, p) = push_empty_gamma_branch(module, Some(&key_fact));
            (er, p.unwrap_or(cur_key_vid))
        };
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
            let (g_nid, g_out) = emit_single_out_node(
                module,
                cur_rid,
                NodeKind::Gamma { branches },
                g_inputs,
                out_fact.clone(),
                span,
            );
            if let Some(reg) = module.regions.get_mut(cur_rid) {
                reg.nodes.extend(pred_nids);
                reg.nodes.push(g_nid);
                reg.results.push(g_out);
            }
        }
        (cur_rid, cur_key_vid) = (else_rid, next_key_vid);
    }
}

fn is_const_map_producer(
    module: &ZirModule,
    nid: NodeId,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
) -> bool {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::MapMake)) => extract_map_make_entries(module, nid).is_some(),
        Some(NodeKind::Prim(PrimOp::MapInverse | PrimOp::MapSet)) => module
            .node_outputs(nid)
            .and_then(|outs| outs.first().copied())
            .is_some_and(|v| resolve_const_map(module, const_map_funcs, parent_node, v).is_some()),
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
    parent_node: &[Option<(RegionId, NodeId)>],
    report: &mut ConstMapLowerReport,
) {
    let orig_nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut unit_cid: Option<ConstId> = None;
    for _ in 0..8 {
        let before = report.dead_maps_eliminated;
        let used = collect_used_values_in_region_tree(module, rid);
        for &nid in orig_nodes.iter().rev() {
            let dead_out = if is_const_map_producer(module, nid, const_map_funcs, parent_node) {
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
        if report.dead_maps_eliminated == before {
            break;
        }
    }
}

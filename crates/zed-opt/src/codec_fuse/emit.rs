//! Emit-site recognition and constant/initializer hoisting helpers for [`super::graph`]
//! and [`super::fuse_pair`].
//!
//! Recognizes single-element and bounded multi-element append sites across all three
//! intermediate carriers (`Array`, `Bytes`, and `Str`) so layered binary/text decoders
//! (fixed-width headers, varint chunks, and UTF-8 literal segments) fuse cleanly without
//! intermediate buffer allocations.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, ValueDef, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::codec_fuse::cert::CarrierKind;
use crate::codec_fuse::scan::{empty_buffer_init, node_tree_uses_val};
use crate::wave_o8_util::{push_child_regions, push_value_pool};

/// Maximum number of elements unrolled from one multi-element `BytesMake`, `ArrayMake`,
/// `ConstVal::Bytes`, or `ConstVal::Str` emit site to bound IR growth.
pub(super) const MAX_BATCH_EMIT: usize = 16;

/// Recognized append-only emission operation targeting a tracked intermediate buffer.
#[derive(Clone, Debug)]
pub(super) enum EmitSpec {
    /// Single dynamic element appended directly (`ArrayPush(buf, elem)`).
    SingleVal(ValueId),
    /// Bounded batch of dynamic elements (`BytesConcat(buf, BytesMake([...]))` or
    /// `ArrayConcat(buf, ArrayMake([...]))`), with the temporary constructor node.
    MultiVals {
        /// Temporary `BytesMake` or `ArrayMake` node feeding the concat RHS.
        make_node: NodeId,
        /// Ordered element values emitted into the buffer.
        elems: Vec<ValueId>,
    },
    /// Bounded batch of compile-time constant bytes (`BytesConcat(buf, ConstVal::Bytes)`
    /// or `SeqConcat(buf, ConstVal::Str)`).
    ConstBytes {
        /// Ordered raw byte values emitted into the buffer.
        bytes: Vec<u8>,
    },
}

/// Recognizes whether `nid` is a valid append-only emit operation on `tracked` for `carrier`.
pub(super) fn recognize_emit_op(
    module: &ZirModule,
    nid: NodeId,
    carrier: CarrierKind,
    tracked: &FastHashSet<ValueId>,
) -> Option<EmitSpec> {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    if ins.len() != 2 || !tracked.contains(&ins[0]) || tracked.contains(&ins[1]) {
        return None;
    }
    match (carrier, module.nodes.get(nid).map(|n| n.kind)) {
        (CarrierKind::Array, Some(NodeKind::Prim(PrimOp::ArrayPush))) => {
            Some(EmitSpec::SingleVal(ins[1]))
        }
        (CarrierKind::Array, Some(NodeKind::Prim(PrimOp::ArrayConcat))) => {
            batch_make_elems(module, ins[1], PrimOp::ArrayMake, tracked)
        }
        (CarrierKind::Bytes, Some(NodeKind::Prim(PrimOp::BytesConcat))) => {
            if let Some(spec) = batch_make_elems(module, ins[1], PrimOp::BytesMake, tracked) {
                Some(spec)
            } else {
                const_bytes_emit(module, ins[1], false)
            }
        }
        (CarrierKind::Str, Some(NodeKind::Prim(PrimOp::SeqConcat))) => {
            const_bytes_emit(module, ins[1], true)
        }
        _ => None,
    }
}

fn batch_make_elems(
    module: &ZirModule,
    val: ValueId,
    expected_make: PrimOp,
    tracked: &FastHashSet<ValueId>,
) -> Option<EmitSpec> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let is_make = module
        .nodes
        .get(node)
        .is_some_and(|n| n.kind == NodeKind::Prim(expected_make));
    if !is_make {
        return None;
    }
    let elems = module.node_inputs(node).unwrap_or(&[]);
    if elems.is_empty() || elems.len() > MAX_BATCH_EMIT || elems.iter().any(|v| tracked.contains(v))
    {
        return None;
    }
    Some(EmitSpec::MultiVals {
        make_node: node,
        elems: elems.to_vec(),
    })
}

fn const_bytes_emit(module: &ZirModule, val: ValueId, is_str: bool) -> Option<EmitSpec> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return None;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    let bytes: Vec<u8> = match (is_str, module.consts.get(cid)) {
        (false, Some(ConstVal::Bytes(bs))) => bs.clone(),
        (true, Some(ConstVal::Str(s))) => s.as_bytes().to_vec(),
        _ => return None,
    };
    if bytes.is_empty() || bytes.len() > MAX_BATCH_EMIT {
        return None;
    }
    Some(EmitSpec::ConstBytes { bytes })
}

/// Collects temporary RHS constructor nodes (`BytesMake` / `ArrayMake`) that are used
/// exclusively by emit sites targeting `buf_map` inside `nodes`, so they can be neutralized.
pub(super) fn collect_dead_emit_rhs(
    module: &ZirModule,
    nodes: &[NodeId],
    buf_map: &FastHashMap<ValueId, Vec<ValueId>>,
    carrier: CarrierKind,
) -> FastHashSet<NodeId> {
    let mut tracked = FastHashSet::default();
    for &v in buf_map.keys() {
        tracked.insert(v);
    }
    let mut candidates: Vec<(NodeId, NodeId)> = Vec::new();
    for &nid in nodes {
        if let Some(EmitSpec::MultiVals { make_node, .. }) =
            recognize_emit_op(module, nid, carrier, &tracked)
        {
            candidates.push((make_node, nid));
        }
    }
    let mut dead = FastHashSet::default();
    for (mk_nid, concat_nid) in candidates {
        let Some(&mk_out) = module.node_outputs(mk_nid).and_then(|o| o.first()) else {
            continue;
        };
        let used_elsewhere = nodes
            .iter()
            .any(|&other| other != concat_nid && node_tree_uses_val(module, other, mk_out));
        if !used_elsewhere {
            dead.insert(mk_nid);
        }
    }
    dead
}

/// Returns `true` iff `a` and `b` are the same [`ValueId`], identical [`ConstVal`]s,
/// or empty buffer initializers of the same [`CarrierKind`].
pub(super) fn same_const_or_empty_init(module: &ZirModule, a: ValueId, b: ValueId) -> bool {
    if a == b {
        return true;
    }
    if let (Some((_, ca)), Some((_, cb))) =
        (empty_buffer_init(module, a), empty_buffer_init(module, b))
    {
        return ca == cb;
    }
    match (const_val_of(module, a), const_val_of(module, b)) {
        (Some(ca), Some(cb)) => ca == cb,
        _ => false,
    }
}

fn const_val_of(module: &ZirModule, val: ValueId) -> Option<&ConstVal> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(val)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    module.consts.get(cid)
}

/// Ensures `val` is available in `enclosing` before `before_node`: if `val` was defined
/// inside a consumer `Gamma` true-branch as a `Const` or empty buffer initializer,
/// clones an equivalent initializer directly into `enclosing` before `before_node`.
pub(super) fn ensure_init_in_enclosing(
    module: &mut ZirModule,
    enclosing: RegionId,
    cons_t_br: RegionId,
    before_node: NodeId,
    val: ValueId,
) -> Option<ValueId> {
    let val_region = module.values.get(val)?.region;
    if val_region != cons_t_br {
        return Some(val);
    }
    let fact = module
        .edge_facts
        .get(val.index())
        .cloned()
        .unwrap_or_default();
    if let Some(cv) = const_val_of(module, val).cloned() {
        let cid = module.consts.push(cv);
        return Some(insert_zero_in_node(
            module,
            enclosing,
            before_node,
            NodeKind::Const(cid),
            fact,
        ));
    }
    if let Some((_, carrier)) = empty_buffer_init(module, val) {
        let kind = match carrier {
            CarrierKind::Bytes => NodeKind::Prim(PrimOp::BytesMake),
            CarrierKind::Array => NodeKind::Prim(PrimOp::ArrayMake),
            CarrierKind::Str => NodeKind::Const(module.consts.push(ConstVal::Str(String::new()))),
        };
        return Some(insert_zero_in_node(
            module,
            enclosing,
            before_node,
            kind,
            fact,
        ));
    }
    None
}

fn insert_zero_in_node(
    module: &mut ZirModule,
    enclosing: RegionId,
    before_node: NodeId,
    kind: NodeKind,
    fact: EdgeFact,
) -> ValueId {
    let nid = module.nodes.push(Node {
        region: enclosing,
        kind,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(Span::synthetic());
    let vid = module.values.push(ValueDef {
        region: enclosing,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    module.edge_facts.push(fact);
    let out_span = push_value_pool(module, &[vid]);
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.outputs = out_span;
    }
    for r in module.regions.get_mut(enclosing).as_mut_slice() {
        let pos = r
            .nodes
            .iter()
            .position(|&n| n == before_node)
            .unwrap_or(r.nodes.len());
        r.nodes.insert(pos, nid);
    }
    vid
}

/// Emits a `ConstVal::Int(byte)` node at the end of `dst_region` for constant-byte streaming.
pub(super) fn emit_const_byte_in_region(
    module: &mut ZirModule,
    dst_region: RegionId,
    byte: u8,
) -> ValueId {
    let cid = module
        .consts
        .push(ConstVal::Int(zed_num::Int::from(i64::from(byte))));
    let nid = module.nodes.push(Node {
        region: dst_region,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(Span::synthetic());
    let vid = module.values.push(ValueDef {
        region: dst_region,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    module.edge_facts.push(EdgeFact::typed(ZirType::Int));
    let out_span = push_value_pool(module, &[vid]);
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.outputs = out_span;
    }
    for r in module.regions.get_mut(dst_region).as_mut_slice() {
        r.nodes.push(nid);
    }
    vid
}

/// Collects sorted failure atoms raised or handled inside `root`, optionally skipping
/// one proven-in-bounds `skip_node` (such as an elided `buf[idx] else #outOfBounds`).
pub(super) fn collect_fail_atoms(
    module: &ZirModule,
    root: RegionId,
    skip_node: Option<NodeId>,
) -> Vec<SymId> {
    let mut atoms = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                if skip_node == Some(nid) {
                    continue;
                }
                for n in module.nodes.get(nid).as_slice() {
                    if let NodeKind::Prim(PrimOp::AtomWrap(sym)) = n.kind {
                        if !atoms.contains(&sym) {
                            atoms.push(sym);
                        }
                    } else if let NodeKind::ElseHandle { arms, .. } = n.kind {
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            if !atoms.contains(&arm.atom) {
                                atoms.push(arm.atom);
                            }
                        }
                    }
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    atoms.sort_unstable();
    atoms
}

pub(super) fn emit_const_before(
    module: &mut ZirModule,
    enclosing: RegionId,
    before_node: NodeId,
    val: ConstVal,
    ty: ZirType,
) -> ValueId {
    let cid = module.consts.push(val);
    let nid = module.nodes.push(Node {
        region: enclosing,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(Span::synthetic());
    let vid = module.values.push(ValueDef {
        region: enclosing,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    module.edge_facts.push(EdgeFact::typed(ty));
    let out_span = push_value_pool(module, &[vid]);
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.outputs = out_span;
    }
    for r in module.regions.get_mut(enclosing).as_mut_slice() {
        let pos = r
            .nodes
            .iter()
            .position(|&n| n == before_node)
            .unwrap_or(r.nodes.len());
        r.nodes.insert(pos, nid);
    }
    vid
}

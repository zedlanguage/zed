//! Phase 1: Algebraic Carrier Laws (Zero-Allocation Deforestation).
//!
//! Applies three strictly sound, fail-closed algebraic laws across `Bytes`,
//! `Utf8String`, `Array`, and `Seq`:
//! 1. Nested slice collapse (`Slice(Slice(x, a, b), c, d) -> Slice(x, lo, hi)`).
//! 2. Concat length folding (`Len(Concat(a, b)) -> Len(a) + Len(b)`).
//! 3. Indexed slice projection (`Get(Slice(x, lo, hi), i) -> guarded Get(x, lo' + i)`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirError, ZirModule,
    ZirType,
};

use super::analysis::{
    UseDefIndex, child_regions, const_int_of, is_array_edge, is_ascii_known, is_bytes_edge,
    is_int_edge, is_str_edge, node_ins, node_kind, node_out0,
};
use super::rewrite::{
    ZirEmit, emit_clamped_nested_bounds, emit_guarded_slice_get, make_cert, replace_value_in_tree,
    splice_tail_before,
};
use super::{
    CarrierFuseReport, CarrierKind, CarrierLawKind, ElidedCarrierPlan, SkipReason,
    SkippedCarrierSite,
};

const MAX_ALGEBRAIC_ROUNDS: usize = 8;

/// Runs Phase 1 algebraic carrier laws to a bounded fixed point over `root_region`.
pub(super) fn apply_algebraic_laws(
    module: &mut ZirModule,
    interner: &mut Interner,
    func: FuncId,
    root_region: RegionId,
    report: &mut CarrierFuseReport,
) -> Result<(), ZirError> {
    for _ in 0..MAX_ALGEBRAIC_ROUNDS {
        let idx = UseDefIndex::build(module, root_region);
        let mut changed = false;
        for rid in collect_regions(module, root_region) {
            let nodes = module
                .regions
                .get(rid)
                .map_or_else(Vec::new, |r| r.nodes.clone());
            for nid in nodes {
                let is_live = module.node_outputs(nid).is_some_and(|outs| {
                    outs.iter()
                        .any(|&v| idx.is_region_result(v) || !idx.uses_of(v).is_empty())
                });
                if is_live
                    && (try_nested_slice(module, &idx, func, root_region, rid, nid, report)?
                        || try_concat_len(module, &idx, func, root_region, rid, nid, report)?
                        || try_indexed_slice(
                            module,
                            interner,
                            &idx,
                            func,
                            root_region,
                            rid,
                            nid,
                            report,
                        )?)
                {
                    changed = true;
                    break;
                }
            }
            if changed {
                break;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(())
}

fn collect_regions(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        out.push(rid);
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            stack.extend(child_regions(module, nid));
        }
    }
    out
}

fn slice_carrier(op: PrimOp) -> Option<CarrierKind> {
    match op {
        PrimOp::BytesSlice => Some(CarrierKind::Bytes),
        PrimOp::StrSlice => Some(CarrierKind::Utf8String),
        PrimOp::ArraySlice => Some(CarrierKind::Array),
        PrimOp::SeqSlice => Some(CarrierKind::Seq),
        _ => None,
    }
}

fn match_nested_slice(
    module: &ZirModule,
    idx: &UseDefIndex,
    nid: NodeId,
) -> Option<(CarrierKind, PrimOp, ValueId, [ValueId; 4], ValueId)> {
    let Some(NodeKind::Prim(op)) = node_kind(module, nid) else {
        return None;
    };
    let carrier = slice_carrier(op)?;
    let outer = node_ins(module, nid);
    let inner_nid = idx.def_of(*outer.first()?)?;
    if node_kind(module, inner_nid) != Some(NodeKind::Prim(op)) {
        return None;
    }
    let inner = node_ins(module, inner_nid);
    let bounds = [inner[1], inner[2], outer[1], outer[2]];
    if !bounds.iter().all(|&v| is_int_edge(module, v)) {
        return None;
    }
    Some((carrier, op, inner[0], bounds, node_out0(module, nid)?))
}

/// Law 1: `Slice(Slice(base, a, b), c, d) -> Slice(base, new_lo, new_hi)`.
fn try_nested_slice(
    module: &mut ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    rid: RegionId,
    nid: NodeId,
    report: &mut CarrierFuseReport,
) -> Result<bool, ZirError> {
    let Some((carrier, op, base, bounds, old_out)) = match_nested_slice(module, idx, nid) else {
        return Ok(false);
    };
    let out_fact = module.edge_fact(old_out).cloned().unwrap_or_default();
    let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let static_bounds = match (
        const_int_of(module, idx, bounds[0]),
        const_int_of(module, idx, bounds[1]),
        const_int_of(module, idx, bounds[2]),
        const_int_of(module, idx, bounds[3]),
    ) {
        (Some(a), Some(b), Some(c), Some(d)) => Some(fold_clamped_bounds(&a, &b, &c, &d)),
        _ => None,
    };

    let prev_len = module.regions.get(rid).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let fi = EdgeFact::typed(ZirType::Int);
    let (new_lo, new_hi) = if let Some((lo_c, hi_c)) = static_bounds {
        let l = e.c_const(rid, ConstVal::Int(lo_c), fi.clone(), span);
        let h = e.c_const(rid, ConstVal::Int(hi_c), fi, span);
        (l, h)
    } else {
        emit_clamped_nested_bounds(&mut e, rid, bounds, span)
    };
    let new_out = e.prim(rid, op, &[base, new_lo, new_hi], out_fact, span);
    e.finish_into(module)?;
    splice_tail_before(module, rid, nid, prev_len);
    replace_value_in_tree(module, root_region, old_out, new_out);

    let plan = ElidedCarrierPlan::AlgebraicDeforest {
        carrier,
        law: CarrierLawKind::NestedSliceCollapse,
        root_node: nid,
    };
    report.stats.nested_slices_collapsed += 1;
    report.certs.push(make_cert(func, carrier, plan));
    Ok(true)
}

fn fold_clamped_bounds(a: &Int, b: &Int, c: &Int, d: &Int) -> (Int, Int) {
    let zero = Int::from(0);
    let lo1 = if *a > zero { a.clone() } else { zero.clone() };
    let hi1 = if *b > lo1 { b.clone() } else { lo1.clone() };
    let c1 = if *c > zero { c.clone() } else { zero };
    let d1 = if *d > c1 { d.clone() } else { c1.clone() };
    let sum_lo = lo1.add(&c1);
    let sum_hi = lo1.add(&d1);
    let new_lo = if sum_lo < hi1 { sum_lo } else { hi1.clone() };
    let new_hi = if sum_hi < hi1 { sum_hi } else { hi1 };
    (new_lo, new_hi)
}

fn match_concat_len(
    module: &ZirModule,
    idx: &UseDefIndex,
    nid: NodeId,
) -> Option<(CarrierKind, PrimOp, ValueId, ValueId, ValueId)> {
    let Some(NodeKind::Prim(len_op)) = node_kind(module, nid) else {
        return None;
    };
    let concat_nid = idx.def_of(*node_ins(module, nid).first()?)?;
    let Some(NodeKind::Prim(concat_op)) = node_kind(module, concat_nid) else {
        return None;
    };
    let c_ins = node_ins(module, concat_nid);
    let (lhs, rhs) = (*c_ins.first()?, *c_ins.get(1)?);
    let carrier = match (len_op, concat_op) {
        (PrimOp::BytesLen, PrimOp::BytesConcat)
            if is_bytes_edge(module, lhs) && is_bytes_edge(module, rhs) =>
        {
            CarrierKind::Bytes
        }
        (PrimOp::StrByteLen | PrimOp::StrLen, PrimOp::Add)
            if is_str_edge(module, lhs) && is_str_edge(module, rhs) =>
        {
            CarrierKind::Utf8String
        }
        (PrimOp::ArrayLen, PrimOp::ArrayConcat)
            if is_array_edge(module, lhs) && is_array_edge(module, rhs) =>
        {
            CarrierKind::Array
        }
        (PrimOp::ArrayLen, PrimOp::SeqConcat) => CarrierKind::Seq,
        _ => return None,
    };
    Some((carrier, len_op, lhs, rhs, node_out0(module, nid)?))
}

/// Law 2: `Len(Concat(a, b)) -> Len(a) + Len(b)` across Bytes, Str, Array, and Seq.
fn try_concat_len(
    module: &mut ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    rid: RegionId,
    nid: NodeId,
    report: &mut CarrierFuseReport,
) -> Result<bool, ZirError> {
    let Some((carrier, len_op, lhs, rhs, old_out)) = match_concat_len(module, idx, nid) else {
        return Ok(false);
    };
    let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let fi = EdgeFact::typed(ZirType::Int);

    let prev_len = module.regions.get(rid).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let len_a = e.prim(rid, len_op, &[lhs], fi.clone(), span);
    let len_b = e.prim(rid, len_op, &[rhs], fi.clone(), span);
    let sum = e.prim(rid, PrimOp::Add, &[len_a, len_b], fi, span);
    e.finish_into(module)?;
    splice_tail_before(module, rid, nid, prev_len);
    replace_value_in_tree(module, root_region, old_out, sum);

    let plan = ElidedCarrierPlan::AlgebraicDeforest {
        carrier,
        law: CarrierLawKind::ConcatLenFold,
        root_node: nid,
    };
    report.stats.concat_lens_folded += 1;
    report.certs.push(make_cert(func, carrier, plan));
    Ok(true)
}

/// Law 3: `Get(Slice(base, lo, hi), i) -> guarded Get(base, lo' + i)`.
#[expect(
    clippy::too_many_arguments,
    reason = "indexed slice projection inspects module, interner, use-def index, region, node, and report"
)]
fn try_indexed_slice(
    module: &mut ZirModule,
    interner: &mut Interner,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    rid: RegionId,
    nid: NodeId,
    report: &mut CarrierFuseReport,
) -> Result<bool, ZirError> {
    let Some((carrier, get_op, base, lo_val, hi_val, idx_val, old_out)) =
        match_indexed_slice_site(module, idx, func, nid, report)
    else {
        return Ok(false);
    };
    let out_fact = module.edge_fact(old_out).cloned().unwrap_or_default();
    let base_fact = module.edge_fact(base).cloned().unwrap_or_default();
    let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let static_check = match (
        const_int_of(module, idx, lo_val),
        const_int_of(module, idx, hi_val),
        const_int_of(module, idx, idx_val),
    ) {
        (Some(lo), Some(hi), Some(i)) => Some(classify_static_index(&lo, &hi, &i)),
        _ => None,
    };

    let prev_len = module.regions.get(rid).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let new_out = match static_check {
        Some(StaticIndex::InSlice(shifted_const)) => {
            let fi = EdgeFact::typed(ZirType::Int);
            let c_idx = e.c_const(rid, ConstVal::Int(shifted_const), fi, span);
            e.prim(rid, get_op, &[base, c_idx], out_fact, span)
        }
        Some(StaticIndex::OutOfBounds) => {
            let oob = interner.intern("outOfBounds");
            let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
            e.c_const(rid, ConstVal::Atom(oob), oob_f, span)
        }
        None => emit_guarded_slice_get(
            &mut e, rid, base, base_fact, lo_val, hi_val, idx_val, get_op, out_fact, interner, span,
        ),
    };
    e.finish_into(module)?;
    splice_tail_before(module, rid, nid, prev_len);
    replace_value_in_tree(module, root_region, old_out, new_out);

    let plan = ElidedCarrierPlan::AlgebraicDeforest {
        carrier,
        law: CarrierLawKind::IndexedSliceProject,
        root_node: nid,
    };
    report.stats.indexed_slices_projected += 1;
    report.certs.push(make_cert(func, carrier, plan));
    Ok(true)
}

type IndexedSliceMatch = (
    CarrierKind,
    PrimOp,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
);

fn match_indexed_slice_site(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    nid: NodeId,
    report: &mut CarrierFuseReport,
) -> Option<IndexedSliceMatch> {
    let Some(NodeKind::Prim(get_op)) = node_kind(module, nid) else {
        return None;
    };
    let ins = node_ins(module, nid);
    let (slice_val, idx_val) = (*ins.first()?, *ins.get(1)?);
    let slice_nid = idx.def_of(slice_val)?;
    let Some(NodeKind::Prim(slice_op)) = node_kind(module, slice_nid) else {
        return None;
    };
    let s_ins = node_ins(module, slice_nid);
    let &[base, lo_val, hi_val] = s_ins else {
        return None;
    };
    if !is_int_edge(module, lo_val) || !is_int_edge(module, hi_val) || !is_int_edge(module, idx_val)
    {
        return None;
    }
    let carrier = match (get_op, slice_op) {
        (PrimOp::BytesGet, PrimOp::BytesSlice) if is_bytes_edge(module, base) => CarrierKind::Bytes,
        (PrimOp::ArrayGet, PrimOp::ArraySlice) if is_array_edge(module, base) => CarrierKind::Array,
        (PrimOp::StrCharAt, PrimOp::StrSlice) if is_str_edge(module, base) => {
            CarrierKind::Utf8String
        }
        (PrimOp::StrByteAt, PrimOp::StrSlice) if is_str_edge(module, base) => {
            if !is_ascii_known(module, idx, base) {
                report.stats.sites_skipped += 1;
                report.skipped.push(SkippedCarrierSite {
                    func,
                    node: nid,
                    carrier: CarrierKind::Utf8String,
                    reason: SkipReason::Utf8BoundaryUnsafe,
                });
                return None;
            }
            CarrierKind::Utf8String
        }
        _ => return None,
    };
    Some((
        carrier,
        get_op,
        base,
        lo_val,
        hi_val,
        idx_val,
        node_out0(module, nid)?,
    ))
}

enum StaticIndex {
    InSlice(Int),
    OutOfBounds,
}

fn classify_static_index(lo: &Int, hi: &Int, i: &Int) -> StaticIndex {
    let zero = Int::from(0);
    if *i < zero {
        return StaticIndex::OutOfBounds;
    }
    let lo1 = if *lo > zero { lo.clone() } else { zero };
    let hi1 = if *hi > lo1 { hi.clone() } else { lo1.clone() };
    let shifted = lo1.add(i);
    if shifted < hi1 {
        StaticIndex::InSlice(shifted)
    } else {
        StaticIndex::OutOfBounds
    }
}

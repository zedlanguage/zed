//! `O(V + E)` structural recognizer for pure unit-stride counted `Theta` loops
//! over contiguous `[f64]` / `[f32]` / `[int]` arrays.

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_zir::{ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use crate::ml_view::{AccSlot, MlView};

use super::{
    DetectedSimdElem, DetectedSimdLoop, DetectedSimdPattern, RejectedSimdLoop, SimdRejectReason,
    THETA_VEC_DETECT_DOMAIN, ThetaVecDetectReport,
};

pub(crate) fn run_detection(module: &ZirModule) -> ThetaVecDetectReport {
    let view = MlView::new(module);
    let mut loops = Vec::new();
    let mut rejected = Vec::new();
    for (theta, body) in view.thetas() {
        let func = enclosing_func(&view, body);
        match inspect_theta(&view, func, theta, body) {
            Ok(det) => loops.push(det),
            Err(reason) => rejected.push(RejectedSimdLoop {
                func,
                theta,
                reason,
            }),
        }
    }
    let mut h = Hasher::with_domain(THETA_VEC_DETECT_DOMAIN);
    h.write_u64(loops.len() as u64);
    for lp in &loops {
        h.write_bytes(&lp.digest);
    }
    ThetaVecDetectReport {
        loops,
        rejected,
        digest: *h.finish().as_bytes(),
    }
}

fn enclosing_func(view: &MlView<'_>, region: RegionId) -> Option<FuncId> {
    view.m
        .funcs
        .iter_enumerated()
        .find(|(_, f)| view.inside(region, f.body))
        .map(|(fid, _)| fid)
}

fn inspect_theta(
    view: &MlView<'_>,
    func: Option<FuncId>,
    theta: NodeId,
    body: RegionId,
) -> Result<DetectedSimdLoop, SimdRejectReason> {
    let Some(fid) = func else {
        return Err(SimdRejectReason::UnsupportedPattern);
    };
    if !body_is_pure_flat(view, body) {
        return Err(SimdRejectReason::SideEffectOrCall);
    }
    let inductions = view.inductions(body);
    let Some(&ind) = inductions.first() else {
        return Err(SimdRejectReason::NonUnitStride);
    };
    verify_contiguous_accesses(view, body, ind)?;
    let accs = view.accumulators(body);
    let mut matched: Option<DetectedSimdPattern> = None;
    let mut first_err: Option<SimdRejectReason> = None;
    for acc in accs {
        match match_accumulator(view, body, ind, acc) {
            Ok(Some(pat)) => {
                if matched.is_some() {
                    return Err(SimdRejectReason::UnsupportedPattern);
                }
                matched = Some(pat);
            }
            Ok(None) => {}
            Err(e) => {
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
    }
    let Some(pattern) = matched else {
        return Err(first_err.unwrap_or(SimdRejectReason::UnsupportedPattern));
    };
    let is_cryptosafe = view.in_cryptosafe(body);
    if is_cryptosafe && pattern.elem().is_float() {
        return Err(SimdRejectReason::CryptosafeFloatForbidden);
    }
    Ok(build_detected_loop(
        fid,
        theta,
        body,
        ind,
        pattern,
        is_cryptosafe,
    ))
}

fn build_detected_loop(
    func: FuncId,
    theta: NodeId,
    body: RegionId,
    induction: ValueId,
    pattern: DetectedSimdPattern,
    is_cryptosafe: bool,
) -> DetectedSimdLoop {
    let mut h = Hasher::with_domain(THETA_VEC_DETECT_DOMAIN);
    h.write_u32(func.0);
    h.write_u32(theta.0);
    h.write_u32(body.0);
    h.write_u32(induction.0);
    h.write_bytes(&[u8::from(is_cryptosafe), 1]);
    pattern.write_hash(&mut h);
    DetectedSimdLoop {
        func,
        theta,
        body,
        induction,
        pattern,
        is_cryptosafe,
        is_affine_layout: true,
        digest: *h.finish().as_bytes(),
    }
}

fn body_is_pure_flat(view: &MlView<'_>, region: RegionId) -> bool {
    let Some(reg) = view.m.regions.get(region) else {
        return false;
    };
    for &nid in &reg.nodes {
        let Some(node) = view.m.nodes.get(nid) else {
            return false;
        };
        match node.kind {
            NodeKind::Const(_) | NodeKind::Prim(_) => {}
            NodeKind::ElseHandle { body, .. } => {
                if !body_is_pure_flat(view, body) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn verify_contiguous_accesses(
    view: &MlView<'_>,
    region: RegionId,
    ind: ValueId,
) -> Result<(), SimdRejectReason> {
    let Some(reg) = view.m.regions.get(region) else {
        return Err(SimdRejectReason::UnsupportedPattern);
    };
    for &nid in &reg.nodes {
        let Some(node) = view.m.nodes.get(nid) else {
            return Err(SimdRejectReason::UnsupportedPattern);
        };
        match node.kind {
            NodeKind::Prim(PrimOp::ArrayGet) => {
                let ins = view.m.node_inputs(nid).unwrap_or(&[]);
                let (Some(&arr), Some(&idx)) = (ins.first(), ins.get(1)) else {
                    return Err(SimdRejectReason::NonContiguousIndex);
                };
                if idx != ind && view.const_int(idx).is_none() {
                    return Err(SimdRejectReason::NonContiguousIndex);
                }
                if !view.invariant(arr, region) && !is_theta_param(view, region, arr) {
                    return Err(SimdRejectReason::NonContiguousIndex);
                }
            }
            NodeKind::Prim(PrimOp::ArraySet) => {
                let ins = view.m.node_inputs(nid).unwrap_or(&[]);
                let Some(&idx) = ins.get(1) else {
                    return Err(SimdRejectReason::NonContiguousIndex);
                };
                if idx != ind {
                    return Err(SimdRejectReason::NonContiguousIndex);
                }
            }
            NodeKind::ElseHandle { body, .. } => {
                verify_contiguous_accesses(view, body, ind)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn is_theta_param(view: &MlView<'_>, region: RegionId, v: ValueId) -> bool {
    view.m
        .regions
        .get(region)
        .is_some_and(|r| r.params.contains(&v))
}

fn match_accumulator(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    acc: AccSlot,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    if let Some((arr, val)) = extract_array_write(view, acc, ind)? {
        return match_array_write(view, body, ind, arr, val);
    }
    if let Some((a, b)) = view.binary(acc.next, PrimOp::Add) {
        let term = if a == acc.acc {
            b
        } else if b == acc.acc {
            a
        } else {
            return Ok(None);
        };
        return match_add_reduction(view, body, ind, acc.acc, term);
    }
    if let Some((a, b)) = view.binary(acc.next, PrimOp::BitXor) {
        let term = if a == acc.acc {
            b
        } else if b == acc.acc {
            a
        } else {
            return Ok(None);
        };
        return match_xor_reduction(view, body, ind, acc.acc, term);
    }
    Ok(None)
}

fn extract_array_write(
    view: &MlView<'_>,
    acc: AccSlot,
    ind: ValueId,
) -> Result<Option<(ValueId, ValueId)>, SimdRejectReason> {
    if let Some((arr, val)) = view.binary(acc.next, PrimOp::ArrayPush) {
        return Ok((arr == acc.acc).then_some((arr, val)));
    }
    if let Some((arr, idx, val)) = unwrap_array_set(view, acc.next) {
        if arr != acc.acc {
            return Err(SimdRejectReason::AliasingWriteForbidden);
        }
        if idx != ind {
            return Err(SimdRejectReason::NonContiguousIndex);
        }
        return Ok(Some((arr, val)));
    }
    Ok(None)
}

fn unwrap_array_set(view: &MlView<'_>, v: ValueId) -> Option<(ValueId, ValueId, ValueId)> {
    if let Some((PrimOp::ArraySet, [arr, idx, val])) = view.prim(v) {
        return Some((*arr, *idx, *val));
    }
    let nid = view.producer(v)?;
    let NodeKind::ElseHandle { body, .. } = view.m.nodes.get(nid)?.kind else {
        return None;
    };
    let res = *view.m.regions.get(body)?.results.first()?;
    match view.prim(res) {
        Some((PrimOp::ArraySet, [arr, idx, val])) => Some((*arr, *idx, *val)),
        _ => None,
    }
}

fn read_at_ind(view: &MlView<'_>, v: ValueId, body: RegionId, ind: ValueId) -> Option<ValueId> {
    let (arr, idx) = view.read(v)?;
    if idx != ind {
        return None;
    }
    if view.invariant(arr, body) || is_theta_param(view, body, arr) {
        Some(arr)
    } else {
        None
    }
}

fn match_add_reduction(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    acc: ValueId,
    term: ValueId,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    if let Some((l, r)) = view.binary(term, PrimOp::Mul)
        && let (Some(lhs), Some(rhs)) = (
            read_at_ind(view, l, body, ind),
            read_at_ind(view, r, body, ind),
        )
    {
        let elem = infer_elem(view, acc, lhs)?;
        return Ok(Some(DetectedSimdPattern::DotProduct { elem, lhs, rhs }));
    }
    if let Some(src) = read_at_ind(view, term, body, ind) {
        let elem = infer_elem(view, acc, src)?;
        return Ok(Some(DetectedSimdPattern::ReduceSumFast { elem, src }));
    }
    Ok(None)
}

fn match_xor_reduction(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    acc: ValueId,
    term: ValueId,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    let Some(src) = read_at_ind(view, term, body, ind) else {
        return Ok(None);
    };
    let elem = infer_elem(view, acc, src)?;
    match elem {
        DetectedSimdElem::I64 => Ok(Some(DetectedSimdPattern::ReduceXorInt {
            elem_is_i64: true,
            src,
        })),
        DetectedSimdElem::I32 => Ok(Some(DetectedSimdPattern::ReduceXorInt {
            elem_is_i64: false,
            src,
        })),
        DetectedSimdElem::F64 | DetectedSimdElem::F32 => Err(SimdRejectReason::UnsupportedElemType),
    }
}

fn match_array_write(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    out_arr: ValueId,
    val: ValueId,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    // Check Axpy: alpha * x[i] + y[i] (commutative in + and *)
    if let Some((l, r)) = view.binary(val, PrimOp::Add) {
        if let Some(pat) = try_axpy(view, body, ind, out_arr, val, l, r)? {
            return Ok(Some(pat));
        }
        if let Some(pat) = try_axpy(view, body, ind, out_arr, val, r, l)? {
            return Ok(Some(pat));
        }
        // Check MapAffine: scale * src[i] + bias
        if let Some(pat) = try_map_affine(view, body, ind, out_arr, val, l, r)? {
            return Ok(Some(pat));
        }
        if let Some(pat) = try_map_affine(view, body, ind, out_arr, val, r, l)? {
            return Ok(Some(pat));
        }
    }
    Ok(None)
}

fn try_axpy(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    out_arr: ValueId,
    val: ValueId,
    mul_side: ValueId,
    y_side: ValueId,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    let Some(y) = read_at_ind(view, y_side, body, ind) else {
        return Ok(None);
    };
    let Some((m1, m2)) = view.binary(mul_side, PrimOp::Mul) else {
        return Ok(None);
    };
    let (alpha, x) = if let Some(x_arr) = read_at_ind(view, m2, body, ind)
        && view.invariant(m1, body)
    {
        (m1, x_arr)
    } else if let Some(x_arr) = read_at_ind(view, m1, body, ind)
        && view.invariant(m2, body)
    {
        (m2, x_arr)
    } else {
        return Ok(None);
    };
    if x == out_arr {
        return Err(SimdRejectReason::AliasingWriteForbidden);
    }
    let elem = infer_elem(view, val, x)?;
    Ok(Some(DetectedSimdPattern::Axpy { elem, alpha, x, y }))
}

fn try_map_affine(
    view: &MlView<'_>,
    body: RegionId,
    ind: ValueId,
    out_arr: ValueId,
    val: ValueId,
    mul_side: ValueId,
    bias_side: ValueId,
) -> Result<Option<DetectedSimdPattern>, SimdRejectReason> {
    let Some((m1, m2)) = view.binary(mul_side, PrimOp::Mul) else {
        return Ok(None);
    };
    let (scale_val, src) = if let Some(s) = read_at_ind(view, m2, body, ind) {
        (m1, s)
    } else if let Some(s) = read_at_ind(view, m1, body, ind) {
        (m2, s)
    } else {
        return Ok(None);
    };
    if src == out_arr {
        return Err(SimdRejectReason::AliasingWriteForbidden);
    }
    let elem = infer_elem(view, val, src)?;
    let (Some(scale_bits), Some(bias_bits)) = (
        const_scalar_bits(view, scale_val, elem),
        const_scalar_bits(view, bias_side, elem),
    ) else {
        return Ok(None);
    };
    Ok(Some(DetectedSimdPattern::MapAffine {
        elem,
        src,
        scale_bits,
        bias_bits,
    }))
}

fn infer_elem(
    view: &MlView<'_>,
    scalar_v: ValueId,
    arr_v: ValueId,
) -> Result<DetectedSimdElem, SimdRejectReason> {
    if let Some(ty) = view.m.edge_fact(scalar_v).map(|f| &f.ty)
        && let Some(e) = elem_from_type(ty)
    {
        return Ok(e);
    }
    if let Some(ZirType::Array(inner)) = view.m.edge_fact(arr_v).map(|f| &f.ty)
        && let Some(e) = elem_from_type(inner)
    {
        return Ok(e);
    }
    Err(SimdRejectReason::UnsupportedElemType)
}

fn elem_from_type(ty: &ZirType) -> Option<DetectedSimdElem> {
    match ty {
        ZirType::F64 => Some(DetectedSimdElem::F64),
        ZirType::F32 => Some(DetectedSimdElem::F32),
        ZirType::Int => Some(DetectedSimdElem::I64),
        _ => None,
    }
}

fn const_scalar_bits(view: &MlView<'_>, v: ValueId, elem: DetectedSimdElem) -> Option<u64> {
    let nid = view.producer(v)?;
    let NodeKind::Const(cid) = view.m.nodes.get(nid)?.kind else {
        return None;
    };
    match (elem, view.m.const_val(cid)?) {
        (DetectedSimdElem::F64, ConstVal::F64(f)) => Some(f.to_bits()),
        (DetectedSimdElem::F32, ConstVal::F32(f)) => Some(u64::from(f.to_bits())),
        (DetectedSimdElem::I64, ConstVal::Int(i)) => i.as_small().map(|x| x as u64),
        (DetectedSimdElem::I32, ConstVal::Int(i)) => i
            .as_small()
            .and_then(|x| i32::try_from(x).ok())
            .map(|x| u64::from(x as u32)),
        _ => None,
    }
}

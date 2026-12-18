//! Projection, push-pattern, and type predicate helpers for [`crate::theta_arr_refine`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use super::{ArrElemIv, MAX_REC_DEPTH};
use crate::theta_iv_eval::{b_at, fits_i64, peel_load_param};

pub(crate) fn is_direct_push_on(m: &ZirModule, pv: ValueId, nv: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) =
        m.values.get(peel_load_param(m, nv)).map(|v| v.origin)
    else {
        return false;
    };
    matches!(
        (m.nodes.get(node).map(|n| n.kind), m.node_inputs(node)),
        (Some(NodeKind::Prim(PrimOp::ArrayPush)), Some([arr, _]))
            if peel_load_param(m, *arr) == peel_load_param(m, pv)
    )
}

pub(super) fn direct_push_elem_iv(
    m: &ZirModule,
    pv: ValueId,
    nv: ValueId,
    bounds: &[Option<(i128, i128)>],
) -> Option<ArrElemIv> {
    let ValueOrigin::NodeOutput { node, .. } = is_direct_push_on(m, pv, nv)
        .then(|| m.values.get(peel_load_param(m, nv)))??
        .origin
    else {
        return None;
    };
    b_at(bounds, *m.node_inputs(node)?.get(1)?).map(|(lo, hi)| ArrElemIv::Bounded(lo, hi))
}

pub(super) fn resolve_proj<T: Copy>(
    m: &ZirModule,
    agg: ValueId,
    d: usize,
    extract: impl Copy + Fn(NodeId) -> Option<ValueId>,
    lookup: impl Copy + Fn(ValueId) -> Option<T>,
    join: impl Copy + Fn(T, T) -> T,
) -> Option<T> {
    let ap = (d < MAX_REC_DEPTH).then(|| peel_load_param(m, agg))?;
    let ValueOrigin::NodeOutput { node, index } = m.values.get(ap)?.origin else {
        return None;
    };
    if let Some(fv) = extract(node) {
        return lookup(fv);
    }
    let NodeKind::Gamma { branches } = m.nodes.get(node)?.kind else {
        return None;
    };
    m.gamma_branches(branches)?
        .iter()
        .try_fold(None::<T>, |acc, &br| {
            let rv = *m.regions.get(br)?.results.get(index as usize)?;
            let iv = resolve_proj(m, rv, d + 1, extract, lookup, join)?;
            Some(Some(acc.map_or(iv, |cur| join(cur, iv))))
        })
        .flatten()
}

pub(crate) fn find_record_make_field(m: &ZirModule, node: NodeId, field: SymId) -> Option<ValueId> {
    if m.nodes.get(node)?.kind != NodeKind::Prim(PrimOp::RecordMake) {
        return None;
    }
    for pair in m.node_inputs(node)?.as_chunks::<2>().0 {
        let ValueOrigin::NodeOutput { node: kn, .. } = m.values.get(pair[0])?.origin else {
            continue;
        };
        if let NodeKind::Const(cid) = m.nodes.get(kn)?.kind
            && let Some(ConstVal::Atom(sym)) = m.const_val(cid)
            && *sym == field
        {
            return Some(pair[1]);
        }
    }
    None
}

pub(crate) fn update_arr_bound(
    tbl: &mut [Option<ArrElemIv>],
    vid: ValueId,
    new_iv: ArrElemIv,
) -> bool {
    let Some(slot) = (!matches!(new_iv, ArrElemIv::Bounded(l, h) if !fits_i64(l, h)))
        .then(|| tbl.get_mut(vid.index()))
        .flatten()
    else {
        return false;
    };
    (*slot != Some(new_iv))
        .then(|| *slot = Some(new_iv))
        .is_some()
}

pub(crate) fn is_int_array(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(&f.ty, ZirType::Array(i) if **i == ZirType::Int))
}

pub(super) fn is_any_array(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
}

pub(crate) fn is_len_coll(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_) | ZirType::Bytes))
}

pub(crate) fn is_any_int(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| match &f.ty {
        ZirType::Int => true,
        ZirType::Union(ms) => ms.contains(&ZirType::Int),
        _ => false,
    })
}

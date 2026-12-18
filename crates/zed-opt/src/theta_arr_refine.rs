//! Local `Array(Int)` element-interval tracking and `Gamma`-aware `RecordGet`
//! forwarding for [`crate::theta_iv_refine`] (`O(V + E)`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::theta_iv_eval::{fits_i64, update_bound};

const MAX_REC_DEPTH: usize = 4;

/// Element-interval summary for a locally constructed `Array(Int)` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArrElemIv {
    /// Known-empty array (`ArrayMake([])`) — identity element for interval join.
    Empty,
    /// All elements are mathematically guaranteed to lie in `[lo, hi]`.
    Bounded(i128, i128),
}

impl ArrElemIv {
    pub(crate) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::Bounded(a, b), Self::Bounded(c, d)) => Self::Bounded(a.min(c), b.max(d)),
        }
    }

    pub(crate) fn is_nonneg(self) -> bool {
        matches!(self, Self::Empty | Self::Bounded(0.., _))
    }
}

/// Propagates element intervals for `Array(Int)` and `RecordGet` nodes.
pub(crate) fn propagate_array_elem_node(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    outputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    let out = outputs[0];
    match (kind, inputs) {
        (NodeKind::Prim(PrimOp::ArrayMake), _)
            if is_int_array(module, out) || (inputs.is_empty() && is_any_array(module, out)) =>
        {
            let mut iv = ArrElemIv::Empty;
            for &e in inputs {
                let Some((lo, hi)) = bounds[e.index()] else {
                    return false;
                };
                iv = iv.join(ArrElemIv::Bounded(lo, hi));
            }
            update_arr_bound(arr_bounds, out, iv)
        }
        (NodeKind::Prim(PrimOp::ArrayPush), [arr, elem]) if is_int_array(module, out) => arr_bounds
            [arr.index()]
        .zip(bounds[elem.index()])
        .is_some_and(|(a_iv, (elo, ehi))| {
            update_arr_bound(arr_bounds, out, a_iv.join(ArrElemIv::Bounded(elo, ehi)))
        }),
        (NodeKind::Prim(PrimOp::ArrayGet), [arr, _]) if is_any_int(module, out) => {
            matches_bounded(arr_bounds[arr.index()]).is_some_and(|iv| update_bound(bounds, out, iv))
        }
        (NodeKind::Prim(PrimOp::RecordGet(field)), [rec, ..]) if is_int_array(module, out) => {
            resolve_record_field_arr(module, *rec, field, arr_bounds, 0)
                .is_some_and(|iv| update_arr_bound(arr_bounds, out, iv))
        }
        (NodeKind::Prim(PrimOp::RecordGet(field)), [rec, ..]) if is_pure_int(module, out) => {
            resolve_record_field_int(module, *rec, field, bounds, 0)
                .is_some_and(|iv| update_bound(bounds, out, iv))
        }
        (NodeKind::Prim(PrimOp::ArraySlice), [arr, _, _]) if is_int_array(module, out) => {
            arr_bounds[arr.index()].is_some_and(|iv| update_arr_bound(arr_bounds, out, iv))
        }
        (NodeKind::Prim(PrimOp::ArrayConcat), [lhs, rhs]) if is_int_array(module, out) => {
            arr_bounds[lhs.index()]
                .zip(arr_bounds[rhs.index()])
                .is_some_and(|(a, b)| update_arr_bound(arr_bounds, out, a.join(b)))
        }
        (NodeKind::Prim(PrimOp::ArraySet), [arr, _, elem]) if is_int_array(module, out) => {
            arr_bounds[arr.index()]
                .zip(bounds[elem.index()])
                .is_some_and(|(a_iv, (elo, ehi))| {
                    update_arr_bound(arr_bounds, out, a_iv.join(ArrElemIv::Bounded(elo, ehi)))
                })
        }
        (NodeKind::Prim(PrimOp::TupleGet(idx)), [tup, ..]) if is_int_array(module, out) => {
            resolve_tuple_elem(module, *tup, idx)
                .and_then(|v| arr_bounds[v.index()])
                .is_some_and(|iv| update_arr_bound(arr_bounds, out, iv))
        }
        (NodeKind::Prim(PrimOp::TupleGet(idx)), [tup, ..]) if is_pure_int(module, out) => {
            resolve_tuple_elem(module, *tup, idx)
                .and_then(|v| bounds[v.index()])
                .is_some_and(|iv| update_bound(bounds, out, iv))
        }
        _ => false,
    }
}

const fn matches_bounded(iv: Option<ArrElemIv>) -> Option<(i128, i128)> {
    match iv {
        Some(ArrElemIv::Bounded(lo, hi)) => Some((lo, hi)),
        _ => None,
    }
}

/// Forwards `Array(Int)` element bounds into child region parameters.
pub(crate) fn forward_arr_params(
    module: &ZirModule,
    rid: RegionId,
    outer_inputs: &[ValueId],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    let mut changed = false;
    if let Some(reg) = module.regions.get(rid) {
        for (&pvid, &outer) in reg.params.iter().zip(outer_inputs.iter()) {
            if is_int_array(module, pvid)
                && let Some(iv) = arr_bounds[outer.index()]
            {
                changed |= update_arr_bound(arr_bounds, pvid, iv);
            }
        }
    }
    changed
}

/// Joins `Array(Int)` element bounds across `Gamma`/`ElseHandle` branch results.
pub(crate) fn join_arr_branch_outputs(
    module: &ZirModule,
    branches: &[RegionId],
    outputs: &[ValueId],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    if branches.is_empty() {
        return false;
    }
    let mut changed = false;
    for (i, &out) in outputs.iter().enumerate() {
        if !is_int_array(module, out) {
            continue;
        }
        let mut acc: Option<ArrElemIv> = None;
        let mut all_ok = true;
        for &br in branches {
            let iv = module
                .regions
                .get(br)
                .and_then(|r| r.results.get(i).copied())
                .and_then(|rv| arr_bounds[rv.index()]);
            if let Some(iv) = iv {
                acc = Some(acc.map_or(iv, |cur| cur.join(iv)));
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok && let Some(iv) = acc {
            changed |= update_arr_bound(arr_bounds, out, iv);
        }
    }
    changed
}

/// Propagates `Array(Int)` element bounds across `Theta` array-builder slots.
pub(crate) fn refine_theta_array_slots(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    bounds: &[Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    let mut changed = false;
    for (slot, &pvid) in module
        .regions
        .get(body)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .enumerate()
    {
        let Some((init_iv, next_v)) = is_int_array(module, pvid)
            .then(|| {
                let init_v = *inputs.get(slot)?;
                let next_v = *module.regions.get(body)?.results.get(slot + 1)?;
                Some((arr_bounds[init_v.index()]?, next_v))
            })
            .flatten()
        else {
            continue;
        };
        let joined = if next_v == pvid {
            Some(init_iv)
        } else {
            arr_bounds[next_v.index()]
                .or_else(|| direct_push_elem_iv(module, pvid, next_v, bounds))
                .map(|niv| init_iv.join(niv))
        };
        if let Some(iv) = joined {
            changed |= update_arr_bound(arr_bounds, pvid, iv);
            changed |= outputs
                .get(slot)
                .is_some_and(|&out_v| update_arr_bound(arr_bounds, out_v, iv));
        }
    }
    changed
}

/// Collects all non-`@cryptosafe` subregions rooted at `root` in preorder.
pub(crate) fn collect_subregions_preorder(
    module: &ZirModule,
    root: RegionId,
    in_crypto: &[bool],
) -> Vec<RegionId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if in_crypto[rid.index()] {
            continue;
        }
        out.push(rid);
        let mut children = Vec::new();
        for node in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| &r.nodes)
            .iter()
            .filter_map(|&nid| module.nodes.get(nid))
        {
            match node.kind {
                NodeKind::Gamma { branches } => {
                    children.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    children.push(body);
                    children.extend(
                        module
                            .else_arms(arms)
                            .unwrap_or(&[])
                            .iter()
                            .map(|a| a.handler),
                    );
                    children.extend(default_arm);
                }
                NodeKind::Theta { body } => children.push(body),
                _ => {}
            }
        }
        for c in children.into_iter().rev() {
            stack.push(c);
        }
    }
    out
}

fn direct_push_elem_iv(
    module: &ZirModule,
    pvid: ValueId,
    next_v: ValueId,
    bounds: &[Option<(i128, i128)>],
) -> Option<ArrElemIv> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(next_v).map(|v| v.origin)
    else {
        return None;
    };
    let [arr, elem] = module.node_inputs(node).unwrap_or(&[]) else {
        return None;
    };
    (module.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::ArrayPush))
        && *arr == pvid)
        .then(|| bounds[elem.index()].map(|(lo, hi)| ArrElemIv::Bounded(lo, hi)))
        .flatten()
}

fn resolve_record_field_arr(
    module: &ZirModule,
    rec: ValueId,
    field: SymId,
    arr_bounds: &[Option<ArrElemIv>],
    depth: usize,
) -> Option<ArrElemIv> {
    resolve_record_field(
        module,
        rec,
        field,
        depth,
        |v| arr_bounds[v.index()],
        ArrElemIv::join,
    )
}

fn resolve_record_field_int(
    module: &ZirModule,
    rec: ValueId,
    field: SymId,
    bounds: &[Option<(i128, i128)>],
    depth: usize,
) -> Option<(i128, i128)> {
    resolve_record_field(
        module,
        rec,
        field,
        depth,
        |v| bounds[v.index()],
        |(a, b), (c, d)| (a.min(c), b.max(d)),
    )
}

fn resolve_record_field<T: Copy>(
    module: &ZirModule,
    rec: ValueId,
    field: SymId,
    depth: usize,
    lookup: impl Copy + Fn(ValueId) -> Option<T>,
    join: impl Copy + Fn(T, T) -> T,
) -> Option<T> {
    let ValueOrigin::NodeOutput { node, index } = (depth < MAX_REC_DEPTH)
        .then(|| module.values.get(rec).map(|v| v.origin))
        .flatten()?
    else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::RecordMake) => lookup(find_record_make_field(module, node, field)?),
        NodeKind::Gamma { branches } => {
            let mut acc: Option<T> = None;
            for &br in module.gamma_branches(branches)? {
                let rv = *module.regions.get(br)?.results.get(index as usize)?;
                let iv = resolve_record_field(module, rv, field, depth + 1, lookup, join)?;
                acc = Some(acc.map_or(iv, |cur| join(cur, iv)));
            }
            acc
        }
        _ => None,
    }
}

fn find_record_make_field(
    module: &ZirModule,
    node: zed_zir::NodeId,
    field: SymId,
) -> Option<ValueId> {
    let ins = module.node_inputs(node)?;
    for pair in ins.as_chunks::<2>().0 {
        let ValueOrigin::NodeOutput { node: kn, .. } = module.values.get(pair[0])?.origin else {
            continue;
        };
        if let NodeKind::Const(cid) = module.nodes.get(kn)?.kind
            && let Some(ConstVal::Atom(sym)) = module.const_val(cid)
            && *sym == field
        {
            return Some(pair[1]);
        }
    }
    None
}

fn update_arr_bound(arr_bounds: &mut [Option<ArrElemIv>], vid: ValueId, new_iv: ArrElemIv) -> bool {
    if let ArrElemIv::Bounded(lo, hi) = new_iv
        && !fits_i64(lo, hi)
    {
        return false;
    }
    let idx = vid.index();
    if arr_bounds[idx] == Some(new_iv) {
        return false;
    }
    arr_bounds[idx] = Some(new_iv);
    true
}

fn is_pure_int(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
}

fn is_int_array(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(&f.ty, ZirType::Array(inner) if **inner == ZirType::Int))
}

fn is_any_array(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
}

fn is_any_int(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| match &f.ty {
        ZirType::Int => true,
        ZirType::Union(members) => members.contains(&ZirType::Int),
        _ => false,
    })
}

fn resolve_tuple_elem(module: &ZirModule, tup: ValueId, idx: u32) -> Option<ValueId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(tup)?.origin else {
        return None;
    };
    if module.nodes.get(node)?.kind != NodeKind::Prim(PrimOp::TupleMake) {
        return None;
    }
    module.node_inputs(node)?.get(idx as usize).copied()
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec};

    #[test]
    fn propagate_slice_concat_set_and_tuple_get_bounds() {
        let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
        let (fi, at) = (
            EdgeFact::typed(ZirType::Int),
            ZirType::Array(Box::new(ZirType::Int)),
        );
        let (fa, ft) = (
            EdgeFact::typed(at.clone()),
            EdgeFact::typed(ZirType::Tuple(vec![at, ZirType::Int])),
        );
        let Ok((fid, r, _)) = b.begin_function(
            it.intern("f"),
            &[ParamSpec {
                name: None,
                fact: fi.clone(),
            }],
            true,
            sp,
        ) else {
            return;
        };
        b.set_entry(fid);
        let c = |b: &mut ModuleBuilder, n: i64| {
            b.emit_const(r, ConstVal::Int(Int::from(n)), fi.clone(), sp)
                .map_or(ValueId(0), |x| x.1)
        };
        let p = |b: &mut ModuleBuilder, op, ins: &[ValueId], f: &EdgeFact| {
            b.emit_prim(r, op, ins, f.clone(), sp)
                .map_or(ValueId(0), |x| x.1)
        };
        let (c0, c5, c9) = (c(&mut b, 0), c(&mut b, 5), c(&mut b, 9));
        let (a1, a2) = (
            p(&mut b, PrimOp::ArrayMake, &[c0, c5], &fa),
            p(&mut b, PrimOp::ArrayMake, &[c9], &fa),
        );
        let sl = p(&mut b, PrimOp::ArraySlice, &[a1, c0, c5], &fa);
        let cc = p(&mut b, PrimOp::ArrayConcat, &[sl, a2], &fa);
        let st = p(&mut b, PrimOp::ArraySet, &[a1, c0, c9], &fa);
        let tp = p(&mut b, PrimOp::TupleMake, &[cc, c5], &ft);
        let (t0, t1) = (
            p(&mut b, PrimOp::TupleGet(0), &[tp], &fa),
            p(&mut b, PrimOp::TupleGet(1), &[tp], &fi),
        );
        let _ = b.set_region_results(r, &[t1]);
        let m = b.finish();
        let (mut bs, mut ab) = (vec![None; m.values.len()], vec![None; m.values.len()]);
        (bs[c0.index()], bs[c5.index()], bs[c9.index()]) =
            (Some((0, 0)), Some((5, 5)), Some((9, 9)));
        for &nid in &m.regions.get(r).map_or(Vec::new(), |x| x.nodes.clone()) {
            let outs = m.node_outputs(nid).unwrap_or(&[]);
            if let (Some(n), false) = (m.nodes.get(nid), outs.is_empty()) {
                propagate_array_elem_node(
                    &m,
                    n.kind,
                    m.node_inputs(nid).unwrap_or(&[]),
                    outs,
                    &mut bs,
                    &mut ab,
                );
            }
        }
        assert_eq!(ab[sl.index()], Some(ArrElemIv::Bounded(0, 5)));
        assert_eq!(ab[cc.index()], Some(ArrElemIv::Bounded(0, 9)));
        assert_eq!(ab[st.index()], Some(ArrElemIv::Bounded(0, 9)));
        assert_eq!(ab[t0.index()], Some(ArrElemIv::Bounded(0, 9)));
        assert_eq!(bs[t1.index()], Some((5, 5)));
    }
}

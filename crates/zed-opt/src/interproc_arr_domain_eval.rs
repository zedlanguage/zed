//! Abstract transfer functions for interprocedural array-length, array-element,
//! and closed-world scalar interval propagation.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use super::{
    ArrIv, PropState, ValFacts, infer_theta_trips, intersect_iv, is_any_arr, is_arr1, is_arr2,
    is_bytes, is_nested_coll_arr, is_tighter_i64, join_arr, prim_node_of, slice_len_interval,
};
use crate::theta_iv_eval::{
    MAX_CONTIG_COLL_LEN, MAX_RUNTIME_COLL_LEN, eval_prim_interval_with, eval_static_bool_with,
    is_pure_int, norm_lt_cmp, peel_load_param,
};
use crate::theta_iv_refine::theta_arr_refine::{
    find_record_make_field, is_direct_push_on, preserves_coll_len,
};

const MAX_THETA_ITERS: usize = 4;

pub(super) fn eval_region(st: &mut PropState<'_>, rid: RegionId) {
    let Some(reg) = st.m.regions.get(rid) else {
        return;
    };
    for &nid in &reg.nodes {
        let Some(node) = st.m.nodes.get(nid) else {
            continue;
        };
        let (ins, outs) = (
            st.m.node_inputs(nid).unwrap_or(&[]),
            st.m.node_outputs(nid).unwrap_or(&[]),
        );
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                    apply_facts(st, ov, st.vals[pv.index()], st.vals[pv.index()].refine_int);
                }
            }
            NodeKind::Prim(op) => {
                if let Some(&out) = outs.first() {
                    eval_prim(st, op, ins, out);
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(c),
            } => {
                if let Some(&ov) = outs.first()
                    && !st.crypto.get(c.index()).copied().unwrap_or(true)
                    && let Some(&ret) = st.fn_ret.get(c.index())
                {
                    apply_facts(st, ov, ret, true);
                }
            }
            NodeKind::Gamma { branches } => eval_gamma(st, branches, ins, outs),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => eval_else(st, body, arms, default_arm, ins, outs),
            NodeKind::Theta { body } => eval_theta(st, body, ins, outs),
            _ => {}
        }
    }
}

fn apply_facts(st: &mut PropState<'_>, dst: ValueId, src: ValFacts, allow_refine: bool) {
    let base = st.seed_int[dst.index()];
    let int_iv = intersect_iv(base, src.int_iv);
    st.vals[dst.index()] = ValFacts {
        int_iv,
        refine_int: allow_refine && int_iv.is_some_and(|iv| is_tighter_i64(base, iv)),
        ..src
    };
}

fn set_refined_int(st: &mut PropState<'_>, out: ValueId, cand: Option<(i128, i128)>, force: bool) {
    let base = st.seed_int[out.index()];
    let merged = intersect_iv(base, cand);
    st.vals[out.index()].int_iv = merged;
    st.vals[out.index()].refine_int = force && merged.is_some_and(|iv| is_tighter_i64(base, iv));
}

fn eval_prim(st: &mut PropState<'_>, op: PrimOp, ins: &[ValueId], out: ValueId) {
    let k_len = ins.len() as i128;
    match op {
        PrimOp::BytesMake if is_bytes(st.m, out) => {
            st.vals[out.index()].len1 = Some((k_len, k_len));
        }
        PrimOp::ArrayMake if is_any_arr(st.m, out) => eval_array_make(st, ins, out, k_len),
        PrimOp::ArrayPush | PrimOp::ArraySet => {
            let (Some(&arr), Some(&el)) = (ins.first(), ins.last()) else {
                return;
            };
            let (av, ev) = (st.vals[arr.index()], st.vals[el.index()]);
            st.vals[out.index()].len1 = if op == PrimOp::ArrayPush {
                av.len1
                    .and_then(|(l, h)| l.checked_add(1).zip(h.checked_add(1)))
            } else {
                av.len1
            };
            if is_arr1(st.m, out) {
                st.vals[out.index()].arr1 =
                    join_arr(av.arr1, ev.int_iv.map(|(l, h)| ArrIv::Bounded(l, h)));
            } else if is_arr2(st.m, out) {
                st.vals[out.index()].arr2 = join_arr(av.arr2, ev.arr1);
            }
            if is_nested_coll_arr(st.m, out) {
                st.vals[out.index()].len2 =
                    join_arr(av.len2, ev.len1.map(|(l, h)| ArrIv::Bounded(l, h)));
            }
        }
        PrimOp::ArrayConcat | PrimOp::BytesConcat => {
            let [a, b] = ins else { return };
            let (va, vb) = (st.vals[a.index()], st.vals[b.index()]);
            st.vals[out.index()].len1 = va
                .len1
                .zip(vb.len1)
                .and_then(|((la, ha), (lb, hb))| la.checked_add(lb).zip(ha.checked_add(hb)));
            if op == PrimOp::ArrayConcat {
                if is_arr1(st.m, out) {
                    st.vals[out.index()].arr1 = join_arr(va.arr1, vb.arr1);
                } else if is_arr2(st.m, out) {
                    st.vals[out.index()].arr2 = join_arr(va.arr2, vb.arr2);
                }
                if is_nested_coll_arr(st.m, out) {
                    st.vals[out.index()].len2 = join_arr(va.len2, vb.len2);
                }
            }
        }
        PrimOp::ArraySlice | PrimOp::BytesSlice => {
            if let [a, s, e] = ins {
                let va = st.vals[a.index()];
                let sl = va.len1.map(|cl| {
                    slice_len_interval(cl, st.vals[s.index()].int_iv, st.vals[e.index()].int_iv)
                });
                st.vals[out.index()] = ValFacts { len1: sl, ..va };
            }
        }
        _ => eval_access_or_scalar_prim(st, op, ins, out),
    }
}

fn eval_array_make(st: &mut PropState<'_>, ins: &[ValueId], out: ValueId, k_len: i128) {
    st.vals[out.index()].len1 = Some((k_len, k_len));
    if ins.is_empty() {
        let e = Some(ArrIv::Empty);
        (
            st.vals[out.index()].arr1,
            st.vals[out.index()].arr2,
            st.vals[out.index()].len2,
        ) = (e, e, e);
        return;
    }
    if is_arr1(st.m, out) {
        st.vals[out.index()].arr1 = ins.iter().try_fold(ArrIv::Empty, |iv, &e| {
            st.vals[e.index()]
                .int_iv
                .map(|(l, h)| iv.join(ArrIv::Bounded(l, h)))
        });
    } else if is_arr2(st.m, out) {
        st.vals[out.index()].arr2 = ins.iter().try_fold(ArrIv::Empty, |iv, &e| {
            st.vals[e.index()].arr1.map(|a| iv.join(a))
        });
    }
    if is_nested_coll_arr(st.m, out) {
        st.vals[out.index()].len2 = ins.iter().try_fold(ArrIv::Empty, |iv, &e| {
            st.vals[e.index()]
                .len1
                .map(|(l, h)| iv.join(ArrIv::Bounded(l, h)))
        });
    }
}

fn eval_access_or_scalar_prim(st: &mut PropState<'_>, op: PrimOp, ins: &[ValueId], out: ValueId) {
    match op {
        PrimOp::ArrayLen | PrimOp::BytesLen => {
            let [a] = ins else { return };
            let (iv, force) = match st.vals[a.index()].len1 {
                Some(lv) => (lv, true),
                None if op == PrimOp::BytesLen => ((0, MAX_CONTIG_COLL_LEN), true),
                None => ((0, MAX_RUNTIME_COLL_LEN), false),
            };
            set_refined_int(st, out, Some(iv), force);
        }
        PrimOp::BytesGet | PrimOp::StrByteAt if is_int_or_union(st.m, out) => {
            set_refined_int(st, out, Some((0, 255)), true);
        }
        PrimOp::ArrayGet => {
            let Some(&arr) = ins.first() else { return };
            let va = st.vals[arr.index()];
            if is_int_or_union(st.m, out) {
                let bnd = match va.arr1 {
                    Some(ArrIv::Bounded(lo, hi)) => Some((lo, hi)),
                    _ => None,
                };
                set_refined_int(st, out, bnd, bnd.is_some());
            } else {
                if is_arr1_or_union(st.m, out) {
                    st.vals[out.index()].arr1 = va.arr2;
                }
                if let Some(ArrIv::Bounded(l, h)) = va.len2 {
                    st.vals[out.index()].len1 = Some((l, h));
                }
            }
        }
        PrimOp::RecordGet(field) => {
            if let Some(&rec) = ins.first()
                && let Some(f) =
                    resolve_agg_facts(st, rec, 0, &|n| find_record_make_field(st.m, n, field))
            {
                apply_facts(st, out, f, f.refine_int);
            }
        }
        PrimOp::TupleGet(idx) => {
            if let Some(&tup) = ins.first()
                && let Some(f) = resolve_agg_facts(st, tup, 0, &|n| {
                    (st.m.nodes.get(n)?.kind == NodeKind::Prim(PrimOp::TupleMake))
                        .then(|| st.m.node_inputs(n)?.get(idx as usize).copied())
                        .flatten()
                })
            {
                apply_facts(st, out, f, f.refine_int);
            }
        }
        _ if is_pure_int(st.m, out) => {
            let force = ins.iter().any(|&v| st.vals[v.index()].refine_int)
                || matches!(op, PrimOp::Mod | PrimOp::BitAnd);
            if let Some(iv) = eval_prim_interval_with(op, ins, &|v| st.vals[v.index()].int_iv) {
                set_refined_int(st, out, Some(iv), force);
            }
        }
        _ => {}
    }
}

fn resolve_agg_facts(
    st: &PropState<'_>,
    agg: ValueId,
    d: usize,
    extract: &dyn Fn(NodeId) -> Option<ValueId>,
) -> Option<ValFacts> {
    let ap = (d < 6).then(|| peel_load_param(st.m, agg))?;
    match st.m.values.get(ap)?.origin {
        ValueOrigin::RegionParam { region, index } => {
            let (fid, _) =
                st.m.funcs
                    .iter_enumerated()
                    .find(|(_, f)| f.body == region)?;
            let sites = st.closed[fid.index()].then(|| &st.calls[fid.index()])?;
            let vs: Option<Vec<_>> = sites
                .iter()
                .map(|s| s.get(index as usize).copied())
                .collect();
            join_agg_vals(st, &vs?, d + 1, extract)
        }
        ValueOrigin::NodeOutput { node, index } => {
            if let Some(fv) = extract(node) {
                return Some(st.vals[fv.index()]);
            }
            match st.m.nodes.get(node).map(|n| n.kind)? {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(c),
                } if index == 0 && !st.crypto.get(c.index()).copied().unwrap_or(true) => {
                    let rs =
                        st.m.funcs
                            .get(c)
                            .and_then(|f| st.m.regions.get(f.body))
                            .map(|r| r.results.as_slice())?;
                    (rs.len() == 1)
                        .then(|| resolve_agg_facts(st, rs[0], d + 1, extract))
                        .flatten()
                }
                NodeKind::Gamma { branches } => {
                    let vs: Option<Vec<_>> =
                        st.m.gamma_branches(branches)?
                            .iter()
                            .map(|&br| {
                                st.m.regions
                                    .get(br)
                                    .and_then(|r| r.results.get(index as usize).copied())
                            })
                            .collect();
                    join_agg_vals(st, &vs?, d + 1, extract)
                }
                _ => None,
            }
        }
    }
}

fn join_agg_vals(
    st: &PropState<'_>,
    vs: &[ValueId],
    d: usize,
    extract: &dyn Fn(NodeId) -> Option<ValueId>,
) -> Option<ValFacts> {
    let mut acc: Option<ValFacts> = None;
    for &v in vs {
        let f = resolve_agg_facts(st, v, d, extract)?;
        acc = Some(acc.map_or(f, |cur| cur.join(f)));
    }
    acc
}

fn forward_params(st: &mut PropState<'_>, rid: RegionId, ins: &[ValueId], off: usize) {
    if let Some(reg) = st.m.regions.get(rid) {
        for (&pv, &ov) in reg.params.iter().skip(off).zip(ins) {
            apply_facts(st, pv, st.vals[ov.index()], st.vals[ov.index()].refine_int);
        }
    }
}

fn eval_gamma(st: &mut PropState<'_>, branches: IdSpan, ins: &[ValueId], outs: &[ValueId]) {
    let (brs, fwd) = (
        st.m.gamma_branches(branches).unwrap_or(&[]),
        ins.get(1..).unwrap_or(&[]),
    );
    let sel = ins.first().copied();
    let choice =
        sel.and_then(|s| eval_static_bool_with(st.m, s, &|v| st.vals[v.index()].int_iv, 0));
    for (idx, &br) in brs.iter().enumerate() {
        forward_params(st, br, fwd, 0);
        let saved = (brs.len() == 2)
            .then(|| sel.and_then(|s| narrow_guard(st, s, idx == 1, br, fwd)))
            .flatten();
        eval_region(st, br);
        if let Some((vi, old)) = saved {
            st.vals[vi] = old;
        }
    }
    let live: &[RegionId] = match (choice, brs) {
        (Some(false), [b0, _]) => std::slice::from_ref(b0),
        (Some(true), [_, b1]) => std::slice::from_ref(b1),
        _ => brs,
    };
    join_region_outputs(st, live, outs);
}

fn narrow_guard(
    st: &mut PropState<'_>,
    sel: ValueId,
    want: bool,
    br: RegionId,
    fwd: &[ValueId],
) -> Option<(usize, ValFacts)> {
    let (NodeKind::Prim(op), [a, b]) = prim_node_of(st.m, peel_load_param(st.m, sel))? else {
        return None;
    };
    let (lhs, rhs, strict) = norm_lt_cmp(op, *a, *b, !want)?;
    let nl = st.vals[lhs.index()].int_iv?.0 + i128::from(strict);
    let (r_lo, r_hi) = st.vals[rhs.index()].int_iv?;
    (nl <= r_hi && nl > r_lo).then(|| {
        let rp = peel_load_param(st.m, rhs);
        let old = st.vals[rp.index()];
        st.vals[rp.index()].int_iv = Some((nl, r_hi));
        if let Some(pos) = fwd.iter().position(|&f| peel_load_param(st.m, f) == rp)
            && let Some(&bp) = st.m.regions.get(br).and_then(|r| r.params.get(pos))
        {
            st.vals[bp.index()].int_iv = Some((nl, r_hi));
        }
        (rp.index(), old)
    })
}

fn eval_else(
    st: &mut PropState<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    ins: &[ValueId],
    outs: &[ValueId],
) {
    let mut regs = vec![body];
    regs.extend(
        st.m.else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| a.handler),
    );
    regs.extend(default_arm);
    for (idx, &r) in regs.iter().enumerate() {
        forward_params(st, r, ins, usize::from(idx > 0));
        eval_region(st, r);
    }
    join_region_outputs(st, &regs, outs);
}

fn join_region_outputs(st: &mut PropState<'_>, regs: &[RegionId], outs: &[ValueId]) {
    if regs.is_empty() {
        return;
    }
    for (k, &ov) in outs.iter().enumerate() {
        let joined = regs.iter().try_fold(None::<ValFacts>, |acc, &r| {
            let f = st.vals[st.m.regions.get(r)?.results.get(k)?.index()];
            Some(Some(acc.map_or(f, |prev| prev.join(f))))
        });
        if let Some(Some(j)) = joined {
            apply_facts(st, ov, j, j.refine_int);
        }
    }
}

fn eval_theta(st: &mut PropState<'_>, body: RegionId, ins: &[ValueId], outs: &[ValueId]) {
    let Some(reg) = st.m.regions.get(body) else {
        return;
    };
    let n = reg.params.len().min(ins.len());
    let trips = infer_theta_trips(st, reg, ins, n);
    let mut exit_lens = vec![None; n];
    for k in 0..n {
        let (src, pv) = (st.vals[ins[k].index()], reg.params[k]);
        let (bl, ol) = match (src.len1, reg.results.get(k + 1).copied(), trips) {
            (Some(l0), Some(bk), _) if preserves_coll_len(st.m, bk, pv, 0) => (Some(l0), Some(l0)),
            (Some((l0, h0)), Some(bk), Some((t0, t1))) if is_direct_push_on(st.m, pv, bk) => (
                h0.checked_add(t1 - 1).map(|h| (l0, h)),
                l0.checked_add(t0).zip(h0.checked_add(t1)),
            ),
            _ => (None, None),
        };
        exit_lens[k] = ol;
        st.vals[pv.index()] = ValFacts {
            int_iv: st.seed_int[pv.index()],
            arr1: src.arr1,
            arr2: src.arr2,
            len1: bl,
            len2: src.len2,
            refine_int: false,
        };
    }
    let converged = (0..MAX_THETA_ITERS).any(|_| !step_theta_arrays(st, body, reg, n));
    if !converged {
        for &pv in reg.params.iter().take(n) {
            (
                st.vals[pv.index()].arr1,
                st.vals[pv.index()].arr2,
                st.vals[pv.index()].len2,
            ) = (None, None, None);
        }
        eval_region(st, body);
    }
    for (k, &ov) in outs.iter().enumerate().take(n) {
        if let Some(&rv) = reg.results.get(k + 1) {
            let rf = st.vals[rv.index()];
            (st.vals[ov.index()].arr1, st.vals[ov.index()].arr2) = (rf.arr1, rf.arr2);
            (st.vals[ov.index()].len1, st.vals[ov.index()].len2) = (exit_lens[k], rf.len2);
        }
    }
}

fn step_theta_arrays(
    st: &mut PropState<'_>,
    body: RegionId,
    reg: &zed_zir::Region,
    n: usize,
) -> bool {
    eval_region(st, body);
    let mut changed = false;
    for k in 0..n {
        let Some(&bk) = reg.results.get(k + 1) else {
            continue;
        };
        let pv = reg.params[k];
        let cur = st.vals[pv.index()];
        let j = cur.join(st.vals[bk.index()]);
        let next = ValFacts {
            arr1: j.arr1,
            arr2: j.arr2,
            len2: j.len2,
            ..cur
        };
        if cur != next {
            st.vals[pv.index()] = next;
            changed = true;
        }
    }
    changed
}

fn is_int_or_union(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| match &f.ty {
        ZirType::Int => true,
        ZirType::Union(arms) => arms.contains(&ZirType::Int),
        _ => false,
    })
}

fn is_arr1_or_union(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| match &f.ty {
        ZirType::Array(i) => **i == ZirType::Int,
        ZirType::Union(arms) => arms
            .iter()
            .any(|a| matches!(a, ZirType::Array(i) if **i == ZirType::Int)),
        _ => false,
    })
}

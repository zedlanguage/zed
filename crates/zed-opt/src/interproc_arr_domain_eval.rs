//! Abstract transfer functions for interprocedural `Array(Int)` /
//! `Array(Array(Int))` element-interval propagation.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{ApplyTarget, IdSpan, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use super::{ArrIv, PropState, ValFacts, join_arr};

const MAX_THETA_ITERS: usize = 4;

pub(super) fn eval_region(st: &mut PropState<'_>, rid: RegionId) {
    let Some(reg) = st.m.regions.get(rid) else {
        return;
    };
    for &nid in &reg.nodes {
        let Some(node) = st.m.nodes.get(nid) else {
            continue;
        };
        let ins = st.m.node_inputs(nid).unwrap_or(&[]);
        let outs = st.m.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                    let src = st.vals[pv.index()];
                    st.vals[ov.index()] = ValFacts {
                        int_iv: st.seed_int[ov.index()].or(src.int_iv),
                        ..src
                    };
                }
            }
            NodeKind::Prim(op) => eval_prim(st, op, ins, outs),
            NodeKind::Apply {
                target: ApplyTarget::Direct(c),
            } => {
                if let Some(&ov) = outs.first()
                    && let Some(&ret) = st.fn_ret.get(c.index())
                {
                    st.vals[ov.index()].arr1 = ret.arr1;
                    st.vals[ov.index()].arr2 = ret.arr2;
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

fn eval_prim(st: &mut PropState<'_>, op: PrimOp, ins: &[ValueId], outs: &[ValueId]) {
    let Some(&out) = outs.first() else {
        return;
    };
    match op {
        PrimOp::ArrayMake if ins.is_empty() && is_any_arr(st.m, out) => {
            st.vals[out.index()].arr1 = Some(ArrIv::Empty);
            st.vals[out.index()].arr2 = Some(ArrIv::Empty);
        }
        PrimOp::ArrayMake if is_arr1(st.m, out) => {
            st.vals[out.index()].arr1 = ins.iter().try_fold(ArrIv::Empty, |iv, &e| {
                st.vals[e.index()]
                    .int_iv
                    .map(|(l, h)| iv.join(ArrIv::Bounded(l, h)))
            });
        }
        PrimOp::ArrayMake if is_arr2(st.m, out) => {
            st.vals[out.index()].arr2 = ins.iter().try_fold(ArrIv::Empty, |iv, &e| {
                st.vals[e.index()].arr1.map(|a| iv.join(a))
            });
        }
        PrimOp::ArrayPush | PrimOp::ArraySet => {
            if let (Some(&arr), Some(&elem)) = (ins.first(), ins.last()) {
                if is_arr1(st.m, out) {
                    let e_iv = st.vals[elem.index()]
                        .int_iv
                        .map(|(l, h)| ArrIv::Bounded(l, h));
                    st.vals[out.index()].arr1 = join_arr(st.vals[arr.index()].arr1, e_iv);
                } else if is_arr2(st.m, out) {
                    st.vals[out.index()].arr2 =
                        join_arr(st.vals[arr.index()].arr2, st.vals[elem.index()].arr1);
                }
            }
        }
        PrimOp::ArrayConcat => {
            if let [a, b] = ins {
                if is_arr1(st.m, out) {
                    st.vals[out.index()].arr1 =
                        join_arr(st.vals[a.index()].arr1, st.vals[b.index()].arr1);
                } else if is_arr2(st.m, out) {
                    st.vals[out.index()].arr2 =
                        join_arr(st.vals[a.index()].arr2, st.vals[b.index()].arr2);
                }
            }
        }
        PrimOp::ArraySlice => {
            if let Some(&arr) = ins.first() {
                st.vals[out.index()].arr1 = st.vals[arr.index()].arr1;
                st.vals[out.index()].arr2 = st.vals[arr.index()].arr2;
            }
        }
        PrimOp::ArrayGet => {
            if let Some(&arr) = ins.first() {
                if is_int_or_union(st.m, out) {
                    if let Some(ArrIv::Bounded(lo, hi)) = st.vals[arr.index()].arr1 {
                        st.vals[out.index()].int_iv = Some((lo, hi));
                        st.vals[out.index()].from_arr = true;
                    } else {
                        st.vals[out.index()].int_iv = st.seed_int[out.index()];
                        st.vals[out.index()].from_arr = false;
                    }
                } else if is_arr1_or_union(st.m, out) {
                    st.vals[out.index()].arr1 = st.vals[arr.index()].arr2;
                }
            }
        }
        _ => {}
    }
}

fn forward_params(st: &mut PropState<'_>, rid: RegionId, ins: &[ValueId], offset: usize) {
    if let Some(reg) = st.m.regions.get(rid) {
        for (&pv, &ov) in reg.params.iter().skip(offset).zip(ins.iter()) {
            let src = st.vals[ov.index()];
            st.vals[pv.index()] = ValFacts {
                int_iv: st.seed_int[pv.index()].or(src.int_iv),
                ..src
            };
        }
    }
}

fn eval_gamma(st: &mut PropState<'_>, branches: IdSpan, ins: &[ValueId], outs: &[ValueId]) {
    let brs = st.m.gamma_branches(branches).unwrap_or(&[]);
    let fwd = ins.get(1..).unwrap_or(&[]);
    for &br in brs {
        forward_params(st, br, fwd, 0);
        eval_region(st, br);
    }
    join_region_outputs(st, brs, outs);
}

fn eval_else(
    st: &mut PropState<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    ins: &[ValueId],
    outs: &[ValueId],
) {
    let mut regs = Vec::with_capacity(4);
    forward_params(st, body, ins, 0);
    eval_region(st, body);
    regs.push(body);
    for arm in st.m.else_arms(arms).unwrap_or(&[]) {
        forward_params(st, arm.handler, ins, 1);
        eval_region(st, arm.handler);
        regs.push(arm.handler);
    }
    if let Some(dr) = default_arm {
        forward_params(st, dr, ins, 1);
        eval_region(st, dr);
        regs.push(dr);
    }
    join_region_outputs(st, &regs, outs);
}

fn join_region_outputs(st: &mut PropState<'_>, regs: &[RegionId], outs: &[ValueId]) {
    if regs.is_empty() {
        return;
    }
    for (k, &ov) in outs.iter().enumerate() {
        let joined = regs.iter().try_fold(None::<ValFacts>, |acc, &r| {
            let rv = *st.m.regions.get(r)?.results.get(k)?;
            let f = st.vals[rv.index()];
            Some(Some(acc.map_or(f, |prev| prev.join(f))))
        });
        if let Some(Some(j)) = joined {
            st.vals[ov.index()].arr1 = j.arr1;
            st.vals[ov.index()].arr2 = j.arr2;
            if j.from_arr && st.seed_int[ov.index()].is_none() {
                st.vals[ov.index()].int_iv = j.int_iv;
                st.vals[ov.index()].from_arr = true;
            } else {
                st.vals[ov.index()].int_iv = st.seed_int[ov.index()];
                st.vals[ov.index()].from_arr = false;
            }
        }
    }
}

fn eval_theta(st: &mut PropState<'_>, body: RegionId, ins: &[ValueId], outs: &[ValueId]) {
    let Some(reg) = st.m.regions.get(body) else {
        return;
    };
    let n = reg.params.len().min(ins.len());
    for k in 0..n {
        let (src, pv) = (st.vals[ins[k].index()], reg.params[k]);
        st.vals[pv.index()] = ValFacts {
            int_iv: st.seed_int[pv.index()],
            arr1: src.arr1,
            arr2: src.arr2,
            from_arr: false,
        };
    }
    let mut converged = false;
    for _ in 0..MAX_THETA_ITERS {
        eval_region(st, body);
        let mut changed = false;
        for k in 0..n {
            let Some(&back) = reg.results.get(k + 1) else {
                continue;
            };
            let pv = reg.params[k];
            let j = st.vals[pv.index()].join(st.vals[back.index()]);
            let next = ValFacts {
                int_iv: st.seed_int[pv.index()],
                arr1: j.arr1,
                arr2: j.arr2,
                from_arr: false,
            };
            if st.vals[pv.index()] != next {
                st.vals[pv.index()] = next;
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        for &pv in reg.params.iter().take(n) {
            st.vals[pv.index()] = ValFacts {
                int_iv: st.seed_int[pv.index()],
                arr1: None,
                arr2: None,
                from_arr: false,
            };
        }
        eval_region(st, body);
    }
    for (k, &ov) in outs.iter().enumerate() {
        if let Some(&rv) = reg.results.get(k + 1) {
            st.vals[ov.index()].arr1 = st.vals[rv.index()].arr1;
            st.vals[ov.index()].arr2 = st.vals[rv.index()].arr2;
        }
    }
}

fn is_any_arr(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
}

fn is_arr1(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(&f.ty, ZirType::Array(i) if matches!(i.as_ref(), ZirType::Int)))
}

fn is_arr2(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| {
        matches!(
            &f.ty,
            ZirType::Array(i)
                if matches!(i.as_ref(), ZirType::Array(e) if matches!(e.as_ref(), ZirType::Int))
        )
    })
}

fn is_int_or_union(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| match &f.ty {
        ZirType::Int => true,
        ZirType::Union(arms) => arms.iter().any(|a| matches!(a, ZirType::Int)),
        _ => false,
    })
}

fn is_arr1_or_union(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| match &f.ty {
        ZirType::Array(i) => matches!(i.as_ref(), ZirType::Int),
        ZirType::Union(arms) => arms
            .iter()
            .any(|a| matches!(a, ZirType::Array(i) if matches!(i.as_ref(), ZirType::Int))),
        _ => false,
    })
}

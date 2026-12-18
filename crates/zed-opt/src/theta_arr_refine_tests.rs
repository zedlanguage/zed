//! Unit tests for [`crate::theta_arr_refine`].

use super::*;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec};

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
    let (mut bs, mut ab, mut ls) = (
        vec![None; m.values.len()],
        vec![None; m.values.len()],
        vec![None; m.values.len()],
    );
    (bs[c0.index()], bs[c5.index()], bs[c9.index()]) = (Some((0, 0)), Some((5, 5)), Some((9, 9)));
    for &nid in &m.regions.get(r).map_or(Vec::new(), |x| x.nodes.clone()) {
        let outs = m.node_outputs(nid).unwrap_or(&[]);
        if let (Some(n), false) = (m.nodes.get(nid), outs.is_empty()) {
            propagate_array_elem_node(
                &m,
                (n.kind, m.node_inputs(nid).unwrap_or(&[]), outs),
                &mut bs,
                &mut ab,
                &mut ls,
            );
        }
    }
    assert_eq!(ab[sl.index()], Some(ArrElemIv::Bounded(0, 5)));
    assert_eq!(ab[cc.index()], Some(ArrElemIv::Bounded(0, 9)));
    assert_eq!(ab[st.index()], Some(ArrElemIv::Bounded(0, 9)));
    assert_eq!(ab[t0.index()], Some(ArrElemIv::Bounded(0, 9)));
    assert_eq!(bs[t1.index()], Some((5, 5)));
}

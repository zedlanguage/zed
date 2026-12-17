#![forbid(unsafe_code)]

//! Unit tests for `gamma_tuple_split` (`Wave O25`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    DomainSummary, IntInterval, ModuleBuilder, ParamSpec, PrimOp, Purity, RegionKind, ValueRepr,
};

use crate::int_interval_prop::zir_int_closed_i128;

use super::tree::{
    BranchPlan, UseIndex, analyze_gamma_tuple, build_slot_fact, elem_int_bounds, repr_conflict,
    val_repr,
};
use super::*;

type Res = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Var {
    Happy,
    ResultUse,
    UnaryNonGet,
    BinaryUse,
    OobGet,
    NoProjs,
    ParamResult,
    SharedMake,
    ShortMake,
    OuterMake,
    TwoResults,
    Impure,
    EmptyTuple,
    StrSlotIntElem,
    ProjConflict,
    UnboundedElem,
    Crypto,
}

fn sp() -> Span {
    Span::synthetic()
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn tup_ty(v: Var) -> ZirType {
    match v {
        Var::EmptyTuple => ZirType::Tuple(Vec::new()),
        _ => ZirType::Tuple(vec![ZirType::Str, ZirType::Str, ZirType::Int, ZirType::Int]),
    }
}

struct Built {
    m: ZirModule,
    gamma: NodeId,
    br0: RegionId,
    gets: Vec<ValueId>,
    sum: ValueId,
}

/// Builds `(short, long, m, n) = if c then (a, b, x, len(a)) else (b, a, y, len(b))`.
fn build(v: Var) -> Result<Built, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_p = if v == Var::UnboundedElem {
        EdgeFact::typed(ZirType::Int)
    } else {
        iv(0, 10)
    };
    let params = [
        p(EdgeFact::typed(ZirType::Str)),
        p(EdgeFact::typed(ZirType::Str)),
        p(int_p),
        p(iv(5, 20)),
        p(EdgeFact::typed(ZirType::Bool)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("distance"), &params, true, sp())?;
    b.set_entry(fid);
    if v == Var::Crypto {
        b.record_cryptosafe(fid);
    }
    let (a, bs, x, y, c) = (pv[0], pv[1], pv[2], pv[3], pv[4]);
    let tt = tup_ty(v);
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, outer_make) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[a, bs, x, y],
        EdgeFact::typed(tt.clone()),
        sp(),
    )?;
    let br_ps = [
        p(EdgeFact::typed(ZirType::Str)),
        p(EdgeFact::typed(ZirType::Str)),
        p(EdgeFact::typed(ZirType::Int)),
        p(iv(5, 20)),
    ];
    let (br0, q0) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, l0) = b.emit_prim(br0, PrimOp::StrByteLen, &[q0[0]], int_f.clone(), sp())?;
    let elems0: Vec<ValueId> = match v {
        Var::ShortMake => vec![q0[0], q0[1], x],
        Var::StrSlotIntElem => vec![x, q0[1], x, l0],
        _ => vec![q0[0], q0[1], x, l0],
    };
    let (_, mk0) = b.emit_prim(
        br0,
        PrimOp::TupleMake,
        &elems0,
        EdgeFact::typed(tt.clone()),
        sp(),
    )?;
    if v == Var::SharedMake {
        b.emit_prim(
            br0,
            PrimOp::TupleGet(0),
            &[mk0],
            EdgeFact::typed(ZirType::Str),
            sp(),
        )?;
    }
    let r0 = match v {
        Var::ParamResult => vec![q0[0]],
        Var::OuterMake => vec![outer_make],
        Var::TwoResults => vec![mk0, mk0],
        _ => vec![mk0],
    };
    b.set_region_results(br0, &r0)?;
    let (br1, q1) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let (_, l1) = b.emit_prim(br1, PrimOp::StrByteLen, &[q1[1]], int_f.clone(), sp())?;
    let (_, mk1) = b.emit_prim(
        br1,
        PrimOp::TupleMake,
        &[q1[1], q1[0], q1[3], l1],
        EdgeFact::typed(tt.clone()),
        sp(),
    )?;
    b.set_region_results(br1, &[mk1])?;
    let mut tf = EdgeFact::typed(tt);
    if v == Var::Impure {
        tf = tf.with_purity(Purity::Impure);
    }
    let (gamma, gouts) = b.emit_gamma(root, c, &[a, bs, x, y], &[br0, br1], &[tf], sp())?;
    let tup = gouts[0];
    let mut gets = Vec::new();
    if v != Var::NoProjs {
        for (i, ty) in [ZirType::Str, ZirType::Str, ZirType::Int]
            .into_iter()
            .enumerate()
        {
            let f = if v == Var::ProjConflict && i == 0 {
                iv(0, 1)
            } else {
                EdgeFact::typed(ty)
            };
            let idx = if v == Var::OobGet && i == 2 {
                9
            } else {
                u32::try_from(i)?
            };
            gets.push(b.emit_prim(root, PrimOp::TupleGet(idx), &[tup], f, sp())?.1);
        }
    }
    if v == Var::UnaryNonGet {
        b.emit_prim(
            root,
            PrimOp::Not,
            &[tup],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
    }
    if v == Var::BinaryUse {
        b.emit_prim(
            root,
            PrimOp::Eq,
            &[tup, tup],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
    }
    let (inner_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let get3 = if v == Var::NoProjs {
        b.emit_const(inner_t, ConstVal::Int(Int::from(1)), iv(1, 1), sp())?
            .1
    } else {
        b.emit_prim(inner_t, PrimOp::TupleGet(3), &[tup], int_f.clone(), sp())?
            .1
    };
    b.set_region_results(inner_t, &[get3])?;
    let (inner_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, zero) = b.emit_const(inner_f, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    b.set_region_results(inner_f, &[zero])?;
    let (_, iouts) = b.emit_gamma(
        root,
        c,
        &[],
        &[inner_f, inner_t],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let lhs = gets.get(2).copied().unwrap_or(iouts[0]);
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[lhs, iouts[0]], int_f, sp())?;
    let res = if v == Var::ResultUse {
        vec![sum, tup]
    } else {
        vec![sum]
    };
    b.set_region_results(root, &res)?;
    gets.push(get3);
    Ok(Built {
        m: b.finish(),
        gamma,
        br0,
        gets,
        sum,
    })
}

fn closed(m: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    zir_int_closed_i128(m, vid)
}

#[test]
fn splits_tuple_gamma_into_multi_output_gamma_with_interval_facts() -> Res {
    let Built {
        mut m,
        gamma,
        br0,
        gets,
        sum,
    } = build(Var::Happy)?;
    let rep = split_gamma_tuples(&mut m)?;
    assert_eq!(
        rep,
        GammaTupleSplitReport {
            gammas_split: 1,
            tuple_makes_eliminated: 2,
            tuple_gets_folded: 4,
        }
    );
    let outs = m.node_outputs(gamma).ok_or("outs")?.to_vec();
    assert_eq!(outs.len(), 4);
    assert_eq!(m.edge_fact(outs[0]).ok_or("f0")?.ty, ZirType::Str);
    assert_eq!(
        m.edge_fact(outs[0]).ok_or("f0")?.value_repr(),
        ValueRepr::HeapRc
    );
    assert_eq!(closed(&m, outs[2]), Some((0, 20)));
    assert_eq!(closed(&m, outs[3]), Some((0, 1i128 << 60)));
    assert_eq!(
        m.edge_fact(outs[3]).ok_or("f3")?.value_repr(),
        ValueRepr::UnboxedScalar
    );
    assert_eq!(m.regions.get(br0).ok_or("br0")?.results.len(), 4);
    assert_eq!(m.node_inputs(gamma).ok_or("ins")?.len(), 5);
    for &g in &gets {
        assert_eq!(m.edge_fact(g).ok_or("g")?.ty, ZirType::Unit);
    }
    let ValueOrigin::NodeOutput { node: sum_nid, .. } = m.values.get(sum).ok_or("sum")?.origin
    else {
        return Err("sum origin".into());
    };
    assert_eq!(m.node_inputs(sum_nid).ok_or("sum ins")?[0], outs[2]);
    let inner_t = (0..m.regions.len())
        .filter_map(|i| m.regions.get(RegionId(i as u32)))
        .filter(|r| r.results.contains(&outs[3]))
        .count();
    assert_eq!(inner_t, 1);

    let again = split_gamma_tuples(&mut m)?;
    assert_eq!(again, GammaTupleSplitReport::default());
    Ok(())
}

#[test]
fn unbounded_branch_element_keeps_plain_int_fact() -> Res {
    let Built { mut m, gamma, .. } = build(Var::UnboundedElem)?;
    let rep = split_gamma_tuples_validated(&mut m);
    assert_eq!(rep.gammas_split, 1);
    let outs = m.node_outputs(gamma).ok_or("outs")?.to_vec();
    assert_eq!(closed(&m, outs[2]), None);
    assert_eq!(
        m.edge_fact(outs[2]).ok_or("f2")?.value_repr(),
        ValueRepr::Mixed
    );
    Ok(())
}

#[test]
fn rejects_every_unsafe_or_unsupported_shape() -> Res {
    for v in [
        Var::ResultUse,
        Var::UnaryNonGet,
        Var::BinaryUse,
        Var::OobGet,
        Var::NoProjs,
        Var::ParamResult,
        Var::SharedMake,
        Var::ShortMake,
        Var::OuterMake,
        Var::TwoResults,
        Var::Impure,
        Var::EmptyTuple,
        Var::StrSlotIntElem,
        Var::ProjConflict,
        Var::Crypto,
    ] {
        let Built { mut m, gamma, .. } = build(v)?;
        let before = m.node_outputs(gamma).ok_or("outs")?.len();
        let rep = split_gamma_tuples_validated(&mut m);
        assert_eq!(rep, GammaTupleSplitReport::default());
        assert_eq!(m.node_outputs(gamma).ok_or("outs")?.len(), before);
    }
    Ok(())
}

#[test]
fn invalid_module_is_rejected_before_rewrite() -> Res {
    let Built { mut m, br0, .. } = build(Var::Happy)?;
    m.regions.get_mut(br0).ok_or("br0")?.params.pop();
    assert!(split_gamma_tuples(&mut m).is_err());
    let Built { mut m, .. } = build(Var::NoProjs)?;
    assert_eq!(
        split_gamma_tuples(&mut m)?,
        GammaTupleSplitReport::default()
    );
    Ok(())
}

#[test]
fn elem_bounds_cover_consts_params_and_non_prim_nodes() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(EdgeFact::typed(ZirType::Int)),
        p(EdgeFact::typed(ZirType::Str)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let big = Int::from(i128::from(i64::MAX) + 1);
    let (_, c_big) = b.emit_const(
        root,
        ConstVal::Int(big),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, len) = b.emit_prim(
        root,
        PrimOp::StrByteLen,
        &[pv[1]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, blen) = b.emit_prim(
        root,
        PrimOp::StrByteLen,
        &[pv[1]],
        EdgeFact::typed(ZirType::Str),
        sp(),
    )?;
    b.set_region_results(root, &[len])?;
    let m = b.finish();
    assert_eq!(elem_int_bounds(&m, pv[0]), None);
    assert_eq!(elem_int_bounds(&m, c_big), None);
    assert_eq!(elem_int_bounds(&m, blen), None);
    assert_eq!(elem_int_bounds(&m, len), Some((0, 1i128 << 60)));
    let bps = vec![BranchPlan::Make {
        br: root,
        make_nid: NodeId(0),
        elems: vec![pv[0]],
    }];
    assert_eq!(
        build_slot_fact(&m, &ZirType::Int, &bps, 0),
        EdgeFact::typed(ZirType::Int)
    );
    assert_eq!(
        build_slot_fact(&m, &ZirType::Str, &bps, 0),
        EdgeFact::typed(ZirType::Str)
    );
    assert!(repr_conflict(ValueRepr::HeapRc, ValueRepr::UnboxedScalar));
    assert!(repr_conflict(ValueRepr::UnboxedScalar, ValueRepr::HeapRc));
    assert!(!repr_conflict(ValueRepr::Mixed, ValueRepr::HeapRc));
    assert_eq!(val_repr(&m, ValueId(99_999)), ValueRepr::Mixed);
    assert_eq!(elem_int_bounds(&m, ValueId(99_999)), None);
    let (pre, crypto_flags) = compute_region_preorder_and_crypto(&m);
    let uses = UseIndex::build(&m, &pre, &crypto_flags);
    assert!(uses.projs_for(ValueId(99_999), 2).is_none());
    assert_eq!(uses.use_count(ValueId(99_999)), 0);
    assert!(analyze_gamma_tuple(&m, root, NodeId(99_999), &crypto_flags, &uses, &[]).is_none());
    Ok(())
}

#[test]
fn rejects_crypto_child_consumer_and_non_tuple_make_branch() -> Res {
    let Built { m, gamma, br0, .. } = build(Var::Happy)?;
    let tup_out = m.node_outputs(gamma).ok_or("outs")?[0];
    let root = m.nodes.get(gamma).ok_or("g")?.region;
    // Consumer inside a `@cryptosafe` child region must abort splitting.
    let (pre, mut crypto) = compute_region_preorder_and_crypto(&m);
    for (i, flag) in crypto.iter_mut().enumerate() {
        if RegionId(i as u32) != root {
            *flag = true;
        }
    }
    let uses = UseIndex::build(&m, &pre, &crypto);
    assert!(uses.projs_for(tup_out, 4).is_none());
    let mut crypto_br = vec![false; m.regions.len()];
    let no_crypto = vec![false; m.regions.len()];
    let uses_ok = UseIndex::build(&m, &pre, &no_crypto);
    crypto_br[br0.index()] = true;
    assert!(analyze_gamma_tuple(&m, root, gamma, &crypto_br, &uses_ok, &[]).is_none());
    // Out-of-bounds neutralization & Apply node elem_int_bounds -> None.
    let mut m_copy = m;
    let ucid = m_copy.consts.push(ConstVal::Unit);
    neutralize_dead_node(&mut m_copy, NodeId(99_999), ucid);
    set_edge_fact(&mut m_copy, ValueId(99_999), EdgeFact::typed(ZirType::Unit));
    // Branch returning a non-TupleMake node (e.g. Const) must reject cleanly.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, pv) = b.begin_function(
        it.intern("non_mk"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let tt = ZirType::Tuple(vec![ZirType::Int]);
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b.emit_const(b0, ConstVal::Unit, EdgeFact::typed(tt.clone()), sp())?;
    b.set_region_results(b0, &[z0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = b.emit_const(b1, ConstVal::Unit, EdgeFact::typed(tt.clone()), sp())?;
    b.set_region_results(b1, &[z1])?;
    let (_, go) = b.emit_gamma(r, pv[0], &[], &[b0, b1], &[EdgeFact::typed(tt)], sp())?;
    let (_, g0) = b.emit_prim(r, PrimOp::TupleGet(0), &[go[0]], iv(0, 1), sp())?;
    b.set_region_results(r, &[g0])?;
    let mut m2 = b.finish();
    assert_eq!(
        split_gamma_tuples_validated(&mut m2),
        GammaTupleSplitReport::default()
    );
    // Apply node output exercises elem_int_bounds non-Prim NodeOutput -> None.
    let mut it3 = Interner::new();
    let mut b3 = ModuleBuilder::new();
    let (f_id, r_id, p_id) = b3.begin_function(
        it3.intern("id"),
        &[p(EdgeFact::typed(ZirType::Int))],
        false,
        sp(),
    )?;
    b3.set_region_results(r_id, &[p_id[0]])?;
    let (f_main, r_main, pm) = b3.begin_function(
        it3.intern("main"),
        &[p(EdgeFact::typed(ZirType::Int))],
        true,
        sp(),
    )?;
    b3.set_entry(f_main);
    let (_, call_o) = b3.emit_apply(
        r_main,
        zed_zir::ApplyTarget::Direct(f_id),
        &[pm[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b3.set_region_results(r_main, &[call_o[0]])?;
    let m3 = b3.finish();
    assert_eq!(elem_int_bounds(&m3, call_o[0]), None);
    Ok(())
}

//! Targeted branch-coverage sweep for `zed-zir` §2.4.1 outcome analysis /
//! restitution and §2.4.2 residual-shell dismantling + verifier edge cases.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn sweep_dismantle_and_else_shell_rejections_and_chains() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let f_s = interner.intern("flag");
    let oob = interner.intern("outOfBounds");
    let nf = interner.intern("notFound");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![
        (f_a, arr_t.clone()),
        (f_b, arr_t.clone()),
        (f_s, ZirType::Bool),
    ]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();

    // 1. RecordWith chain stopping on: (a) Dup before second RecordWith, (b) child region mention of rw1,
    //    (c) RecordWith value slot escaping agg, (d) agg used by two ElseHandles (`sc.else_node.is_some()`).
    let (_, r1, p1) = b.begin_function(
        interner.intern("dismantle_chain_and_escape_cases"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, k_a) = b.emit_const(
        r1,
        ConstVal::Atom(f_a),
        EdgeFact::typed(ZirType::Atom(Some(f_a))),
        sp,
    )?;
    let (_, k_b) = b.emit_const(
        r1,
        ConstVal::Atom(f_b),
        EdgeFact::typed(ZirType::Atom(Some(f_b))),
        sp,
    )?;
    let (_, k_s) = b.emit_const(
        r1,
        ConstVal::Atom(f_s),
        EdgeFact::typed(ZirType::Atom(Some(f_s))),
        sp,
    )?;

    // 1a. RecordWith chain where rw1 is Dup'd (used twice -> stops chain at rw1!).
    let (_, rec1) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (_, g1a) = b.emit_prim(r1, PrimOp::RecordGet(f_a), &[rec1], arr_f.clone(), sp)?;
    let (_, g1b) = b.emit_prim(r1, PrimOp::RecordGet(f_b), &[rec1], arr_f.clone(), sp)?;
    let (_, rw1a) = b.emit_prim(r1, PrimOp::RecordWith(f_a), &[rec1, g1a], rec_f.clone(), sp)?;
    let (_, _rw1_keep) = b.emit_prim(r1, PrimOp::RecordGet(f_s), &[rw1a], bool_f.clone(), sp)?;
    let (_, _rw1b) = b.emit_prim(r1, PrimOp::RecordWith(f_b), &[rw1a, g1b], rec_f.clone(), sp)?;

    // 1b. RecordWith chain where rw1 is captured by a child Gamma (`node_children_mention` -> stops chain!).
    let (_, rec2) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (_, g2a) = b.emit_prim(r1, PrimOp::RecordGet(f_a), &[rec2], arr_f.clone(), sp)?;
    let (_, rw2a) = b.emit_prim(r1, PrimOp::RecordWith(f_a), &[rec2, g2a], rec_f.clone(), sp)?;
    let (bg20, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _f20) = b.emit_prim(bg20, PrimOp::RecordGet(f_s), &[rw2a], bool_f.clone(), sp)?;
    b.set_region_results(bg20, &[p1[2]])?;
    let (bg21, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bg21, &[p1[2]])?;
    let (_, _) = b.emit_gamma(
        r1,
        p1[3],
        &[],
        &[bg20, bg21],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // 1c. RecordWith value-slot escape (putting `rec3` as RHS value of another RecordWith!) + Dup'd agg.
    let (_, rec3) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (_, _rw3) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_a),
        &[rec3, rec3],
        rec_f.clone(),
        sp,
    )?;

    // 1d. ElseHandle shell rejections:
    //     - ElseBody with 2 RecordGets (scalar + 2 RC gets), child mention, non-get use, dst used twice!
    //     - Handler returning agg, reading 2 fields, reading dead field, reading non-untouched arm, non-get use!
    let (_, rec4) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (eb4, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, _sc4) = b.emit_prim(eb4, PrimOp::RecordGet(f_s), &[rec4], bool_f.clone(), sp)?;
    let (_, a4) = b.emit_prim(eb4, PrimOp::RecordGet(f_a), &[rec4], arr_f.clone(), sp)?;
    let (_, _b4) = b.emit_prim(eb4, PrimOp::RecordGet(f_b), &[rec4], arr_f.clone(), sp)?;
    let (_, s4) = b.emit_prim(
        eb4,
        PrimOp::ArraySet,
        &[a4, p1[2], p1[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(eb4, &[s4])?;
    let (ha4, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, a4h) = b.emit_prim(ha4, PrimOp::RecordGet(f_a), &[rec4], arr_f.clone(), sp)?;
    b.set_region_results(ha4, &[a4h])?;
    let (_, _eh4) = b.emit_else_handle(
        r1,
        eb4,
        &[ElseArm {
            atom: oob,
            handler: ha4,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 1e. ElseBody where dst is used twice (`ArraySet(a5, idx, a5)`) AND handler returns `rec5` directly!
    let (_, rec5) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (eb5, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a5) = b.emit_prim(eb5, PrimOp::RecordGet(f_a), &[rec5], arr_f.clone(), sp)?;
    let (_, s5) = b.emit_prim(
        eb5,
        PrimOp::ArraySet,
        &[a5, p1[2], a5],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(eb5, &[s5])?;
    let (ha5, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(ha5, &[rec5])?;
    let (_, _eh5) = b.emit_else_handle(
        r1,
        eb5,
        &[ElseArm {
            atom: oob,
            handler: ha5,
        }],
        None,
        &[],
        std::slice::from_ref(&rec_f),
        sp,
    )?;

    // 1f. Handler reading non-untouched arm `#notFound` AND handler reading dead field (`LastUseSite::Unused`)
    //     AND handler reading sibling field `f_b` + reading `f_a` twice!
    let (_, rec6) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (eb6, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a6) = b.emit_prim(eb6, PrimOp::RecordGet(f_a), &[rec6], arr_f.clone(), sp)?;
    let (_, s6) = b.emit_prim(
        eb6,
        PrimOp::ArraySet,
        &[a6, p1[2], p1[2]],
        arr_ret_f.clone(),
        sp,
    )?;
    b.set_region_results(eb6, &[s6])?;
    let (ha6_nf, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    let (_, a6_nf) = b.emit_prim(ha6_nf, PrimOp::RecordGet(f_a), &[rec6], arr_f.clone(), sp)?;
    b.set_region_results(ha6_nf, &[a6_nf])?;
    let (ha6_oob, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, _sb6) = b.emit_prim(ha6_oob, PrimOp::RecordGet(f_b), &[rec6], arr_f.clone(), sp)?;
    let (_, _dead6) = b.emit_prim(ha6_oob, PrimOp::RecordGet(f_a), &[rec6], arr_f.clone(), sp)?;
    b.set_region_results(ha6_oob, &[p1[0]])?;
    let (_, _eh6) = b.emit_else_handle(
        r1,
        eb6,
        &[
            ElseArm {
                atom: nf,
                handler: ha6_nf,
            },
            ElseArm {
                atom: oob,
                handler: ha6_oob,
            },
        ],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 1g. Same `rec7` touched by TWO sequential ElseHandles (`sc.else_node.is_some()` -> escaped!)
    //     + `rec8` with non-RecordGet use in ElseBody (`TupleMake`) and `rec9` with `dst` used by second node!
    let (_, rec7) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    for _ in 0..2 {
        let (eb7, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, a7) = b.emit_prim(eb7, PrimOp::RecordGet(f_a), &[rec7], arr_f.clone(), sp)?;
        let (_, s7) = b.emit_prim(
            eb7,
            PrimOp::ArraySet,
            &[a7, p1[2], p1[2]],
            arr_ret_f.clone(),
            sp,
        )?;
        b.set_region_results(eb7, &[s7])?;
        let (ha7, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
        let (_, a7h) = b.emit_prim(ha7, PrimOp::RecordGet(f_a), &[rec7], arr_f.clone(), sp)?;
        b.set_region_results(ha7, &[a7h])?;
        let (_, _) = b.emit_else_handle(
            r1,
            eb7,
            &[ElseArm {
                atom: oob,
                handler: ha7,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
    }

    let (_, rec8) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f.clone(),
        sp,
    )?;
    let (eb8, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, _t8) = b.emit_prim(
        eb8,
        PrimOp::TupleMake,
        &[rec8, p1[2]],
        EdgeFact::typed(ZirType::Tuple(vec![rec_f.ty.clone(), ZirType::Int])),
        sp,
    )?;
    b.set_region_results(eb8, &[p1[0]])?;
    let (ha8, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    b.set_region_results(ha8, &[p1[0]])?;
    let (_, _) = b.emit_else_handle(
        r1,
        eb8,
        &[ElseArm {
            atom: oob,
            handler: ha8,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    let (_, rec9) = b.emit_prim(
        r1,
        PrimOp::RecordMake,
        &[k_a, p1[0], k_b, p1[1], k_s, p1[3]],
        rec_f,
        sp,
    )?;
    let (eb9, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, a9) = b.emit_prim(eb9, PrimOp::RecordGet(f_a), &[rec9], arr_f.clone(), sp)?;
    let (_, _l9) = b.emit_prim(eb9, PrimOp::ArrayLen, &[a9], int_f.clone(), sp)?;
    let (_, s9) = b.emit_prim(eb9, PrimOp::ArraySet, &[a9, p1[2], p1[2]], arr_ret_f, sp)?;
    b.set_region_results(eb9, &[s9])?;
    let (ha9, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    let (_, _th9) = b.emit_prim(
        ha9,
        PrimOp::TupleMake,
        &[rec9, p1[2]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    b.set_region_results(ha9, &[p1[0]])?;
    let (_, eh9) = b.emit_else_handle(
        r1,
        eb9,
        &[ElseArm {
            atom: oob,
            handler: ha9,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r1, &[eh9[0]])?;

    let m = b.finish();
    let rc_plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc_plan)?;
    Ok(())
}

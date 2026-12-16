//! Unit tests for `int_interval_prop`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ElseArm, ModuleBuilder, ParamSpec, RegionKind};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

#[test]
fn int_interval_prop_covers_all_primops_const_and_edge_cases() -> Res {
    let big = Int::from(i128::from(i64::MAX) + 1);
    assert!(has_closed_i64(&int_const_fact(&Int::from(42))));
    assert!(!has_closed_i64(&int_const_fact(&big)));
    assert_eq!(nonneg_bit_ceil_mask(0), 0);
    assert_eq!(nonneg_bit_ceil_mask(5), 7);

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let fs_dom = DomainSummary {
        interval: None,
        finite_set: Some(vec![Int::from(1), Int::from(3)]),
        congruence: None,
        is_bottom: false,
    };
    let params = [
        p(iv_fact(2, 10)),
        p(iv_fact(-5, -1)),
        p(iv_fact(-4, 6)),
        p(EdgeFact::typed(ZirType::Int).with_domain(fs_dom)),
        p(EdgeFact::typed(ZirType::Bool)),
        p(iv_fact(0, 70)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let (p_pos, p_neg, p_mix, p_fs, p_bool, p_bigsh) = (pv[0], pv[1], pv[2], pv[3], pv[4], pv[5]);
    let (_, c_untyped) = b.emit_const(
        root,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, c_big) = b.emit_const(
        root,
        ConstVal::Int(big),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[c_untyped])?;
    let m = b.finish();

    assert_eq!(zir_int_closed_i128(&m, p_pos), Some((2, 10)));
    assert_eq!(zir_int_closed_i128(&m, p_fs), Some((1, 3)));
    assert_eq!(zir_int_closed_i128(&m, c_untyped), Some((7, 7)));
    assert_eq!(zir_int_closed_i128(&m, p_bool), None);
    assert_eq!(zir_int_closed_i128(&m, c_big), None);

    assert_eq!(
        prim_int_bounds(&m, PrimOp::ArrayLen, &[p_pos]),
        Some((0, MAX_RUNTIME_COLL_LEN))
    );
    for len_op in [PrimOp::StrByteLen, PrimOp::BytesLen] {
        assert_eq!(
            prim_int_bounds(&m, len_op, &[p_bool]),
            Some((0, MAX_RUNTIME_COLL_LEN))
        );
    }
    assert_eq!(prim_int_bounds(&m, PrimOp::StrLen, &[p_bool]), None);
    assert_eq!(prim_int_bounds(&m, PrimOp::Neg, &[p_pos]), Some((-10, -2)));
    assert_eq!(prim_int_bounds(&m, PrimOp::Abs, &[p_pos]), Some((2, 10)));
    assert_eq!(prim_int_bounds(&m, PrimOp::Abs, &[p_neg]), Some((1, 5)));
    assert_eq!(prim_int_bounds(&m, PrimOp::Abs, &[p_mix]), Some((0, 6)));
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Add, &[p_pos, p_fs]),
        Some((3, 13))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Sub, &[p_pos, p_fs]),
        Some((-1, 9))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Mul, &[p_neg, p_mix]),
        Some((-30, 20))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Div, &[p_pos, p_fs]),
        Some((0, 10))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Div, &[p_neg, p_fs]),
        Some((-5, -1))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::Div, &[p_pos, p_mix]), None);
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Mod, &[p_pos, p_fs]),
        Some((0, 2))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Mod, &[p_neg, p_fs]),
        Some((0, 2))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::Mod, &[p_pos, p_mix]), None);
    assert_eq!(
        prim_int_bounds(&m, PrimOp::BitAnd, &[p_pos, p_fs]),
        Some((0, 3))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::BitAnd, &[p_neg, p_fs]),
        Some((0, 3))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::BitAnd, &[c_big, p_fs]),
        Some((0, 3))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::BitAnd, &[p_fs, c_big]),
        Some((0, 3))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::BitAnd, &[p_neg, p_neg]), None);
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Mod, &[c_big, p_fs]),
        Some((0, 2))
    );
    assert_eq!(
        prim_int_bounds(&m, PrimOp::BitOr, &[p_pos, p_fs]),
        Some((0, 15))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::BitXor, &[p_neg, p_fs]), None);
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Shr, &[p_pos, p_fs]),
        Some((0, 5))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::Shr, &[p_pos, p_bigsh]), None);
    assert_eq!(
        prim_int_bounds(&m, PrimOp::Shl, &[p_pos, p_fs]),
        Some((4, 80))
    );
    assert_eq!(prim_int_bounds(&m, PrimOp::Shl, &[p_pos, p_bigsh]), None);
    assert_eq!(prim_int_bounds(&m, PrimOp::Eq, &[p_pos, p_fs]), None);
    assert_eq!(prim_int_bounds(&m, PrimOp::Add, &[p_pos]), None);

    let tight = tighten_prim_int_fact(
        &m,
        PrimOp::Add,
        &[p_pos, p_fs],
        EdgeFact::typed(ZirType::Int),
    );
    assert!(has_closed_i64(&tight));
    let already = tighten_prim_int_fact(&m, PrimOp::Add, &[p_pos, p_fs], iv_fact(0, 5));
    assert_eq!(already, iv_fact(0, 5));
    let unb = tighten_prim_int_fact(
        &m,
        PrimOp::Eq,
        &[p_pos, p_fs],
        EdgeFact::typed(ZirType::Int),
    );
    assert!(!has_closed_i64(&unb));
    let half =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(5)),
            hi: None,
        }));
    assert!(has_closed_i64(&intersect_into_fact(half, 0, 10)));
    assert_eq!(intersect_into_fact(iv_fact(20, 30), 0, 10), iv_fact(20, 30));
    Ok(())
}

#[test]
fn propagate_int_intervals_tightens_const_prim_gamma_and_else_handle() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [p(EdgeFact::typed(ZirType::Bool)), p(iv_fact(1, 5))];
    let (fid, root, pv) = b.begin_function(interner.intern("g"), &params, true, sp())?;
    b.set_entry(fid);
    let (cond, px) = (pv[0], pv[1]);
    let (_, c1) = b.emit_const(
        root,
        ConstVal::Int(Int::from(10)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        root,
        PrimOp::Add,
        &[px, c1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g0) = b.emit_const(
        br0,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(br0, &[g0])?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1) = b.emit_const(
        br1,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(br1, &[g1])?;

    let (_, gouts) = b.emit_gamma(
        root,
        cond,
        &[],
        &[br0, br1],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ev) = b.emit_const(
        eb,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(eb, &[ev])?;

    let (ea, _) = b.create_region(RegionKind::ElseHandler, &[p(EdgeFact::typed(ZirType::Int))])?;
    let (_, eav) = b.emit_const(
        ea,
        ConstVal::Int(Int::from(4)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(ea, &[eav])?;

    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[p(EdgeFact::typed(ZirType::Int))])?;
    let (_, edv) = b.emit_const(
        ed,
        ConstVal::Int(Int::from(8)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(ed, &[edv])?;

    let atom = interner.intern("err");
    let (_, eouts) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm { atom, handler: ea }],
        Some(ed),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;

    b.set_region_results(root, &[sum])?;
    let mut m = b.finish();
    let n = propagate_int_intervals_validated(&mut m);
    assert!(n >= 5, "expected >= 5 tightened facts, got {n}");
    assert_eq!(zir_int_closed_i128(&m, sum), Some((11, 15)));
    assert_eq!(zir_int_closed_i128(&m, gouts[0]), Some((3, 9)));
    assert_eq!(zir_int_closed_i128(&m, eouts[0]), Some((2, 8)));
    Ok(())
}

#[test]
fn propagate_int_intervals_handles_defensive_dangling_ids_zero_out_and_else_default() {
    use zed_zir::NodeId;

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, rid, ps) = b
        .begin_function(
            it.intern("def_f"),
            &[ParamSpec {
                name: None,
                fact: int_f.clone(),
            }],
            true,
            sp(),
        )
        .expect("fn");
    let _ = b.emit_return(rid, &[ps[0]], sp()).expect("ret");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, ev) = b
        .emit_const(eb, ConstVal::Int(Int::from(5)), int_f.clone(), sp())
        .expect("ev");
    b.set_region_results(eb, &[ev]).expect("eres");
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    let (_, edv) = b
        .emit_const(ed, ConstVal::Int(Int::from(9)), int_f.clone(), sp())
        .expect("edv");
    b.set_region_results(ed, &[edv]).expect("edres");
    let (_, eouts) = b
        .emit_else_handle(
            rid,
            eb,
            &[],
            Some(ed),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh");
    b.set_region_results(rid, &[eouts[0]]).expect("fres");
    let mut m = b.finish();
    m.regions
        .get_mut(rid)
        .expect("reg")
        .nodes
        .push(NodeId(9999));
    let tightened = propagate_int_intervals_validated(&mut m);
    assert!(tightened >= 3);
    assert_eq!(propagate_int_intervals_validated(&mut m), 0);
}

#[test]
fn zir_int_closed_i128_and_prim_int_bounds_cover_missing_and_open_intervals() {
    use zed_zir::ValueId;

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let open_lo =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: None,
            hi: Some(Int::from(5)),
        }));
    let open_hi =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(Int::from(0)),
            hi: None,
        }));
    let c_one = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(1)),
    ));
    let c_neg = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-2), Int::from(-1)),
    ));
    let c_big = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(200), Int::from(200)),
    ));
    let c_mix = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(200)),
    ));
    let c_neg_hi = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-5), Int::from(2)),
    ));
    let (_, rid, ps) = b
        .begin_function(
            it.intern("open_f"),
            &[
                ParamSpec {
                    name: None,
                    fact: open_lo,
                },
                ParamSpec {
                    name: None,
                    fact: open_hi,
                },
                ParamSpec {
                    name: None,
                    fact: c_one,
                },
                ParamSpec {
                    name: None,
                    fact: c_neg,
                },
                ParamSpec {
                    name: None,
                    fact: c_big,
                },
                ParamSpec {
                    name: None,
                    fact: c_mix,
                },
                ParamSpec {
                    name: None,
                    fact: c_neg_hi,
                },
                ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Int),
                },
            ],
            true,
            sp(),
        )
        .expect("fn");
    b.set_region_results(rid, &[ps[0]]).expect("res");
    let m = b.finish();
    assert!(zir_int_closed_i128(&m, ValueId(9999)).is_none());
    assert!(zir_int_closed_i128(&m, ps[0]).is_none());
    assert!(zir_int_closed_i128(&m, ps[1]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Neg, &[ps[0]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Abs, &[ps[0]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Add, &[ps[0], ps[1]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Add, &[ValueId(9999), ps[1]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Add, &[ps[2], ps[7]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shl, &[ps[2], ps[3]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shl, &[ps[2], ps[4]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shl, &[ps[2], ps[5]]).is_none());
    assert!(prim_int_bounds(&m, PrimOp::Shl, &[ps[2], ps[6]]).is_none());
}

#[test]
fn covers_non_i64_const_and_else_handle_default_arm_hull() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let closed_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(3), Int::from(7)),
    ));
    let (_, rid, ps) = b
        .begin_function(
            it.intern("eh_def"),
            &[ParamSpec {
                name: None,
                fact: int_f.clone(),
            }],
            true,
            sp(),
        )
        .expect("fn");
    // BigInt outside i64 triggers `continue` in Const arm.
    let _ = b
        .emit_const(rid, ConstVal::Unit, int_f.clone(), sp())
        .expect("big");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, v_eb) = b
        .emit_const(eb, ConstVal::Int(Int::from(4)), closed_f.clone(), sp())
        .expect("v_eb");
    b.set_region_results(eb, &[v_eb]).expect("res_eb");
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh");
    let (_, v_eh) = b
        .emit_const(eh, ConstVal::Int(Int::from(5)), closed_f.clone(), sp())
        .expect("v_eh");
    b.set_region_results(eh, &[v_eh]).expect("res_eh");
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    let (_, v_ed) = b
        .emit_const(ed, ConstVal::Int(Int::from(6)), closed_f.clone(), sp())
        .expect("v_ed");
    b.set_region_results(ed, &[v_ed]).expect("res_ed");
    let (_, eh_outs) = b
        .emit_else_handle(
            rid,
            eb,
            &[zed_zir::ElseArm {
                atom: it.intern("E"),
                handler: eh,
            }],
            Some(ed),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh_node");
    b.set_region_results(rid, &[eh_outs[0]]).expect("fres");
    let mut m = b.finish();
    let changed = propagate_int_intervals_validated(&mut m);
    assert!(changed >= 1);
    assert_eq!(
        hull_child_results(&m, &[zed_zir::RegionId(999)], 0, None),
        None
    );
    assert_eq!(hull_child_results(&m, &[eb], 9, None), None);
    assert!(hull_child_results(&m, &[rid], 0, None).is_some());
    // Also cover non-closed branch result in hull_child_results.
    m.regions.get_mut(eb).expect("eb").results = vec![ps[0]];
    assert_eq!(hull_child_results(&m, &[eb], 0, None), None);
}

#[test]
fn mul_bounds_overflow_returns_none() {
    assert_eq!(mul_bounds(i128::MAX, i128::MAX, 2, 2), None);
    assert_eq!(mul_bounds(i128::MIN, 0, -1, 1), None);
    assert_eq!(mul_bounds(-3, 4, -2, 5), Some((-15, 20)));
}

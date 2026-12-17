//! Targeted coverage closure tests for `cleanup.rs`, `cleanup_fold.rs`, and `scalarize.rs`.

use zed_intern::SymId;
use zed_num::CanonF64;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ValueId, ZirAdKind, ZirAdSite, ZirType,
};

use super::super::{AdOptConfig, optimize_ad_module};

use super::{ef, sp};

#[test]
fn ad_opt_cleanup_else_default_reals_crypto_and_invalid_err() {
    let f64_t = EdgeFact::typed(ZirType::F64);

    // 1. Invalid module triggers validate_module error branch in optimize_ad_module.
    let mut bad = ModuleBuilder::new();
    let (_, bad_body, _) = bad
        .begin_function(SymId(1), &[], true, sp())
        .expect("bad fn");
    bad.set_region_results(bad_body, &[ValueId(999)])
        .expect("bad res");
    let bad_mod = bad.finish();
    assert!(optimize_ad_module(&bad_mod, &AdOptConfig::strict_ieee()).is_err());

    // 2. ElseHandle with default_arm + Reals ad_site + @cryptosafe func + Apply helper.
    let mut b = ModuleBuilder::new();
    let (h_fid, h_body, h_p) = b
        .begin_function(
            SymId(0xF000_0001),
            &[ParamSpec::new(f64_t.clone())],
            false,
            sp(),
        )
        .expect("helper");
    b.set_region_results(h_body, &[h_p[0]]).expect("hres");

    let (cfid, cbody, cp) = b
        .begin_function(SymId(9), &[ParamSpec::new(f64_t.clone())], false, sp())
        .expect("cfn");
    b.record_cryptosafe(cfid);
    b.set_region_results(cbody, &[cp[0]]).expect("cres");

    let (fid, body, p) = b
        .begin_function(SymId(2), &[ParamSpec::new(f64_t.clone())], true, sp())
        .expect("main");
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f64_t.clone())])
        .expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("ebr");

    let (ea, eap) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f64_t.clone()), ParamSpec::new(f64_t.clone())],
        )
        .expect("ea");
    b.set_region_results(ea, &[eap[1]]).expect("ear");

    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f64_t.clone()), ParamSpec::new(f64_t.clone())],
        )
        .expect("ed");
    let (_, call_out) = b
        .emit_apply(
            ed,
            ApplyTarget::Direct(h_fid),
            &[edp[1]],
            std::slice::from_ref(&f64_t),
            sp(),
        )
        .expect("call");
    b.set_region_results(ed, &[call_out[0]]).expect("edr");

    let (_, eouts) = b
        .emit_else_handle(
            body,
            eb,
            &[ElseArm {
                atom: SymId(10),
                handler: ea,
            }],
            Some(ed),
            &[p[0]],
            std::slice::from_ref(&f64_t),
            sp(),
        )
        .expect("eh");
    b.set_region_results(body, &[eouts[0]]).expect("res");
    b.set_entry(fid);
    b.record_ad_site(ZirAdSite {
        func: fid,
        primal_func: fid,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    b.record_ad_site(ZirAdSite {
        func: cfid,
        primal_func: cfid,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let m = b.finish();
    let res = optimize_ad_module(&m, &AdOptConfig::reals()).expect("opt reals");
    assert!(res.stats.nodes_after >= 1);
}

#[test]
fn ad_opt_cleanup_fold_empty_tuple_arity_mismatch_dyn_rec_and_abs_sub_neg_zero() {
    let f64_t = EdgeFact::typed(ZirType::F64);
    let atom_t = EdgeFact::typed(ZirType::Atom(None));
    let t3_t = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::F64,
        ZirType::F64,
        ZirType::F64,
    ]));
    let t2_t = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));
    let t0_t = EdgeFact::typed(ZirType::Tuple(vec![]));
    let rec_t = EdgeFact::typed(ZirType::Record(vec![(SymId(7), ZirType::F64)]));

    let mut b = ModuleBuilder::new();
    let (fid, body, p) = b
        .begin_function(
            SymId(3),
            &[
                ParamSpec::new(f64_t.clone()),
                ParamSpec::new(t3_t),
                ParamSpec::new(atom_t),
            ],
            true,
            sp(),
        )
        .expect("fn");
    // Empty TupleMake -> hits resolved.first()? == None in match_tuple_eta.
    let _empty = b
        .emit_prim(body, PrimOp::TupleMake, &[], t0_t, sp())
        .expect("t0")
        .1;
    // Partial TupleMake from 3-tuple -> hits es.len() != resolved.len() in match_tuple_eta.
    let g0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[p[1]], f64_t.clone(), sp())
        .expect("g0")
        .1;
    let g1 = b
        .emit_prim(body, PrimOp::TupleGet(1), &[p[1]], f64_t.clone(), sp())
        .expect("g1")
        .1;
    let t2 = b
        .emit_prim(body, PrimOp::TupleMake, &[g0, g1], t2_t, sp())
        .expect("t2")
        .1;
    let t2_0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[t2], f64_t.clone(), sp())
        .expect("t20")
        .1;
    // RecordMake with dynamic (param) key -> hits extract_record_key_sym == None branch.
    let r_dyn = b
        .emit_prim(body, PrimOp::RecordMake, &[p[2], p[0]], rec_t, sp())
        .expect("rd")
        .1;
    let rg_miss = b
        .emit_prim(
            body,
            PrimOp::RecordGet(SymId(7)),
            &[r_dyn],
            f64_t.clone(),
            sp(),
        )
        .expect("rgm")
        .1;
    // StrictIeee: Sub(Abs(x), -0.0) -> hits st.non_neg_zero.contains(&ra) && is_const_zero(rb).
    let ax = b
        .emit_prim(body, PrimOp::Abs, &[p[0]], f64_t.clone(), sp())
        .expect("abs")
        .1;
    let nz = b
        .emit_const(
            body,
            ConstVal::F64(CanonF64::new(-0.0)),
            f64_t.clone(),
            sp(),
        )
        .expect("nz")
        .1;
    let sub_nz = b
        .emit_prim(body, PrimOp::Sub, &[ax, nz], f64_t.clone(), sp())
        .expect("sub")
        .1;
    let s1 = b
        .emit_prim(body, PrimOp::Add, &[t2_0, rg_miss], f64_t.clone(), sp())
        .expect("s1")
        .1;
    let s2 = b
        .emit_prim(body, PrimOp::Add, &[s1, sub_nz], f64_t, sp())
        .expect("s2")
        .1;
    b.set_region_results(body, &[s2]).expect("res");
    b.set_entry(fid);
    let m = b.finish();
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt fold");
    assert!(res.stats.identities_folded >= 1);
    assert!(res.stats.tuple_projections_folded >= 1);
}

#[test]
fn ad_opt_scalarize_edge_filters_crypto_gamma_and_intrinsics() {
    let f64_t = EdgeFact::typed(ZirType::F64);
    let bool_t = EdgeFact::typed(ZirType::Bool);
    let t1_t = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64]));
    let t2_t = EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));

    let mut b = ModuleBuilder::new();
    let (helper_fid, h_body, h_p) = b
        .begin_function(SymId(50), &[ParamSpec::new(f64_t.clone())], false, sp())
        .expect("hfn");
    let h_mk = b
        .emit_prim(
            h_body,
            PrimOp::TupleMake,
            &[h_p[0], h_p[0]],
            t2_t.clone(),
            sp(),
        )
        .expect("hmk")
        .1;
    b.set_region_results(h_body, &[h_mk]).expect("hres");

    let (_fid, body, p) = b
        .begin_function(
            SymId(4),
            &[ParamSpec::new(bool_t), ParamSpec::new(f64_t.clone())],
            true,
            sp(),
        )
        .expect("fn");
    let mk2 = b
        .emit_prim(body, PrimOp::TupleMake, &[p[1], p[1]], t2_t.clone(), sp())
        .expect("mk2")
        .1;
    let mk1 = b
        .emit_prim(body, PrimOp::TupleMake, &[p[1]], t1_t.clone(), sp())
        .expect("mk1")
        .1;

    // Theta with 1-tuple (arity < 2 -> skipped) + 2-tuple (scalarized) + intrinsic tag.
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(t1_t.clone()),
                ParamSpec::new(t2_t.clone()),
                ParamSpec::new(t2_t.clone()),
            ],
        )
        .expect("tb");
    let t1_0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], f64_t.clone(), sp())
        .expect("t10")
        .1;
    let t1_sum = b
        .emit_prim(tb, PrimOp::Add, &[t1_0, t1_0], f64_t.clone(), sp())
        .expect("t1s")
        .1;
    let nt1 = b
        .emit_prim(tb, PrimOp::TupleMake, &[t1_sum], t1_t.clone(), sp())
        .expect("nt1")
        .1;
    let t2_0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f64_t.clone(), sp())
        .expect("t20")
        .1;
    let t2_1 = b
        .emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], f64_t.clone(), sp())
        .expect("t21")
        .1;
    let nt2 = b
        .emit_prim(tb, PrimOp::TupleMake, &[t2_1, t2_0], t2_t.clone(), sp())
        .expect("nt2")
        .1;
    let t3_0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[2]], f64_t.clone(), sp())
        .expect("t30")
        .1;
    let (_, nt3) = b
        .emit_apply(
            tb,
            ApplyTarget::Direct(helper_fid),
            &[t3_0],
            std::slice::from_ref(&t2_t),
            sp(),
        )
        .expect("nt3");
    let fls = b
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("fls")
        .1;
    b.set_region_results(tb, &[fls, nt1, nt2, nt3[0]])
        .expect("tbr");
    let (_, touts) = b
        .emit_theta(
            body,
            tb,
            &[mk1, mk2, mk2],
            &[t1_t, t2_t.clone(), t2_t.clone()],
            sp(),
        )
        .expect("th");

    // Gamma where branch returns non-TupleMake (Apply) -> hits non-TupleMake rejection in tuple_make_inputs_matching.
    let (gb0, gp0) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_t.clone())])
        .expect("gb0");
    let (_, gcall) = b
        .emit_apply(
            gb0,
            ApplyTarget::Direct(helper_fid),
            &[gp0[0]],
            std::slice::from_ref(&t2_t),
            sp(),
        )
        .expect("gc");
    b.set_region_results(gb0, &[gcall[0]]).expect("gb0r");
    let (gb1, gp1) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_t.clone())])
        .expect("gb1");
    let gm1 = b
        .emit_prim(
            gb1,
            PrimOp::TupleMake,
            &[gp1[0], gp1[0]],
            t2_t.clone(),
            sp(),
        )
        .expect("gm1")
        .1;
    b.set_region_results(gb1, &[gm1]).expect("gb1r");
    let (_, gouts) = b
        .emit_gamma(body, p[0], &[p[1]], &[gb0, gb1], &[t2_t], sp())
        .expect("g");

    let o0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[touts[0]], f64_t.clone(), sp())
        .expect("o0")
        .1;
    let o1 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[touts[1]], f64_t.clone(), sp())
        .expect("o1")
        .1;
    let o2 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[gouts[0]], f64_t.clone(), sp())
        .expect("o2")
        .1;
    let s1 = b
        .emit_prim(body, PrimOp::Add, &[o0, o1], f64_t.clone(), sp())
        .expect("s1")
        .1;
    let s2 = b
        .emit_prim(body, PrimOp::Add, &[s1, o2], f64_t, sp())
        .expect("s2")
        .1;
    b.set_region_results(body, &[s2]).expect("res");
    b.record_intrinsic(helper_fid, IntrinsicId::BitPopcount);
    let m = b.finish();

    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt scalar");
    assert!(!res.module.intrinsics.is_empty());
}

#[test]
fn ad_opt_scalarize_negative_filters_theta_and_gamma() {
    let mut b = ModuleBuilder::new();
    let f64_t = ef(ZirType::F64);
    let bool_t = ef(ZirType::Bool);
    let t1_t = ef(ZirType::Tuple(vec![ZirType::F64]));
    let t2_t = ef(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));
    let (fid, body, ps) = b
        .begin_function(
            SymId(9),
            &[
                ParamSpec::new(bool_t.clone()),
                ParamSpec::new(t1_t.clone()),
                ParamSpec::new(t2_t.clone()),
                ParamSpec::new(f64_t.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    // Theta with arity-1 tuple (rejected), non-TupleMake body result (rejected), and escaped tuple.
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(t1_t.clone()),
                ParamSpec::new(t2_t.clone()),
                ParamSpec::new(bool_t.clone()),
            ],
        )
        .expect("tb");
    let u0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], f64_t.clone(), sp())
        .expect("u0")
        .1;
    let m1 = b
        .emit_prim(tb, PrimOp::TupleMake, &[u0], t1_t.clone(), sp())
        .expect("m1")
        .1;
    let _g0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f64_t.clone(), sp())
        .expect("g0")
        .1;
    b.set_region_results(tb, &[tp[2], m1, tp[1], tp[2]])
        .expect("tbres");
    let (_, touts) = b
        .emit_theta(
            body,
            tb,
            &[ps[1], ps[2], ps[0]],
            &[t1_t.clone(), t2_t.clone(), bool_t],
            sp(),
        )
        .expect("theta");

    // Gamma where br0 returns param directly (not TupleMake) and br1 returns TupleMake -> rejected.
    let (br0, bp0) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(t1_t.clone()), ParamSpec::new(t2_t.clone())],
        )
        .expect("br0");
    b.set_region_results(br0, &[bp0[0], bp0[1]]).expect("b0r");
    let (br1, bp1) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(t1_t.clone()), ParamSpec::new(t2_t.clone())],
        )
        .expect("br1");
    let x0 = b
        .emit_prim(br1, PrimOp::TupleGet(0), &[bp1[1]], f64_t.clone(), sp())
        .expect("x0")
        .1;
    let x1 = b
        .emit_prim(br1, PrimOp::TupleGet(1), &[bp1[1]], f64_t.clone(), sp())
        .expect("x1")
        .1;
    let m2 = b
        .emit_prim(br1, PrimOp::TupleMake, &[x1, x0], t2_t.clone(), sp())
        .expect("m2")
        .1;
    b.set_region_results(br1, &[bp1[0], m2]).expect("b1r");
    let (_, gouts) = b
        .emit_gamma(
            body,
            touts[2],
            &[touts[0], touts[1]],
            &[br0, br1],
            &[t1_t, t2_t],
            sp(),
        )
        .expect("gamma");
    let r0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[gouts[0]], f64_t.clone(), sp())
        .expect("r0")
        .1;
    let r1 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[gouts[1]], f64_t.clone(), sp())
        .expect("r1")
        .1;
    let s0 = b
        .emit_prim(body, PrimOp::Add, &[r0, r1], f64_t, sp())
        .expect("s0")
        .1;
    b.set_region_results(body, &[s0]).expect("res");
    b.set_entry(fid);
    let m = b.finish();
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt neg");
    assert!(res.stats.tuple_projections_folded <= 1);
}

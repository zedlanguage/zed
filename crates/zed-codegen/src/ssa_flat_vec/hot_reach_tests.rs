#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

use super::*;

#[test]
fn empty_module_returns_empty_hot_table() {
    let m = ModuleBuilder::new().finish();
    assert!(compute_transitive_loop_hot(&m).is_empty());
    assert!(!is_transitively_loop_hot(&m, FuncId(0)));
}

#[test]
fn transitive_theta_lambda_else_gamma_mutual_cycles_and_cap() {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let unk = EdgeFact::unknown();
    let p1 = [ParamSpec {
        name: None,
        fact: unk.clone(),
    }];
    let mut mb = ModuleBuilder::new();

    let (f_leaf, r_leaf, p_leaf) = mb
        .begin_function(it.intern("leaf"), &p1, false, sp)
        .unwrap();
    mb.set_region_results(r_leaf, &[p_leaf[0]]).unwrap();

    let (f_cb, r_cb, p_cb) = mb.begin_function(it.intern("cb"), &p1, false, sp).unwrap();
    mb.set_region_results(r_cb, &[p_cb[0]]).unwrap();

    let (f_cold, r_cold, p_cold) = mb
        .begin_function(it.intern("cold"), &p1, false, sp)
        .unwrap();
    mb.set_region_results(r_cold, &[p_cold[0]]).unwrap();

    let (f_cyc_callee, r_cc, p_cc) = mb.begin_function(it.intern("cc"), &p1, false, sp).unwrap();
    mb.set_region_results(r_cc, &[p_cc[0]]).unwrap();

    let (f_mid, r_mid, p_mid) = mb.begin_function(it.intern("mid"), &p1, false, sp).unwrap();
    let (f_cyc_a, r_ca, p_ca) = mb
        .begin_function(it.intern("cyc_a"), &p1, false, sp)
        .unwrap();
    let (f_cyc_b, r_cb2, p_cb2) = mb
        .begin_function(it.intern("cyc_b"), &p1, false, sp)
        .unwrap();
    let (f_self, r_self, p_self) = mb
        .begin_function(it.intern("self_r"), &p1, false, sp)
        .unwrap();
    let (f_giant, r_giant, p_giant) = mb
        .begin_function(it.intern("giant"), &p1, false, sp)
        .unwrap();
    let (f_entry, r_entry, p_entry) = mb
        .begin_function(it.intern("entry"), &p1, true, sp)
        .unwrap();

    // f_mid: >300 Const nodes (above 256, below 4096) + Gamma -> ElseHandle (arm + default) -> f_leaf.
    for _ in 0..300 {
        let _ = mb.emit_const(r_mid, ConstVal::Int(1.into()), unk.clone(), sp);
    }
    let (r_g0, g0p) = mb.create_region(RegionKind::GammaBranch, &p1).unwrap();
    let (r_eb, ebp) = mb.create_region(RegionKind::ElseBody, &p1).unwrap();
    mb.set_region_results(r_eb, &[ebp[0]]).unwrap();
    let (r_eh, ehp) = mb.create_region(RegionKind::ElseHandler, &p1).unwrap();
    let (_, call_leaf) = mb
        .emit_apply(
            r_eh,
            ApplyTarget::Direct(f_leaf),
            &[ehp[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_eh, &[call_leaf[0]]).unwrap();
    let (r_ed, edp) = mb.create_region(RegionKind::ElseHandler, &p1).unwrap();
    mb.set_region_results(r_ed, &[edp[0]]).unwrap();
    let arm = ElseArm {
        atom: it.intern("outOfBounds"),
        handler: r_eh,
    };
    let (_, eh_out) = mb
        .emit_else_handle(
            r_g0,
            r_eb,
            &[arm],
            Some(r_ed),
            &[g0p[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_g0, &[eh_out[0]]).unwrap();
    let (_, g_out) = mb
        .emit_gamma(
            r_mid,
            p_mid[0],
            &[p_mid[0]],
            &[r_g0],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_mid, &[g_out[0]]).unwrap();

    // Mutual recursion with duplicate edges to exercise BFS `seen[next] == stamp` paths.
    let (_, ca_out0) = mb
        .emit_apply(
            r_ca,
            ApplyTarget::Direct(f_cyc_b),
            &[p_ca[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, ca_out1) = mb
        .emit_apply(
            r_ca,
            ApplyTarget::Direct(f_cyc_b),
            &[ca_out0[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_ca, &[ca_out1[0]]).unwrap();
    let (_, cc_out0) = mb
        .emit_apply(
            r_cb2,
            ApplyTarget::Direct(f_cyc_callee),
            &[p_cb2[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, cc_out1) = mb
        .emit_apply(
            r_cb2,
            ApplyTarget::Direct(f_cyc_callee),
            &[cc_out0[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, cb_out) = mb
        .emit_apply(
            r_cb2,
            ApplyTarget::Direct(f_cyc_a),
            &[cc_out1[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_cb2, &[cb_out[0]]).unwrap();
    let (_, sr_out) = mb
        .emit_apply(
            r_self,
            ApplyTarget::Direct(f_self),
            &[p_self[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_self, &[sr_out[0]]).unwrap();

    // f_giant: > FLAT_VEC_HOT_MAX_NODES (4096) so it gets capped out even when called in a loop.
    let mut g_acc = p_giant[0];
    let (_, c1) = mb
        .emit_const(r_giant, ConstVal::Int(1.into()), unk.clone(), sp)
        .unwrap();
    for _ in 0..4100 {
        let (_, n) = mb
            .emit_prim(r_giant, PrimOp::Add, &[g_acc, c1], unk.clone(), sp)
            .unwrap();
        g_acc = n;
    }
    mb.set_region_results(r_giant, &[g_acc]).unwrap();

    // f_entry: Theta loop calling f_mid twice, f_giant, and a Lambda calling f_cb.
    let (r_theta, tp) = mb.create_region(RegionKind::ThetaBody, &p1).unwrap();
    let (r_lam, lp) = mb.create_region(RegionKind::Lambda, &p1).unwrap();
    let (_, cb_res) = mb
        .emit_apply(
            r_lam,
            ApplyTarget::Direct(f_cb),
            &[lp[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_lam, &[cb_res[0]]).unwrap();
    let _ = mb.emit_lambda(r_theta, r_lam, 1, 1, &[], unk.clone(), sp);
    let (_, m_res0) = mb
        .emit_apply(
            r_theta,
            ApplyTarget::Direct(f_mid),
            &[tp[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, m_res) = mb
        .emit_apply(
            r_theta,
            ApplyTarget::Direct(f_mid),
            &[m_res0[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, g_res) = mb
        .emit_apply(
            r_theta,
            ApplyTarget::Direct(f_giant),
            &[m_res[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    let (_, cond) = mb
        .emit_const(r_theta, ConstVal::Bool(false), unk.clone(), sp)
        .unwrap();
    mb.set_region_results(r_theta, &[cond, g_res[0]]).unwrap();
    let (_, t_out) = mb
        .emit_theta(
            r_entry,
            r_theta,
            &[p_entry[0]],
            std::slice::from_ref(&unk),
            sp,
        )
        .unwrap();
    mb.set_region_results(r_entry, &[t_out[0]]).unwrap();

    let zir = mb.finish();
    assert!(!is_transitively_loop_hot(&zir, f_entry));
    assert!(is_transitively_loop_hot(&zir, f_mid));
    assert!(is_transitively_loop_hot(&zir, f_leaf));
    assert!(is_transitively_loop_hot(&zir, f_cb));
    assert!(is_transitively_loop_hot(&zir, f_cyc_a));
    assert!(is_transitively_loop_hot(&zir, f_cyc_b));
    assert!(is_transitively_loop_hot(&zir, f_cyc_callee));
    assert!(is_transitively_loop_hot(&zir, f_self));
    assert!(!is_transitively_loop_hot(&zir, f_giant));
    assert!(!is_transitively_loop_hot(&zir, f_cold));
}

#[test]
fn boxed_get_on_static_flat_arrays_lowers_unboxed_then_boxes() {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    for (name, elem_ty) in [
        ("get_f64_boxed", ZirType::F64),
        ("get_int_boxed", ZirType::Int),
    ] {
        let mut mb = ModuleBuilder::new();
        let params = [
            ParamSpec::typed(None, ZirType::Array(Box::new(elem_ty))),
            ParamSpec::typed(None, ZirType::Int),
        ];
        let (fid, body, p) = mb
            .begin_function(it.intern(name), &params, true, sp)
            .unwrap();
        let (_, got) = mb
            .emit_prim(
                body,
                PrimOp::ArrayGet,
                &[p[0], p[1]],
                EdgeFact::unknown(),
                sp,
            )
            .unwrap();
        mb.set_region_results(body, &[got]).unwrap();
        mb.set_entry(fid);
        let zir = mb.finish();
        let rc = zed_zir::plan_module_rc(&zir).unwrap();
        let report = crate::inspect_module_codegen(
            &zir,
            &rc,
            crate::abi_map::AtomTable::default(),
            Some(&it),
            crate::InspectConfig::default(),
        )
        .unwrap();
        assert!(!report.is_empty());
    }
}

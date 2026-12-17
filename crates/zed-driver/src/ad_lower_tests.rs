//! Unit tests exercising fail-closed AD/symbolic lowering error paths in [`super`].

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    EdgeFact, FuncId, JvpMathCatalog, ModuleBuilder, ParamSpec, PrimOp, RegionId, ZirAdKind,
    ZirAdSite, ZirType,
};

use super::{
    DeferredAdKind, SymSiteKind, lower_deferred_first_order_site, lower_hvp_site,
    lower_pending_sites_in_module, lower_symbolic_site, revalidate_and_plan_rc,
    verify_revolve_schedules,
};

fn make_site(func: FuncId, primal_func: FuncId, kind: ZirAdKind) -> ZirAdSite {
    ZirAdSite {
        func,
        primal_func,
        kind,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    }
}

#[test]
fn ad_lower_error_paths_fail_closed_cleanly() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // `verify_revolve_schedules` fails on `steps == 0` (invalid Revolve budget).
    let mut bad_rev = make_site(FuncId(0), FuncId(0), ZirAdKind::Vjp);
    bad_rev.checkpoints = Some(2);
    bad_rev.steps = Some(0);
    assert!(verify_revolve_schedules(&[bad_rev]).is_err());

    // Build a module with a non-differentiable / non-symbolic primal function (`SeqConcat`)
    // and a stub target function.
    let mut b = ModuleBuilder::new();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (primal_fid, p_rid, ps) = b
        .begin_function(
            interner.intern("bad_primal"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp,
        )
        .expect("primal");
    let (_, out) = b
        .emit_prim(p_rid, PrimOp::SeqConcat, &[ps[0], ps[0]], unk.clone(), sp)
        .expect("seq concat");
    b.set_region_results(p_rid, &[out]).expect("primal res");
    let (dst_fid, d_rid, dps) = b
        .begin_function(interner.intern("dst"), &[ParamSpec::new(unk)], false, sp)
        .expect("dst");
    b.set_region_results(d_rid, &[dps[0]]).expect("dst res");
    let mut m = b.finish();
    let math = JvpMathCatalog::from_module(&m, &interner);
    let mut helper_sym = 1000u32;

    // `lower_symbolic_site`: OOB primal_func, lift refusal on non-symbolic op, OOB target func.
    assert!(
        lower_symbolic_site(
            &mut m,
            make_site(dst_fid, FuncId(99), ZirAdKind::SymDiff),
            SymSiteKind::Diff,
            &math,
            None,
            &mut helper_sym,
        )
        .is_err()
    );
    assert!(
        lower_symbolic_site(
            &mut m,
            make_site(dst_fid, primal_fid, ZirAdKind::SymDiff),
            SymSiteKind::Diff,
            &math,
            None,
            &mut helper_sym,
        )
        .is_err()
    );

    // Valid simple f64 function for testing symbolic simplify refusal (strict IEEE float)
    // and OOB target function (`site.func = FuncId(99)`).
    let mut b2 = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (f_id, f_rid, fps) = b2
        .begin_function(
            interner.intern("id_f64"),
            &[ParamSpec::new(f64_f.clone())],
            false,
            sp,
        )
        .expect("f64 fn");
    let (_, sum) = b2
        .emit_prim(f_rid, PrimOp::Add, &[fps[0], fps[0]], f64_f, sp)
        .expect("add");
    b2.set_region_results(f_rid, &[sum]).expect("f64 res");
    let mut m2 = b2.finish();
    let math2 = JvpMathCatalog::from_module(&m2, &interner);
    assert!(
        lower_symbolic_site(
            &mut m2,
            make_site(FuncId(99), f_id, ZirAdKind::SymDiff),
            SymSiteKind::Diff,
            &math2,
            None,
            &mut helper_sym,
        )
        .is_err()
    );
    // Strict IEEE float simplify/expand refuses float algebraic laws.
    assert!(
        lower_symbolic_site(
            &mut m2,
            make_site(FuncId(99), f_id, ZirAdKind::SymSimplify),
            SymSiteKind::Simplify,
            &math2,
            None,
            &mut helper_sym,
        )
        .is_err()
    );
    assert!(
        lower_symbolic_site(
            &mut m2,
            make_site(FuncId(99), f_id, ZirAdKind::SymExpand),
            SymSiteKind::Expand,
            &math2,
            None,
            &mut helper_sym,
        )
        .is_err()
    );

    // `lower_hvp_site`: OOB primal and non-differentiable primal.
    assert!(
        lower_hvp_site(
            &mut m,
            make_site(dst_fid, FuncId(99), ZirAdKind::Hvp),
            &[],
            &interner,
            &mut helper_sym,
        )
        .is_err()
    );
    assert!(
        lower_hvp_site(
            &mut m,
            make_site(dst_fid, primal_fid, ZirAdKind::Hvp),
            &[],
            &interner,
            &mut helper_sym,
        )
        .is_err()
    );

    // `lower_deferred_first_order_site`: OOB primal, non-diff JVP, non-diff VJP.
    assert!(
        lower_deferred_first_order_site(
            &mut m,
            make_site(dst_fid, FuncId(99), ZirAdKind::Jvp),
            DeferredAdKind::Jvp,
            &[],
            &interner,
            &mut helper_sym,
        )
        .is_err()
    );
    assert!(
        lower_deferred_first_order_site(
            &mut m,
            make_site(dst_fid, primal_fid, ZirAdKind::Jvp),
            DeferredAdKind::Jvp,
            &[],
            &interner,
            &mut helper_sym,
        )
        .is_err()
    );
    assert!(
        lower_deferred_first_order_site(
            &mut m,
            make_site(dst_fid, primal_fid, ZirAdKind::Vjp),
            DeferredAdKind::Vjp,
            &[],
            &interner,
            &mut helper_sym,
        )
        .is_err()
    );

    // `lower_pending_sites_in_module` error propagation across all dispatch arms.
    for kind in [
        ZirAdKind::SymSimplify,
        ZirAdKind::SymExpand,
        ZirAdKind::SymIntegral,
        ZirAdKind::SymNnf,
        ZirAdKind::SymAnf,
        ZirAdKind::SymDnf,
        ZirAdKind::SymCnf,
        ZirAdKind::SymCollect,
        ZirAdKind::Hvp,
        ZirAdKind::Jvp,
        ZirAdKind::Vjp,
        ZirAdKind::Grad,
    ] {
        let mut m_err = m.clone();
        m_err.ad_sites.push(make_site(dst_fid, primal_fid, kind));
        assert!(lower_pending_sites_in_module(&mut m_err, &interner, None).is_err());
    }

    // `lower_pending_sites_in_module` on empty/already-lowered sites skips compaction cleanly.
    assert!(lower_pending_sites_in_module(&mut m2, &interner, None).is_ok());

    // `revalidate_and_plan_rc` fails closed on invalid ZIR module.
    let mut broken = m.clone();
    if let Some(f) = broken.funcs.get_mut(FuncId(0)) {
        f.body = RegionId(u32::MAX);
    }
    assert!(revalidate_and_plan_rc(&mut broken).is_err());

    // Happy paths across all AD site kinds (`SymDiff` strict+reals, `SymSimplify`,
    // `SymExpand`, `Hvp` reals+kinks_zero+revolve, and deferred `Jvp`/`Vjp`/`Grad` with
    // reals+kinks_zero+checkpointed) inside this `--lib` instantiation so all functions
    // in `ad_lower.rs` cover both normal and error paths together.
    let ad_all_src = r#"
poly(x: f64) -> f64 = x * x * x + 2.0 * x;
kink_f(x: f64) -> f64 = abs(x) + x * x;
bipoly(x: f64, y: f64) -> f64 = (x + y) * (x + 2.0 * y);

main() -> f64 {
    d1 = diff(poly, 3.0);
    d2 = diff(bipoly, 2.0, 3.0, axis: 1, laws: #reals);
    s1 = simplify(bipoly, 2.0, 3.0, laws: #reals);
    e1 = expand(bipoly, 2.0, 3.0, laws: #reals);
    h1 = hvp(poly, 2.0, 1.0, laws: #reals, checkpoints: 2, steps: 4);
    h2 = hvp(kink_f, 0.0, 1.0, kinks: #zero);
    j_def = jvp(diff(poly), 2.0, 1.0);
    j_def_r = jvp(diff(poly, laws: #reals), 2.0, 1.0, laws: #reals, kinks: #zero);
    v_def = vjp(diff(poly), 2.0, 1.0);
    v_def_cp = vjp(expand(bipoly, laws: #reals), 2.0, 3.0, 1.0, laws: #reals, kinks: #zero, checkpoints: 2, steps: 4);
    g_def = grad(diff(poly), 2.0);
    g_def_cp = grad(simplify(poly, laws: #reals), 2.0, laws: #reals, kinks: #zero, checkpoints: 2, steps: 4);
    d1 + d2 + s1 + e1 + h1 + h2 + j_def[1] + j_def_r[1] + v_def[1] + v_def_cp[1][0] + g_def + g_def_cp
}
"#;
    let mut ad_unit =
        crate::compile_source("ad_all.zed", ad_all_src, crate::CompileConfig::default())
            .expect("compile ad_all");
    assert!(
        !ad_unit.has_errors(),
        "{}",
        ad_unit.render_diagnostics(crate::DiagFormat::Plain)
    );

    // Also exercise `lower_staged_ad_sites` edge cases directly by mutating `ad_unit.staged`
    // in place: Revolve error, elaborated pending-site error, residual pending-site error,
    // residual RC revalidation error, and `elaborated: None`.
    if let Some(e) = ad_unit.staged.elaborated.as_mut() {
        let mut s = make_site(FuncId(0), FuncId(0), ZirAdKind::Vjp);
        s.checkpoints = Some(2);
        s.steps = Some(0);
        e.module.ad_sites.push(s);
    }
    assert!(super::lower_staged_ad_sites(&mut ad_unit.staged, &ad_unit.interner, None).is_err());
    if let Some(e) = ad_unit.staged.elaborated.as_mut() {
        e.module.ad_sites.pop();
        e.module
            .ad_sites
            .push(make_site(FuncId(0), FuncId(999), ZirAdKind::Hvp));
    }
    assert!(super::lower_staged_ad_sites(&mut ad_unit.staged, &ad_unit.interner, None).is_err());
    if let Some(e) = ad_unit.staged.elaborated.as_mut() {
        e.module.ad_sites.pop();
    }
    if let Some(r) = ad_unit.staged.residual.as_mut() {
        r.residual_module
            .ad_sites
            .push(make_site(FuncId(0), FuncId(999), ZirAdKind::Hvp));
    }
    assert!(super::lower_staged_ad_sites(&mut ad_unit.staged, &ad_unit.interner, None).is_err());
    if let Some(r) = ad_unit.staged.residual.as_mut() {
        r.residual_module.ad_sites.pop();
        r.residual_module.entry = Some(FuncId(999));
    }
    if let Some(e) = ad_unit.staged.elaborated.as_mut()
        && let Some(first) = e
            .module
            .ad_sites
            .iter_mut()
            .find(|s| s.kind == ZirAdKind::SymDiff)
    {
        first.lowered = false;
    }
    assert!(super::lower_staged_ad_sites(&mut ad_unit.staged, &ad_unit.interner, None).is_err());
    ad_unit.staged.elaborated = None;
    assert!(super::lower_staged_ad_sites(&mut ad_unit.staged, &ad_unit.interner, None).is_ok());
}

#[test]
fn ad_lower_symbolic_variants_and_valid_revolve() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // Valid Revolve schedule passes simulation invariant.
    let mut ok_rev = make_site(FuncId(0), FuncId(0), ZirAdKind::Vjp);
    ok_rev.checkpoints = Some(3);
    ok_rev.steps = Some(5);
    assert!(verify_revolve_schedules(&[ok_rev]).is_ok());

    // Build a simple polynomial primal `f(x) = x + x` and target stub `dst(x) = x`.
    let build_mod = |interner: &mut Interner| {
        let mut b = ModuleBuilder::new();
        let f64_ty = EdgeFact::typed(ZirType::F64);
        let (primal_fid, p_rid, ps) = b
            .begin_function(
                interner.intern("poly"),
                &[ParamSpec::new(f64_ty.clone())],
                false,
                sp,
            )
            .expect("primal");
        let (_, sum) = b
            .emit_prim(p_rid, PrimOp::Add, &[ps[0], ps[0]], f64_ty.clone(), sp)
            .expect("add");
        b.set_region_results(p_rid, &[sum]).expect("res");
        let (dst_fid, d_rid, dps) = b
            .begin_function(interner.intern("dst"), &[ParamSpec::new(f64_ty)], false, sp)
            .expect("dst");
        b.set_region_results(d_rid, &[dps[0]]).expect("dst res");
        (b.finish(), primal_fid, dst_fid)
    };

    for (ad_kind, sym_kind) in [
        (ZirAdKind::SymIntegral, SymSiteKind::Integral),
        (ZirAdKind::SymNnf, SymSiteKind::Nnf),
        (ZirAdKind::SymAnf, SymSiteKind::Anf),
        (ZirAdKind::SymDnf, SymSiteKind::Dnf),
        (ZirAdKind::SymCnf, SymSiteKind::Cnf),
        (ZirAdKind::SymCollect, SymSiteKind::Collect),
    ] {
        let (mut m, primal_fid, dst_fid) = build_mod(&mut interner);
        let math = JvpMathCatalog::from_module(&m, &interner);
        let mut helper_sym = 2000u32;
        let _ = lower_symbolic_site(
            &mut m,
            make_site(dst_fid, primal_fid, ad_kind),
            sym_kind,
            &math,
            None,
            &mut helper_sym,
        );
    }
}

#[test]
fn ad_lower_symbolic_bool_and_poly_success_paths() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let build_bool_mod = |interner: &mut Interner| {
        let mut b = ModuleBuilder::new();
        let bty = EdgeFact::typed(ZirType::Bool);
        let (primal_fid, p_rid, ps) = b
            .begin_function(
                interner.intern("bfn"),
                &[ParamSpec::new(bty.clone())],
                false,
                sp,
            )
            .expect("primal");
        let (_, not_x) = b
            .emit_prim(p_rid, PrimOp::Not, &[ps[0]], bty.clone(), sp)
            .expect("not");
        b.set_region_results(p_rid, &[not_x]).expect("res");
        let (dst_fid, d_rid, dps) = b
            .begin_function(interner.intern("bdst"), &[ParamSpec::new(bty)], false, sp)
            .expect("dst");
        b.set_region_results(d_rid, &[dps[0]]).expect("dst res");
        (b.finish(), primal_fid, dst_fid)
    };
    for (ad_kind, sym_kind) in [
        (ZirAdKind::SymNnf, SymSiteKind::Nnf),
        (ZirAdKind::SymAnf, SymSiteKind::Anf),
        (ZirAdKind::SymDnf, SymSiteKind::Dnf),
        (ZirAdKind::SymCnf, SymSiteKind::Cnf),
    ] {
        let (mut m, primal_fid, dst_fid) = build_bool_mod(&mut interner);
        let math = JvpMathCatalog::from_module(&m, &interner);
        let mut helper_sym = 3000u32;
        assert!(
            lower_symbolic_site(
                &mut m,
                make_site(dst_fid, primal_fid, ad_kind),
                sym_kind,
                &math,
                None,
                &mut helper_sym,
            )
            .is_ok()
        );
    }
}

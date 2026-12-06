//! Additional edge-path and error-path tests for `R7-01/mix-eval` covering
//! `local_hash` structured callees, `eval_zir` loops/int-Gamma/limits,
//! `equiv` & `equiv_domain` error/probe paths, and `rewrite` AST forms.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaSeeds, EquivConfig, EquivStatus, EquivalenceMismatch, MixConfig, MixResidualCache,
    StageLimits, apply_structural_rewrite, mix_module, verify_mix_equivalence,
    verify_source_rewrite_equivalence,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, Purity, RegionKind, ZirModule, ZirType,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn invalid_zir() -> ZirModule {
    let mut m = ZirModule::new();
    m.entry = Some(FuncId(99));
    m
}

fn build_static_theta_mod(
    iters: i64,
    interner: &mut Interner,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("loop_fn");
    let (_, rid, _) = b.begin_function(fname, &[], true, sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, ti) = b.emit_load_param(tb, 0, int_f(), sp)?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let (_, clim) = b.emit_const(tb, ConstVal::Int(Int::from(iters)), int_f(), sp)?;
    let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, c1], int_f(), sp)?;
    let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, clim], bool_f(), sp)?;
    b.set_region_results(tb, &[tc, tn])?;
    let (_, tout) = b.emit_theta(rid, tb, &[c0], &[int_f()], sp)?;
    b.set_region_results(rid, &tout)?;
    Ok(b.finish())
}

#[test]
fn local_hash_structured_specialized_callee_and_eval_zir_full_paths() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let err_sym = interner.intern("fail");
    let ok_sym = interner.intern("ok");

    // 1. Specialized pure callees exercising local_hash::hash_ctrl_kind (Theta, Lambda,
    //    ElseHandle with Some(default) and None, pinned PortCall) + extract_pure_const_body
    //    rejections (multi-result, param return, impure node, Gamma alongside const return).
    let pinned_port = interner.intern("cfg_port");
    let mut b = ModuleBuilder::new();
    let cn = interner.intern("rich_callee");
    let (cfid, crid, _) = b.begin_function(
        cn,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let (_, ck) = b.emit_load_param(crid, 0, int_f(), sp)?;
    let (_, cx) = b.emit_load_param(crid, 1, int_f(), sp)?;
    let (tb, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, ti) = b.emit_load_param(tb, 0, int_f(), sp)?;
    let (_, tl) = b.emit_load_param(tb, 1, int_f(), sp)?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, one], int_f(), sp)?;
    let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, tl], bool_f(), sp)?;
    b.set_region_results(tb, &[tc, tn, tl])?;
    let (_, to) = b.emit_theta(crid, tb, &[ck, cx], &[int_f(), int_f()], sp)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    let (_, lp) = b.emit_load_param(lb, 0, int_f(), sp)?;
    b.set_region_results(lb, &[lp])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam) = b.emit_lambda(crid, lb, 1, 1, &[], fn_f, sp)?;
    let (_, st0) = b.emit_const(crid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, prd) = b.emit_port_call(
        crid,
        pinned_port,
        PortOp::Read,
        &[st0],
        &[int_f(), EdgeFact::typed(ZirType::State(pinned_port))],
        sp,
    )?;
    let (_, mix_in) = b.emit_prim(crid, PrimOp::Add, &[to[0], prd[0]], int_f(), sp)?;
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f())])?;
    let (_, eb1p) = b.emit_load_param(eb1, 0, int_f(), sp)?;
    b.set_region_results(eb1, &[eb1p])?;
    let (eh1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, eh1c) = b.emit_const(eh1, ConstVal::Int(Int::from(-1)), int_f(), sp)?;
    b.set_region_results(eh1, &[eh1c])?;
    let (ed1, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, ed1c) = b.emit_const(ed1, ConstVal::Int(Int::from(-2)), int_f(), sp)?;
    b.set_region_results(ed1, &[ed1c])?;
    let (_, eo1) = b.emit_else_handle(
        crid,
        eb1,
        &[ElseArm {
            atom: err_sym,
            handler: eh1,
        }],
        Some(ed1),
        &[mix_in],
        &[int_f()],
        sp,
    )?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f())])?;
    let (_, eb2p) = b.emit_load_param(eb2, 0, int_f(), sp)?;
    b.set_region_results(eb2, &[eb2p])?;
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, eh2c) = b.emit_const(eh2, ConstVal::Int(Int::from(-3)), int_f(), sp)?;
    b.set_region_results(eh2, &[eh2c])?;
    let (_, eo2) = b.emit_else_handle(
        crid,
        eb2,
        &[ElseArm {
            atom: err_sym,
            handler: eh2,
        }],
        None,
        &eo1,
        &[int_f()],
        sp,
    )?;
    b.set_region_results(crid, &eo2)?;

    // Multi-result pure callee -> extract_pure_const_body hits reg.results.len() != 1.
    let (f_multi, r_multi, _) = b.begin_function(
        interner.intern("multi_ret"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let (_, mp0) = b.emit_load_param(r_multi, 0, int_f(), sp)?;
    let (_, mp1) = b.emit_load_param(r_multi, 1, int_f(), sp)?;
    b.set_region_results(r_multi, &[mp0, mp1])?;

    // Direct RegionParam result -> extract_pure_const_body hits ValueOrigin::RegionParam.
    let (f_param, r_param, p_params) = b.begin_function(
        interner.intern("param_ret"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    b.set_region_results(r_param, &[p_params[1]])?;

    // Impure prim on dynamic arg alongside pure const return -> survives specialization so
    // is_pure_non_trapping_const_body_node hits !all_pure (local_hash.rs:244).
    let (f_imp, r_imp, _) = b.begin_function(
        interner.intern("imp_const"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        sp,
    )?;
    let (_, imp_x) = b.emit_load_param(r_imp, 1, int_f(), sp)?;
    let (_, okc) = b.emit_const(r_imp, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let mut imp_f = int_f();
    imp_f.purity = Purity::Impure;
    let (_, _) = b.emit_prim(r_imp, PrimOp::Add, &[imp_x, okc], imp_f, sp)?;
    b.set_region_results(r_imp, &[okc])?;

    // Const return alongside Gamma node -> is_pure_non_trapping_const_body_node (_ => false).
    let (f_gam, r_gam, _) = b.begin_function(
        interner.intern("gam_const"),
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        false,
        sp,
    )?;
    let (_, gb) = b.emit_load_param(r_gam, 1, bool_f(), sp)?;
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gak0) = b.emit_const(ga0, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    b.set_region_results(ga0, &[gak0])?;
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gak1) = b.emit_const(ga1, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    b.set_region_results(ga1, &[gak1])?;
    let (_, _) = b.emit_gamma(r_gam, gb, &[], &[ga0, ga1], &[int_f()], sp)?;
    let (_, gc) = b.emit_const(r_gam, ConstVal::Int(Int::from(42)), int_f(), sp)?;
    b.set_region_results(r_gam, &[gc])?;

    let mn = interner.intern("caller");
    let (_, mrid, _) = b.begin_function(
        mn,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        true,
        sp,
    )?;
    let (_, mx) = b.emit_load_param(mrid, 0, int_f(), sp)?;
    let (_, mb) = b.emit_load_param(mrid, 1, bool_f(), sp)?;
    let (_, c7) = b.emit_const(mrid, ConstVal::Int(Int::from(7)), int_f(), sp)?;
    let (_, r0) = b.emit_apply(mrid, ApplyTarget::Direct(cfid), &[c7, mx], &[int_f()], sp)?;
    let (_, r1) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(f_multi),
        &[c7, mx],
        &[int_f(), int_f()],
        sp,
    )?;
    let (_, r2) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(f_param),
        &[c7, mx],
        &[int_f()],
        sp,
    )?;
    let (_, r3) = b.emit_apply(mrid, ApplyTarget::Direct(f_imp), &[c7, mx], &[int_f()], sp)?;
    let (_, r4) = b.emit_apply(mrid, ApplyTarget::Direct(f_gam), &[c7, mb], &[int_f()], sp)?;
    let (_, s1) = b.emit_prim(mrid, PrimOp::Add, &[r0[0], r1[1]], int_f(), sp)?;
    let (_, s2) = b.emit_prim(mrid, PrimOp::Add, &[s1, r2[0]], int_f(), sp)?;
    let (_, s3) = b.emit_prim(mrid, PrimOp::Add, &[s2, r3[0]], int_f(), sp)?;
    let (_, s4) = b.emit_prim(mrid, PrimOp::Add, &[s3, r4[0]], int_f(), sp)?;
    b.set_region_results(mrid, &[s4])?;
    let m_rich = b.finish();
    let mut rich_seeds = BtaSeeds::default();
    rich_seeds.pinned_ports.insert(pinned_port);
    let mut cache = MixResidualCache::default();
    let o_rich = mix_module(
        &m_rich,
        &rich_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&o_rich.residual.residual_module)?;

    // 2. eval_zir full paths: multi-iter Theta (2..=3), 3-way int Gamma (0..=2), normal ElseHandle exit,
    //    and WorkLimitExceeded / MemoryLimitExceeded / UnsupportedOp stops.
    let build_eval_pair =
        |alt: bool, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let d_tag = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
                IntInterval::closed(Int::from(0), Int::from(2)),
            ));
            let d_lim = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
                IntInterval::closed(Int::from(2), Int::from(3)),
            ));
            let fn_n = interner.intern("eval_all");
            let (_, rid, _) = b.begin_function(
                fn_n,
                &[ParamSpec::new(d_tag.clone()), ParamSpec::new(d_lim.clone())],
                true,
                sp,
            )?;
            let (_, ptag) = b.emit_load_param(rid, 0, d_tag, sp)?;
            let (_, plim) = b.emit_load_param(rid, 1, d_lim, sp)?;
            // 3-branch int Gamma.
            let mut brs = Vec::new();
            for k in [10i64, 20, 30] {
                let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, ck) = b.emit_const(br, ConstVal::Int(Int::from(k)), int_f(), sp)?;
                b.set_region_results(br, &[ck])?;
                brs.push(br);
            }
            let (_, go) = b.emit_gamma(rid, ptag, &[], &brs, &[int_f()], sp)?;
            // Multi-iteration Theta (runs 2..=3 iterations -> exercises cont == true AND cont == false).
            let (tb, _) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            )?;
            let (_, ti) = b.emit_load_param(tb, 0, int_f(), sp)?;
            let (_, tl) = b.emit_load_param(tb, 1, int_f(), sp)?;
            let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
            let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, c1], int_f(), sp)?;
            let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, tl], bool_f(), sp)?;
            b.set_region_results(tb, &[tc, tn, tl])?;
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
            let (_, to) = b.emit_theta(rid, tb, &[z0, plim], &[int_f(), int_f()], sp)?;
            // ElseHandle with normal non-atom Int return.
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f())])?;
            let (_, ebp) = b.emit_load_param(eb, 0, int_f(), sp)?;
            b.set_region_results(eb, &[ebp])?;
            let (eh, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            )?;
            let (_, ehc) = b.emit_const(eh, ConstVal::Int(Int::from(0)), int_f(), sp)?;
            b.set_region_results(eh, &[ehc])?;
            let (_, eo) = b.emit_else_handle(
                rid,
                eb,
                &[ElseArm {
                    atom: err_sym,
                    handler: eh,
                }],
                None,
                &[to[0]],
                &[int_f()],
                sp,
            )?;
            let (_, res) = if alt {
                b.emit_prim(rid, PrimOp::Add, &[eo[0], go[0]], int_f(), sp)?
            } else {
                b.emit_prim(rid, PrimOp::Add, &[go[0], eo[0]], int_f(), sp)?
            };
            b.set_region_results(rid, &[res])?;
            Ok(b.finish())
        };
    let ev_a = build_eval_pair(false, &mut interner)?;
    let ev_b = build_eval_pair(true, &mut interner)?;
    let cert_ev = verify_mix_equivalence(
        &ev_a,
        &ev_b,
        Some("eval_all"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(
        cert_ev.proofs[0].status,
        EquivStatus::ExhaustiveDomainVerified { points_checked: 6 }
    );

    // eval_zir WorkLimitExceeded inside verify_by_domain_or_counterexample (mix passes, eval stops on 100-iter Theta).
    let build_big_loop =
        |add_k: i64, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let d = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
                IntInterval::closed(Int::from(80), Int::from(81)),
            ));
            let fn_n = interner.intern("slow");
            let (_, rid, _) = b.begin_function(fn_n, &[ParamSpec::new(d.clone())], true, sp)?;
            let (_, pl) = b.emit_load_param(rid, 0, d, sp)?;
            let (tb, _) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
            )?;
            let (_, ti) = b.emit_load_param(tb, 0, int_f(), sp)?;
            let (_, tl) = b.emit_load_param(tb, 1, int_f(), sp)?;
            let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
            let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, c1], int_f(), sp)?;
            let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, tl], bool_f(), sp)?;
            b.set_region_results(tb, &[tc, tn, tl])?;
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
            let (_, to) = b.emit_theta(rid, tb, &[z0, pl], &[int_f(), int_f()], sp)?;
            let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(add_k)), int_f(), sp)?;
            let (_, r) = b.emit_prim(rid, PrimOp::Add, &[to[0], ck], int_f(), sp)?;
            b.set_region_results(rid, &[r])?;
            Ok(b.finish())
        };
    let sl_a = build_big_loop(1, &mut interner)?;
    let sl_b = build_big_loop(2, &mut interner)?;
    let tight_eval = EquivConfig {
        limits: StageLimits {
            work_limit: 80,
            mem_limit_bytes: 1024 * 1024,
        },
        ..EquivConfig::default()
    };
    assert!(matches!(
        verify_mix_equivalence(&sl_a, &sl_b, Some("slow"), &mut interner, tight_eval),
        Err(EquivalenceMismatch::UncertifiableDivergence { .. })
    ));

    // eval_zir UnsupportedOp (div by zero + out-of-range int Gamma + Lambda).
    let build_stop =
        |mode: u8, alt: bool, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let fn_n = interner.intern("stop_fn");
            let (_, rid, _) = b.begin_function(fn_n, &[ParamSpec::new(bool_f())], true, sp)?;
            let (_, pb) = b.emit_load_param(rid, 0, bool_f(), sp)?;
            let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f(), sp)?;
            let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
            let (_, out) = match mode {
                0 => {
                    let (_, d) = b.emit_prim(rid, PrimOp::Div, &[c2, c0], int_f(), sp)?;
                    if alt {
                        b.emit_prim(rid, PrimOp::Add, &[d, c2], int_f(), sp)?
                    } else {
                        (zed_zir::NodeId(0), d)
                    }
                }
                1 => {
                    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    let (_, k) = b.emit_const(
                        br0,
                        ConstVal::Int(Int::from(if alt { 1 } else { 2 })),
                        int_f(),
                        sp,
                    )?;
                    b.set_region_results(br0, &[k])?;
                    let (_, c9) = b.emit_const(rid, ConstVal::Int(Int::from(9)), int_f(), sp)?;
                    let (_, g) = b.emit_gamma(rid, c9, &[], &[br0], &[int_f()], sp)?;
                    (zed_zir::NodeId(0), g[0])
                }
                _ => {
                    let (lb, _) =
                        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
                    let (_, lp) = b.emit_load_param(lb, 0, int_f(), sp)?;
                    b.set_region_results(lb, &[lp])?;
                    let fn_f = EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    });
                    let (_, lam) = b.emit_lambda(rid, lb, 1, 1, &[], fn_f, sp)?;
                    let (_, r) = b.emit_apply(
                        rid,
                        ApplyTarget::Indirect,
                        &[lam, if alt { c2 } else { c0 }],
                        &[int_f()],
                        sp,
                    )?;
                    (zed_zir::NodeId(0), r[0])
                }
            };
            let _ = pb;
            b.set_region_results(rid, &[out])?;
            Ok(b.finish())
        };
    for mode in 0..3u8 {
        let sa = build_stop(mode, false, &mut interner)?;
        let sb = build_stop(mode, true, &mut interner)?;
        assert!(
            verify_mix_equivalence(
                &sa,
                &sb,
                Some("stop_fn"),
                &mut interner,
                EquivConfig::default()
            )
            .is_err()
        );
    }
    let _ = ok_sym;
    Ok(())
}

#[test]
fn equiv_error_paths_domain_probes_and_rewrite_match_ast_forms() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let ok_sym = interner.intern("ok");

    // 1. equiv.rs error paths: parse, resolve, type, and invalid ZIR on both sides.
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f( = ;",
            "f() -> int = 1;\n",
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::CompilationFailed { side: "before", .. })
    ));
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = 1;\n",
            "f() -> int = nope;\n",
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::CompilationFailed { side: "after", .. })
    ));
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = true;\n",
            "f() -> int = 1;\n",
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::CompilationFailed { side: "before", .. })
    ));
    let bad = invalid_zir();
    let ok_m = build_static_theta_mod(1, &mut interner)?;
    assert!(matches!(
        verify_mix_equivalence(&bad, &ok_m, None, &mut interner, EquivConfig::default()),
        Err(EquivalenceMismatch::CompilationFailed { side: "before", .. })
    ));
    assert!(matches!(
        verify_mix_equivalence(&ok_m, &bad, None, &mut interner, EquivConfig::default()),
        Err(EquivalenceMismatch::CompilationFailed { side: "after", .. })
    ));

    // 2. equiv_domain.rs: missing on after (scoped & unscoped), result type mismatch, zero-arg
    //    divergence, probe inputs (Bool/Unit/Atom/Str), max_exhaustive_domain overflow, unnamed SymId.
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = 1;\n",
            "g() -> int = 1;\n",
            Some("f"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::MissingFunction {
            missing_side: "after",
            ..
        })
    ));
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = 1;\ng() -> int = 2;\n",
            "f() -> int = 1;\n",
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::MissingFunction {
            missing_side: "after",
            ..
        })
    ));
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f(x: int) -> int = 1;\n",
            "f(x: int) -> bool = true;\n",
            Some("f"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = 1;\n",
            "f() -> int = 2;\n",
            Some("f"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    // Duplicate function name on the `after` side -> equiv_domain::index_unique_funcs("after") error.
    let dup_n = interner.intern("dup_after");
    let mut b_dup_ok = ModuleBuilder::new();
    let (_, r_ok, _) = b_dup_ok.begin_function(dup_n, &[], true, sp)?;
    let (_, k_ok) = b_dup_ok.emit_const(r_ok, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    b_dup_ok.set_region_results(r_ok, &[k_ok])?;
    let m_dup_ok = b_dup_ok.finish();
    let mut b_dup_bad = ModuleBuilder::new();
    for _ in 0..2 {
        let (_, r_d, _) = b_dup_bad.begin_function(dup_n, &[], true, sp)?;
        let (_, k_d) = b_dup_bad.emit_const(r_d, ConstVal::Int(Int::from(1)), int_f(), sp)?;
        b_dup_bad.set_region_results(r_d, &[k_d])?;
    }
    let m_dup_bad = b_dup_bad.finish();
    assert!(matches!(
        verify_mix_equivalence(
            &m_dup_ok,
            &m_dup_bad,
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::CompilationFailed { side: "after", .. })
    ));
    // Parameter taint security mismatch -> equiv_domain::check_param_facts L167-168.
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f(k: int with taint(\"secret\")) -> int = k;\n",
            "f(k: int) -> int = k;\n",
            Some("f"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));
    // Bool x Bool (cardinality 4) with max_exhaustive_domain=2 -> hits L232 overflow -> probes find divergence.
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f(a: bool, b: bool) -> int = if !a { 1 } else { 0 };\n",
            "f(a: bool, b: bool) -> int = 0;\n",
            Some("f"),
            &mut interner,
            EquivConfig {
                max_exhaustive_domain: 2,
                ..EquivConfig::default()
            }
        ),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    // Zero-arg function with max_exhaustive_domain=0 -> build_probe_inputs empty-params branch (L252).
    assert!(matches!(
        verify_source_rewrite_equivalence(
            "f() -> int = 1;\n",
            "f() -> int = 2;\n",
            Some("f"),
            &mut interner,
            EquivConfig {
                max_exhaustive_domain: 0,
                ..EquivConfig::default()
            }
        ),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    // Non-probeable ZirType::Str param -> build_probe_inputs returns empty -> UncertifiableDivergence.
    let build_str_fn = |k: i64, sym: SymId| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (_, rid, _) = b.begin_function(
            sym,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
            true,
            sp,
        )?;
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), int_f(), sp)?;
        b.set_region_results(rid, &[ck])?;
        Ok(b.finish())
    };
    let s_sym = interner.intern("str_param");
    let sta = build_str_fn(1, s_sym)?;
    let stb = build_str_fn(2, s_sym)?;
    assert!(matches!(
        verify_mix_equivalence(
            &sta,
            &stb,
            Some("str_param"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::UncertifiableDivergence { .. })
    ));

    // Oversized finite domain -> falls through to build_probe_inputs over Bool + Unit + Atom + Int.
    let build_probe_fn = |k: i64, sym: SymId| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (_, rid, _) = b.begin_function(
            sym,
            &[
                ParamSpec::new(bool_f()),
                ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(ok_sym)))),
                ParamSpec::new(int_f()),
            ],
            true,
            sp,
        )?;
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), int_f(), sp)?;
        b.set_region_results(rid, &[ck])?;
        Ok(b.finish())
    };
    let pa = build_probe_fn(1, SymId(999_991))?;
    let pb = build_probe_fn(2, SymId(999_991))?;
    let small_dom = EquivConfig {
        max_exhaustive_domain: 1,
        ..EquivConfig::default()
    };
    assert!(matches!(
        verify_mix_equivalence(&pa, &pb, None, &mut interner, small_dom),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));

    // 3. rewrite.rs & rewrite_match.rs full AST forms & error paths.
    assert!(
        apply_structural_rewrite("f(x: int) -> int = x;\n", "$A", "$A +", None, &mut interner)
            .is_err()
    );
    assert!(apply_structural_rewrite("f( = ;", "$A", "$A", None, &mut interner).is_err());

    let ast_src = concat!(
        "type AliasInt = int;\n",
        "top_k = 1 + 0;\n",
        "m_bool(b: bool) -> bool = b && true;\n",
        "m_rep(x: int) -> int = (x + 1) - (x + 2);\n",
        "m_call(x: int) -> int = foo(x) + foo(a: x) + foo(a:);\n",
        "m_meth(xs: [int]) -> int = xs.len() + xs[0];\n",
        "m_fld(r: { x: int }) -> int = r.x;\n",
        "m_str() -> str = \"a\\\"b\";\n",
        "m_if(b: bool) -> () = if b { () };\n",
    );
    let p_top = apply_structural_rewrite(ast_src, "$A + 0", "$A", None, &mut interner)?;
    assert_eq!(p_top.match_count, 1);
    let p_bool =
        apply_structural_rewrite(ast_src, "$A && true", "$A", Some("m_bool"), &mut interner)?;
    assert_eq!(p_bool.match_count, 1);
    let p_rep_miss =
        apply_structural_rewrite(ast_src, "$A - $A", "0", Some("m_rep"), &mut interner)?;
    assert_eq!(p_rep_miss.match_count, 0);
    let p_c1 =
        apply_structural_rewrite(ast_src, "foo($A, $B)", "0", Some("m_call"), &mut interner)?;
    assert_eq!(p_c1.match_count, 0);
    let p_c2 = apply_structural_rewrite(ast_src, "foo(b: $A)", "0", Some("m_call"), &mut interner)?;
    assert_eq!(p_c2.match_count, 0);
    let p_c3 = apply_structural_rewrite(ast_src, "foo(a:)", "1", Some("m_call"), &mut interner)?;
    assert_eq!(p_c3.match_count, 1);
    let p_m = apply_structural_rewrite(
        ast_src,
        "$A.len()",
        "$A.len()",
        Some("m_meth"),
        &mut interner,
    )?;
    assert_eq!(p_m.match_count, 1);
    let p_idx = apply_structural_rewrite(ast_src, "$A[0]", "$A[0]", Some("m_meth"), &mut interner)?;
    assert_eq!(p_idx.match_count, 1);
    let p_fld = apply_structural_rewrite(ast_src, "$A.x", "$A.x", Some("m_fld"), &mut interner)?;
    assert_eq!(p_fld.match_count, 1);
    let p_str = apply_structural_rewrite(
        ast_src,
        "\"a\\\"b\"",
        "\"c\\\"d\"",
        Some("m_str"),
        &mut interner,
    )?;
    assert_eq!(p_str.match_count, 1);
    let p_if_no_else =
        apply_structural_rewrite(ast_src, "if $C { () }", "()", Some("m_if"), &mut interner)?;
    assert_eq!(p_if_no_else.match_count, 1);
    let p_if_mismatch = apply_structural_rewrite(
        ast_src,
        "if $C { () } else { () }",
        "()",
        Some("m_if"),
        &mut interner,
    )?;
    assert_eq!(p_if_mismatch.match_count, 0);
    Ok(())
}

#[test]
fn par_bool_mix_dce_local_hash_and_equiv_eval_paths() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let ok_err = interner.intern("par_err");

    // 1. Specialized pure callee with ParBool (And + Or) + dead pure Const so mix, local_hash,
    //    structured, and dce all process NodeKind::ParBool and preserve its branch regions.
    let mut b = ModuleBuilder::new();
    let (cfid, crid, _) = b.begin_function(
        interner.intern("par_callee"),
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        false,
        sp,
    )?;
    let (_, ck) = b.emit_load_param(crid, 0, int_f(), sp)?;
    let (_, cb) = b.emit_load_param(crid, 1, bool_f(), sp)?;
    let (_, _dead) = b.emit_const(crid, ConstVal::Int(Int::from(999)), int_f(), sp)?;
    let (_, _dead_dyn) = b.emit_prim(crid, PrimOp::Not, &[cb], bool_f(), sp)?;
    let (pb0, _) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
    )?;
    let (_, p0k) = b.emit_load_param(pb0, 0, int_f(), sp)?;
    let (_, z0) = b.emit_const(pb0, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (_, gt0) = b.emit_prim(pb0, PrimOp::Gt, &[p0k, z0], bool_f(), sp)?;
    b.set_region_results(pb0, &[gt0])?;
    let (pb1, _) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
    )?;
    let (_, p1b) = b.emit_load_param(pb1, 1, bool_f(), sp)?;
    b.set_region_results(pb1, &[p1b])?;
    let (_, par_out) = b.emit_par_bool(
        crid,
        ParBoolOp::And,
        false,
        &[ck, cb],
        &[pb0, pb1],
        bool_f(),
        sp,
    )?;
    b.set_region_results(crid, &[par_out])?;

    let (_, mrid, _) = b.begin_function(
        interner.intern("par_main"),
        &[ParamSpec::new(bool_f())],
        true,
        sp,
    )?;
    let (_, mb) = b.emit_load_param(mrid, 0, bool_f(), sp)?;
    let (_, c5) = b.emit_const(mrid, ConstVal::Int(Int::from(5)), int_f(), sp)?;
    let (_, r) = b.emit_apply(mrid, ApplyTarget::Direct(cfid), &[c5, mb], &[bool_f()], sp)?;
    b.set_region_results(mrid, &r)?;
    let m_par = b.finish();
    let mut cache = MixResidualCache::default();
    let o_par = mix_module(
        &m_par,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&o_par.residual.residual_module)?;
    assert!(
        o_par
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::ParBool { .. }))
    );
    assert!(
        !o_par
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Not)))
    );

    // 2. Equivalence verification over finite-domain Bool x Bool with ParBool (And & Or,
    //    short-circuit & full_scan) exercising eval_zir ParBool execution paths.
    let build_par_equiv = |op: ParBoolOp,
                           full_scan: bool,
                           swap: bool,
                           interner: &mut Interner|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let fn_n = interner.intern("par_eq");
        let (_, rid, _) = b.begin_function(
            fn_n,
            &[ParamSpec::new(bool_f()), ParamSpec::new(bool_f())],
            true,
            sp,
        )?;
        let (_, pa) = b.emit_load_param(rid, 0, bool_f(), sp)?;
        let (_, pb) = b.emit_load_param(rid, 1, bool_f(), sp)?;
        let (br0, _) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::new(bool_f()), ParamSpec::new(bool_f())],
        )?;
        let (_, v0) = b.emit_load_param(br0, u32::from(swap), bool_f(), sp)?;
        b.set_region_results(br0, &[v0])?;
        let (br1, _) = b.create_region(
            RegionKind::ParBoolBranch,
            &[ParamSpec::new(bool_f()), ParamSpec::new(bool_f())],
        )?;
        let (_, v1) = b.emit_load_param(br1, u32::from(!swap), bool_f(), sp)?;
        b.set_region_results(br1, &[v1])?;
        let (_, po) = b.emit_par_bool(rid, op, full_scan, &[pa, pb], &[br0, br1], bool_f(), sp)?;
        b.set_region_results(rid, &[po])?;
        Ok(b.finish())
    };
    for (op, fs) in [
        (ParBoolOp::And, false),
        (ParBoolOp::Or, false),
        (ParBoolOp::And, true),
        (ParBoolOp::Or, true),
    ] {
        let ma = build_par_equiv(op, fs, false, &mut interner)?;
        let mb = build_par_equiv(op, fs, true, &mut interner)?;
        let cert = verify_mix_equivalence(
            &ma,
            &mb,
            Some("par_eq"),
            &mut interner,
            EquivConfig::default(),
        )?;
        assert_eq!(
            cert.proofs[0].status,
            EquivStatus::ExhaustiveDomainVerified { points_checked: 4 }
        );
    }
    let _ = ok_err;
    Ok(())
}

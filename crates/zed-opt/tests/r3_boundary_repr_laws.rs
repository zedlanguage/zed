//! Regression tests proving Group C2 laws (`FailureBubbling`, `ElseRecovery`,
//! `ConditionalCommuting`) preserve `ValueRepr` boundary invariants across
//! non-transitive `HeapRc ~ Mixed ~ UnboxedScalar` chains.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{LawConfig, apply_law, optimize_laws};
use zed_span::Span;
use zed_verify::{AlgebraLawId, Grade, LawReplayContext, replay_law_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn ps(ty: ZirType) -> ParamSpec {
    ParamSpec::new(EdgeFact::typed(ty))
}

/// Builds a module with an outer `Gamma` whose result is `outer_ty`, one branch
/// returning a `Str` constant, and the other branch containing a `Mixed`
/// `PrimOp::Add` fed by a failure atom (`UnboxedScalar`).
fn build_gamma_failure_bubbling_module(outer_ty: ZirType) -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let fail_sym = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ps(ZirType::Bool), ps(ZirType::Int)],
        true,
        Span::synthetic(),
    )?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Int)])?;
    let (_, s0) = b.emit_const(
        br0,
        ConstVal::Str("ok".to_string()),
        EdgeFact::typed(ZirType::Str),
        Span::synthetic(),
    )?;
    b.set_region_results(br0, &[s0])?;

    let (br1, br1_p) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Int)])?;
    let (_, atom) = b.emit_const(
        br1,
        ConstVal::Atom(fail_sym),
        EdgeFact::typed(ZirType::Atom(Some(fail_sym))),
        Span::synthetic(),
    )?;
    let (_, mixed_add) = b.emit_prim(
        br1,
        PrimOp::Add,
        &[br1_p[0], atom],
        EdgeFact::typed(ZirType::Unknown),
        Span::synthetic(),
    )?;
    b.set_region_results(br1, &[mixed_add])?;

    let (_, g_outs) = b.emit_gamma(
        body,
        params[0],
        &[params[1]],
        &[br0, br1],
        &[EdgeFact::typed(outer_ty.clone())],
        Span::synthetic(),
    )?;
    b.set_region_results(body, &g_outs)?;
    let module = b.finish();
    validate_module(&module)?;

    let out = apply_law(
        &module,
        &interner,
        AlgebraLawId::FailureBubbling,
        &LawConfig::default(),
    )?;
    validate_module(&out.module)?;
    if matches!(outer_ty, ZirType::Str) {
        assert_eq!(
            out.stats.rewrites_applied, 0,
            "HeapRc outer Gamma must block UnboxedScalar FailureBubbling substitution"
        );
    } else {
        assert_eq!(
            out.stats.rewrites_applied, 1,
            "Mixed outer Gamma must still permit FailureBubbling substitution"
        );
        let rep = replay_law_cert(
            &module,
            &out.module,
            &out.cert,
            &interner,
            &LawReplayContext::default(),
        )?;
        assert_eq!(rep, Grade::Proved);
    }
    Ok(())
}

#[test]
fn failure_bubbling_respects_outer_gamma_heap_repr_and_allows_mixed() -> TestRes {
    build_gamma_failure_bubbling_module(ZirType::Str)?;
    build_gamma_failure_bubbling_module(ZirType::Unknown)?;
    Ok(())
}

/// Builds a `Gamma` returning `outer_ty` whose branch contains an `ElseHandle`
/// returning `Mixed`, whose pure non-failing body returns `inner_ty` (via a
/// pass-through region param) and whose caught handler also returns `inner_ty`.
fn run_else_recovery_repr_case(
    outer_ty: ZirType,
    inner_ty: ZirType,
    caught_atom: bool,
) -> Result<usize, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let err_sym = interner.intern("boom");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ps(ZirType::Bool), ps(inner_ty.clone())],
        true,
        Span::synthetic(),
    )?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[ps(inner_ty.clone())])?;
    let (_, c0) = if matches!(outer_ty, ZirType::Bool) {
        b.emit_const(
            br0,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?
    } else {
        b.emit_const(
            br0,
            ConstVal::Str("ok".to_string()),
            EdgeFact::typed(ZirType::Str),
            Span::synthetic(),
        )?
    };
    b.set_region_results(br0, &[c0])?;

    let (br1, br1_p) = b.create_region(RegionKind::GammaBranch, &[ps(inner_ty.clone())])?;
    let (e_body, eb_p) = b.create_region(RegionKind::ElseBody, &[ps(inner_ty.clone())])?;
    if caught_atom {
        let (_, ea) = b.emit_const(
            e_body,
            ConstVal::Atom(err_sym),
            EdgeFact::typed(ZirType::Atom(Some(err_sym))),
            Span::synthetic(),
        )?;
        b.set_region_results(e_body, &[ea])?;
    } else {
        b.set_region_results(e_body, &[eb_p[0]])?;
    }
    let (e_arm, ea_p) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(ZirType::Atom(Some(err_sym))), ps(inner_ty)],
    )?;
    b.set_region_results(e_arm, &[ea_p[1]])?;
    let (_, e_outs) = b.emit_else_handle(
        br1,
        e_body,
        &[ElseArm {
            atom: err_sym,
            handler: e_arm,
        }],
        None,
        &[br1_p[0]],
        &[EdgeFact::typed(ZirType::Unknown)],
        Span::synthetic(),
    )?;
    b.set_region_results(br1, &e_outs)?;

    let (_, g_outs) = b.emit_gamma(
        body,
        params[0],
        &[params[1]],
        &[br0, br1],
        &[EdgeFact::typed(outer_ty)],
        Span::synthetic(),
    )?;
    b.set_region_results(body, &g_outs)?;
    let module = b.finish();
    validate_module(&module)?;
    let out = apply_law(
        &module,
        &interner,
        AlgebraLawId::ElseRecovery,
        &LawConfig::default(),
    )?;
    validate_module(&out.module)?;
    if out.stats.rewrites_applied > 0 {
        let rep = replay_law_cert(
            &module,
            &out.module,
            &out.cert,
            &interner,
            &LawReplayContext::default(),
        )?;
        assert_eq!(rep, Grade::Proved);
    }
    Ok(out.stats.rewrites_applied)
}

#[test]
fn else_recovery_blocks_conflicting_repr_and_allows_compatible_repr() -> TestRes {
    assert_eq!(
        run_else_recovery_repr_case(ZirType::Str, ZirType::Bool, false)?,
        0
    );
    assert_eq!(
        run_else_recovery_repr_case(ZirType::Bool, ZirType::Str, false)?,
        0
    );
    assert_eq!(
        run_else_recovery_repr_case(ZirType::Str, ZirType::Bool, true)?,
        0
    );
    assert_eq!(
        run_else_recovery_repr_case(ZirType::Unknown, ZirType::Bool, false)?,
        1
    );
    assert_eq!(
        run_else_recovery_repr_case(ZirType::Str, ZirType::Str, true)?,
        1
    );
    Ok(())
}

/// Builds a `Gamma` returning `outer_ty` whose branch contains a constant-condition
/// inner `Gamma` (`Mixed`) whose chosen arm returns a pass-through `Bool` (`UnboxedScalar`).
fn run_const_gamma_repr_case(outer_ty: ZirType) -> Result<usize, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ps(ZirType::Bool), ps(ZirType::Bool)],
        true,
        Span::synthetic(),
    )?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Bool)])?;
    let (_, s0) = b.emit_const(
        br0,
        ConstVal::Str("ok".to_string()),
        EdgeFact::typed(ZirType::Str),
        Span::synthetic(),
    )?;
    b.set_region_results(br0, &[s0])?;

    let (br1, br1_p) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Bool)])?;
    let (_, c_true) = b.emit_const(
        br1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (in0, _) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Bool)])?;
    let (_, is0) = b.emit_const(
        in0,
        ConstVal::Str("a".to_string()),
        EdgeFact::typed(ZirType::Str),
        Span::synthetic(),
    )?;
    b.set_region_results(in0, &[is0])?;
    let (in1, in1_p) = b.create_region(RegionKind::GammaBranch, &[ps(ZirType::Bool)])?;
    b.set_region_results(in1, &[in1_p[0]])?;
    let (_, inner_g) = b.emit_gamma(
        br1,
        c_true,
        &[br1_p[0]],
        &[in0, in1],
        &[EdgeFact::typed(ZirType::Unknown)],
        Span::synthetic(),
    )?;
    b.set_region_results(br1, &inner_g)?;

    let (_, g_outs) = b.emit_gamma(
        body,
        params[0],
        &[params[1]],
        &[br0, br1],
        &[EdgeFact::typed(outer_ty)],
        Span::synthetic(),
    )?;
    b.set_region_results(body, &g_outs)?;
    let module = b.finish();
    validate_module(&module)?;
    let out = apply_law(
        &module,
        &interner,
        AlgebraLawId::ConditionalCommuting,
        &LawConfig::default(),
    )?;
    validate_module(&out.module)?;
    Ok(out.stats.rewrites_applied)
}

#[test]
fn const_gamma_elim_respects_outer_heap_repr_and_allows_mixed() -> TestRes {
    assert_eq!(run_const_gamma_repr_case(ZirType::Str)?, 0);
    assert_eq!(run_const_gamma_repr_case(ZirType::Unknown)?, 1);
    Ok(())
}

/// Exercises `build_boundary_repr_reqs` across `Apply` (Direct + Indirect),
/// `Lambda`, `Theta`, `ElseHandle` (default arm), and `ParBool` boundaries.
#[test]
fn boundary_repr_reqs_covers_all_structured_nodes() -> TestRes {
    let mut interner = Interner::new();
    let helper_sym = interner.intern("helper");
    let main_sym = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let (helper_fid, h_body, h_params) =
        b.begin_function(helper_sym, &[ps(ZirType::Str)], false, Span::synthetic())?;
    b.set_region_results(h_body, &[h_params[0]])?;

    let (_, m_body, m_params) = b.begin_function(
        main_sym,
        &[ps(ZirType::Str), ps(ZirType::Int)],
        true,
        Span::synthetic(),
    )?;
    let (_, dir_out) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(helper_fid),
        &[m_params[0]],
        &[EdgeFact::typed(ZirType::Str)],
        Span::synthetic(),
    )?;
    let (lam_r, lam_p) =
        b.create_region(RegionKind::Lambda, &[ps(ZirType::Int), ps(ZirType::Str)])?;
    b.set_region_results(lam_r, &[lam_p[1]])?;
    let lam_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Str],
    };
    let (_, lam_v) = b.emit_lambda(
        m_body,
        lam_r,
        1,
        1,
        &[dir_out[0]],
        EdgeFact::typed(lam_ty),
        Span::synthetic(),
    )?;
    let (_, ind_out) = b.emit_apply(
        m_body,
        ApplyTarget::Indirect,
        &[lam_v, m_params[1]],
        &[EdgeFact::typed(ZirType::Str)],
        Span::synthetic(),
    )?;

    let (th_r, th_p) = b.create_region(RegionKind::ThetaBody, &[ps(ZirType::Str)])?;
    let (_, c_false) = b.emit_const(
        th_r,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(th_r, &[c_false, th_p[0]])?;
    let (_, th_out) = b.emit_theta(
        m_body,
        th_r,
        &[ind_out[0]],
        &[EdgeFact::typed(ZirType::Str)],
        Span::synthetic(),
    )?;

    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[ps(ZirType::Int)])?;
    let (_, bt0) = b.emit_const(
        pb0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(pb0, &[bt0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[ps(ZirType::Int)])?;
    let (_, bt1) = b.emit_const(
        pb1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(pb1, &[bt1])?;
    let (_, _pb_out) = b.emit_par_bool(
        m_body,
        ParBoolOp::And,
        false,
        &[m_params[1]],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;

    let (eb, eb_p) = b.create_region(RegionKind::ElseBody, &[ps(ZirType::Str)])?;
    b.set_region_results(eb, &[eb_p[0]])?;
    let (ed, ed_p) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(ZirType::Unknown), ps(ZirType::Str)],
    )?;
    b.set_region_results(ed, &[ed_p[1]])?;
    let (_, eh_out) = b.emit_else_handle(
        m_body,
        eb,
        &[],
        Some(ed),
        &[th_out[0]],
        &[EdgeFact::typed(ZirType::Str)],
        Span::synthetic(),
    )?;
    b.set_region_results(m_body, &eh_out)?;

    let module: ZirModule = b.finish();
    validate_module(&module)?;
    let out = optimize_laws(&module, &interner, &LawConfig::default())?;
    validate_module(&out.module)?;
    Ok(())
}

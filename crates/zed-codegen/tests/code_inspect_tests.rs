//! Unit and integration tests for `A3` per-function lowered CLIF & native
//! `vcode` inspection (`code_inspect.rs`) and `A2` per-function optimization
//! summary extraction (`opt_summary.rs`).

use std::error::Error;

use zed_codegen::{
    AtomTable, CodegenError, EmitKind, InspectConfig, OptLevel, inspect_function_codegen,
    inspect_module_codegen, summarize_func_opt_stats,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
type SingleFnFixture = (ZirModule, ModuleRcPlan, AtomTable, Interner, SymId);
type MultiFnFixture = (ZirModule, ModuleRcPlan, AtomTable, Interner);

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_unboxed_add_module() -> Result<SingleFnFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let add_sym = interner.intern("add");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(16));
    let int_f = bounded(-1_000, 1_000);
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b.begin_function(
        add_sym,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[params[0], params[1]], int_f, sp)?;
    b.set_region_results(root, &[sum])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms, interner, add_sym))
}

fn build_tail_sum_module() -> Result<SingleFnFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sum_sym = interner.intern("sum_tail");
    let sp = Span::new(FileId(0), BytePos(0), BytePos(32));
    let int_f = bounded(0, 100_000);
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b.begin_function(
        sum_sym,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, one) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done) = b.emit_prim(
        root,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n_next) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], one], int_f.clone(), sp)?;
    let (_, a_next) = b.emit_prim(
        br_rec,
        PrimOp::Add,
        &[params[1], params[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, tail_r) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n_next, a_next],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tail_r[0]])?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[params[1]])?;

    let (_, g) = b.emit_gamma(root, done, &[], &[br_rec, br_base], &[int_f], sp)?;
    b.set_region_results(root, &[g[0]])?;

    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms, interner, sum_sym))
}

fn build_multi_region_module() -> Result<MultiFnFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::new(FileId(0), BytePos(0), BytePos(24));
    let int_f = bounded(0, 1_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_div = interner.intern("divByZero");
    let mut b = ModuleBuilder::new();

    // Function 1: Theta loop + Lambda + ElseHandle with named arm and default arm.
    let f1_sym = interner.intern("rich_regions");
    let (f1, r1, p1) = b.begin_function(f1_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_entry(f1);

    // Theta loop that terminates immediately (cond = false).
    let (theta_body, tp) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls) = b.emit_const(theta_body, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(theta_body, &[fls, tp[0]])?;
    let (_, th_out) = b.emit_theta(r1, theta_body, &[p1[0]], std::slice::from_ref(&int_f), sp)?;

    // Lambda body.
    let (lam_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, one) = b.emit_const(lam_r, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, inc) = b.emit_prim(lam_r, PrimOp::Add, &[lp[0], one], int_f.clone(), sp)?;
    b.set_region_results(lam_r, &[inc])?;
    let (_, clo) = b.emit_lambda(r1, lam_r, 1, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, applied) = b.emit_apply(
        r1,
        ApplyTarget::Indirect,
        &[clo, th_out[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // ElseHandle with arm + default arm (handler regions receive the failure value param).
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(ebody, &[applied[0]])?;
    let (earm, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z1) = b.emit_const(earm, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    b.set_region_results(earm, &[z1])?;
    let (edef, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z2) = b.emit_const(edef, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    b.set_region_results(edef, &[z2])?;
    let (_, handled) = b.emit_else_handle(
        r1,
        ebody,
        &[ElseArm {
            atom: atom_div,
            handler: earm,
        }],
        Some(edef),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r1, &[handled[0]])?;

    // Function 2: escaping lambda (survives contification, exercising NodeKind::Lambda traversal).
    let f2_sym = interner.intern("make_adder");
    let (_, r2, p2) = b.begin_function(f2_sym, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (esc_lam, esc_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, esc_sum) = b.emit_prim(esc_lam, PrimOp::Add, &[esc_p[0], esc_p[1]], int_f, sp)?;
    b.set_region_results(esc_lam, &[esc_sum])?;
    let (_, esc_clo) = b.emit_lambda(r2, esc_lam, 1, 1, &[p2[0]], EdgeFact::unknown(), sp)?;
    b.set_region_results(r2, &[esc_clo])?;

    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms, interner))
}

#[test]
fn emit_kind_parse_and_display_and_negative_control() -> TestRes {
    assert_eq!(EmitKind::parse("clif")?, EmitKind::Clif);
    assert_eq!(EmitKind::parse("vcode")?, EmitKind::VCode);
    assert_eq!(EmitKind::Clif.as_str(), "clif");
    assert_eq!(EmitKind::VCode.as_str(), "vcode");
    assert_eq!(InspectConfig::default().emit, EmitKind::VCode);
    assert_eq!(InspectConfig::default().opt_level, OptLevel::Speed);
    assert!(InspectConfig::default().enable_proof_opts);

    let err = EmitKind::parse("bogus");
    assert!(matches!(err, Err(CodegenError::Backend(_))));
    Ok(())
}

#[test]
fn inspect_unboxed_scalar_add_emits_zero_jit_calls_and_deterministic_vcode() -> TestRes {
    let (zir, rc, atoms, interner, add_sym) = build_unboxed_add_module()?;

    // Clif mode: vcode is None, CLIF shows iadd and zero zed_jit_ calls.
    let clif_cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit: EmitKind::Clif,
    };
    let clif_info = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), add_sym, clif_cfg)?;
    assert_eq!(clif_info.name, "add");
    assert!(clif_info.vcode.is_none());
    assert!(clif_info.code_bytes > 0);
    assert!(clif_info.clif.contains("iadd"), "clif:\n{}", clif_info.clif);
    assert!(!clif_info.clif.contains("zed_jit_"));
    assert!(clif_info.opt_stats.unboxed_scalars >= 3);

    // VCode mode: deterministic byte-for-byte across repeated invocations, zero zed_jit_ calls.
    let vcode_cfg = InspectConfig::default();
    let run1 = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), add_sym, vcode_cfg)?;
    let run2 = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), add_sym, vcode_cfg)?;
    assert_eq!(run1, run2, "vcode inspection must be 100% deterministic");
    let vc = run1.vcode.as_deref().ok_or("expected vcode")?;
    assert!(!vc.trim().is_empty());
    assert!(!vc.contains("zed_jit_"), "unexpected runtime call:\n{vc}");

    // Fallback name when Interner is omitted.
    let anon = inspect_function_codegen(&zir, &rc, atoms, None, add_sym, clif_cfg)?;
    assert_eq!(anon.name, "zed_fn_0");

    // Negative control: unknown SymId returns CodegenError::MissingFunction.
    let mut interner2 = interner;
    let missing = interner2.intern("does_not_exist");
    let err = inspect_function_codegen(&zir, &rc, atoms, Some(&interner2), missing, vcode_cfg);
    assert!(matches!(
        err,
        Err(CodegenError::MissingFunction { name }) if name == missing
    ));

    // Negative control: invalid/empty RC plan fails cleanly via prepare_module_for_codegen.
    let empty_rc = ModuleRcPlan::default();
    assert!(
        inspect_function_codegen(&zir, &empty_rc, atoms, Some(&interner2), add_sym, vcode_cfg)
            .is_err()
    );
    Ok(())
}

#[test]
fn inspect_tail_recursive_sum_lowers_to_loop_jump_with_zero_recursive_call() -> TestRes {
    let (zir, rc, atoms, interner, sum_sym) = build_tail_sum_module()?;
    let cfg = InspectConfig::default();
    let info = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), sum_sym, cfg)?;
    assert_eq!(info.name, "sum_tail");
    assert_eq!(info.opt_stats.tail_calls_lowered, 1);
    assert!(info.clif.contains("jump block"), "clif:\n{}", info.clif);
    assert!(
        !info.clif.contains("call ") && !info.clif.contains("return_call"),
        "expected zero recursive calls in CLIF:\n{}",
        info.clif
    );
    let vc = info.vcode.as_deref().ok_or("expected vcode")?;
    assert!(!vc.trim().is_empty());
    // Native vcode must not contain any recursive call instruction.
    assert!(
        !vc.lines().any(|l| l.trim_start().starts_with("call")),
        "unexpected call instruction in tail-loop vcode:\n{vc}"
    );
    let info2 = inspect_function_codegen(&zir, &rc, atoms, Some(&interner), sum_sym, cfg)?;
    assert_eq!(info, info2);
    Ok(())
}

#[test]
fn inspect_module_and_summarize_func_opt_stats_cover_all_region_kinds() -> TestRes {
    let (zir, rc, atoms, interner) = build_multi_region_module()?;
    let all = inspect_module_codegen(&zir, &rc, atoms, Some(&interner), InspectConfig::default())?;
    assert_eq!(all.len(), 2);
    assert_eq!(all[0].name, "rich_regions");
    assert_eq!(all[1].name, "make_adder");
    assert!(all.iter().all(|f| f.vcode.is_some() && f.code_bytes > 0));

    let (mod_stats, funcs) = summarize_func_opt_stats(&zir, &rc, true)?;
    assert_eq!(funcs.len(), 2);
    assert_eq!(interner.resolve(funcs[0].name), Some("rich_regions"));
    assert_eq!(interner.resolve(funcs[1].name), Some("make_adder"));
    assert!(mod_stats.unboxed_scalars > 0);
    assert!(funcs[0].stats.unboxed_scalars > 0);
    assert!(funcs[1].stats.unboxed_scalars > 0);
    Ok(())
}

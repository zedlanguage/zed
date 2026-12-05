#![forbid(unsafe_code)]
//! Production compiler `ddg_ranks` & `TraceOrderCert` emission verification
//! suite (`R5-U2` / `F3`).
//!
//! Exercises genuine compiler-emitted `ZirModule::ddg_ranks` and
//! `TraceOrderCert`s on BOTH `PreSpecZir` and `ResidualZir` across:
//! - Tier 1 static arithmetic, forward binds, and α-invariance under renaming,
//! - Tier 2 `Gamma` / `ElseHandle` branches, `Lambda` closures, and dynamic
//!   `ArrayGet` / `MapGet` / `BytesGet` / `RangeGet` versioned reads,
//! - Tier 3 verified recursion (`@total`, mutual recursion, helper calls, and
//!   `@fuel`-bounded `Grade::Checked` recursion),
//! - Negative controls: uncertified unbounded recursion rejected with
//!   `UncertifiedRecursiveScc`, compile-failed units rejected by
//!   `verify_compiled_trace_order`, and post-emission rank tampering rejected.

use std::error::Error;

use zed_driver::{
    BuildConfig, CompileConfig, DriverError, ReplayLog, RunConfig, build_aot, compile_source,
    emit_module_ddg_ranks, replay_jit, run_jit, verify_compiled_trace_order,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::ReplayEvent;
use zed_span::Span;
use zed_verify::{Grade, TraceOrderError, verify_trace_order_cert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn compiled_tier1_and_alpha_invariance_roundtrip() -> TestRes {
    let src_a = r#"
offset = seed * 3;
seed = 7;
compute(alpha_in: int) -> int = {
    local step1 = alpha_in + offset;
    local step2 = step1 * 2;
    step2 - seed
};
main() -> int = compute(5);
"#;
    let src_b = r#"
offset = seed * 3;
seed = 7;
compute(beta_in: int) -> int = {
    local first = beta_in + offset;
    local second = first * 2;
    second - seed
};
main() -> int = compute(5);
"#;

    let cu_a = compile_source("tier1_a", src_a, CompileConfig::default())?;
    let cu_b = compile_source("tier1_b", src_b, CompileConfig::default())?;
    assert!(!cu_a.has_errors() && !cu_b.has_errors());

    let pre_a = verify_compiled_trace_order(&cu_a, false)?;
    let res_a = verify_compiled_trace_order(&cu_a, true)?;
    let pre_b = verify_compiled_trace_order(&cu_b, false)?;
    let res_b = verify_compiled_trace_order(&cu_b, true)?;

    assert_eq!(pre_a.grade, Grade::Proved);
    assert_eq!(res_a.grade, Grade::Proved);
    assert!(pre_a.tier1_count >= 4);
    assert!(res_a.tier1_count >= 1);
    assert_eq!(pre_a.tier1_count, pre_b.tier1_count);
    assert_eq!(res_a.tier1_count, res_b.tier1_count);

    // α-invariance: renaming local variables/parameters preserves `module_alpha_hash`
    // and `pre_spec_hash` across `ddg_ranks` emission!
    let pre_cert_a = cu_a
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing pre cert a")?;
    let pre_cert_b = cu_b
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing pre cert b")?;
    assert_eq!(pre_cert_a.module_alpha_hash, pre_cert_b.module_alpha_hash);
    assert_eq!(
        cu_a.staged.pre_spec_hash,
        Some(pre_cert_a.module_alpha_hash)
    );
    assert_eq!(
        cu_a.residual().map(|r| r.pre_spec_hash),
        Some(pre_cert_a.module_alpha_hash)
    );
    Ok(())
}

#[test]
fn compiled_tier2_branch_else_versioned_read_and_loop_verified() -> TestRes {
    let src = r#"
lookup_branch(xs: Vec(int), idx: int, flag: bool) -> int = {
    local picked = if flag {
        xs[idx] else #outOfBounds -> 10
    } else {
        (xs[idx + 1] else #outOfBounds -> 20) + (12 div (idx + 1) else #divByZero -> 0)
    };
    local run = loop t {
        initial acc = picked;
        while t < 3;
        acc' = acc + t;
    };
    run.acc
};
main() -> int = lookup_branch([4, 8, 12], 1, true) + lookup_branch([4, 8, 12], 0, false);
"#;
    let cu = compile_source("tier2_branch_loop", src, CompileConfig::default())?;
    assert!(
        !cu.has_errors(),
        "unexpected compile errors: {:?}",
        cu.diagnostics
    );

    let pre = verify_compiled_trace_order(&cu, false)?;
    let res = verify_compiled_trace_order(&cu, true)?;
    assert_eq!((pre.grade, res.grade), (Grade::Proved, Grade::Proved));
    assert!(pre.tier1_count > 0 && pre.tier2_count > 0);
    assert!(res.tier1_count > 0);

    let elab_mod = &cu.elaborated().ok_or("missing elab")?.module;
    let has_branch = elab_mod
        .ddg_ranks
        .iter()
        .any(|r| matches!(r.edge_rank, DdgEdgeRank::Tier2BranchInduced));
    let has_vread = elab_mod
        .ddg_ranks
        .iter()
        .any(|r| matches!(r.edge_rank, DdgEdgeRank::Tier2VersionedRead { .. }));
    assert!(
        has_branch,
        "expected Tier2BranchInduced entries in compiled ZIR"
    );
    assert!(
        has_vread,
        "expected Tier2VersionedRead entries in compiled ZIR"
    );
    Ok(())
}

#[test]
fn compiled_tier3_total_mutual_helper_and_fuel_recursion() -> TestRes {
    let src_proved = r#"
helper_inc(x: int) -> int = x + 1;

@total
sum_down(n: int) -> int =
    if n <= 0 { 0 } else { helper_inc(n - 1) + sum_down(n - 1) };

@total
is_even(n: int) -> bool = if n <= 0 { true } else { is_odd(n - 1) };

@total
is_odd(n: int) -> bool = if n <= 0 { false } else { is_even(n - 1) };

main() -> int = sum_down(5) + (if is_even(6) { 1 } else { 0 });
"#;
    let cu = compile_source("tier3_proved_rec", src_proved, CompileConfig::default())?;
    assert!(
        !cu.has_errors(),
        "unexpected compile errors: {:?}",
        cu.diagnostics
    );

    let pre = verify_compiled_trace_order(&cu, false)?;
    let res = verify_compiled_trace_order(&cu, true)?;
    assert_eq!(pre.grade, Grade::Proved);
    assert_eq!(res.grade, Grade::Proved);
    assert!(
        pre.tier3_count >= 3,
        "expected Tier3RecCall ranks for recursive SCCs"
    );

    let pre_cert = cu
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing pre cert")?;
    assert!(
        pre_cert.termination_certs.len() >= 2,
        "expected TerminationCerts for both sum_down and {{is_even, is_odd}}"
    );

    // `@fuel`-bounded recursion emits a genuine `Grade::Checked` certificate.
    let src_fuel = r#"
@fuel(16)
step_up(n: int) -> int | #fuelExhausted =
    if n >= 10 { n } else { step_up(n + 1) };

main() -> int = step_up(4) else #fuelExhausted -> -1;
"#;
    let cu_fuel = compile_source("tier3_fuel_rec", src_fuel, CompileConfig::default())?;
    assert!(
        !cu_fuel.has_errors(),
        "unexpected @fuel compile errors: {:?}",
        cu_fuel.diagnostics
    );
    let pre_fuel = verify_compiled_trace_order(&cu_fuel, false)?;
    let res_fuel = verify_compiled_trace_order(&cu_fuel, true)?;
    assert!(matches!(pre_fuel.grade, Grade::Checked | Grade::Proved));
    assert!(matches!(res_fuel.grade, Grade::Checked | Grade::Proved));
    assert!(pre_fuel.tier3_count >= 1);
    Ok(())
}

#[test]
fn compiled_uncertified_recursion_and_error_paths_fail_closed() -> TestRes {
    // 1. Unbounded non-terminating recursion MUST fail closed with `UncertifiedRecursiveScc`.
    let bad_rec = r#"
spin(n: int) -> int = spin(n + 1);
main() -> int = spin(0);
"#;
    let cu_bad = compile_source("tier3_uncertified_rec", bad_rec, CompileConfig::default())?;
    assert!(!cu_bad.has_errors(), "spin parses and typechecks cleanly");
    let pre_err = verify_compiled_trace_order(&cu_bad, false);
    assert!(
        pre_err.is_err(),
        "uncertified recursive SCC must be rejected by verify_compiled_trace_order"
    );
    let err_msg = format!("{}", pre_err.err().ok_or("missing err")?);
    assert!(
        err_msg.contains("uncertified call-graph SCC"),
        "expected UncertifiedRecursiveScc error, got: {err_msg}"
    );

    // 2. Compile-failed unit returns `DriverError::CompileFailed`.
    let bad_ty = compile_source(
        "compile_fail",
        "main() -> int = \"not_an_int\";\n",
        CompileConfig::default(),
    )?;
    assert!(bad_ty.has_errors());
    assert!(matches!(
        verify_compiled_trace_order(&bad_ty, false),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        verify_compiled_trace_order(&bad_ty, true),
        Err(DriverError::CompileFailed { .. })
    ));

    // 3. Post-emission rank tampering fails closed with `ModuleAlphaHashMismatch`.
    let mut cu_ok = compile_source(
        "tamper_test",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
    )?;
    let cert = cu_ok
        .pre_spec_trace_order_cert
        .clone()
        .ok_or("missing pre cert")?;
    let elab_mod = &mut cu_ok
        .staged
        .elaborated
        .as_mut()
        .ok_or("missing elab")?
        .module;
    elab_mod.ddg_ranks[0].version_rank.step += 99;
    assert!(matches!(
        verify_trace_order_cert(elab_mod, &cert, &cu_ok.interner),
        Err(TraceOrderError::ModuleAlphaHashMismatch { .. })
    ));
    Ok(())
}

#[test]
fn emit_module_ddg_ranks_covers_lambda_and_all_versioned_read_prims() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let any_f = EdgeFact::typed(ZirType::Unknown);

    let (fid, body, ps) = b.begin_function(
        interner.intern("all_kinds"),
        &[
            ParamSpec::new(arr_f),
            ParamSpec::new(map_f),
            ParamSpec::new(bytes_f),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        s,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    let (_, r_arr) = b.emit_prim(body, PrimOp::ArrayGet, &[ps[0], c0], int_f.clone(), s)?;
    let (_, r_map) = b.emit_prim(body, PrimOp::MapGet, &[ps[1], c0], int_f.clone(), s)?;
    let (_, r_byt) = b.emit_prim(body, PrimOp::BytesGet, &[ps[2], c0], int_f.clone(), s)?;
    let (_, r_rng) = b.emit_prim(body, PrimOp::RangeGet, &[ps[3], c0], int_f.clone(), s)?;

    // Nested Lambda capturing `r_arr` with one parameter.
    let (lam_reg, lam_ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, lam_sum) = b.emit_prim(
        lam_reg,
        PrimOp::Add,
        &[lam_ps[0], lam_ps[1]],
        int_f.clone(),
        s,
    )?;
    b.set_region_results(lam_reg, &[lam_sum])?;
    let (_, lam_val) = b.emit_lambda(body, lam_reg, 1, 1, &[r_arr], any_f.clone(), s)?;

    // Nested ElseHandle with catch-all region.
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ec) = b.emit_const(eb, ConstVal::Int(Int::from(7)), int_f.clone(), s)?;
    b.set_region_results(eb, &[ec])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(any_f.clone())])?;
    let (_, hc) = b.emit_const(eh, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    b.set_region_results(eh, &[hc])?;
    let (ca, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(any_f)])?;
    let (_, cac) = b.emit_const(ca, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    b.set_region_results(ca, &[cac])?;
    let (_, eout) = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: interner.intern("err"),
            handler: eh,
        }],
        Some(ca),
        &[],
        std::slice::from_ref(&int_f),
        s,
    )?;

    // Unused bool const + final sum combining all values.
    let (_, _flag) = b.emit_const(body, ConstVal::Bool(true), bool_f, s)?;
    let (_, s1) = b.emit_prim(body, PrimOp::Add, &[r_map, r_byt], int_f.clone(), s)?;
    let (_, s2) = b.emit_prim(body, PrimOp::Add, &[r_rng, eout[0]], int_f.clone(), s)?;
    let (_, tot) = b.emit_prim(body, PrimOp::Add, &[s1, s2], int_f.clone(), s)?;
    let _ = lam_val;
    b.set_region_results(body, &[tot])?;

    let mut module = b.finish();
    let cert = emit_module_ddg_ranks(&mut module, &interner)?;
    let rep = verify_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    let vread_cnt = module
        .ddg_ranks
        .iter()
        .filter(|r| matches!(r.edge_rank, DdgEdgeRank::Tier2VersionedRead { .. }))
        .count();
    assert_eq!(
        vread_cnt, 4,
        "all 4 versioned-read primops must emit Tier2VersionedRead"
    );
    assert!(rep.tier1_count > 0 && rep.tier2_count >= 5);

    // Defensive edge paths: empty-output `Return` node + missing region/node/duplicate value ids
    // never panic inside `emit_module_ddg_ranks`.
    let mut b2 = ModuleBuilder::new();
    let (_, r2, p2) = b2.begin_function(
        interner.intern("defensive_edges"),
        &[ParamSpec::new(int_f.clone())],
        true,
        s,
    )?;
    let (_, c_dup) = b2.emit_const(r2, ConstVal::Int(Int::one()), int_f.clone(), s)?;
    let _ = b2.emit_return(r2, &[p2[0]], s)?;
    b2.set_region_results(r2, &[c_dup])?;
    let mut m2 = b2.finish();
    let _ = emit_module_ddg_ranks(&mut m2, &interner)?;
    // Duplicate param/node/region refs exercise defensive skip guards cleanly.
    if let Some(reg) = m2.regions.get_mut(r2) {
        let first_node = reg.nodes[0];
        reg.params.push(p2[0]);
        reg.nodes.push(first_node);
        reg.nodes.push(zed_zir::NodeId(999));
    }
    let _ = emit_module_ddg_ranks(&mut m2, &interner);
    // Out-of-bounds function body exercises missing-region guard cleanly.
    if let Some(f) = m2.funcs.get_mut(zed_zir::FuncId(0)) {
        f.body = zed_zir::RegionId(999);
    }
    let _ = emit_module_ddg_ranks(&mut m2, &interner);
    Ok(())
}

#[test]
fn compiled_non_recursive_lambda_proved_and_dynamic_patch_update_checked() -> TestRes {
    // 1. Non-recursive first-order local lambda invoked directly and across branches -> Grade::Proved!
    let direct_lam = r#"
apply_inc(x: int, flag: bool) -> int = {
    local add_five = (v: int) -> v + 5;
    if flag { add_five(x) } else { add_five(x + 1) }
};
main() -> int = apply_inc(10, true) + apply_inc(20, false);
"#;
    let cu = compile_source(
        "r5_r2_u4_direct_lambda",
        direct_lam,
        CompileConfig::default(),
    )?;
    assert!(
        !cu.has_errors(),
        "unexpected compile errors: {:?}",
        cu.diagnostics
    );
    let pre = verify_compiled_trace_order(&cu, false)?;
    let res = verify_compiled_trace_order(&cu, true)?;
    assert_eq!((pre.grade, res.grade), (Grade::Proved, Grade::Proved));
    let pre_jit = run_jit(
        &cu,
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre_jit.canonical, "int:41");
    assert_eq!(pre_jit.live_objects, 0);
    let bad_cu = compile_source(
        "r5_r2_bad_jit",
        "main() -> int = \"bad\";",
        CompileConfig::default(),
    )?;
    assert!(matches!(
        run_jit(&bad_cu, &RunConfig::default(), None),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        build_aot(&bad_cu, &BuildConfig::new("unused_aot_out")),
        Err(DriverError::CompileFailed { .. })
    ));
    assert!(matches!(
        replay_jit(
            &cu,
            ReplayLog::from_events(vec![ReplayEvent::StdinRead { line: None }]),
            &RunConfig::default(),
        ),
        Err(DriverError::Port(_))
    ));
    let mut missing_cu = compile_source(
        "r5_r2_missing",
        "main() -> int = 1;",
        CompileConfig::default(),
    )?;
    missing_cu.staged.residual = None;
    missing_cu.staged.elaborated = None;
    assert!(matches!(
        run_jit(
            &missing_cu,
            &RunConfig {
                use_residual: true,
                ..RunConfig::default()
            },
            None,
        ),
        Err(DriverError::MissingEntry)
    ));
    assert!(matches!(
        run_jit(
            &missing_cu,
            &RunConfig {
                use_residual: false,
                ..RunConfig::default()
            },
            None,
        ),
        Err(DriverError::MissingEntry)
    ));

    // 2. Dynamic map-fetched `.patch(#update(closure))` lowers through MapGet -> AtomPayload ->
    //    ApplyTarget::Indirect and therefore caps `PreSpecZir` cleanly at `Grade::Checked`.
    let patch_lam = r#"
patch_inc(xs: Vec(int)) -> Vec(int) = xs.patch({ 1 -> #update((v: int) -> v + 2) }) else #outOfBounds -> xs;
main() -> Vec(int) = patch_inc([10, 20]);
"#;
    let cu_p = compile_source("r5_r2_u4_patch_lambda", patch_lam, CompileConfig::default())?;
    assert!(
        !cu_p.has_errors(),
        "unexpected compile errors: {:?}",
        cu_p.diagnostics
    );
    let pre_p = verify_compiled_trace_order(&cu_p, false)?;
    let res_p = verify_compiled_trace_order(&cu_p, true)?;
    assert_eq!(pre_p.grade, Grade::Checked);
    assert!(matches!(res_p.grade, Grade::Checked | Grade::Proved));
    Ok(())
}

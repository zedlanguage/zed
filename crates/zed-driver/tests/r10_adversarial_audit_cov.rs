//! Targeted unit-level coverage tests for `contify_scc_analyze.rs` defensive and subregion paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::StringInterner;
use zed_num::Int;
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, IntrinsicId, IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirAdKind, ZirAdSite, ZirCExport, ZirLinalgOp, ZirLinalgTag, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn attach_protected_metadata(
    m: &mut zed_zir::ZirModule,
    interner: &mut StringInterner,
    fid: zed_zir::FuncId,
    hid: zed_zir::FuncId,
) {
    m.memoized_funcs.push(hid);
    m.intrinsics.push(IntrinsicTag {
        func: hid,
        id: IntrinsicId::BitPopcount,
    });
    m.c_exports.push(ZirCExport {
        func: hid,
        c_symbol: "h_c".into(),
        zed_name: "h".into(),
        arena_mode: false,
    });
    let dm = interner.intern("dimensionMismatch");
    let sm = interner.intern("singularMatrix");
    m.linalg_tags.push(ZirLinalgTag {
        func: hid,
        op: ZirLinalgOp::Dot { k: None },
        layout: None,
        dim_mismatch_atom: dm,
        singular_atom: sm,
    });
    m.ad_sites.push(ZirAdSite {
        func: hid,
        primal_func: fid,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
}

#[test]
fn contify_scc_analyze_covers_protected_tags_and_subregion_guards() -> TestRes {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let bt = EdgeFact::typed(ZirType::Bool);
    let mut interner = StringInterner::new();
    let mut b = ModuleBuilder::new();

    // f: tail-calls g, plus a Gamma branch returning its output directly, plus Return node,
    // plus Theta + ElseHandle with default_arm.
    let (fb, fp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (gb, gp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (hb, hp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (eb_empty, _) = b.create_region(RegionKind::Function, &[])?;
    let fid = b.add_function(interner.intern("f"), fb, false, sp)?;
    let gid = b.add_function(interner.intern("g"), gb, false, sp)?;
    let hid = b.add_function(interner.intern("h"), hb, false, sp)?;
    let _eid = b.add_function(interner.intern("empty_fn"), eb_empty, false, sp)?;

    let (_, cy) = b.emit_apply(
        fb,
        ApplyTarget::Direct(gid),
        &[fp[0]],
        std::slice::from_ref(&it),
        sp,
    )?;
    let (_, one) = b.emit_const(fb, ConstVal::Int(Int::from(1)), it.clone(), sp)?;
    let (_, du) = b.emit_prim(fb, PrimOp::Add, &[cy[0], one], it.clone(), sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(it.clone())])?;
    let (_, tc) = b.emit_const(tb, ConstVal::Bool(false), bt.clone(), sp)?;
    b.set_region_results(tb, &[tc, tp[0]])?;
    let _ = b.emit_theta(fb, tb, &[du], std::slice::from_ref(&it), sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (da, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(it.clone())])?;
    b.set_region_results(eb, &[one])?;
    b.set_region_results(da, &[one])?;
    let _ = b.emit_else_handle(fb, eb, &[], Some(da), &[], std::slice::from_ref(&it), sp)?;
    let _ = b.emit_return(fb, &[cy[0]], sp)?;
    b.set_region_results(fb, &[cy[0]])?;

    // g: tail-calls f, plus a Gamma whose branch directly returns gcall[0] (result-level capture),
    // and a non-tail call to f (`all_intra != tail_intra`).
    let (_, gc) = b.emit_apply(
        gb,
        ApplyTarget::Direct(fid),
        &[gp[0]],
        std::slice::from_ref(&it),
        sp,
    )?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ge, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gt, &[gc[0]])?;
    b.set_region_results(ge, &[gp[0]])?;
    let (_, gcond) = b.emit_const(gb, ConstVal::Bool(true), bt.clone(), sp)?;
    let _ = b.emit_gamma(gb, gcond, &[], &[gt, ge], std::slice::from_ref(&it), sp)?;
    b.set_region_results(gb, &[gc[0]])?;

    // h: strict tail node is a PrimOp::Add (base return), plus a Gamma branch returning param.
    let (_, h1) = b.emit_const(hb, ConstVal::Int(Int::from(2)), it.clone(), sp)?;
    let (_, hadd) = b.emit_prim(hb, PrimOp::Add, &[hp[0], h1], it.clone(), sp)?;
    let (hbt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (hbe, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(hbt, &[hp[0]])?;
    b.set_region_results(hbe, &[hadd])?;
    let (_, hc) = b.emit_const(hb, ConstVal::Bool(false), bt, sp)?;
    let (_, hres) = b.emit_gamma(hb, hc, &[], &[hbt, hbe], std::slice::from_ref(&it), sp)?;
    b.set_region_results(hb, &hres)?;

    let mut m = b.finish();
    attach_protected_metadata(&mut m, &mut interner, fid, hid);
    let res = contify_scc_module(&m, &interner, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 0);
    Ok(())
}

#[test]
fn contify_scc_analyze_rejects_mixed_tail_and_nontail_intra_scc_calls() -> TestRes {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let bt = EdgeFact::typed(ZirType::Bool);
    let mut interner = StringInterner::new();
    let mut b = ModuleBuilder::new();

    let (ab, ap) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (bb, bp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let aid = b.add_function(interner.intern("a"), ab, false, sp)?;
    let bid = b.add_function(interner.intern("b"), bb, false, sp)?;

    // a: makes BOTH a non-tail call to b (used in Add) AND a tail call to b -> all_intra != tail_intra.
    let (_, nt) = b.emit_apply(
        ab,
        ApplyTarget::Direct(bid),
        &[ap[0]],
        std::slice::from_ref(&it),
        sp,
    )?;
    let (_, one) = b.emit_const(ab, ConstVal::Int(Int::from(1)), it.clone(), sp)?;
    let (_, arg) = b.emit_prim(ab, PrimOp::Add, &[nt[0], one], it.clone(), sp)?;
    let (_, tc) = b.emit_apply(
        ab,
        ApplyTarget::Direct(bid),
        &[arg],
        std::slice::from_ref(&it),
        sp,
    )?;
    b.set_region_results(ab, &tc)?;

    // b: tail-calls a in one branch, returns base const in the other.
    let (_, z) = b.emit_const(bb, ConstVal::Int(Int::from(0)), it.clone(), sp)?;
    let (_, cond) = b.emit_prim(bb, PrimOp::Le, &[bp[0], z], bt, sp)?;
    let (bt_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z2) = b.emit_const(bt_r, ConstVal::Int(Int::from(0)), it.clone(), sp)?;
    b.set_region_results(bt_r, &[z2])?;
    let (be_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ba) = b.emit_apply(
        be_r,
        ApplyTarget::Direct(aid),
        &[bp[0]],
        std::slice::from_ref(&it),
        sp,
    )?;
    b.set_region_results(be_r, &ba)?;
    let (_, gres) = b.emit_gamma(bb, cond, &[], &[bt_r, be_r], std::slice::from_ref(&it), sp)?;
    b.set_region_results(bb, &gres)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &interner, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 0);
    Ok(())
}

#[test]
fn cross_s0_package_staging_and_host_run_cov() -> TestRes {
    use zed_driver::{
        CrossBuildConfig, ReleaseTargetTriple, build_cross_target, run_cross_target_binary,
    };
    let dir = std::env::temp_dir().join(format!("zed_cross_s0_cov_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    std::fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let entry = dir.join("main.zed");
    std::fs::write(
        &entry,
        "main() -> int = if ZED_TARGET_ARCH == \"x86_64\" then 0 else 1;\n",
    )?;
    let out_bin = dir.join("app.elf");
    let cfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::X86_64Linux);
    let _ = build_cross_target(&entry, &out_bin, &cfg);
    let _ = run_cross_target_binary(&entry, &[], &cfg);
    // Cover execute_wasmtime_binary success path (stdout/stderr/exit_code decoding) safely via child env.
    if std::env::var_os("ZED_ADV_WASM_CHILD").is_some() {
        let wcfg = CrossBuildConfig::for_triple(ReleaseTargetTriple::Wasm32Wasi);
        let wasi_entry = dir.join("wasi_main.zed");
        std::fs::write(&wasi_entry, "main() -> int = 0;\n")?;
        let out = run_cross_target_binary(&wasi_entry, &[], &wcfg)?;
        assert_eq!(out.exit_code, 0);
        return Ok(());
    }
    let bin_dir = dir.join("bin");
    std::fs::create_dir_all(&bin_dir)?;
    let stub = bin_dir.join("wasmtime");
    std::fs::write(&stub, "#!/bin/sh\nprintf ok\nexit 0\n")?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&stub, std::fs::Permissions::from_mode(0o755))?;
    }
    let old_path = std::env::var("PATH").unwrap_or_default();
    let new_path = format!("{}:{old_path}", bin_dir.display());
    let status = std::process::Command::new(std::env::current_exe()?)
        .arg("--exact")
        .arg("cross_s0_package_staging_and_host_run_cov")
        .env("ZED_ADV_WASM_CHILD", "1")
        .env("PATH", new_path)
        .status()?;
    assert!(status.success());
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn arity2_rekey_chain_and_scoped_reals_ad_preserve_4way_parity() -> TestRes {
    use zed_driver::{
        CompileConfig, MiddleEndLevel, OracleConfig, RunConfig, SyntaxMode,
        compile_source_with_mode, run_jit, verify_differential_with_mode,
    };

    let rekey_src = r#"
step(m: Map(int, int)) -> Map(int, int) =
    m.rekey((k, v) -> k + 1).rekey((k, v) -> k * 2);

main() -> int {
    out = step(Map((1, 10), (2, 20)));
    (out[4] else #notFound -> 0) + (out[6] else #notFound -> 0)
}
"#;
    let d1 = verify_differential_with_mode(
        "arity2_rekey_chain.zed",
        rekey_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(d1.kernel_canonical, "int:30");
    assert_eq!(d1.kernel_canonical, d1.jit_post_pe_canonical);
    assert_eq!(d1.kernel_canonical, d1.aot_canonical);

    let reals_src = r#"
poly(x: f64) -> f64 = x * x + 0.0;
keep_neg_zero(x: f64) -> f64 = x * 0.0;

main() -> (bool, f64) {
    s = simplify(poly, 3.0, laws: #reals);
    nz = keep_neg_zero(-1.0);
    (1.0 / nz < 0.0, s)
}
"#;
    let unit = compile_source_with_mode(
        "scoped_reals_ieee.zed",
        reals_src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(run.surface, "(true, 9)");
    assert!(
        run.canonical.contains("f64:") && !run.canonical.contains("int:"),
        "expected F64(9.0) carrier, got {}",
        run.canonical
    );
    let d2 = verify_differential_with_mode(
        "scoped_reals_ieee_diff.zed",
        reals_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(d2.kernel_canonical, d2.jit_post_pe_canonical);
    assert_eq!(d2.kernel_canonical, d2.aot_canonical);
    Ok(())
}

#[test]
fn persist_store_enforces_port_caps_and_rejects_ungranted_or_symlink_paths() -> TestRes {
    use zed_driver::{
        CompileConfig, PortCaps, RunConfig, SyntaxMode, compile_source_with_mode, run_jit,
    };

    let base = std::env::temp_dir().join(format!("zed_rtio01_e2e_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let granted = base.join("granted");
    let outside = base.join("outside");
    std::fs::create_dir_all(&granted)?;
    std::fs::create_dir_all(&outside)?;
    let granted_canon = std::fs::canonicalize(&granted)?;
    let outside_canon = std::fs::canonicalize(&outside)?;
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside_canon, granted_canon.join("sym_escape"))?;

    let granted_s = granted_canon.to_string_lossy().replace('\\', "/");
    let outside_s = outside_canon.to_string_lossy().replace('\\', "/");
    let escape_s = format!("{granted_s}/sym_escape");
    let sub_s = format!("{granted_s}/ok_store");

    let src = format!(
        r#"
run_store(sid: int) -> int {{
    tx0 = store_begin(sid) else _ -> -1;
    tx1 = store_put(tx0, "k1", {{ id: 1, bal: 42 }}) else _ -> -1;
    g = store_commit(tx1) else _ -> -1;
    c = @after(g) store_close(sid) else _ -> -1;
    c
}}

probe(p: Utf8String) -> int {{
    match store_open("v1:acct:file:transactional:id=i64!pk,bal=i32", p) {{
        #permissionDenied -> -10,
        #ioError -> -20,
        #contractMismatch -> -30,
        sid -> run_store(sid),
    }}
}}

main() -> (int, int, int, int) {{
    a = probe("{outside_s}");
    b = probe("{granted_s}/../outside");
    c = probe("{escape_s}");
    d = probe("{sub_s}");
    (a, b, c, d)
}}
"#
    );
    let unit = compile_source_with_mode(
        "persist_store_caps_e2e.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);

    // 1. Default deny-all capabilities reject even `sub_s` without creating directories.
    let deny_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(deny_out.surface, "(-10, -10, -10, -10)");
    assert!(!granted_canon.join("ok_store").exists());
    assert!(!outside_canon.join("wal.zdb").exists());

    // 2. Granting only `granted_s` rejects `outside_s`, `..`, and `sym_escape`, while `sub_s` succeeds.
    let granted_cfg = RunConfig {
        port_caps: PortCaps::deny_all().allow_write(&granted_s)?,
        ..RunConfig::default()
    };
    let ok_out = run_jit(&unit, &granted_cfg, None)?;
    assert_eq!(ok_out.surface, "(-10, -10, -10, 1)");
    assert!(granted_canon.join("ok_store").join("wal.zdb").exists());
    assert!(!outside_canon.join("wal.zdb").exists());

    let _ = std::fs::remove_dir_all(&base);
    Ok(())
}

/// Regression for `ZIR-B-02`: parallel boolean `&&&` / `|||` (`NodeKind::ParBool`)
/// combined with a local tail-called lambda compiles and executes identically
/// across kernel, pre-PE JIT, post-PE JIT, and AOT without `ScopeViolation`.
#[test]
fn par_bool_combined_with_tail_called_local_lambda_executes_4way() -> TestRes {
    use zed_driver::{
        CompileConfig, OracleConfig, RunConfig, SyntaxMode, compile_source_with_mode, run_jit,
        verify_differential_with_mode,
    };
    let src = r#"
compute_with_par_and_tail_lambda(n: int) -> int {
    ok = (n > 0) &&& ((n < 100) ||| (n == 200));
    finish = (x: int) -> x * 3 + 1;
    if ok { finish(n + 2) } else { finish(0) }
}

main() -> (int, int) {
    (compute_with_par_and_tail_lambda(5), compute_with_par_and_tail_lambda(-3))
}
"#;
    let rep = verify_differential_with_mode(
        "par_bool_tail_lambda.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);

    let unit = compile_source_with_mode(
        "par_bool_tail_lambda.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.surface, "(22, 1)");
    assert_eq!(out.live_objects, 0);
    Ok(())
}

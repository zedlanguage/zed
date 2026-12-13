//! End-to-end surface-Zed integration tests for direct calls to all 6 `R8-00/pmu-port`
//! prelude builtins (`pmu_open`, `pmu_start`, `pmu_stop_read`, `pmu_close`,
//! `heap_alloc_bytes`, `heap_live_objects`) across JIT, stripped `< 1 MB` AOT ELF,
//! `zed.manifest` grant derivation (`pmu` / `bench` / `port(Pmu)`), `@pure` /
//! `@cryptosafe` static rejection, and `SyntaxMode::{DotAssign, Legacy}`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::order_facet::E_CAPABILITY_DENIED;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, PackageConfig, SyntaxMode,
    build_mock_port_host, compile_source_with_mode, compile_workspace_file, default_cli_caps,
    derive_manifest_runtime_policy, derive_workspace_runtime_policy, inspect_elf64,
};
use zed_intern::Interner;
use zed_resolve::parse_manifest;
use zed_rt::{PortCaps, RtContext, StdPortHost};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static FD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_pmu_surface_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(target_os = "linux")]
fn open_fd_count() -> Result<usize, Box<dyn Error>> {
    Ok(fs::read_dir("/proc/self/fd")?.count())
}

const SURFACE_PMU_DOT_SRC: &str = r#"
local sum_rec(i: int, n: int, acc: int) -> int =
  if i >= n then acc else sum_rec(i + 1, n, acc + i);

local make_arr(n: int) -> [int] = for i in 0..<n { i * 2 };

main() -> int {
  h = pmu_open() else #pmuUnavailable -> -101;
  if h < 0 {
    h
  } else {
    b0 = heap_alloc_bytes() else #pmuUnavailable -> -102;
    l0 = heap_live_objects() else #pmuUnavailable -> -103;
    _ = pmu_start(h) else #pmuUnavailable -> ();
    s1 = sum_rec(0, 512, 0);
    c1 = pmu_stop_read(h) else #pmuUnavailable -> -104 else #pmuMultiplexed -> -105;
    b1 = heap_alloc_bytes() else #pmuUnavailable -> -106;
    _ = pmu_start(h) else #pmuUnavailable -> ();
    s2 = sum_rec(0, 4096, 0);
    c2 = pmu_stop_read(h) else #pmuUnavailable -> -107 else #pmuMultiplexed -> -108;
    arr = make_arr(64);
    b2 = heap_alloc_bytes() else #pmuUnavailable -> -109;
    l1 = heap_live_objects() else #pmuUnavailable -> -110;
    _ = pmu_close(h) else #pmuUnavailable -> ();
    ok_pure_zero = b1 == b0 && l0 == 0;
    ok_alloc_seen = b2 > b1 && l1 > 0 && len(arr) == 64;
    ok_pmu_counts = c1 > 0 && c2 > c1 && s1 > 0 && s2 > s1;
    if ok_pure_zero && ok_alloc_seen && ok_pmu_counts { 1 } else { 0 }
  }
}
"#;

const SURFACE_PMU_DENIED_SRC: &str = r#"
main() -> int {
  r0 = pmu_open() else #pmuUnavailable -> 1;
  r1 = pmu_start(1) else #pmuUnavailable -> 1;
  r2 = pmu_stop_read(1) else #pmuUnavailable -> 1 else #pmuMultiplexed -> 99;
  r3 = pmu_close(1) else #pmuUnavailable -> 1;
  r4 = heap_alloc_bytes() else #pmuUnavailable -> 1;
  r5 = heap_live_objects() else #pmuUnavailable -> 1;
  r0 + r4 + r5 + (match r1 { 1 -> 1, _ -> 0 }) + r2 + (match r3 { 1 -> 1, _ -> 0 })
}
"#;

const SURFACE_PMU_LEGACY_SRC: &str = r#"
sum_rec(i: int, n: int, acc: int) -> int =
  if i >= n then acc else sum_rec(i + 1, n, acc + i);

main() -> int {
  local h = pmu_open() else #pmuUnavailable -> -1;
  local b0 = heap_alloc_bytes() else #pmuUnavailable -> -2;
  local l0 = heap_live_objects() else #pmuUnavailable -> -3;
  _ = pmu_start(h) else #pmuUnavailable -> ();
  local s = sum_rec(0, 512, 0);
  local c = pmu_stop_read(h) else #pmuUnavailable -> -4 else #pmuMultiplexed -> -5;
  _ = pmu_close(h) else #pmuUnavailable -> ();
  if h > 0 && b0 >= 0 && l0 == 0 && s > 0 && c > 0 then 7 else 0
}
"#;

#[test]
fn manifest_pmu_bench_and_port_grants_flow_into_port_caps() -> TestRes {
    assert!(!default_cli_caps().pmu);
    let tmp = TempDirGuard::new("manifest_pmu")?;
    let unit = vec!["app".to_owned()];

    for (grant_txt, expect_pmu) in [
        ("grants = \"app: pmu;\";\n", true),
        ("grants = \"app: bench;\";\n", true),
        ("grants = \"app: port(Pmu);\";\n", true),
        ("grants = \"app: clock, stdio;\";\n", false),
        ("version = \"0.1.0\";\n", false),
    ] {
        let manifest =
            parse_manifest(FileId(0), grant_txt).map_err(|e| format!("parse_manifest: {e:?}"))?;
        let policy = derive_manifest_runtime_policy(&manifest, std::slice::from_ref(&unit), &tmp.0);
        assert_eq!(
            policy.port_caps.pmu, expect_pmu,
            "unexpected PortCaps.pmu for `{grant_txt}`"
        );
        assert!(policy.from_manifest);
    }

    // Verify `derive_workspace_runtime_policy` both with and without `zed.manifest`.
    let ws_dir = TempDirGuard::new("ws_pmu_policy")?;
    let entry = ws_dir.0.join("app.zed");
    fs::write(&entry, "main() -> int = 1;\n")?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let cw_no_m = compile_workspace_file(&entry, pkg_cfg)?;
    let pol_no_m = derive_workspace_runtime_policy(&cw_no_m);
    assert!(!pol_no_m.from_manifest);
    assert!(!pol_no_m.port_caps.pmu);

    fs::write(ws_dir.0.join("zed.manifest"), "grants = \"app: pmu;\";\n")?;
    let cw_with_m = compile_workspace_file(&entry, pkg_cfg)?;
    let pol_with_m = derive_workspace_runtime_policy(&cw_with_m);
    assert!(pol_with_m.from_manifest);
    assert!(pol_with_m.port_caps.pmu);

    // Cover fallback/error edges of `manifest_caps`: non-existent fs root, missing spec file,
    // and out-of-range mock proc exit status + full capability grant matrix.
    let all_m = parse_manifest(
        FileId(0),
        "grants = \"app: stdio, port(MainArgs), clock, log, port(Log), fs, net, proc, env, pmu;\";\n\
         options = \"max_steps_100, max_wall_ms_50, max_heap_bytes_4096, max_stack_depth_16\";\n",
    )
    .map_err(|e| format!("all_m: {e:?}"))?;
    let missing_root = tmp.0.join("does_not_exist_root");
    let all_pol =
        derive_manifest_runtime_policy(&all_m, std::slice::from_ref(&unit), &missing_root);
    assert!(all_pol.port_caps.pmu && all_pol.port_caps.clock && all_pol.port_caps.log);
    assert!(build_mock_port_host(all_pol.port_caps.clone(), Some(&missing_root)).is_err());

    let spec_file = tmp.0.join("mock_spec.txt");
    fs::write(
        &spec_file,
        "# comment\nstdin=hi\\n\nclock=10,20,1\nfile:/a.txt=ok\\n\nproc:/bin/bad|x=999|out|err\nproc:/bin/ok=0|ok|\n",
    )?;
    let _host = build_mock_port_host(all_pol.port_caps.clone(), Some(&spec_file))?;
    for bad_line in [
        "no_equals_here\n",
        "clock=1,2\n",
        "clock=bad,2,3\n",
        "clock=1,bad,3\n",
        "clock=1,2,bad\n",
        "proc:/bin/x=not_int|a|b\n",
        "file:=bad\n",
        "unknown_key=1\n",
    ] {
        fs::write(&spec_file, bad_line)?;
        assert!(build_mock_port_host(all_pol.port_caps.clone(), Some(&spec_file)).is_err());
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn surface_zed_direct_pmu_calls_run_in_jit_and_stripped_aot_elf() -> TestRes {
    for (label, src, mode, expected_ok) in [
        (
            "dot_assign_all6",
            SURFACE_PMU_DOT_SRC,
            SyntaxMode::DotAssign,
            1i64,
        ),
        (
            "legacy_all6",
            SURFACE_PMU_LEGACY_SRC,
            SyntaxMode::Legacy,
            7i64,
        ),
    ] {
        let unit = compile_source_with_mode(label, src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "[{label}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let main_sym = unit.interner.get("main").ok_or("missing main")?;

        let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        // 1. Pre-PE JIT & Post-PE JIT with `PortCaps.pmu = true` (zero leaks, zero FD leaks).
        let _fd_guard = FD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let fds_before = open_fd_count()?;
        for (stage, zir_mod, rc_plan) in [
            ("pre_pe", &elab.module, &elab.rc_plan),
            ("post_pe", &res.residual_module, &res.residual_rc_plan),
        ] {
            let jit = JitModule::compile(
                zir_mod,
                rc_plan,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    atoms: unit.atoms,
                    enable_proof_opts: true,
                },
            )?;
            let caps = PortCaps::deny_all().with_pmu(true);
            let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
            let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
            assert_eq!(
                out.as_int(),
                Some(expected_ok),
                "[{label}/{stage}] expected {expected_ok}, got {out:?}"
            );
            let _ = rt.heap.release(out);
            assert_eq!(rt.heap.live_objects(), 0, "[{label}/{stage}] RC leak");
            assert_eq!(rt.pmu.open_count(), 0, "[{label}/{stage}] PMU handle leak");
        }
        assert_eq!(
            fds_before,
            open_fd_count()?,
            "[{label}] FD leak after JIT runs"
        );

        // 2. Stripped < 1 MB AOT ELF with `pmu` grant (`0` compiler symbols, `0` RPATHs).
        let res = unit.residual().ok_or("missing residual")?;
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            Some(&unit.interner),
            &AotConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                output_mode: AotOutputMode::PrintResult,
                emit_dwarf: false,
                port_caps: PortCaps::deny_all().with_pmu(true),
                ..AotConfig::default()
            },
        )?;
        let tmp = TempDirGuard::new(label)?;
        let exe_path = tmp.0.join(format!("pmu_surface_{label}"));
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        let linked = link_executable(&obj, &link_cfg)?;
        assert!(
            linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{label}] stripped AOT ELF exceeded 1 MB: {} bytes",
            linked.size_bytes
        );
        let elf_bytes = fs::read(&linked.path)?;
        let info = inspect_elf64(&elf_bytes)?;
        for sym_name in info
            .defined
            .iter()
            .map(|s| s.name.as_str())
            .chain(info.undefined.iter().map(String::as_str))
        {
            for bad in COMPILER_SYMBOL_DENYLIST {
                assert!(
                    !sym_name.to_ascii_lowercase().contains(bad),
                    "[{label}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
                );
            }
        }
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
        let run_out = Command::new(&linked.path).output()?;
        assert!(
            run_out.status.success(),
            "[{label}] AOT exit {:?}, stderr: {}",
            run_out.status,
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert_eq!(
            String::from_utf8(run_out.stdout)?.trim(),
            format!("int:{expected_ok}")
        );
    }
    Ok(())
}

#[test]
fn surface_zed_pmu_calls_fail_closed_without_grant_in_jit_and_aot() -> TestRes {
    let unit = compile_source_with_mode(
        "pmu_denied_all6.zed",
        SURFACE_PMU_DENIED_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let res = unit.residual().ok_or("missing residual")?;

    // JIT with `PortCaps::deny_all()` -> every one of the 6 calls returns `#pmuUnavailable` -> sum == 6.
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(PortCaps::deny_all())));
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    assert_eq!(out.as_int(), Some(6));
    let _ = rt.heap.release(out);
    assert_eq!(rt.heap.live_objects(), 0);

    // Stripped AOT ELF with `PortCaps::deny_all()` -> returns `int:6`.
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            port_caps: PortCaps::deny_all(),
            ..AotConfig::default()
        },
    )?;
    let tmp = TempDirGuard::new("denied_aot")?;
    let exe_path = tmp.0.join("pmu_denied_aot");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let run_out = Command::new(&linked.path).output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), "int:6");

    // Static rejection in `@pure` and `@cryptosafe` across both syntax modes.
    for (tag, src, cfg) in [
        (
            "pure_dot",
            "@pure\nf() -> int = pmu_open() else #pmuUnavailable -> 0;\nmain() -> int = f();\n",
            CheckConfig::DOT_ASSIGN,
        ),
        (
            "cryptosafe_legacy",
            "@cryptosafe\nf() -> int = heap_alloc_bytes() else #pmuUnavailable -> 0;\nmain() -> int = f();\n",
            CheckConfig::default(),
        ),
    ] {
        let mut interner = Interner::new();
        let (_p, _r, typed) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.0 == E_CAPABILITY_DENIED),
            "[{tag}] expected {E_CAPABILITY_DENIED}, got {:?}",
            typed.diags
        );
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn surface_zed_pmu_calls_inside_loop_thread_linear_state_cleanly() -> TestRes {
    let src = r#"
local work(i: int, n: int, acc: int) -> int =
  if i >= n then acc else work(i + 1, n, acc + i);

main() -> int {
  h = pmu_open() else #pmuUnavailable -> -1;
  if h < 0 {
    -1
  } else {
    total = loop {
      initial i = 0;
      initial .acc = 0;
      initial .sum = 0;
      while i < 4;
      st = pmu_start(h) else #pmuUnavailable -> ();
      h1 = match st { () -> h };
      w = work(0, 512 + i + (h1 - h), 0);
      h2 = if w >= 0 { h1 } else { h1 };
      c = pmu_stop_read(h2) else #pmuUnavailable -> -10 else #pmuMultiplexed -> -20;
      acc' = acc + c;
      sum' = sum + w;
      i' = i + 1;
    };
    _ = pmu_close(h) else #pmuUnavailable -> ();
    if total.acc > 0 && total.sum > 0 { 1 } else { total.acc }
  }
}
"#;
    let unit = compile_source_with_mode(
        "pmu_in_loop.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let caps = PortCaps::deny_all().with_pmu(true);
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    assert_eq!(out.as_int(), Some(1));
    let _ = rt.heap.release(out);
    assert_eq!(rt.heap.live_objects(), 0);
    assert_eq!(rt.pmu.open_count(), 0);

    // Also verify `ssa_lower` propagates PMU bad-arity lowering error from `ParBool` thunks.
    use zed_intern::SymId;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParBoolOp, ParamSpec, PortOp, RegionKind,
        ZirType, plan_module_rc,
    };
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let mut bp = ModuleBuilder::new();
    let (rp_main, _) = bp.create_region(
        RegionKind::Function,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (rb0, _) = bp.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, u_in) = bp.emit_const(
        rb0,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    let (_, bad_op) = bp.emit_const(
        rb0,
        ConstVal::Int(Int::from(i64::from(zed_codegen::pmu_ops::OP_PMU_START))),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, pb_outs) = bp.emit_node(
        rb0,
        NodeKind::PortCall {
            port: SymId(1),
            op: PortOp::Sync,
        },
        &[u_in, bad_op],
        &[st_f, EdgeFact::typed(ZirType::Bool)],
        Span::synthetic(),
    )?;
    bp.set_region_results(rb0, &[pb_outs[1]])?;
    let (rb1, _) = bp.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c_true) = bp.emit_const(
        rb1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    bp.set_region_results(rb1, &[c_true])?;
    let (_, pb_res) = bp.emit_par_bool(
        rp_main,
        ParBoolOp::And,
        false,
        &[],
        &[rb0, rb1],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    bp.set_region_results(rp_main, &[pb_res])?;
    let _ = bp.add_function(SymId(4), rp_main, true, Span::synthetic())?;
    let m_pb = bp.finish();
    let rc_pb = plan_module_rc(&m_pb)?;
    let aot_no_main = AotConfig {
        emit_main: false,
        emit_dwarf: false,
        ..AotConfig::default()
    };
    assert!(
        JitModule::compile(&m_pb, &rc_pb, JitConfig::default())
            .is_err_and(|e| e.to_string().contains("PMU PortOp::Sync op 91"))
    );
    assert!(
        emit_module_object(&m_pb, &rc_pb, None, None, &aot_no_main)
            .is_err_and(|e| e.to_string().contains("PMU PortOp::Sync op 91"))
    );
    Ok(())
}

#[test]
fn t6_pmu_port_in_helper_functions_4way_parity_and_aot_under_1mb() -> TestRes {
    let _fd_guard = FD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    // 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped < 1 MB AOT ELF`,
    //    0 compiler symbols, 0 live objects) for `port(Pmu)` builtins called from helper functions:
    //    direct helper + main, nested helpers, fallible helper without `else`, helper in `loop`,
    //    one-sided `if` branch, recursive helper, early `return` helper, and closure-taking helper.
    let helper_4way_src = r#"
local open_h() -> int | #pmuUnavailable = pmu_open();
local read_b() -> int = heap_alloc_bytes() else #pmuUnavailable -> -1;
local diff_b() -> int {
  b0 = read_b();
  b1 = read_b();
  b1 - b0
}
local run_one(h: int) -> int {
  _ = pmu_start(h) else #pmuUnavailable -> ();
  pmu_stop_read(h) else #pmuUnavailable -> -1 else #pmuMultiplexed -> -2
}
local measure_cb(f: (int) -> int, n: int) -> int {
  b0 = read_b();
  x = f(n);
  b1 = read_b();
  x + (b1 - b0)
}
local rec_b(n: int) -> int =
  if n <= 0 { 0 } else { (heap_alloc_bytes() else #pmuUnavailable -> 1) + rec_b(n - 1) };
local early_b(flag: bool) -> int {
  b0 = heap_alloc_bytes() else #pmuUnavailable -> -1;
  if flag { return b0; };
  b1 = heap_live_objects() else #pmuUnavailable -> -2;
  b0 + b1
}
local work(k: int) -> int = k + 1;

main() -> int {
  h = open_h() else #pmuUnavailable -> -10;
  c = if h >= 0 {
    r = run_one(h);
    _ = pmu_close(h) else #pmuUnavailable -> ();
    r
  } else { h };
  a = heap_alloc_bytes() else #pmuUnavailable -> -1;
  d = diff_b();
  cb = measure_cb(work, 41);
  lp = loop i {
    initial .acc = 0;
    while i < 3;
    acc' = acc + read_b();
  }.acc;
  br = if true { read_b() } else { 0 };
  rc = rec_b(3);
  er = early_b(true) + early_b(false);
  c + a + d + cb + lp + br + rc + er
}
"#;
    let oracle = zed_driver::verify_differential_with_mode(
        "pmu_helper_4way.zed",
        helper_4way_src,
        &zed_driver::OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(oracle.kernel_canonical, "int:26");
    assert_eq!(oracle.kernel_canonical, oracle.jit_pre_pe_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.jit_post_pe_canonical);
    assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    assert!(
        oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF too large: {} B",
        oracle.aot_size_bytes
    );

    // 2. Live granted `PortCaps::pmu()` execution across helper functions (JIT + stripped AOT ELF):
    //    proves `State(clock)` ordering keeps `pmu_open` -> `run_one(h)` -> `pmu_close` & heap reads live!
    let live_helper_src = r#"
local sum_rec(i: int, n: int, acc: int) -> int =
  if i >= n then acc else sum_rec(i + 1, n, acc + i);
local make_arr(n: int) -> [int] = for i in 0..<n { i * 2 };
local read_bytes() -> int = heap_alloc_bytes() else #pmuUnavailable -> -102;
local read_live() -> int = heap_live_objects() else #pmuUnavailable -> -103;
local measure_sum(h: int, n: int) -> int {
  _ = pmu_start(h) else #pmuUnavailable -> ();
  s = sum_rec(0, n, 0);
  c = pmu_stop_read(h) else #pmuUnavailable -> -104 else #pmuMultiplexed -> -105;
  if s > 0 then c else -106
}

main() -> int {
  h = pmu_open() else #pmuUnavailable -> -101;
  if h < 0 {
    h
  } else {
    b0 = read_bytes();
    l0 = read_live();
    c1 = measure_sum(h, 512);
    b1 = read_bytes();
    c2 = measure_sum(h, 4096);
    arr = make_arr(64);
    b2 = read_bytes();
    l1 = read_live();
    _ = pmu_close(h) else #pmuUnavailable -> ();
    ok_pure_zero = b1 == b0 && l0 == 0;
    ok_alloc_seen = b2 > b1 && l1 > 0 && len(arr) == 64;
    ok_pmu_counts = c1 > 0 && c2 > c1;
    if ok_pure_zero && ok_alloc_seen && ok_pmu_counts { 1 } else { 0 }
  }
}
"#;
    let unit = compile_source_with_mode(
        "pmu_helper_live.zed",
        live_helper_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "pmu_helper_live errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            enable_proof_opts: true,
        },
    )?;
    let caps = PortCaps::deny_all().with_pmu(true);
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(caps)));
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let val = out.as_int().ok_or("expected int from live pmu helper")?;
    let _ = rt.heap.release(out);
    assert_eq!(rt.heap.live_objects(), 0);
    assert_eq!(rt.pmu.open_count(), 0);
    // On hosts with PMU enabled `val == 1`; if perf_event_open is restricted `val == -101`.
    assert!(
        val == 1 || val == -101,
        "unexpected live helper PMU result: {val}"
    );

    // 3. Method-based PMU helper, pure helper taken as first-class value, and stdio-push helper.
    let method_src = r#"
struct Probe { bias: int }
Probe.read_b() -> int = (heap_alloc_bytes() else #pmuUnavailable -> -1) + this.bias;
Probe.open_h() -> int | #pmuUnavailable = pmu_open();
local pure_fn() -> int = 1;
local log_it(m: MainArgs) -> int { m.stdout <- "ok\n"; 0 }

main(m: MainArgs) -> int {
  p = Probe(bias: 2);
  a = p.read_b();
  b = p.read_b();
  h = p.open_h() else #pmuUnavailable -> -5;
  c = if true { p.read_b() } else { 0 };
  f = pure_fn;
  d = f();
  e = log_it(m);
  a + b + h + c + d + e
}
"#;
    let m_unit = compile_source_with_mode(
        "pmu_method_helper.zed",
        method_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !m_unit.has_errors(),
        "pmu_method_helper errors:\n{}",
        m_unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

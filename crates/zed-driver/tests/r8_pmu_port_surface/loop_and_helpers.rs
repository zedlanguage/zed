//! Loop-threading and helper-function 4-way parity tests for `R8-00/pmu-port`.

use super::*;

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
      c = pmu_stop_read(h2) else #pmuUnavailable -> -10, #pmuMultiplexed -> -20;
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
  pmu_stop_read(h) else #pmuUnavailable -> -1, #pmuMultiplexed -> -2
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
  c = pmu_stop_read(h) else #pmuUnavailable -> -104, #pmuMultiplexed -> -105;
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

//! Regression, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), and Core-0
//! Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for `ElseHandle`
//! RC handling & outcome-conditioned restitution (`rc_restitute*.rs` + `ssa_restitute*.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, assert_bytes_ratio, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, link_workspace_to_source,
    load_workspace_from_file, prepare_source_with_prelude, run_tests_file, verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct JitUnit {
    jit: JitModule,
    interner: Interner,
    restituted_calls: usize,
}

impl JitUnit {
    fn compile_source(
        label: &str,
        src: &str,
        use_residual: bool,
        opt: OptLevel,
    ) -> Result<Self, Box<dyn Error>> {
        let prep = prepare_source_with_prelude(src, true);
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &prep.source,
            zed_check::intrinsics::IntrinsicCheckConfig {
                allow_intrinsic_decls: true,
                trusted_prelude_start: None,
            },
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            staged.parsed.errors.is_empty()
                && staged.resolved.errors.is_empty()
                && !staged.typed.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?} typed={:?}",
            staged.parsed.errors,
            staged.resolved.errors,
            staged.typed.has_errors()
        );
        let (zir, rc) = if use_residual {
            let r = staged.residual.as_ref().ok_or("missing residual")?;
            (&r.residual_module, &r.residual_rc_plan)
        } else {
            let e = staged.elaborated.as_ref().ok_or("missing elaborated")?;
            (&e.module, &e.rc_plan)
        };
        let restituted_calls = rc.restituted_calls.len();
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            zir,
            rc,
            JitConfig {
                atoms,
                opt_level: opt,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner,
            restituted_calls,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`").into())
    }

    fn call_i64_0(&self, sym: SymId, ctx: &mut RtContext) -> Result<i64, Box<dyn Error>> {
        let w = self.jit.call_by_name_owned(sym, ctx, &[])?;
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .ok_or("expected int return")?;
        ctx.heap.release(w)?;
        Ok(val)
    }

    fn call_i64_1(&self, sym: SymId, ctx: &mut RtContext, n: i64) -> i64 {
        let mut out = 0_i64;
        if let Ok(a) = OwnedWord::from_scalar(Word::int(n)) {
            if let Ok(w) = self.jit.call_by_name_owned(sym, ctx, &[&a]) {
                out = w
                    .as_ref(&ctx.heap)
                    .ok()
                    .and_then(|r| r.as_word().as_int())
                    .unwrap_or(0);
                let _ = ctx.heap.release(w);
            }
            let _ = ctx.heap.release(a);
        }
        out
    }
}

fn assert_four_way(tag: &str, src: &str, expected: &str) -> TestRes {
    let report = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(report.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, expected,
        "[{tag}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "[{tag}] Post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, expected, "[{tag}] AOT ELF mismatch");
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= 1 MB",
        report.aot_size_bytes
    );
    eprintln!(
        "[4-WAY] {tag}: ok ({expected}, aot={} B)",
        report.aot_size_bytes
    );
    Ok(())
}

#[test]
fn test_01_http2_else_handle_cross_unit_and_net_suites_zero_leak() -> TestRes {
    let http2_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib/net/http2.zed");
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&http2_path, &pkg)?;
    assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
    let mut src = link_workspace_to_source(&ws);
    src.push_str(
        r#"
repro_h2_else_handle() -> int {
  c0 = h2_conn_new();
  prio2 = H2Frame(frame_type: H2_PRIORITY, flags: 0, stream_id: 2, payload: [0, 0, 0, 0, 15]);
  c1 = (h2_conn_step(c0, prio2) else _ -> H2StepOut(conn: c0)).conn;
  c1.send_window
}
"#,
    );
    for (label, use_res, opt) in [
        ("http2_pre_pe_fast", false, OptLevel::Fast),
        ("http2_post_pe_speed", true, OptLevel::Speed),
    ] {
        let unit = JitUnit::compile_source(label, &src, use_res, opt)?;
        let sym = unit.sym("repro_h2_else_handle")?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let got = unit.call_i64_0(sym, &mut ctx)?;
        assert_eq!(got, 65535, "{label}: unexpected send_window");
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "{label}: HTTP/2 ElseHandle leaked {} object(s)",
            ctx.heap.live_objects()
        );
    }

    for (rel, expect_count) in [
        ("../../zed/lib/net/crypto_tls_net_audit_test.zed", 7_usize),
        ("../../zed/lib/net/server_test.zed", 6_usize),
    ] {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel);
        let cfg = RunConfig {
            opt_level: OptLevel::Speed,
            ..RunConfig::default()
        };
        let rep = run_tests_file(&p, &cfg)?;
        assert_eq!(
            rep.failed, 0,
            "{rel}: {} test(s) failed: {:?}",
            rep.failed, rep.cases
        );
        assert_eq!(rep.passed, expect_count, "{rel}: unexpected test count");
        eprintln!(
            "[NET] {rel}: {}/{} passed (0 leaks)",
            rep.passed, expect_count
        );
    }
    Ok(())
}

#[test]
fn test_02_else_handle_default_arm_live_and_dead_capture_4way() -> TestRes {
    let src = r#"
struct BoxRec { items: [int], label: String, tag: int }
struct StepOut { box_rec: BoxRec, extra: [int] }

fallible_step(c: BoxRec, fail: bool) -> StepOut | #errA | #errB {
  if fail {
    #errA
  } else {
    StepOut(box_rec: BoxRec(items: c.items.push(9), label: c.label, tag: c.tag + 1), extra: [10, 20])
  }
}

dead_after(fail: bool) -> int {
  c0 = BoxRec(items: [1, 2, 3], label: "dead", tag: 10);
  c1 = (fallible_step(c0, fail) else _ -> StepOut(box_rec: c0, extra: [])).box_rec;
  c1.tag + c1.items.len
}

live_after(fail: bool) -> int {
  c0 = BoxRec(items: [4, 5], label: "live", tag: 20);
  c1 = (fallible_step(c0, fail) else _ -> StepOut(box_rec: c0, extra: [])).box_rec;
  c1.tag + c0.tag + c1.items.len + c0.items.len
}

main() -> (int, int, int, int) {
  (dead_after(false), dead_after(true), live_after(false), live_after(true))
}
"#;
    assert_four_way(
        "else_default_arm_live_and_dead",
        src,
        "tuple:(int:15,int:13,int:46,int:44)",
    )
}

#[test]
fn test_03_else_handle_restitution_multi_arm_unhandled_and_nested_4way() -> TestRes {
    let src = r#"
struct Payload { xs: [int], tag: int }
struct Wrap { p: Payload, note: String }

consume_or_fail(p: Payload, mode: int) -> Wrap | #errA | #errB {
  if mode == 1 {
    #errA
  } else if mode == 2 {
    #errB
  } else {
    Wrap(p: p, note: "ok")
  }
}

run_specific_arms(mode: int) -> int {
  p0 = Payload(xs: [1, 2, 3], tag: 7);
  w = consume_or_fail(p0, mode) else {
    #errA -> Wrap(p: p0, note: "restituted"),
    #errB -> Wrap(p: Payload(xs: [9], tag: 99), note: "fresh"),
  };
  w.p.tag + w.p.xs.len
}

run_unhandled_inner(mode: int) -> int | #errB {
  p0 = Payload(xs: [10, 20], tag: 5);
  w = consume_or_fail(p0, mode) else #errA -> Wrap(p: p0, note: "caughtA");
  w.p.tag + w.p.xs.len
}

run_nested(m1: int, m2: int) -> int {
  p0 = Payload(xs: [3, 4], tag: 8);
  outer = (consume_or_fail(p0, m1) else #errA -> {
    p1 = Payload(xs: p0.xs.push(5), tag: p0.tag + 1);
    consume_or_fail(p1, m2) else _ -> Wrap(p: p1, note: "inner_fb")
  }) else _ -> Wrap(p: Payload(xs: [], tag: 40), note: "outer_fb");
  outer.p.tag + outer.p.xs.len
}

run_loop_carry(iters: int) -> int = loop i {
  initial .acc = 0;
  while i < iters;
  p = Payload(xs: [i, i + 1], tag: i);
  w = consume_or_fail(p, i mod 3) else {
    #errA -> Wrap(p: p, note: "a"),
    #errB -> Wrap(p: Payload(xs: [0], tag: 1), note: "b"),
  };
  acc' = acc + w.p.tag + w.p.xs.len;
}.acc;

main() -> (int, int, int, int, int, int, int, int) {
  u0 = run_unhandled_inner(0) else _ -> -1;
  u1 = run_unhandled_inner(1) else _ -> -2;
  u2 = run_unhandled_inner(2) else _ -> -3;
  (
    run_specific_arms(0),
    run_specific_arms(1),
    run_specific_arms(2),
    u0,
    u1,
    u2,
    run_nested(1, 2),
    run_loop_carry(12),
  )
}
"#;
    // Verify outcome-conditioned restitution actually fired on Pre-PE ZIR.
    let pre = JitUnit::compile_source("restitution_check", src, false, OptLevel::Fast)?;
    assert!(
        pre.restituted_calls > 0,
        "expected outcome-conditioned restitution to fire on specific-arm ElseHandle"
    );
    assert_four_way(
        "else_restitution_multi_arm_unhandled_nested",
        src,
        "tuple:(int:10,int:10,int:100,int:7,int:7,int:-3,int:12,int:64)",
    )
}

#[test]
fn test_04_pmu_else_handle_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let bench_src = r#"
struct Frame { buf: [int], sid: int }
struct Res { f: Frame, code: int }

step_owned(f: Frame, fail: bool) -> Res | #protoErr {
  if fail { #protoErr } else { Res(f: f, code: 1) }
}

bench_else_heap_loop(n: int) -> int {
  st = loop i {
    initial .acc = 0;
    initial .buf = [0];
    while i < n;
    f0 = Frame(buf: buf.push(i), sid: i);
    r = step_owned(f0, (i mod 4) == 0) else #protoErr -> Res(f: f0, code: 2);
    acc' = acc + r.code;
    buf' = r.f.buf;
  };
  st.acc + st.buf.len
}

step_scalar(x: int) -> int | #neg {
  if x < 0 { #neg } else { x * 3 + 1 }
}

bench_else_scalar_zero_alloc(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = step_scalar(if (i mod 5) == 0 then -1 else i) else #neg -> 7;
  acc' = acc + v;
}.acc;
"#;
    let unit = JitUnit::compile_source("else_pmu_bench", bench_src, true, OptLevel::Speed)?;
    let sym_heap = unit.sym("bench_else_heap_loop")?;
    let sym_scalar = unit.sym("bench_else_scalar_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Allocating ElseHandle loop (MustAllocate, 1x -> 8x linear scaling, 0 leaks).
    let heap_rep = check_scaling_allocating(
        "else_handle_heap_loop_128_to_1024",
        128,
        3,
        |n| n as i64,
        |&n| unit.call_i64_1(sym_heap, &mut ctx, n),
    )?;
    eprintln!(
        "[PMU] else_handle_heap_loop ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes={:?}",
        heap_rep.metric,
        heap_rep.work_ratio,
        heap_rep.work_small,
        heap_rep.work_large,
        heap_rep.bytes_ratio
    );
    assert_eq!(ctx.heap.live_objects(), 0, "heap loop leaked objects");

    // 2. Scalar ElseHandle loop (ExpectZero, 1x -> 8x linear scaling, 0 leaks).
    let scalar_rep = check_scaling(
        "else_handle_scalar_zero_alloc_256_to_2048",
        256,
        3,
        |n| n as i64,
        |&n| unit.call_i64_1(sym_scalar, &mut ctx, n),
    )?;
    assert_bytes_ratio(&scalar_rep, BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] else_handle_scalar_zero_alloc ({:?}) 1x->8x: work={:.2}x ({} -> {}), bytes=0",
        scalar_rep.metric, scalar_rep.work_ratio, scalar_rep.work_small, scalar_rep.work_large
    );
    assert_eq!(ctx.heap.live_objects(), 0, "scalar loop leaked objects");

    // 3. Fail-closed negative controls.
    let neg_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc)
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(i ^ j ^ 1);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    eprintln!("[PMU] neg_ctrl_quadratic_work caught: {neg_work:?}");

    let neg_alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n as u64,
        |&n| {
            let v: Vec<u64> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    let neg_alloc = assert_bytes_ratio(&neg_alloc_rep, BytesExpectation::ExpectZero);
    assert!(matches!(
        neg_alloc,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[PMU] neg_ctrl_unexpected_alloc caught: {neg_alloc:?}");
    Ok(())
}

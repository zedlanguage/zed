//! Zero-overhead guarded `FusedElse` & direct unboxed flat field load chain verification:
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!   under `ZED_RT_ASSERT_UNIQUE=1` with `live_objects() == 0`.
//! - Core-0 hardware-PMU `1x -> 8x` scaling (`RetiredInstructions`, `0 -> 0 B` `ExpectZero`) on
//!   hot fallible decode/indexing chains (`a[i] else #_ -> 0`, `bs[i] else #_ -> 0`, chained
//!   record/tuple field loads + arithmetic).
//! - Fail-closed negative controls proving every scaling and allocation gate can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const DECODE_CHAIN_SOURCE: &str = r#"
struct Inner { off: int, vals: [int], raw: Bytes, weights: [f64] }
struct Frame { scale: int, inner: Inner }

make_ints(n: int) -> [int] {
  loop i {
    initial .xs: [int] = [];
    while i < n;
    xs' = xs.push(bitAnd(i * 7 + 3, 255));
  }.xs
}

make_weights(n: int) -> [f64] {
  loop i {
    initial .ws: [f64] = [];
    while i < n;
    ws' = ws.push(f64(i) * 0.5);
  }.ws
}

make_bytes(n: int) -> Bytes {
  loop i {
    initial .bs = Bytes();
    while i < n;
    b = bitAnd(i * 7 + 3, 255);
    chunk = Bytes(b) else #_ -> Bytes(0);
    bs' = bs.concat(chunk);
  }.bs
}

make_frame(n: int) -> Frame {
  inner = Inner(
    off: 2,
    vals: make_ints(n + 4),
    raw: make_bytes(n + 4),
    weights: make_weights(n + 4),
  );
  Frame(scale: 3, inner: inner)
}

decode_array_chain(xs: [int], reps: int) -> int {
  half = shr(xs.len(), 1) - 1;
  loop r {
    initial .acc = 0;
    while r < reps;
    step = loop i {
      initial .s = 0;
      while i < half;
      a = xs[i * 2] else #_ -> 0;
      b = xs[i * 2 + 1] else #_ -> 0;
      c = xs[bitOr(shl(i, 1), 1)] else #_ -> 0;
      s' = s + a + b + bitAnd(c, 15);
    }.s;
    acc' = acc + step;
  }.acc
}

decode_bytes_chain(bs: Bytes, reps: int) -> int {
  quads = shr(bs.len(), 2);
  loop r {
    initial .acc = 0;
    while r < reps;
    step = loop i {
      initial .s = 0;
      while i < quads;
      b0 = bs[i * 4] else #_ -> 0;
      b1 = bs[i * 4 + 1] else #_ -> 0;
      b2 = bs[i * 4 + 2] else #_ -> 0;
      b3 = bs[i * 4 + 3] else #_ -> 0;
      s' = s + b0 + shl(b1, 1) + shl(b2, 2) + shl(b3, 3);
    }.s;
    acc' = acc + step;
  }.acc
}

decode_frame_chain(f: Frame, reps: int) -> int {
  n = f.inner.vals.len() - 4;
  loop r {
    initial .acc = 0;
    while r < reps;
    step = loop i {
      initial .s = 0;
      while i < n;
      v = f.inner.vals[f.inner.off + i] else #_ -> 0;
      b = f.inner.raw[f.inner.off + i] else #_ -> 0;
      w = f.inner.weights[f.inner.off + i] else #_ -> 0.0;
      wi = int(w) else #_ -> 0;
      s' = s + v * f.scale + b + wi;
    }.s;
    acc' = acc + step;
  }.acc
}

decode_small_bytes(reps: int) -> int {
  sb = Bytes(3, 7, 11, 19, 23, 29, 31, 37);
  loop r {
    initial .acc = 0;
    while r < reps;
    b0 = sb[bitAnd(r, 7)] else #_ -> 0;
    b1 = sb[bitAnd(r + 3, 7)] else #_ -> 0;
    acc' = acc + b0 + b1;
  }.acc
}

mutate_chain(xs: [int], n: int) -> [int] {
  loop i {
    initial .arr = xs;
    while i < n;
    v = arr[i] else #_ -> 0;
    arr' = arr.set(i, v + 1) else #_ -> arr;
  }.arr
}

main() -> int {
  xs = make_ints(32);
  bs = make_bytes(32);
  fr = make_frame(24);
  a = decode_array_chain(xs, 2);
  b = decode_bytes_chain(bs, 2);
  c = decode_frame_chain(fr, 2);
  d = decode_small_bytes(16);
  m = mutate_chain(xs, 16);
  e = m[15] else #_ -> -1;
  a + b + c + d + e
}
"#;

const EDGE_FALLBACK_SOURCE: &str = r#"
struct Boxed { off: int, xs: [int], bs: Bytes }

oob_and_overflow_checks(b: Boxed, big: int) -> int {
  neg = b.xs[-1] else #_ -> 11;
  hi = b.xs[999] else #_ -> 17;
  boob = b.bs[999] else #_ -> 23;
  ovf_add = b.xs[big + 1] else #_ -> 29;
  ovf_mul = b.xs[big * 2] else #_ -> 31;
  ovf_neg = b.xs[0 - big] else #_ -> 37;
  sh_oob = b.xs[shl(1, 70)] else #_ -> 41;
  ok_v = b.xs[b.off + 1] else #_ -> 0;
  ok_b = b.bs[b.off + 1] else #_ -> 0;
  neg + hi + boob + ovf_add + ovf_mul + ovf_neg + sh_oob + ok_v + ok_b
}

main() -> int {
  xs = [10, 20, 30, 40];
  bs = Bytes(5, 6, 7, 8);
  b = Boxed(off: 1, xs: xs, bs: bs);
  oob_and_overflow_checks(b, 9223372036854775807)
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    Ok(compile_source_with_mode(name, src, cfg, DotAssign)?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if unit.interner.resolve(f.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

fn compile_jit(unit: &CompiledUnit, opt: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

#[test]
fn t01_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_flat_else_field_chain_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src) in [
        ("decode_chain_4way", DECODE_CHAIN_SOURCE),
        ("edge_fallback_4way", EDGE_FALLBACK_SOURCE),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        for (me, cg) in [
            (MiddleEndLevel::Off, OptLevel::Fast),
            (MiddleEndLevel::Release, OptLevel::Speed),
        ] {
            let cu = compile_unit(name, src, me)?;
            let fid = find_func(&cu, "main")?;
            let jit = compile_jit(&cu, cg)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects != 0");
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
        }

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let mut build_cfg = BuildConfig::new(exe_path.clone());
        build_cfg.strip = true;
        let _ = build_aot(&cu, &build_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        let audit = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(
            audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
            "{name}: stripped ELF {} B >= 1 MB",
            audit.total_bytes
        );
        assert_eq!(audit.debug_bytes, 0, "{name}: debug bytes leaked");
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "{name}: RPATH");
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let stdout = String::from_utf8(run_out.stdout)?.trim().to_string();
        assert_eq!(stdout, rep.kernel_canonical);
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

struct OwnedFixture {
    reps: i64,
    ctx: RefCell<RtContext>,
    arg: RefCell<Option<OwnedWord>>,
}

impl OwnedFixture {
    fn new(jit: &JitModule, make_fid: FuncId, len: i64, reps: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_arg = OwnedWord::int(len);
        let res = jit.call_func_owned(make_fid, &mut ctx, &[&n_arg]);
        assert!(res.is_ok(), "fixture constructor failed");
        Self {
            reps: reps as i64,
            ctx: RefCell::new(ctx),
            arg: RefCell::new(res.ok()),
        }
    }
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.arg.get_mut().take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "OwnedFixture leaked objects");
    }
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[flat_else_field_chain_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

fn run_decode_fixture(jit: &JitModule, fid: FuncId, fx: &OwnedFixture) {
    let mut ctx = fx.ctx.borrow_mut();
    let arg_ref = fx.arg.borrow();
    assert!(arg_ref.is_some(), "missing fixture arg");
    if let Some(val) = arg_ref.as_ref() {
        let reps_w = OwnedWord::int(fx.reps);
        let res = jit.call_func_owned(fid, &mut ctx, &[val, &reps_w]);
        assert!(res.is_ok(), "decode bench call failed");
        if let Ok(out) = res {
            black_box(out.as_int());
            let _ = ctx.heap.release(out);
        }
    }
}

#[test]
fn t02_pmu_flat_else_array_and_bytes_decode_1x_to_8x() -> TestRes {
    let cu = compile_unit("decode_chain", DECODE_CHAIN_SOURCE, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let mk_ints = find_func(&cu, "make_ints")?;
    let dec_arr = find_func(&cu, "decode_array_chain")?;
    let mk_bytes = find_func(&cu, "make_bytes")?;
    let dec_bytes = find_func(&cu, "decode_bytes_chain")?;

    let rep_arr = check_scaling(
        "flat_else_array_decode_1x_to_8x",
        64,
        5,
        |reps| OwnedFixture::new(&jit, mk_ints, 256, reps),
        |fx| run_decode_fixture(&jit, dec_arr, fx),
    )?;
    assert_pmu_report(&rep_arr, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let rep_bytes = check_scaling(
        "flat_else_bytes_decode_1x_to_8x",
        64,
        5,
        |reps| OwnedFixture::new(&jit, mk_bytes, 256, reps),
        |fx| run_decode_fixture(&jit, dec_bytes, fx),
    )?;
    assert_pmu_report(&rep_bytes, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn t03_pmu_chained_record_field_load_decode_1x_to_8x() -> TestRes {
    let cu = compile_unit("frame_chain", DECODE_CHAIN_SOURCE, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let mk_frame = find_func(&cu, "make_frame")?;
    let dec_frame = find_func(&cu, "decode_frame_chain")?;

    let rep_frame = check_scaling(
        "flat_else_record_field_chain_1x_to_8x",
        64,
        5,
        |reps| OwnedFixture::new(&jit, mk_frame, 256, reps),
        |fx| run_decode_fixture(&jit, dec_frame, fx),
    )?;
    assert_pmu_report(&rep_frame, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn t04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad_err = check_scaling(
        "neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation under ExpectZero"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                acc = acc.wrapping_add(i as u64);
            }
            black_box(acc);
        },
    )?;
    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "expected ExpectedAllocation under MustAllocate"
    );
    Ok(())
}

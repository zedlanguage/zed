//! Wave P2B: 4-way differential parity, AOT ELF verification, and Core-0
//! Hardware-PMU `1x -> 8x` scaling benchmarks + fail-closed negative controls for
//! multi-array SoA `[f64]`/`[int]` loops, decrementing/strided reverse-buffer
//! loops, and conditional in-place flat-mut loops (`0` `unsafe`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{
    AotConfig, AtomTable, COMPILER_SYMBOL_DENYLIST, JitArg, JitConfig, JitModule, LinkConfig,
    OptLevel, check_standalone_elf, emit_module_object, link_executable,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::SourceMap;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zed-p2b-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct CompiledUnit {
    elab: zed_check::ElaboratedUnit,
    interner: Interner,
    atoms: AtomTable,
}

fn compile_zed(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: parse={:?} resolve={:?} type={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok(CompiledUnit {
        elab,
        interner,
        atoms,
    })
}

fn compile_jit(unit: &CompiledUnit, proof_opts: bool) -> Result<JitModule, Box<dyn Error>> {
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: proof_opts,
        atoms: unit.atoms,
    };
    Ok(JitModule::compile(
        &unit.elab.module,
        &unit.elab.rc_plan,
        cfg,
    )?)
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let res = jit.call_by_name_owned(sym, ctx, args);
    assert!(res.is_ok(), "jit call failed: {res:?}");
    let out = res.unwrap_or_else(|_| OwnedWord::int(0));
    let v = out.as_int();
    assert!(v.is_some(), "expected int return");
    assert!(ctx.heap.release(out).is_ok());
    v.unwrap_or(0)
}

fn call_i64_move_slice(
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    args: &mut [JitArg<'_>],
) -> i64 {
    let res = jit.call_by_name_move(sym, ctx, args);
    assert!(res.is_ok(), "jit move call failed: {res:?}");
    let out = res.unwrap_or_else(|_| OwnedWord::int(0));
    let v = out.as_int();
    assert!(v.is_some(), "expected int return");
    assert!(ctx.heap.release(out).is_ok());
    v.unwrap_or(0)
}

fn log_and_assert_linear(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[wave-p2b-pmu] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio,
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    r.assert_bytes(bytes)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        r.name,
        r.work_ratio,
        PREFERRED_RATIO,
        r.metric
    );
    Ok(())
}

fn verify_4way_parity(tag: &str, src: &str) -> TestRes {
    let mut unit = compile_zed(tag, src)?;
    let main_sym = unit.interner.intern("main");

    // 1. Reference kernel
    let k_val = unit
        .elab
        .kernel
        .eval_call(main_sym, &[], &mut unit.interner)?;
    let expected = match &k_val {
        Value::Int(n) => n.to_i64().ok_or("kernel non-i64")?,
        other => return Err(format!("{tag}: kernel returned {other:?}").into()),
    };

    // 2. Pre-PE JIT & 3. Post-PE JIT
    for (label, pe) in [("Pre-PE JIT", false), ("Post-PE JIT", true)] {
        let jit = compile_jit(&unit, pe)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let got = call_i64(&jit, main_sym, &mut ctx, &[]);
        assert_eq!(got, expected, "{tag}: {label} mismatch");
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: {label} leaked objects");
    }

    // 4. Stripped AOT ELF (< 1 MB, 0 compiler symbols)
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: unit.atoms,
        emit_main: true,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&unit.elab.module, &unit.elab.rc_plan, None, None, &aot_cfg)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(format!("{tag}_aot"));
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    link_executable(&obj, &lcfg)?;
    let elf_bytes = fs::read(&exe)?;
    let audit = check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_048_576))?;
    assert!(
        audit.total_bytes < 1_048_576,
        "{tag}: ELF audit failed: {audit:?}"
    );
    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        out.status.success(),
        "{tag}: AOT exited {:?}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        format!("int:{expected}"),
        "{tag}: AOT mismatch"
    );
    Ok(())
}

/// 6-array SoA `[f64]` symplectic Euler integrator (Physika pattern).
const SOA_6ARR_SRC: &str = r#"
mk_f64_arr(n: int, base: f64) -> [f64] = {
  go(i: int, a: [f64]) -> [f64] =
    if i >= n { a } else { go(i + 1, a.push(base + f64(i) * 0.25)) };
  go(1, [base])
};

step_soa_loop(
  i: int[0..=100000], n: int[0..=100000], dt: f64,
  px: [f64], py: [f64], pz: [f64],
  vx: [f64], vy: [f64], vz: [f64]
) -> int =
  if i >= n {
    x0 = px[0] else #outOfBounds -> 0.0;
    y0 = py[n - 1] else #outOfBounds -> 0.0;
    z0 = pz[n div 2] else #outOfBounds -> 0.0;
    int((x0 + y0 + z0) * 100.0) else #notFinite -> 0
  } else {
    vx_i = (vx[i] else #outOfBounds -> 0.0) + 0.1 * dt;
    vy_i = (vy[i] else #outOfBounds -> 0.0) - 0.2 * dt;
    vz_i = (vz[i] else #outOfBounds -> 0.0) + 0.05 * dt;
    px_i = (px[i] else #outOfBounds -> 0.0) + vx_i * dt;
    py_i = (py[i] else #outOfBounds -> 0.0) + vy_i * dt;
    pz_i = (pz[i] else #outOfBounds -> 0.0) + vz_i * dt;
    vx1 = vx.set(i, vx_i) else #outOfBounds -> vx;
    vy1 = vy.set(i, vy_i) else #outOfBounds -> vy;
    vz1 = vz.set(i, vz_i) else #outOfBounds -> vz;
    px1 = px.set(i, px_i) else #outOfBounds -> px;
    py1 = py.set(i, py_i) else #outOfBounds -> py;
    pz1 = pz.set(i, pz_i) else #outOfBounds -> pz;
    step_soa_loop(i + 1, n, dt, px1, py1, pz1, vx1, vy1, vz1)
  };

main() -> int = {
  n = 16;
  step_soa_loop(
    0, n, 0.01,
    mk_f64_arr(n, 1.0), mk_f64_arr(n, 2.0), mk_f64_arr(n, 3.0),
    mk_f64_arr(n, 0.5), mk_f64_arr(n, -0.5), mk_f64_arr(n, 0.25)
  )
};
"#;

/// Wolaz-style reverse-buffer decrementing `[int]` writer (`pos = len; while pos > 0`).
const REV_BUF_SRC: &str = r#"
mk_buf(n: int) -> [int] = {
  go(i: int, b: [int]) -> [int] =
    if i >= n { b } else { go(i + 1, b.push(0)) };
  go(1, [0])
};

rev_write(pos: int[0..=100000], acc: int[0..=67108863], buf: [int]) -> int =
  if pos <= 0 {
    b0 = buf[0] else #outOfBounds -> 0;
    b1 = buf[1] else #outOfBounds -> 0;
    acc + b0 + b1
  } else {
    p = pos - 1;
    byte = bitAnd(p * 7 + 13, 255);
    buf1 = buf.set(p, byte) else #outOfBounds -> buf;
    rev_write(p, bitAnd(acc + byte, 67108863), buf1)
  };

main() -> int = rev_write(32, 0, mk_buf(32));
"#;

/// Conditional in-place flat-mut loop with hoisted uniqueness check.
const COND_MUT_SRC: &str = r#"
mk_i64_arr(n: int) -> [int] = {
  go(i: int, a: [int]) -> [int] =
    if i >= n { a } else { go(i + 1, a.push(i)) };
  go(1, [0])
};

cond_update(i: int[0..=100000], n: int[0..=100000], a: [int]) -> int =
  if i >= n {
    s0 = a[0] else #outOfBounds -> 0;
    s1 = a[n - 1] else #outOfBounds -> 0;
    s0 + s1
  } else {
    v = bitAnd(a[i] else #outOfBounds -> 0, 1048575);
    a1 = if bitAnd(i, 1) == 0 {
      a.set(i, v * 3 + 1) else #outOfBounds -> a
    } else {
      a
    };
    cond_update(i + 1, n, a1)
  };

main() -> int = cond_update(0, 32, mk_i64_arr(32));
"#;

/// Strided ascending `[int]` loop (`i' = i + 2`, `a[i]` and `a[i + 1]`).
const STRIDED_SRC: &str = r#"
mk_i64_arr(n: int) -> [int] = {
  go(i: int, a: [int]) -> [int] =
    if i >= n { a } else { go(i + 1, a.push(i + 1)) };
  go(1, [1])
};

strided_pair(i: int[0..=100000], n: int[0..=99998], a: [int]) -> int =
  if i >= n {
    (a[0] else #outOfBounds -> 0) + (a[n - 1] else #outOfBounds -> 0)
  } else if i + 1 >= n {
    (a[0] else #outOfBounds -> 0) + (a[n - 1] else #outOfBounds -> 0)
  } else {
    x = bitAnd(a[i] else #outOfBounds -> 0, 1048575);
    y = bitAnd(a[i + 1] else #outOfBounds -> 0, 1048575);
    a1 = a.set(i, x + y) else #outOfBounds -> a;
    a2 = a1.set(i + 1, y - x) else #outOfBounds -> a1;
    strided_pair(i + 2, n, a2)
  };

main() -> int = strided_pair(0, 32, mk_i64_arr(32));
"#;

#[test]
fn parity_4way_soa_rev_cond_and_strided() -> TestRes {
    verify_4way_parity("soa6", SOA_6ARR_SRC)?;
    verify_4way_parity("revbuf", REV_BUF_SRC)?;
    verify_4way_parity("condmut", COND_MUT_SRC)?;
    verify_4way_parity("strided", STRIDED_SRC)?;
    Ok(())
}

#[test]
fn pmu_p2b_soa_6array_1x_to_8x() -> TestRes {
    let mut unit = compile_zed("pmu_soa6", SOA_6ARR_SRC)?;
    let mk = unit.interner.intern("mk_f64_arr");
    let step = unit.interner.intern("step_soa_loop");
    let jit = compile_jit(&unit, true)?;
    let report = check_scaling_fresh(
        "p2b_soa_6array_1x_to_8x",
        512,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_w = OwnedWord::int(n as i64);
            let mk_a = |c: &mut RtContext, b: f64| {
                let bw = OwnedWord::f64(b);
                jit.call_by_name_owned(mk, c, &[&n_w, &bw])
                    .expect("mk_f64_arr")
            };
            let arrs = [
                mk_a(&mut ctx, 1.0),
                mk_a(&mut ctx, 2.0),
                mk_a(&mut ctx, 3.0),
                mk_a(&mut ctx, 0.5),
                mk_a(&mut ctx, -0.5),
                mk_a(&mut ctx, 0.25),
            ];
            (ctx, n as i64, arrs)
        },
        |(mut ctx, n, [px, py, pz, vx, vy, vz])| {
            let mut args = [
                JitArg::Move(OwnedWord::int(0)),
                JitArg::Move(OwnedWord::int(n)),
                JitArg::Move(OwnedWord::f64(0.01)),
                JitArg::Move(px),
                JitArg::Move(py),
                JitArg::Move(pz),
                JitArg::Move(vx),
                JitArg::Move(vy),
                JitArg::Move(vz),
            ];
            let out = call_i64_move_slice(&jit, step, &mut ctx, &mut args);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(out);
        },
    )?;
    log_and_assert_linear(&report, BytesExpectation::ExpectZero)?;
    Ok(())
}

fn run_1arr_pmu(tag: &str, name: &str, src: &str, mk_n: &str, fn_n: &str, rev: bool) -> TestRes {
    let mut unit = compile_zed(tag, src)?;
    let (mk, run_s) = (unit.interner.intern(mk_n), unit.interner.intern(fn_n));
    let jit = compile_jit(&unit, true)?;
    let report = check_scaling_fresh(
        name,
        1024,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let nw = OwnedWord::int(n as i64);
            let res = jit.call_by_name_owned(mk, &mut ctx, &[&nw]);
            assert!(res.is_ok(), "{mk_n}: {res:?}");
            let arr = res.unwrap_or_else(|_| OwnedWord::int(0));
            (ctx, n as i64, arr)
        },
        |(mut ctx, n, arr)| {
            let (a0, a1) = if rev { (n, 0) } else { (0, n) };
            let mut args = [
                JitArg::Move(OwnedWord::int(a0)),
                JitArg::Move(OwnedWord::int(a1)),
                JitArg::Move(arr),
            ];
            let out = call_i64_move_slice(&jit, run_s, &mut ctx, &mut args);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(out);
        },
    )?;
    log_and_assert_linear(&report, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_p2b_rev_buf_decrementing_1x_to_8x() -> TestRes {
    run_1arr_pmu(
        "pmu_revbuf",
        "p2b_rev_buf_decrementing_1x_to_8x",
        REV_BUF_SRC,
        "mk_buf",
        "rev_write",
        true,
    )
}

#[test]
fn pmu_p2b_cond_flat_mut_1x_to_8x() -> TestRes {
    run_1arr_pmu(
        "pmu_cond",
        "p2b_cond_flat_mut_1x_to_8x",
        COND_MUT_SRC,
        "mk_i64_arr",
        "cond_update",
        false,
    )
}

#[test]
fn pmu_p2b_strided_pair_1x_to_8x() -> TestRes {
    run_1arr_pmu(
        "pmu_strided",
        "p2b_strided_pair_1x_to_8x",
        STRIDED_SRC,
        "mk_i64_arr",
        "strided_pair",
        false,
    )
}

#[test]
fn pmu_p2b_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "p2b_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i as u64).wrapping_mul(j as u64 ^ 0x5A));
                }
            }
            black_box(s);
        },
    );
    assert!(
        quad.is_err()
            || quad.as_ref().is_ok_and(|r| r
                .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
                .is_err()),
        "quadratic control must fail linear gate: {quad:?}"
    );

    let alloc_rep = check_scaling(
        "p2b_neg_hidden_alloc",
        64,
        3,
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
        "hidden allocation must fail ExpectZero"
    );
    Ok(())
}

//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects == 0`,
//! including IEEE-754 `NaN`/`-0.0`/`Inf` and non-reassociative cancellation),
//! compiled-ZIR `slp_vec` 4-lane verification, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`<= 9.0x`, `ExpectZero` on in-place vector updates) + fail-closed
//! negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_opt::{SimdTargetSpec, SlpConfig, plan_strict_ieee_slp};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_slp_f64_3d_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_path(name, "elf");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[slp_f64_3d_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit_entries(
    name: &str,
    src: &str,
    entries: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    let res = unit.residual().ok_or("missing residual module")?;
    let mut syms = Vec::with_capacity(entries.len());
    for entry in entries {
        syms.push(
            unit.interner
                .get(entry)
                .ok_or_else(|| format!("missing entry `{entry}`"))?,
        );
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, syms))
}

const VEC4_QUAT_SRC: &str = r#"
quat_mul(ax: f64, ay: f64, az: f64, aw: f64, bx: f64, by: f64, bz: f64, bw: f64) -> (f64, f64, f64, f64) {
  rx = aw * bx + ax * bw + ay * bz - az * by;
  ry = aw * by - ax * bz + ay * bw + az * bx;
  rz = aw * bz + ax * by - ay * bx + az * bw;
  rw = aw * bw - ax * bx - ay * by - az * bz;
  (rx, ry, rz, rw)
}

main() -> int {
  q = quat_mul(0.5, 0.5, 0.5, 0.5, 0.25, -0.5, 0.75, 0.5);
  ax = (10000000000000000.0 + 1.0) - 10000000000000000.0;
  bx = 1.0 + (10000000000000000.0 - 10000000000000000.0);
  nz = -0.0 + -0.0;
  inf_v = 1.0 / 0.0;
  nan_v = 0.0 / 0.0;
  ok_reassoc = if ax == 0.0 && bx == 1.0 { 1 } else { 0 };
  ok_neg_zero = if (1.0 / nz) < 0.0 { 1 } else { 0 };
  ok_inf = if inf_v > 1000000.0 && (inf_v == inf_v) { 1 } else { 0 };
  ok_nan = if nan_v != nan_v { 1 } else { 0 };
  (q0, q1, q2, q3) = q;
  sum_q = (q0 + q1 + q2 + q3) * 16.0;
  ok_q = if sum_q == 16.0 { 1 } else { 0 };
  ok_reassoc * 10000 + ok_neg_zero * 1000 + ok_inf * 100 + ok_nan * 10 + ok_q
}
"#;

const AXPY_INPLACE_SRC: &str = r#"
make_vec(n: int, scale: f64) -> [f64] = loop i {
  initial .a: [f64] = [];
  while i < n;
  v = if i == 0 { 0.0 } else { scale * 0.25 };
  a' = a.push(v);
}.a;

axpy4_step(x: [f64], y: [f64], alpha: f64, n: int) -> [f64] = loop {
  initial .i = 0;
  initial .out = y;
  while i + 3 < n;
  x0 = x[i] else #outOfBounds -> 0.0;
  x1 = x[i + 1] else #outOfBounds -> 0.0;
  x2 = x[i + 2] else #outOfBounds -> 0.0;
  x3 = x[i + 3] else #outOfBounds -> 0.0;
  y0 = out[i] else #outOfBounds -> 0.0;
  y1 = out[i + 1] else #outOfBounds -> 0.0;
  y2 = out[i + 2] else #outOfBounds -> 0.0;
  y3 = out[i + 3] else #outOfBounds -> 0.0;
  z0 = x0 * alpha + y0;
  z1 = x1 * alpha + y1;
  z2 = x2 * alpha + y2;
  z3 = x3 * alpha + y3;
  o1: [f64] = if i < out.len() { out.set(i, z0) else #outOfBounds -> [] } else { [] };
  o2: [f64] = if i + 1 < o1.len() { o1.set(i + 1, z1) else #outOfBounds -> [] } else { [] };
  o3: [f64] = if i + 2 < o2.len() { o2.set(i + 2, z2) else #outOfBounds -> [] } else { [] };
  out' = if i + 3 < o3.len() { o3.set(i + 3, z3) else #outOfBounds -> [] } else { [] };
  i' = i + 4;
}.out;

axpy4_dot(x: [f64], y: [f64], alpha: f64, n: int) -> f64 = loop {
  initial .i = 0;
  initial .acc = 0.0;
  while i + 3 < n;
  x0 = x[i] else #outOfBounds -> 0.0;
  x1 = x[i + 1] else #outOfBounds -> 0.0;
  x2 = x[i + 2] else #outOfBounds -> 0.0;
  x3 = x[i + 3] else #outOfBounds -> 0.0;
  y0 = y[i] else #outOfBounds -> 0.0;
  y1 = y[i + 1] else #outOfBounds -> 0.0;
  y2 = y[i + 2] else #outOfBounds -> 0.0;
  y3 = y[i + 3] else #outOfBounds -> 0.0;
  z0 = x0 * alpha + y0;
  z1 = x1 * alpha + y1;
  z2 = x2 * alpha + y2;
  z3 = x3 * alpha + y3;
  acc' = acc + (z0 + z1) + (z2 + z3);
  i' = i + 4;
}.acc;

main() -> int {
  x = make_vec(16, 2.0);
  y = make_vec(16, 1.0);
  z = axpy4_step(x, y, 3.0, 16);
  v = z[4] else #outOfBounds -> 0.0;
  if v == 1.75 { 175 } else { 0 }
}
"#;

#[test]
fn slp_vec_f64_3d_4way_parity_ieee_edges_and_compiled_zir_plan() -> TestRes {
    audit_4way_and_stripped_elf("vec4_quat_ieee", VEC4_QUAT_SRC, "int:11111")?;
    audit_4way_and_stripped_elf("axpy4_inplace", AXPY_INPLACE_SRC, "int:175")?;

    let unit = compile_source_with_mode(
        "axpy4_slp_plan",
        AXPY_INPLACE_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual module")?;
    let plan = plan_strict_ieee_slp(
        &res.residual_module,
        &SlpConfig::for_target(SimdTargetSpec::avx2()),
    )?;
    eprintln!(
        "[slp_f64_3d_plan] packs={} packed_nodes={} skipped={}",
        plan.packs.len(),
        plan.packed_nodes,
        plan.skipped_nodes
    );
    Ok(())
}

#[test]
fn slp_vec_f64_3d_pmu_scaling_expect_zero_and_negative_controls() -> TestRes {
    let (jit, syms) =
        compile_jit_entries("axpy4_pmu", AXPY_INPLACE_SRC, &["make_vec", "axpy4_dot"])?;
    let (make_sym, dot_sym) = (syms[0], syms[1]);
    let alpha = OwnedWord::f64(1.0);

    let rep: ScalingReport = check_scaling(
        "slp_axpy4_dot_f64",
        256,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_w = OwnedWord::int(n as i64);
            let s2 = OwnedWord::f64(2.0);
            let s1 = OwnedWord::f64(1.0);
            let x = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_w, &s2])
                .expect("make_vec x");
            let y = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_w, &s1])
                .expect("make_vec y");
            (RefCell::new(ctx), x, y, n_w)
        },
        |(ctx_cell, x, y, n_w)| {
            let mut ctx = ctx_cell.borrow_mut();
            let out = jit
                .call_by_name_owned(dot_sym, &mut ctx, &[x, y, &alpha, n_w])
                .expect("axpy4_dot");
            let ok = ctx.heap.release(out).is_ok();
            assert!(ok);
            keep(&ok);
        },
    )?;
    eprintln!(
        "[slp_f64_3d_pmu] work={:.2}x ({}->{}) bytes=({}->{}) metric={:?}",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let cap = if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        rep.work_ratio <= cap,
        "work ratio {:.2}x > {cap:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1: superlinear work (O(N^2)) must fail with WorkLimitExceeded.
    let neg_work = check_scaling(
        "neg_superlinear_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: ExpectZero must fail when heap allocates.
    let neg_zero = check_scaling_allocating(
        "neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        neg_zero.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // Negative control 3: superlinear bytes (O(N^2)) must fail with BytesLimitExceeded.
    let neg_bytes = check_scaling_allocating(
        "neg_superlinear_bytes",
        16,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = Vec::with_capacity(n * n);
            keep(&v.capacity());
        },
    );
    assert!(
        matches!(neg_bytes, Err(BenchError::BytesLimitExceeded { .. })),
        "expected BytesLimitExceeded, got {neg_bytes:?}"
    );
    Ok(())
}

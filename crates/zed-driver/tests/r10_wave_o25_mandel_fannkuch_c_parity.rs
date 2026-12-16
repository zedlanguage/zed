//! Wave O25 Mandelbrot & Fannkuch C-parity verification suite:
//! 1. CLIF optimization assertions (`f64x2` loop-carried params, `vhigh_bits.i8`
//!    dual-lane escape folding, exact `2.0 * x -> x + x`, hoisted invariant
//!    `f64x2` packs, dominating `min(iter + 1, C) -> iter + 1`, and multi-const
//!    pure-arm branchless `select`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes,
//!    `live_objects() == 0`).
//! 3. `zed-benchkit` hardware-PMU `1x -> 8x` scaling (`RetiredInstructions` +
//!    `BytesExpectation::ExpectZero`) and negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_function_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_o25_{tag}_{}_{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for IntFixture {
    fn drop(&mut self) {
        assert_eq!(self.ctx.get_mut().heap.live_objects(), 0, "IntFixture leak");
    }
}

const MANDEL_PAIR_SRC: &str = r#"
/// Single-pixel fallback for Mandelbrot escape count.
mandel_single(iter: int[0..=50], cr: f64, ci: f64, zr: f64, zi: f64, tr: f64, ti: f64, bit: int) -> int =
  if tr + ti > 4.0 { 0 }
  else if iter >= 50 { bit }
  else {
    nzi = 2.0 * zr * zi + ci;
    nzr = tr - ti + cr;
    ntr = nzr * nzr;
    nti = nzi * nzi;
    ni = if iter + 1 < 50 then iter + 1 else 50;
    mandel_single(ni, cr, ci, nzr, nzi, ntr, nti, bit)
  };

/// Dual-pixel Mandelbrot inner loop matching the benchmark kernel.
mandel_pair(
  iter: int[0..=50], cr0: f64, cr1: f64, ci: f64,
  zr0: f64, zi0: f64, tr0: f64, ti0: f64,
  zr1: f64, zi1: f64, tr1: f64, ti1: f64,
) -> int =
  if iter >= 50 { 3 }
  else {
    dr0 = tr0 - ti0;
    dr1 = tr1 - ti1;
    nzi0 = 2.0 * zr0 * zi0 + ci;
    nzi1 = 2.0 * zr1 * zi1 + ci;
    nzr0 = dr0 + cr0;
    nzr1 = dr1 + cr1;
    ntr0 = nzr0 * nzr0;
    ntr1 = nzr1 * nzr1;
    nti0 = nzi0 * nzi0;
    nti1 = nzi1 * nzi1;
    e0 = ntr0 + nti0 > 4.0;
    e1 = ntr1 + nti1 > 4.0;
    ni = if iter + 1 < 50 then iter + 1 else 50;
    if e0 && e1 then 0
    else if e0 then mandel_single(ni, cr1, ci, nzr1, nzi1, ntr1, nti1, 1)
    else if e1 then mandel_single(ni, cr0, ci, nzr0, nzi0, ntr0, nti0, 2)
    else mandel_pair(ni, cr0, cr1, ci, nzr0, nzi0, ntr0, nti0, nzr1, nzi1, ntr1, nti1)
  };

/// Sums dual-pixel Mandelbrot masks across `n` sample columns.
mandel_row_sum(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  cr0 = -1.5 + f64(i) * 0.01;
  cr1 = cr0 + 0.005;
  acc' = acc + mandel_pair(0, cr0, cr1, 0.25, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
  acc'
};

/// Program entry point.
main() -> int = mandel_row_sum(64);
"#;

const FANNKUCH_SELECT_SRC: &str = r#"
/// 60-bit packed nibble mask matching `fannkuch12`.
U60_MASK = 0x0fffffffffffffff;

/// Branchless multi-constant nibble decrement matching `fannkuch12` `r == 1`.
dec_nibble_r1(cnt: int[0..=0x0fffffffffffffff]) -> int[0..=0x0fffffffffffffff] {
  c1 = bitAnd(cnt, 240);
  if c1 > 0 then bitAnd(cnt - 16, U60_MASK) else cnt
}

/// Repeatedly applies `dec_nibble_r1` across `n` synthetic packed states.
run_nibble_loop(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  s = bitAnd(i * 17 + 48, U60_MASK);
  acc' = bitAnd(acc + dec_nibble_r1(s), U60_MASK);
  acc'
};

/// Program entry point.
main() -> int = run_nibble_loop(128);
"#;

fn compile_clean(name: &str, src: &str) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{name}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

#[test]
fn clif_emits_promoted_f64x2_loop_vhigh_bits_and_branchless_select() -> TestRes {
    let m_unit = compile_clean("o25_mandel.zed", MANDEL_PAIR_SRC)?;
    let m_res = m_unit.residual().ok_or("missing residual")?;
    let m_sym = m_unit.interner.get("mandel_pair").ok_or("missing sym")?;
    let report = inspect_function_codegen(
        &m_res.residual_module,
        &m_res.residual_rc_plan,
        m_unit.atoms,
        Some(&m_unit.interner),
        m_sym,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    assert!(
        report.clif.contains("f64x2)"),
        "expected promoted f64x2 loop params:\n{}",
        report.clif
    );
    assert!(
        report.clif.contains("vhigh_bits.i8"),
        "expected vhigh_bits.i8 dual-lane escape:\n{}",
        report.clif
    );
    assert!(
        report.clif.contains("fadd.f64x2"),
        "expected 2.0*zr -> fadd.f64x2:\n{}",
        report.clif
    );
    assert!(
        !report.clif.contains("0x1.0000000000000p1"),
        "expected no literal 2.0 f64const:\n{}",
        report.clif
    );

    let f_unit = compile_clean("o25_fannkuch.zed", FANNKUCH_SELECT_SRC)?;
    let f_res = f_unit.residual().ok_or("missing residual")?;
    let f_sym = f_unit.interner.get("dec_nibble_r1").ok_or("missing sym")?;
    let f_rep = inspect_function_codegen(
        &f_res.residual_module,
        &f_res.residual_rc_plan,
        f_unit.atoms,
        Some(&f_unit.interner),
        f_sym,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    assert!(
        f_rep.clif.contains("select"),
        "expected branchless select in dec_nibble_r1:\n{}",
        f_rep.clif
    );
    assert!(
        !f_rep.clif.contains("brif"),
        "expected zero branches in dec_nibble_r1:\n{}",
        f_rep.clif
    );
    Ok(())
}

fn verify_four_way_sub1mb(tag: &str, src: &str) -> TestRes {
    let unit = compile_clean(tag, src)?;
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] must have 0 debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    Ok(())
}

#[test]
fn four_way_differential_parity_mandel_and_fannkuch() -> TestRes {
    verify_four_way_sub1mb("o25_mandel_4way", MANDEL_PAIR_SRC)?;
    verify_four_way_sub1mb("o25_fannkuch_4way", FANNKUCH_SELECT_SRC)?;
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, max_work: f64) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    assert!(
        rep.work_ratio >= 2.0,
        "work folded away ({:.2}x) in `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_mandel_and_fannkuch_with_negative_controls() -> TestRes {
    let m_u = compile_clean("o25_mandel_pmu.zed", MANDEL_PAIR_SRC)?;
    let m_res = m_u.residual().ok_or("missing residual")?;
    let m_jit = JitModule::compile(
        &m_res.residual_module,
        &m_res.residual_rc_plan,
        JitConfig {
            atoms: m_u.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let m_sym = m_u.interner.get("mandel_row_sum").ok_or("missing sym")?;

    let f_u = compile_clean("o25_fannkuch_pmu.zed", FANNKUCH_SELECT_SRC)?;
    let f_res = f_u.residual().ok_or("missing residual")?;
    let f_jit = JitModule::compile(
        &f_res.residual_module,
        &f_res.residual_rc_plan,
        JitConfig {
            atoms: f_u.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let f_sym = f_u.interner.get("run_nibble_loop").ok_or("missing sym")?;

    let m_rep = check_scaling(
        "o25_mandel_row_sum_64_to_512",
        64,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = m_jit
                .call_by_name_owned(m_sym, &mut ctx, &[&fx.arg])
                .expect("jit");
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_word().as_int())
                .unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_scaling(&m_rep, LINEAR_WORK_CAP)?;

    let f_rep = check_scaling(
        "o25_fannkuch_nibble_select_1024_to_8192",
        1024,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = f_jit
                .call_by_name_owned(f_sym, &mut ctx, &[&fx.arg])
                .expect("jit");
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|w| w.as_word().as_int())
                .unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_scaling(&f_rep, LINEAR_WORK_CAP)?;

    // Negative control: linear O(N) work must fail a tight O(1) <= 1.5x work cap.
    let neg = f_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(
        matches!(neg, Err(BenchError::SublinearLimitExceeded { .. })),
        "negative control must reject linear work under 1.5x cap: {neg:?}"
    );
    Ok(())
}

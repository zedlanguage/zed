//! Wave O15-C C-parity optimization differential parity, `live_objects() == 0`,
//! stripped AOT ELF (`< 1 MB`, `0` compiler symbols), `1x -> 8x` scaling
//! (`BytesExpectation::{ExpectZero, MustAllocate}`), and negative-control suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const CONTIFY_CHAIN_SRC: &str = r#"
step_p1(k: int, n: int, x: f64, y: f64) -> f64 =
  if k >= n { x + y } else {
    inv = 1.0 / (x * x + y * y + 1.0);
    step_p2(k, n, x + inv * 0.25, y + inv * 0.5)
  };

step_p2(k: int, n: int, x: f64, y: f64) -> f64 =
  step_p3(k, n, x * 0.99 + 0.01, y * 0.98 + 0.02);

step_p3(k: int, n: int, x: f64, y: f64) -> f64 =
  step_p1(k + 1, n, x, y);

main() -> f64 = step_p1(0, 200, 1.0, 2.0);
"#;

const FLAT_MAP_FREQ_COW_SRC: &str = r#"
freq_and_cow(n: int[1..=4096]) -> int {
  m0: Map(int, int) = Map();
  m1 = loop i {
    initial .m = m0;
    while i < n;
    k = i mod 17;
    cur = m[k] else #notFound -> 0;
    m' = m.set(k, cur + 1);
  }.m;
  snap = m1;
  m2 = snap.set(0, 999);
  old0 = m1[0] else #notFound -> -1;
  new0 = m2[0];
  sum = loop k {
    initial .acc = 0;
    while k < 17;
    v = m1[k] else #notFound -> 0;
    acc' = acc + v;
  }.acc;
  sum + old0 * 10 + new0
}
main() -> int = freq_and_cow(128);
"#;

const THETA_IV_FASTMOD_BOTHI64_SRC: &str = r#"
iv_fastmod_sum(n: int[1..=8192]) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    a = i mod 26;
    b = (i * 7 + 3) mod 100;
    c = bitAnd(i, 31) * 1024 + a;
    acc' = acc + a + b + (c mod 3808);
  }.acc
}
main() -> int = iv_fastmod_sum(256);
"#;

const SLP_NESTED_ELSE_HANDLE_SRC: &str = r#"
slp_nested_else(n: int[1..=64]) -> f64 {
  xs = loop i {
    initial .a: [f64] = [];
    initial .x = 0.5;
    while i < n * 4;
    a' = a.push(x);
    x' = x + 0.5;
  }.a;
  loop b {
    initial .s = 0.0;
    while b < n;
    v0 = xs[b * 4 + 0] else #outOfBounds -> 0.0;
    v1 = xs[b * 4 + 1] else #outOfBounds -> 0.0;
    v2 = xs[b * 4 + 2] else #outOfBounds -> 0.0;
    v3 = xs[b * 4 + 3] else #outOfBounds -> 0.0;
    s' = s + (v0 + v1) + (v2 + v3);
  }.s
}
main() -> f64 = slp_nested_else(16);
"#;

const BIGINT_OVERFLOW_NEG_CTRL_SRC: &str = r#"
overflow_check(x: int) -> int {
  big = x + 10;
  back = big - 10;
  prod = (x * 2) div 2;
  back - prod + 42
}
main() -> int = overflow_check(9223372036854775800);
"#;

const CRYPTOSAFE_NEG_CTRL_SRC: &str = r#"
@cryptosafe
ct_mix(n: int[1..=256]) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (bitAnd(i, 15) + 1);
  }.acc
}
main() -> int = ct_mix(64);
"#;

const FLAT_MAP_GROW_SCALE_SRC: &str = r#"
grow_map(n: int[1..=16384]) -> int {
  m0: Map(int, int) = Map();
  m1 = loop i {
    initial .m = m0;
    while i < n;
    m' = m.set(i, i + 1);
  }.m;
  m1[n - 1] else #notFound -> 0
}
main() -> int = grow_map(64);
"#;

fn run_four_way_and_aot(src: &str, tag: &str, expected: Option<i64>) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    if let Some(exp) = expected {
        assert_eq!(rep.kernel_canonical, format!("int:{exp}"));
    }
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let got_word = out.as_ref(&ctx.heap)?.as_word();
    if let Some(exp) = expected {
        assert_eq!(got_word.as_int(), Some(exp), "[{tag}] JIT result mismatch");
    }
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin: PathBuf =
        std::env::temp_dir().join(format!("zed_o15c_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    // Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "o15c_neg_expect_zero_fails_on_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn wave_o15c_four_way_parity_aot_and_zero_leaks() -> TestRes {
    run_four_way_and_aot(CONTIFY_CHAIN_SRC, "contify_chain", None)?;
    // freq_and_cow(128): 128 keys mod 17 => sum = 128, key 0 appears 8 times => 128 + 80 + 999 = 1207
    run_four_way_and_aot(FLAT_MAP_FREQ_COW_SRC, "flat_map_freq_cow", Some(1207))?;
    let expected_iv: i64 = (0..256i64)
        .map(|i| {
            let a = i % 26;
            let b = (i * 7 + 3) % 100;
            let c = (i & 31) * 1024 + a;
            a + b + (c % 3808)
        })
        .sum();
    run_four_way_and_aot(
        THETA_IV_FASTMOD_BOTHI64_SRC,
        "theta_iv_fastmod",
        Some(expected_iv),
    )?;
    // slp_nested_else(16): 64 elements 0.5..=32.0 => sum = 0.5 * 64 * 65 / 2 = 1040.0 => floor(*10) = 10400
    run_four_way_and_aot(SLP_NESTED_ELSE_HANDLE_SRC, "slp_nested_else", None)?;
    run_four_way_and_aot(BIGINT_OVERFLOW_NEG_CTRL_SRC, "bigint_overflow", Some(42))?;
    // Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "o15c_neg_expect_zero_fails_on_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn wave_o15c_contify_cryptosafe_and_ml_telemetry() -> TestRes {
    let unit = compile_source_with_mode(
        "contify_chain.zed",
        CONTIFY_CHAIN_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let rep = unit.middle_end.as_ref().ok_or("missing middle_end")?;
    assert!(
        rep.contify_sccs_fused >= 1 && rep.contify_scc_funcs_fused >= 3,
        "expected 3-phase chain contification, got {rep:?}"
    );
    // Step 9B ML planner telemetry is always populated cleanly on release MiddleEndReport.
    assert_eq!(rep.ml.quant_kernels, 0);
    assert_eq!(rep.ml.reduce_fusions, 0);
    assert_eq!(rep.ml.batch_lifts, 0);

    // @cryptosafe negative control: 4-way parity preserved and theta_iv_refine skips cryptosafe fns.
    let expected_ct: i64 = (0..64i64).map(|i| (i & 15) + 1).sum();
    run_four_way_and_aot(CRYPTOSAFE_NEG_CTRL_SRC, "cryptosafe_ct", Some(expected_ct))?;
    let ct_unit = compile_source_with_mode(
        "cryptosafe_ct.zed",
        CRYPTOSAFE_NEG_CTRL_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let ct_zir = &ct_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module;
    let iv_rep = zed_opt::refine_theta_iv_domains(&mut ct_zir.clone());
    assert_eq!(
        iv_rep?.facts_refined, 0,
        "cryptosafe function must be skipped by theta_iv_refine"
    );
    // Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "o15c_neg_expect_zero_fails_on_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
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

fn compile_jit_entry(
    src: &str,
    tag: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:
{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get(entry).ok_or("missing entry")?;
    Ok((jit, sym))
}

#[test]
fn wave_o15c_scaling_1x_to_8x_expect_zero_and_must_allocate() -> TestRes {
    let rep_zero = check_scaling(
        "o15c_flat_map_inc_steady_expect_zero",
        1024,
        5,
        |n| {
            let mut h = RtHeap::new();
            let mut m = h.alloc_flat_map_owned(&[]).expect("flat map");
            for k in 0..32i64 {
                m = h
                    .pmap_inc_or_insert_owned(m, &OwnedWord::int(k), 1)
                    .expect("seed");
            }
            RefCell::new((h, Some(m), n))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (h, m_slot, n) = &mut *guard;
            let mut m = m_slot.take().expect("map");
            for i in 0..*n {
                m = h
                    .pmap_inc_or_insert_owned(m, &OwnedWord::int((i & 31) as i64), 1)
                    .expect("inc");
            }
            let bits = m.payload_bits();
            *m_slot = Some(m);
            black_box(bits)
        },
    )?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_zero.work_ratio <= LINEAR_WORK_CAP,
        "ExpectZero work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep_zero.work_ratio
    );

    let (jit_map, sym_map) =
        compile_jit_entry(FLAT_MAP_GROW_SCALE_SRC, "scale_flat_map_grow", "grow_map")?;
    let rep_alloc = check_scaling(
        "o15c_flat_map_must_allocate",
        256,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit_map
                .call_by_name_owned(sym_map, &mut ctx, &[&fx.arg])
                .expect("jit map");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v as u64)
        },
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_alloc.work_ratio <= LINEAR_WORK_CAP,
        "MustAllocate work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep_alloc.work_ratio
    );
    // Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "o15c_neg_expect_zero_fails_on_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

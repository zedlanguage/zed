//! Differential 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `live_objects() == 0`, `@cryptosafe` fail-closed verification, and `zed-benchkit` hardware-PMU
//! `1x -> 8x` scaling + negative controls for the C-parity optimizations (`theta_acc_refine`,
//! `theta_arr_refine`, `ssa_theta_fast_loop`, `ssa_min_reassoc`, inline flat seed stores).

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
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Unannotated `loops_u`-style accumulator loop exercising `theta_acc_refine`.
const LOOPS_ACC_SRC: &str = r#"
loops_acc(n: int[1..=2000], u: int[1..=100]) -> int {
  a = loop i {
    initial .out: [int] = [];
    while i < n;
    s = loop j {
      initial acc = 0;
      while j < n;
      acc' = acc + (i + j) mod u;
      acc'
    };
    out' = out.push(s);
  }.out;
  loop k {
    initial total = 0;
    while k < a.len;
    v = a[k] else #outOfBounds -> 0;
    total' = total + v;
    total'
  }
}
main() -> int = loops_acc(32, 13);
"#;

/// Unannotated 2-row Levenshtein DP exercising `theta_arr_refine`, `theta_acc_refine`,
/// `ssa_theta_fast_loop`, `ssa_min_reassoc`, and inline flat seed stores.
const UNANNOTATED_LEV_SRC: &str = r#"
lev_pair(a: [int], b: [int]) -> int {
  m = a.len;
  n = b.len;
  if m == 0 { n } else if n == 0 { m } else {
    init_row = loop j {
      initial .row: [int] = [];
      while j <= n;
      row' = row.push(j);
    }.row;
    final_row = loop i {
      initial .row: [int] = init_row;
      while i < m;
      ai = a[i] else #outOfBounds -> 0;
      next = loop j {
        initial .out: [int] = [i + 1];
        initial .left: int = i + 1;
        while j < n;
        bj = b[j] else #outOfBounds -> 0;
        cost = if ai == bj then 0 else 1;
        diag = row[j] else #outOfBounds -> 0;
        up = row[j + 1] else #outOfBounds -> 0;
        v = min(min(up + 1, left + 1), diag + cost);
        left' = v;
        out' = out.push(v);
      };
      row' = next.out;
    }.row;
    final_row[n] else #outOfBounds -> 0
  }
}
main() -> int = lev_pair([1, 2, 3, 4, 2, 1, 3, 2], [1, 3, 2, 4, 4, 1, 2, 3]);
"#;

/// Float seeded array-builder loop exercising `ARRAY_PREALLOC_FLAT_F64` inline seed stores
/// and preheader-unswitched fast-loop array reads/pushes.
const FLAT_F64_SEED_SRC: &str = r#"
f64_seed_scan(n: int[1..=256]) -> int {
  xs = loop i {
    initial .a: [f64] = [0.5, 1.5];
    while i < n;
    a' = a.push(1.0);
  }.a;
  ys = loop j {
    initial .b: [f64] = [2.0];
    while j < n;
    v = xs[j] else #outOfBounds -> 0.0;
    u = xs[j + 1] else #outOfBounds -> 0.0;
    b' = b.push(v + u);
  }.b;
  ys.len
}
main() -> int = f64_seed_scan(40);
"#;

/// `@cryptosafe` negative control: must fail closed in `theta_iv_refine` and fast-loop versioning.
const CRYPTOSAFE_GUARD_SRC: &str = r#"
@cryptosafe
ct_loop(n: int[1..=64]) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (i mod 7);
  }.acc
}
main() -> int = ct_loop(32);
"#;

/// Scalable single-row DP kernel for `1x -> 8x` PMU scaling verification.
const SCALING_DP_SRC: &str = r#"
dp_row(n: int[1..=65536]) -> int {
  row = loop j {
    initial .r: [int] = [];
    while j <= n;
    r' = r.push(j);
  }.r;
  next = loop j {
    initial .out: [int] = [1];
    initial .left: int = 1;
    while j < n;
    diag = row[j] else #outOfBounds -> 0;
    up = row[j + 1] else #outOfBounds -> 0;
    v = min(min(up + 1, left + 1), diag + (j mod 2));
    left' = v;
    out' = out.push(v);
  };
  next.out[n] else #outOfBounds -> 0
}
main() -> int = dp_row(16);
"#;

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

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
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
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin: PathBuf =
        std::env::temp_dir().join(format!("zed_bd_cparity_{tag}_{}_{seq}", std::process::id()));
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
    Ok(())
}

#[test]
fn bddicken_cparity_four_way_and_cryptosafe_controls() -> TestRes {
    let expected_loops: i64 = (0..32i64)
        .map(|i| (0..32i64).map(|j| (i + j) % 13).sum::<i64>())
        .sum();
    run_four_way_and_aot(LOOPS_ACC_SRC, "loops_acc", expected_loops)?;
    run_four_way_and_aot(UNANNOTATED_LEV_SRC, "unannotated_lev", 5)?;
    run_four_way_and_aot(FLAT_F64_SEED_SRC, "flat_f64_seed", 41)?;

    let expected_ct: i64 = (0..32i64).map(|i| i % 7).sum();
    run_four_way_and_aot(CRYPTOSAFE_GUARD_SRC, "cryptosafe_guard", expected_ct)?;
    let ct_unit = compile_source_with_mode(
        "cryptosafe_guard.zed",
        CRYPTOSAFE_GUARD_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let ct_zir = &ct_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module;
    let iv_rep = zed_opt::refine_theta_iv_domains(&mut ct_zir.clone())?;
    assert_eq!(
        iv_rep.facts_refined, 0,
        "@cryptosafe function must not be refined by theta_iv_refine"
    );
    Ok(())
}

#[test]
fn bddicken_cparity_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "scaling_dp.zed",
        SCALING_DP_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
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
    let dp_sym = unit.interner.get("dp_row").ok_or("missing dp_row")?;

    // 1x -> 8x linear scaling of unswitched fast-loop DP row execution (N = 2048 -> 16384).
    let report = check_scaling(
        "bddicken_fast_loop_dp_row_linear",
        2048,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_by_name_owned(dp_sym, &mut ctx, &[&fx.arg])
                .expect("dp_row call");
            let val = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        report.work_ratio <= LINEAR_WORK_CAP,
        "fast-loop DP work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        report.work_ratio
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;

    // Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "bddicken_neg_expect_zero_fails_on_alloc",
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

    // Negative control: O(n^2) closure must fail O(n) Linear work ratio check.
    let neg_quad = check_scaling(
        "bddicken_neg_quadratic_fails_linear",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    )?;
    assert!(
        neg_quad
            .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err()
    );
    Ok(())
}

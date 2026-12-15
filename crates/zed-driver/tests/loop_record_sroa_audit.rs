//! Differential 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `live_objects() == 0`, `@cryptosafe` fail-closed verification, residual ZIR negative controls,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling for `loop_record_sroa` and
//! `interproc_arr_domain`.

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
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Nested non-escaping multi-field loop-result records (pure scalar state).
const SROA_NESTED_SRC: &str = r#"
nested_sroa(n: int[1..=8192]) -> int {
  outer = loop i {
    initial .acc: int = 0;
    initial .cnt: int = 0;
    while i < n;
    inner = loop j {
      initial .s: int = i;
      initial .t: int = 1;
      while j < 4;
      s' = s + j;
      t' = t + 1;
    };
    acc' = acc + inner.s;
    cnt' = cnt + inner.t;
  };
  outer.acc + outer.cnt
}
main() -> int = nested_sroa(64);
"#;

/// Gamma-wrapped loop-result record where only projected fields are live.
const GAMMA_LOOP_REC_SRC: &str = r#"
choose_loop(flag: bool, n: int[1..=256]) -> int {
  res = if flag {
    loop i {
      initial .a: int = 1;
      initial .b: int = 2;
      while i < n;
      a' = a + i;
      b' = b + 3;
    }
  } else {
    loop i {
      initial .a: int = 10;
      initial .b: int = 20;
      while i < n;
      a' = a + 2;
      b' = b + i;
    }
  };
  res.a + res.b
}
main() -> int = choose_loop(true, 16) + choose_loop(false, 16);
"#;

/// Escaping loop-result record (returned to caller) + COW array field.
const ESCAPING_COW_REC_SRC: &str = r#"
make_rec(n: int[1..=64]) -> { sum: int, xs: [int] } {
  loop i {
    initial .sum: int = 0;
    initial .xs: [int] = [];
    while i < n;
    sum' = sum + i;
    xs' = xs.push(i);
  }
}
main() -> int {
  r = make_rec(12);
  r.sum + r.xs.len + (r.xs[11] else #outOfBounds -> 0)
}
"#;

/// Interprocedural `[[int]]` producer -> closed-world local consumer with `else` handling.
const INTERPROC_MAT_SRC: &str = r#"
local make_rows(n: int[1..=2048]) -> [[int]] {
  loop i {
    initial .rows: [[int]] = [];
    while i < n;
    r = loop j {
      initial .row: [int] = [];
      while j < 4;
      row' = row.push((i + j) mod 17);
    }.row;
    rows' = rows.push(r);
  }.rows
}
local sum_rows(mat: [[int]]) -> int {
  empty_row: [int] = [];
  loop i {
    initial .acc: int = 0;
    while i < mat.len;
    row = mat[i] else #outOfBounds -> empty_row;
    s = loop j {
      initial .t: int = 0;
      while j < row.len;
      v = row[j] else #outOfBounds -> 0;
      t' = t + v;
    }.t;
    acc' = acc + s;
  }.acc
}
run_mat(n: int[1..=2048]) -> int {
  m = make_rows(n);
  sum_rows(m)
}
main() -> int = run_mat(24);
"#;

/// `@cryptosafe` function must skip both `loop_record_sroa` and `interproc_arr_domain`.
const CRYPTO_REC_SRC: &str = r#"
@cryptosafe
secret_fold(n: int[1..=32]) -> int {
  r = loop i {
    initial .acc: int = 3;
    initial .k: int = 1;
    while i < n;
    acc' = acc + k;
    k' = k + 2;
  };
  r.acc + r.k
}
main() -> int = secret_fold(10);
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
        std::env::temp_dir().join(format!("zed_sroa_audit_{tag}_{}_{seq}", std::process::id()));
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

fn count_record_ops(zir: &zed_zir::ZirModule) -> (usize, usize) {
    let (mut makes, mut gets) = (0usize, 0usize);
    for (_, node) in zir.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Prim(PrimOp::RecordMake) => makes += 1,
            NodeKind::Prim(PrimOp::RecordGet(_)) => gets += 1,
            _ => {}
        }
    }
    (makes, gets)
}

#[test]
fn differential_4way_parity_and_stripped_elf_audit() -> TestRes {
    run_four_way_and_aot(SROA_NESTED_SRC, "sroa_nested", 2720)?;
    run_four_way_and_aot(GAMMA_LOOP_REC_SRC, "gamma_loop_rec", 353)?;
    run_four_way_and_aot(ESCAPING_COW_REC_SRC, "escaping_cow_rec", 89)?;

    let expected_mat: i64 = (0..24)
        .flat_map(|i| (0..4).map(move |j| (i + j) % 17))
        .sum();
    run_four_way_and_aot(INTERPROC_MAT_SRC, "interproc_mat", expected_mat)?;
    run_four_way_and_aot(CRYPTO_REC_SRC, "crypto_rec", 124)?;
    Ok(())
}

#[test]
fn residual_zir_negative_controls_and_cryptosafe_guard() -> TestRes {
    let cfg = CompileConfig::at(MiddleEndLevel::Release);

    let out_nested = compile_source_with_mode("sroa_nested.zed", SROA_NESTED_SRC, cfg, DotAssign)?;
    let zir_nested = &out_nested
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module;
    assert_eq!(
        count_record_ops(zir_nested),
        (0, 0),
        "expected 0 RecordMake/RecordGet after SROA"
    );

    let out_gamma =
        compile_source_with_mode("gamma_loop_rec.zed", GAMMA_LOOP_REC_SRC, cfg, DotAssign)?;
    let zir_gamma = &out_gamma
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module;
    assert_eq!(
        count_record_ops(zir_gamma),
        (0, 0),
        "expected 0 RecordMake/RecordGet after Gamma SROA"
    );

    let out_crypto = compile_source_with_mode("crypto_rec.zed", CRYPTO_REC_SRC, cfg, DotAssign)?;
    let zir_crypto = &out_crypto
        .residual()
        .ok_or("missing residual ZIR")?
        .residual_module;
    let (cmakes, cgets) = count_record_ops(zir_crypto);
    assert!(
        cmakes >= 1 && cgets >= 2,
        "expected @cryptosafe record ops preserved, got ({cmakes}, {cgets})"
    );
    // Verify pre-populated DDG ranks are re-emitted cleanly when rec_dp lowers a function.
    let dp_src = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\nacc(n: int[0..=16]) -> int = (loop i { initial .s: int = 0; while i < n; s' = s + i; }).s;\nmain() -> int = fib(10) + acc(8);\n";
    let dp_unit = compile_source_with_mode(
        "dp_ddg.zed",
        dp_src,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let mut dp_mod = dp_unit
        .residual()
        .ok_or("missing dp residual")?
        .residual_module
        .clone();
    let _ = zed_driver::emit_module_ddg_ranks(&mut dp_mod, &dp_unit.interner)?;
    let dp_opt = zed_driver::middle_end::optimize_residual(
        &dp_mod,
        &dp_unit.interner,
        MiddleEndLevel::Release,
    )?;
    assert!(dp_opt.1.rec_dp_lowered >= 1);
    struct FailWriter(usize);
    impl std::fmt::Write for FailWriter {
        fn write_str(&mut self, _: &str) -> std::fmt::Result {
            if self.0 == 0 {
                Err(std::fmt::Error)
            } else {
                self.0 -= 1;
                Ok(())
            }
        }
    }
    for budget in 0..160 {
        let _ = std::fmt::write(&mut FailWriter(budget), format_args!("{}", dp_opt.1));
    }
    Ok(())
}

#[test]
fn pmu_scaling_and_zero_record_alloc_negative_control() -> TestRes {
    // 1. Non-escaping nested loop-result records: 0 heap bytes & linear 1x -> 8x PMU scaling.
    let unit_sroa = compile_source_with_mode(
        "sroa_nested.zed",
        SROA_NESTED_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res_sroa = unit_sroa.residual().ok_or("missing residual")?;
    let jit_sroa = JitModule::compile(
        &res_sroa.residual_module,
        &res_sroa.residual_rc_plan,
        JitConfig {
            atoms: unit_sroa.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym_sroa = unit_sroa
        .interner
        .get("nested_sroa")
        .ok_or("missing nested_sroa")?;
    let rep_sroa = check_scaling(
        "loop_record_sroa_zero_alloc",
        512,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit_sroa
                .call_by_name_owned(sym_sroa, &mut ctx, &[&fx.arg])
                .expect("nested_sroa call");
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
    rep_sroa.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep_sroa.work_ratio <= LINEAR_WORK_CAP,
        "SROA nested loop work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep_sroa.work_ratio
    );
    rep_sroa.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. Interprocedural [[int]] matrix workload: allocates rows & scales linearly 1x -> 8x.
    let unit_mat = compile_source_with_mode(
        "interproc_mat.zed",
        INTERPROC_MAT_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let res_mat = unit_mat.residual().ok_or("missing residual")?;
    let jit_mat = JitModule::compile(
        &res_mat.residual_module,
        &res_mat.residual_rc_plan,
        JitConfig {
            atoms: unit_mat.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym_mat = unit_mat.interner.get("run_mat").ok_or("missing run_mat")?;
    let rep_mat = check_scaling(
        "interproc_arr_domain_mat_scaling",
        128,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit_mat
                .call_by_name_owned(sym_mat, &mut ctx, &[&fx.arg])
                .expect("run_mat call");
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
    rep_mat.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep_mat.work_ratio <= LINEAR_WORK_CAP,
        "interproc mat work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep_mat.work_ratio
    );
    rep_mat.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. Negative control: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "sroa_neg_expect_zero_fails_on_alloc",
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

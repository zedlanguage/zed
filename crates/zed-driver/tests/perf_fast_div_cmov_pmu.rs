//! End-to-end 4-way differential parity, `< 1 MB` stripped AOT ELF audit,
//! CLIF instruction verification, and Core-0 Hardware-PMU `1x -> 8x` scaling
//! suite for Lemire `fastmod` / constant-divisor Euclidean `div`/`mod`,
//! unboxed small-int ops, and branchless `CMOV` (`select`) lowering.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const DIV_MOD_PARITY_SRC: &str = r#"
check_signed() -> int {
  a = (-7 div 3) == -3;
  b = (-7 mod 3) == 2;
  c = (-1 mod 251) == 250;
  d = (-1000 div 1000) == -1;
  e = (-1001 div 1000) == -2;
  f = (0 div 7) == 0 && (0 mod 7) == 0;
  g = (123456789 div 10) == 12345678 && (123456789 mod 10) == 9;
  h = (123456789 div 65537) == 1883 && (123456789 mod 65537) == 50618;
  i = (4099 div 16) == 256 && (4099 mod 16) == 3;
  j = (-7 div -3) == 3 && (-100 div -10) == 10;
  k = (999 div 12) == 83 && (999 mod 12) == 3 && (999 mod 100) == 99;
  m = (-9223372036854775808 div 2) == -4611686018427387904;
  n = (-9223372036854775808 mod 16) == 0;
  p = (9223372036854775807 div 5) == 1844674407370955161;
  q = (9223372036854775807 mod 5) == 2;
  r = (-9223372036854775808 div -1) == 9223372036854775808;
  z = (7 div 0) is #divByZero && (7 mod 0) is #divByZero;
  if a && b && c && d && e && f && g && h && i && j && k && m && n && p && q && r && z then 1 else 0
}

main() -> int = check_signed();
"#;

const DIV_MOD_LOOP_SRC: &str = r#"
divmod_hot(n: int[0..=100000]) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    x = i * 37 + 13;
    q10 = x div 10;
    r251 = x mod 251;
    r16 = x mod 16;
    r1000 = x mod 1000;
    r65537 = x mod 65537;
    acc' = (acc + q10 + r251 + r16 + r1000 + r65537) mod 1000000000;
  }.acc
}

main() -> int = divmod_hot(32);
"#;

const CMOV_DP_SRC: &str = r#"
@cryptosafe
cs_clamp(
  x: int[-1000000..=1000000],
  lo: int[-1000000..=1000000],
  hi: int[-1000000..=1000000],
) -> int {
  if x < lo then lo else if x > hi then hi else x
}

boxed_zero_floor(x: int) -> int = if x < 0 then 0 else x;

dp_cmov_loop(n: int[0..=100000]) -> int {
  res = loop i {
    initial .best = 0;
    initial .cur = 0;
    while i < n;
    v = ((i * 73 + 19) mod 199) - 99;
    next_cur = if cur + v > v then cur + v else v;
    clamped = if next_cur < -500 then -500 else if next_cur > 500 then 500 else next_cur;
    cur' = clamped;
    best' = if clamped > best then clamped else best;
  };
  res.best + cs_clamp(-42, 0, 100) + cs_clamp(250, 0, 100) + boxed_zero_floor(-5) + boxed_zero_floor(7)
}

main() -> int = dp_cmov_loop(32);
"#;

struct CompiledFn {
    jit: JitModule,
    interner: Interner,
}

impl CompiledFn {
    fn build(
        tag: &str,
        src: &str,
        level: MiddleEndLevel,
        opt_level: OptLevel,
    ) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing function `{name}`").into())
    }

    fn call_i64(&self, ctx: &mut RtContext, sym: SymId, n: usize) -> i64 {
        let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
        let mut err_msg: Option<String> = None;
        let mut val = 0i64;
        match self.jit.call_by_name_owned(sym, ctx, &[&arg]) {
            Ok(out) => {
                match out.as_ref(&ctx.heap).ok().and_then(|w| w.as_int()) {
                    Some(v) => val = v,
                    None => err_msg = Some("expected i64 JIT result".to_owned()),
                }
                if let Err(e) = ctx.heap.release(out) {
                    err_msg = Some(e.to_string());
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        }
        assert_eq!(err_msg, None, "JIT call failed");
        assert_eq!(ctx.heap.live_objects(), 0, "live_objects leak after call");
        val
    }
}

fn assert_4way_and_stripped_elf(name: &str, src: &str, expected: &str) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, expected, "{name} kernel mismatch");
    assert_eq!(
        report.jit_pre_pe_canonical, expected,
        "{name} pre-PE mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "{name} post-PE mismatch"
    );

    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let out = std::env::temp_dir().join(format!("zed_{name}_aot_elf"));
    let mut cfg = BuildConfig::new(&out);
    cfg.opt_level = OptLevel::Speed;
    cfg.strip = true;
    let _build = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&out)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{name} non-zero debug_bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{name} non-empty RPATH"
    );

    let run = std::process::Command::new(&out).output()?;
    let _ = fs::remove_file(&out);
    assert!(run.status.success(), "{name} AOT binary exited non-zero");
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
    assert_eq!(stdout, expected, "{name} AOT stdout mismatch");
    eprintln!(
        "[perf_fast_div_cmov_4way] {name}: 4-way={expected}, stripped_elf={} B (< 1 MB), debug=0",
        audit.total_bytes
    );
    Ok(())
}

#[test]
fn fast_div_mod_4way_parity_clif_and_stripped_elf() -> TestRes {
    assert_4way_and_stripped_elf("fast_div_mod_signed_edge", DIV_MOD_PARITY_SRC, "int:1")?;

    let mut unit = compile_source_with_mode(
        "divmod_clif",
        DIV_MOD_LOOP_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    let hot = inspected
        .iter()
        .find(|f| f.name.contains("divmod_hot"))
        .ok_or("missing divmod_hot")?;
    assert!(
        !hot.clif.contains("sdiv ") && !hot.clif.contains("srem "),
        "unexpected sdiv/srem in constant-divisor divmod_hot CLIF:\n{}",
        hot.clif
    );
    assert!(
        !hot.clif.contains("int_divmod"),
        "unexpected C-ABI int_divmod in divmod_hot CLIF:\n{}",
        hot.clif
    );
    assert!(
        hot.clif.contains("umulhi "),
        "expected Lemire/Granlund-Montgomery umulhi in divmod_hot CLIF:\n{}",
        hot.clif
    );
    eprintln!("[perf_fast_div_clif] divmod_hot: 0 sdiv, 0 srem, 0 int_divmod, umulhi verified");
    Ok(())
}

#[test]
fn fast_div_mod_pmu_1x_to_8x_expect_zero() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fast = CompiledFn::build(
        "divmod_fast",
        DIV_MOD_LOOP_SRC,
        MiddleEndLevel::Release,
        OptLevel::Speed,
    )?;
    let off = CompiledFn::build(
        "divmod_off",
        DIV_MOD_LOOP_SRC,
        MiddleEndLevel::Off,
        OptLevel::Speed,
    )?;
    let (s_fast, s_off) = (fast.sym("divmod_hot")?, off.sym("divmod_hot")?);

    assert_eq!(
        fast.call_i64(&mut ctx, s_fast, 256),
        off.call_i64(&mut ctx, s_off, 256)
    );

    let rep_off = check_scaling(
        "fast_div_mod_off_256_to_2048",
        256,
        5,
        |n| n,
        |&n| black_box(off.call_i64(&mut ctx, s_off, n)),
    )?;
    let rep = check_scaling(
        "fast_div_mod_256_to_2048",
        256,
        5,
        |n| n,
        |&n| black_box(fast.call_i64(&mut ctx, s_fast, n)),
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    eprintln!(
        "[perf_fast_div_pmu] metric={:?} work={:.2}x ({}->{}) off_2048={} speedup={:.2}x bytes=0B",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep_off.work_large,
        rep_off.work_large as f64 / rep.work_large.max(1) as f64
    );
    assert!(
        rep.work_large < rep_off.work_large,
        "expected Release ({}) < Off ({}) retired insns",
        rep.work_large,
        rep_off.work_large
    );
    Ok(())
}

#[test]
fn branchless_cmov_select_4way_parity_clif_and_stripped_elf() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fast = CompiledFn::build(
        "cmov_fast",
        CMOV_DP_SRC,
        MiddleEndLevel::Release,
        OptLevel::Speed,
    )?;
    let sym = fast.sym("dp_cmov_loop")?;
    let expected = format!("int:{}", fast.call_i64(&mut ctx, sym, 32));
    assert_4way_and_stripped_elf("branchless_cmov_dp", CMOV_DP_SRC, &expected)?;

    let mut unit = compile_source_with_mode(
        "cmov_clif",
        CMOV_DP_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    for target in ["cs_clamp", "boxed_zero_floor", "dp_cmov_loop"] {
        let f = inspected
            .iter()
            .find(|x| x.name.contains(target))
            .ok_or_else(|| format!("missing {target}"))?;
        assert!(
            f.clif.contains("select ") || f.clif.contains("select."),
            "expected branchless `select ` in {target} CLIF:\n{}",
            f.clif
        );
    }
    eprintln!("[perf_cmov_clif] cs_clamp, boxed_zero_floor, dp_cmov_loop all emit `select`");
    Ok(())
}

#[test]
fn branchless_cmov_dp_pmu_1x_to_8x_expect_zero_and_neg_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fast = CompiledFn::build(
        "cmov_fast",
        CMOV_DP_SRC,
        MiddleEndLevel::Release,
        OptLevel::Speed,
    )?;
    let off = CompiledFn::build(
        "cmov_off",
        CMOV_DP_SRC,
        MiddleEndLevel::Off,
        OptLevel::Speed,
    )?;
    let (s_fast, s_off) = (fast.sym("dp_cmov_loop")?, off.sym("dp_cmov_loop")?);

    let rep_off = check_scaling(
        "branchless_cmov_dp_off_256_to_2048",
        256,
        5,
        |n| n,
        |&n| black_box(off.call_i64(&mut ctx, s_off, n)),
    )?;
    let rep = check_scaling(
        "branchless_cmov_dp_256_to_2048",
        256,
        5,
        |n| n,
        |&n| black_box(fast.call_i64(&mut ctx, s_fast, n)),
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    eprintln!(
        "[perf_cmov_pmu] metric={:?} work={:.2}x ({}->{}) off_2048={} speedup={:.2}x bytes=0B",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep_off.work_large,
        rep_off.work_large as f64 / rep.work_large.max(1) as f64
    );
    assert!(
        rep.work_large < rep_off.work_large,
        "expected Release ({}) < Off ({}) retired insns",
        rep.work_large,
        rep_off.work_large
    );

    // Negative control 1: quadratic work MUST fail with WorkLimitExceeded.
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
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
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for quadratic workload, got {quad:?}"
    );

    // Negative control 2: heap allocation MUST fail with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

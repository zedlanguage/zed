//! Wave O26 (`json_escape_scan` + `bddicken_*` + `RopeConcat` stack-slot LICM +
//! `SmallBytes` inline extraction + `RemBoundedId` / `Word`-const `FastDiv`)
//! 4-way differential parity, stripped AOT ELF (`< 1 MB`, `0` compiler symbols),
//! `live_objects() == 0`, negative controls, and `1x -> 8x` hardware-PMU scaling.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    black_box, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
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

/// Dynamic `RopeConcat` (< 512B) scanned `reps` times in a `Theta` loop (zero-alloc stack flatten).
const ROPE_CONCAT_LICM_SRC: &str = r#"
scan_rope(s: Utf8String, reps: int[1..=65536]) -> int {
  n = s.byte_len;
  loop r {
    initial .acc = 0;
    while r < reps;
    inner = loop i {
      initial .sum = 0;
      while i < n;
      b = s.byte_at(i) else #outOfBounds -> 0;
      sum' = sum + b;
    }.sum;
    acc' = acc + inner;
  }.acc
}

make_rope() -> Utf8String = "alpha-" ++ "beta-heap-leaf-segment-" ++ "gamma";

build_and_scan(reps: int[1..=65536]) -> int {
  s = make_rope();
  scan_rope(s, reps) + s.byte_len
}

main() -> int = build_and_scan(16);
"#;

/// `SmallBytes` (`<= 14B` register-only extraction) and heap `BytesSlice` (`> 14B`),
/// plus `#outOfBounds` negative controls.
const SMALL_BYTES_AND_SLICE_SRC: &str = r#"
sum_bytes(bs: Bytes, limit: int[1..=64]) -> int = loop i {
  initial .acc = 0;
  while i < limit;
  v = bs[i] else #outOfBounds -> 7;
  acc' = acc + v;
}.acc + bs.len;

main() -> int {
  sm = Bytes(97, 98, 99, 100, 101, 102, 48, 49, 50, 51, 52, 53);
  lg = sm ++ sm ++ sm;
  sum_bytes(sm, 15) + sum_bytes(lg, 40)
}
"#;

/// `Word`-const identity/zero/FastDiv (`+ 0`, `- 0`, `* 1`, `* 0`, `div 1`, `mod 1`,
/// `div 7`, `div -7`, `mod 7`), `RemBoundedId`, oversized `RopeConcat` (> 512B) fallback,
/// and `BigInt` non-`tag::INT` cold fallback negative controls.
const WORD_CONST_AND_NEGATIVES_SRC: &str = r#"
word_ops(w: int, bounded: int[0..=6]) -> int {
  a = (w + 0) + (0 + w) + (w - 0) + (w * 1) + (1 * w) + (w * 0) + (w div 1) + (w mod 1);
  b = (w div 7) + (w div -7) + (w mod 7);
  c = (bounded div 10) + (bounded mod 10);
  a + b + c
}

oversized_rope_scan() -> int {
  chunk = "0123456789abcdef0123456789abcdef";
  s64 = chunk ++ chunk;
  s128 = s64 ++ s64;
  s256 = s128 ++ s128;
  s576 = s256 ++ s256 ++ s64;
  loop i {
    initial .acc = 0;
    while i < 16;
    b = s576.byte_at(i * 35) else #outOfBounds -> 1;
    acc' = acc + b;
  }.acc + s576.byte_len
}

main() -> int {
  big = 1000000000000000000000000;
  big_ok = if (big + 0) == big && (big * 1) == big && (big * 0) == 0 && (big mod 7) == 1 {
    100
  } else {
    0
  };
  word_ops(-23, 5) + oversized_rope_scan() + big_ok
}
"#;

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let expected_canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected_canon);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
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
    let got = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(got, expected, "[{tag}] JIT result mismatch");
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin: PathBuf =
        std::env::temp_dir().join(format!("zed_o26_{tag}_{}_{seq}", std::process::id()));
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
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

#[test]
fn wave_o26_four_way_parity_aot_and_zero_leaks() -> TestRes {
    let rope_s = "alpha-beta-heap-leaf-segment-gamma";
    let rope_exp: i64 = rope_s.bytes().map(i64::from).sum::<i64>() * 16 + rope_s.len() as i64;
    run_four_way_and_aot(ROPE_CONCAT_LICM_SRC, "rope_concat_licm", rope_exp)?;

    let sm = b"abcdef012345";
    let lg = b"abcdef012345abcdef012345abcdef012345";
    let sm_sum: i64 = sm.iter().map(|&b| i64::from(b)).sum::<i64>() + 3 * 7 + sm.len() as i64;
    let lg_sum: i64 = lg.iter().map(|&b| i64::from(b)).sum::<i64>() + 4 * 7 + lg.len() as i64;
    run_four_way_and_aot(
        SMALL_BYTES_AND_SLICE_SRC,
        "small_bytes_fast",
        sm_sum + lg_sum,
    )?;

    // word_ops(-23, 5) = 6*(-23) + (-4 + 4 + 5) + (0 + 5) = -128
    let s576 = "0123456789abcdef0123456789abcdef".repeat(18);
    let over_sum: i64 = (0..16)
        .map(|i| i64::from(s576.as_bytes()[i * 35]))
        .sum::<i64>()
        + 576;
    run_four_way_and_aot(
        WORD_CONST_AND_NEGATIVES_SRC,
        "word_const_and_neg",
        -128 + over_sum + 100,
    )?;
    Ok(())
}

struct RopeScaleFixture {
    ctx: RefCell<RtContext>,
    rope: Option<OwnedWord>,
    reps: OwnedWord,
}

impl Drop for RopeScaleFixture {
    fn drop(&mut self) {
        if let Some(r) = self.rope.take() {
            let _ = self.ctx.get_mut().heap.release(r);
        }
        assert_eq!(
            self.ctx.get_mut().heap.live_objects(),
            0,
            "RopeScaleFixture leak"
        );
    }
}

#[test]
fn wave_o26_rope_concat_licm_scales_linearly_1x_to_8x_with_pmu() -> TestRes {
    let unit = compile_source_with_mode(
        "o26_rope_scale",
        ROPE_CONCAT_LICM_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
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
    let make_sym = unit.interner.get("make_rope").ok_or("missing make_rope")?;
    let scan_sym = unit.interner.get("scan_rope").ok_or("missing scan_rope")?;

    let rep = check_scaling(
        "wave_o26_rope_concat_licm_1x_to_8x",
        512,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let rope = jit
                .call_by_name_owned(make_sym, &mut ctx, &[])
                .expect("make_rope");
            RopeScaleFixture {
                ctx: RefCell::new(ctx),
                rope: Some(rope),
                reps: OwnedWord::int(n as i64),
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let rope = fx.rope.as_ref().expect("rope");
            let out = jit
                .call_by_name_owned(scan_sym, &mut ctx, &[rope, &fx.reps])
                .expect("scan_rope call");
            let v = out
                .as_ref(&ctx.heap)
                .expect("ref")
                .as_word()
                .as_int()
                .expect("int");
            ctx.heap.release(out).expect("release");
            black_box(v as u64)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    Ok(())
}

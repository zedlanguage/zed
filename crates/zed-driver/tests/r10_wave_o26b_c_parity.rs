//! Wave O26b (`Tier-0` static-syscall ELF for pure ASCII `Utf8String`/`f64`/`BigInt`,
//! `Bytes` preheader LICM, and 16-byte `I8X16` SIMD `RopeConcat` stack-flatten copy):
//! 4-way differential parity, stripped AOT ELF (`<= 536 B` Tier-0 / `< 1 MB` full),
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

/// `bddicken_hello_world` CLI program (`<= 536 B` Tier-0 static-syscall ELF).
const HELLO_WORLD_CLI_SRC: &str = r#"
main(m: MainArgs) {
  m.stdout <- "Hello, World!\n";
}
"#;

/// Pure zero-arg ASCII `Utf8String` return (`Tier-0` `PrintResult` static-syscall ELF).
const PURE_ASCII_STR_SRC: &str = r#"
main() -> Utf8String = "Hello, World!";
"#;

/// Pure zero-arg `f64` return (`Tier-0` `PrintResult` static-syscall ELF).
const PURE_F64_SRC: &str = r#"
main() -> f64 = 1.5;
"#;

/// Negative control: non-ASCII UTF-8 string falls back cleanly to standard AOT.
const NON_ASCII_STR_SRC: &str = "main() -> Utf8String = \"caf\u{00e9}\";\n";

/// Loop-invariant `Bytes` (`SmallBytes` <= 14B + `BytesSlice` > 14B) scanned in `Theta` loops
/// with `#outOfBounds` negative controls.
const BYTES_LICM_SCAN_SRC: &str = r#"
scan_bytes_reps(bs: Bytes, reps: int[1..=65536]) -> int {
  n = bs.len;
  loop r {
    initial .acc = 0;
    while r < reps;
    inner = loop i {
      initial .sum = 0;
      while i < n;
      b = bs[i] else #outOfBounds -> 0;
      sum' = sum + (if b < 32 || b == 34 || b == 92 then 2 else 1);
    }.sum;
    acc' = acc + inner;
  }.acc
}

run_bytes_bench(reps: int[1..=65536]) -> int {
  sm = Bytes(97, 98, 34, 92, 10, 99, 100, 101);
  lg = sm ++ sm ++ sm ++ sm ++ sm ++ sm;
  oob = loop i {
    initial .acc = 0;
    while i < 12;
    b = sm[i] else #outOfBounds -> 7;
    acc' = acc + b;
  }.acc;
  scan_bytes_reps(sm, reps) + scan_bytes_reps(lg, reps) + oob
}

make_lg_bytes() -> Bytes {
  sm = Bytes(97, 98, 34, 92, 10, 99, 100, 101);
  sm ++ sm ++ sm ++ sm ++ sm ++ sm
}

main() -> int = run_bytes_bench(16);
"#;

/// Multi-segment `RopeConcat` (> 64B) exercising 16-byte `I8X16` SIMD copy + 8-byte + tail
/// during preheader zero-allocation stack flattening.
const ROPE_SIMD_FLATTEN_SRC: &str = r#"
scan_rope_reps(s: Utf8String, reps: int[1..=65536]) -> int {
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

build_and_scan_rope(reps: int[1..=65536]) -> int {
  s = "0123456789abcdef-segment-one-"
    ++ "ghijklmnopqrstuvwxyz-segment-two-"
    ++ "tail-0123456789xyz";
  scan_rope_reps(s, reps) + s.byte_len
}

make_rope() -> Utf8String = "0123456789abcdef-segment-one-"
  ++ "ghijklmnopqrstuvwxyz-segment-two-"
  ++ "tail-0123456789xyz";

main() -> int = build_and_scan_rope(16);
"#;

fn unique_tmp_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_o26b_{tag}_{}_{seq}", std::process::id()))
}

fn build_and_run_tier0(
    src: &str,
    tag: &str,
    max_bytes: usize,
    expected_stdout: &[u8],
    output_mode: zed_codegen::AotOutputMode,
) -> TestRes {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = unique_tmp_path(tag);
    let mut cfg = BuildConfig::new(out.clone());
    cfg.strip = true;
    cfg.emit_dwarf = false;
    cfg.output_mode = output_mode;
    cfg.port_caps = zed_driver::PortCaps {
        stdout: true,
        stderr: true,
        ..zed_driver::PortCaps::default()
    };
    let _res = build_aot(&unit, &cfg)?;
    let elf = fs::read(&out)?;
    assert!(
        elf.len() <= max_bytes,
        "[{tag}] expected Tier-0 ELF <= {max_bytes} B, got {} B",
        elf.len()
    );
    let sum = check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some((max_bytes + 1) as u64))?;
    assert_eq!(sum.debug_bytes, 0, "[{tag}] expected 0 debug bytes");
    assert_eq!(sum.symbol_count, 0, "[{tag}] expected 0 symbols");
    let run = Command::new(&out).output()?;
    let _ = fs::remove_file(&out);
    assert!(run.status.success(), "[{tag}] exit status {:?}", run.status);
    assert_eq!(run.stdout, expected_stdout, "[{tag}] stdout mismatch");
    Ok(())
}

fn run_four_way_and_aot(src: &str, tag: &str, expected_canon: &str) -> TestRes {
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
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let exe = unique_tmp_path(tag);
    let mut cfg = BuildConfig::new(exe.clone());
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _built = build_aot(&unit, &cfg)?;
    let elf = fs::read(&exe)?;
    let _ = fs::remove_file(&exe);
    check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    Ok(())
}

#[test]
fn tier0_static_syscall_elf_hello_world_and_pure_ascii_str_and_f64() -> TestRes {
    build_and_run_tier0(
        HELLO_WORLD_CLI_SRC,
        "o26b_hello_cli",
        536,
        b"Hello, World!\n",
        zed_codegen::AotOutputMode::ExitCode,
    )?;
    build_and_run_tier0(
        PURE_ASCII_STR_SRC,
        "o26b_pure_ascii",
        560,
        b"str:\"Hello, World!\"\n",
        zed_codegen::AotOutputMode::PrintResult,
    )?;
    build_and_run_tier0(
        PURE_F64_SRC,
        "o26b_pure_f64",
        560,
        b"f64:0x3ff8000000000000\n",
        zed_codegen::AotOutputMode::PrintResult,
    )?;
    run_four_way_and_aot(
        NON_ASCII_STR_SRC,
        "o26b_non_ascii_neg",
        "str:\"caf\u{00e9}\"",
    )?;
    Ok(())
}

#[test]
fn bytes_licm_and_rope_simd_flatten_four_way_parity() -> TestRes {
    // sm: 8 bytes (3 special: 34, 92, 10 -> 3*2 + 5*1 = 11); lg: 6*sm -> 66;
    // 16*(11+66) = 1232; oob = sum(sm) + 4*7 = (97+98+34+92+10+99+100+101) + 28 = 631 + 28 = 659.
    // total = 1232 + 659 = 1891.
    run_four_way_and_aot(BYTES_LICM_SCAN_SRC, "o26b_bytes_licm", "int:1891")?;
    let expected_rope_bytes: i64 =
        b"0123456789abcdef-segment-one-ghijklmnopqrstuvwxyz-segment-two-tail-0123456789xyz"
            .iter()
            .map(|&b| i64::from(b))
            .sum();
    let expected_rope = expected_rope_bytes * 16 + 80;
    run_four_way_and_aot(
        ROPE_SIMD_FLATTEN_SRC,
        "o26b_rope_simd",
        &format!("int:{expected_rope}"),
    )?;
    Ok(())
}

struct ScaleFixture {
    ctx: RefCell<RtContext>,
    val: Option<OwnedWord>,
    reps: OwnedWord,
}

impl Drop for ScaleFixture {
    fn drop(&mut self) {
        if let Some(v) = self.val.take() {
            let mut c = self.ctx.borrow_mut();
            let _ = c.heap.release(v);
            assert_eq!(c.heap.live_objects(), 0, "ScaleFixture heap leak on drop");
        }
    }
}

#[test]
fn scaling_bytes_licm_and_rope_simd_flatten_1x_to_8x() -> TestRes {
    for (name, src, make_fn, scan_fn, n_small) in [
        (
            "o26b_bytes_licm",
            BYTES_LICM_SCAN_SRC,
            "make_lg_bytes",
            "scan_bytes_reps",
            1_000usize,
        ),
        (
            "o26b_rope_simd",
            ROPE_SIMD_FLATTEN_SRC,
            "make_rope",
            "scan_rope_reps",
            1_000usize,
        ),
    ] {
        let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
        assert!(!unit.has_errors(), "[{name}] compile errors");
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
        let make_sym = unit.interner.get(make_fn).ok_or("missing make_fn")?;
        let scan_sym = unit.interner.get(scan_fn).ok_or("missing scan_fn")?;
        let rep = check_scaling(
            name,
            n_small,
            5,
            |n| {
                let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
                let val = jit.call_by_name_owned(make_sym, &mut c, &[]).expect("make");
                ScaleFixture {
                    ctx: RefCell::new(c),
                    val: Some(val),
                    reps: OwnedWord::int(n as i64),
                }
            },
            |fx| {
                let mut c = fx.ctx.borrow_mut();
                let val = fx.val.as_ref().expect("val");
                let out = jit
                    .call_by_name_owned(scan_sym, &mut c, &[val, &fx.reps])
                    .expect("jit");
                let v = out
                    .as_ref(&c.heap)
                    .expect("ref")
                    .as_word()
                    .as_int()
                    .expect("int");
                c.heap.release(out).expect("release");
                black_box(v as u64)
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        assert!(
            rep.work_ratio <= LINEAR_WORK_CAP,
            "[{name}] work ratio {:.3} > {LINEAR_WORK_CAP}",
            rep.work_ratio
        );
    }
    Ok(())
}

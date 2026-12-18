//! `IntDomain`-proven overflow-free `Int64` codegen fast paths (`§6.1`):
//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects() == 0`),
//! adversarial `i64` overflow-to-`BigInt` boundary soundness, `.text` size &
//! retired-instruction reduction on varint/hash/integer loops, Core-0 PMU
//! `1x -> 8x` `ExpectZero` heap scaling (`ZED_BENCH_REQUIRE_PMU=1`), and all 3
//! fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
    emit_module_object,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const VARINT_HASH_SRC: &str = r#"
varint_hash(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    b = bitAnd(i * 37 + 19, 255);
    lo7 = bitAnd(b, 127);
    sh = bitAnd(i, 31);
    shifted = shl(lo7, sh);
    back = shr(shifted, sh);
    neg_lo = -lo7;
    a1 = abs(neg_lo);
    a2 = abs(lo7 - 64);
    acc' = bitXor(bitAnd(acc, 65535) + b * 3 + back + a1 + a2, bitAnd(i, 63));
  }.acc
}

main() -> int = varint_hash(64);
"#;

const BOUNDED_COUNTER_SRC: &str = r#"
bounded_counter_sum(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    lo = bitAnd(i, 1023);
    hi = bitAnd(shr(i, 4), 255);
    delta = lo * 3 - hi + bitAnd(acc, 65535);
    acc' = delta + abs(-hi);
  }.acc
}

main() -> int = bounded_counter_sum(128);
"#;

const ADVERSARIAL_OVERFLOW_SRC: &str = r#"
dyn_max(k: int) -> int = 9223372036854775807 + k;
dyn_min(k: int) -> int = (-9223372036854775807 - 1) + k;

check_boundaries(z: int) -> int = {
  max64 = dyn_max(z);
  min64 = dyn_min(z);
  a = max64 + 1;
  b = min64 - 1;
  c = min64 * -1;
  d = -min64;
  e = abs(min64);
  f = shl(1 + z, 63);
  g = shl(1 + z, 64);
  h = shr(min64, 1);
  ok = a == 9223372036854775808
    && b == -9223372036854775809
    && c == 9223372036854775808
    && d == 9223372036854775808
    && e == 9223372036854775808
    && f == 9223372036854775808
    && g == 18446744073709551616
    && h == -4611686018427387904;
  if ok { a + b + c + d + e + f + g + h } else { -1 }
};

main() -> int = check_boundaries(0);
"#;

fn temp_elf_path(tag: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!(
        "zed_i64_elide_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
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
        "[i64_elide_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), text={} B, live_objects=0",
        bytes.len(),
        elf_info.text_bytes
    );
    Ok(())
}

fn assert_linear_zero_alloc(rep: &ScalingReport) {
    eprintln!(
        "[i64_elide_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "expected zero heap allocation for `{}`: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x exceeded 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
}

#[test]
fn bounded_varint_hash_and_masked_ops_four_way_parity() -> TestRes {
    audit_4way_and_stripped_elf("varint_hash", VARINT_HASH_SRC, "int:34014")
}

#[test]
fn adversarial_i64_overflow_boundaries_four_way_parity() -> TestRes {
    audit_4way_and_stripped_elf(
        "adversarial_i64_overflow",
        ADVERSARIAL_OVERFLOW_SRC,
        "int:50728546202701266943",
    )
}

#[test]
fn int64_overflow_elision_text_size_and_retired_insn_reduction() -> TestRes {
    let unit = compile_source_with_mode(
        "varint_hash_size",
        VARINT_HASH_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual module")?;
    let fn_sym = unit.interner.get("varint_hash").ok_or("missing fn")?;

    let opt_obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    let unopt_obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms: unit.atoms,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    let opt_text = inspect_elf64(&opt_obj.bytes)?.text_bytes;
    let unopt_text = inspect_elf64(&unopt_obj.bytes)?.text_bytes;
    eprintln!(
        "[i64_elide_text] varint_hash .text: proof_opts={opt_text} B vs baseline={unopt_text} B"
    );
    assert!(
        opt_text < unopt_text,
        "expected smaller .text with IntDomain overflow elision ({opt_text} B >= {unopt_text} B)"
    );

    let jit_opt = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let jit_unopt = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms: unit.atoms,
        },
    )?;
    let ctx_opt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let ctx_unopt = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let opt_rep = check_scaling(
        "varint_hash_proof_opts",
        2_000,
        3,
        |n| n,
        |&n| {
            let mut ctx = ctx_opt.borrow_mut();
            let out = jit_opt
                .call_by_name_owned(fn_sym, &mut ctx, &[&OwnedWord::int(n as i64)])
                .expect("opt jit call");
            let v = out.as_int().expect("i64");
            ctx.heap.release(out).expect("release");
            keep(&v);
        },
    )?;
    let unopt_rep = check_scaling(
        "varint_hash_baseline",
        2_000,
        3,
        |n| n,
        |&n| {
            let mut ctx = ctx_unopt.borrow_mut();
            let out = jit_unopt
                .call_by_name_owned(fn_sym, &mut ctx, &[&OwnedWord::int(n as i64)])
                .expect("unopt jit call");
            let v = out.as_int().expect("i64");
            ctx.heap.release(out).expect("release");
            keep(&v);
        },
    )?;
    assert_eq!(ctx_opt.borrow().heap.live_objects(), 0);
    assert_eq!(ctx_unopt.borrow().heap.live_objects(), 0);
    assert_linear_zero_alloc(&opt_rep);
    eprintln!(
        "[i64_elide_insns] varint_hash N=16000: proof_opts={} vs baseline={}",
        opt_rep.work_large, unopt_rep.work_large
    );
    assert!(
        opt_rep.work_large < unopt_rep.work_large,
        "expected fewer retired instructions with overflow elision ({} >= {})",
        opt_rep.work_large,
        unopt_rep.work_large
    );
    Ok(())
}

#[test]
fn bounded_counter_loop_pmu_linear_scaling() -> TestRes {
    let unit = compile_source_with_mode(
        "bounded_counter",
        BOUNDED_COUNTER_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual module")?;
    let fn_sym = unit
        .interner
        .get("bounded_counter_sum")
        .ok_or("missing fn")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep = check_scaling(
        "bounded_counter_sum",
        4_000,
        3,
        |n| n,
        |&n| {
            let mut c = ctx.borrow_mut();
            let out = jit
                .call_by_name_owned(fn_sym, &mut c, &[&OwnedWord::int(n as i64)])
                .expect("jit call");
            let v = out.as_int().expect("i64");
            c.heap.release(out).expect("release");
            keep(&v);
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_linear_zero_alloc(&rep);
    Ok(())
}

#[test]
fn int64_overflow_elision_pmu_negative_controls() {
    let quad = check_scaling(
        "neg_quad",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&s);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )
    .and_then(|r| r.assert_bytes(BytesExpectation::ExpectZero));
    assert!(
        matches!(alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc:?}"
    );

    let sub = check_scaling(
        "neg_sub",
        10_000,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }));
    assert!(
        matches!(sub, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got {sub:?}"
    );
}

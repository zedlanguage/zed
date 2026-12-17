//! UMP-8J Adversarial Multi-Carrier & Multi-Stage Codec Differential Parity (`--opt off` vs
//! `--opt release`), Stripped `< 1 MB` AOT ELF Audit, Poisoned-Heap Uniqueness Oracle, and
//! Core-0 Hardware-PMU `1x -> 8x` Scaling Suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext, RtError, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const CODEC_FUZZ_REL: &str = "zed/tests/ump/ump8_codec_fuzz_test.zed";
const CODEC_PMU_REL: &str = "zed/tests/ump/ump8_codec_fuzz_pmu.zed";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ump8j_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn load_with_main(
    rel_path: &str,
    ret_ty: &str,
    entry_call: &str,
) -> Result<String, Box<dyn Error>> {
    let base = fs::read_to_string(repo_root().join(rel_path))?;
    Ok(format!("{base}\nmain() -> {ret_ty} = {entry_call};\n"))
}

fn assert_four_way_and_elf(
    label: &str,
    rel_path: &str,
    ret_ty: &str,
    entry_call: &str,
    expected_canonical: &str,
    level: MiddleEndLevel,
) -> TestRes {
    let src = load_with_main(rel_path, ret_ty, entry_call)?;
    let oracle_cfg = OracleConfig {
        middle_end: level,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(label, &src, &oracle_cfg, DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected_canonical, "{label}: kernel");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "{label}: pre-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "{label}: post-PE JIT"
    );
    assert_eq!(rep.aot_canonical, expected_canonical, "{label}: AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new(label)?;
    let elf_path = guard.0.join(label);
    let unit = compile_source_with_mode(label, &src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: compile errors: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{label}: RPATH retained"
    );

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected_canonical);
    assert_eq!(jit_out.live_objects, 0, "{label}: live_objects() != 0");
    eprintln!(
        "[4way-ump8j] {label} ({level:?}): canonical={} elf={} B debug={} rpaths=0 live=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

fn run_poisoned_heap_jit_audit(
    label: &str,
    rel_path: &str,
    ret_ty: &str,
    entry_call: &str,
    expected_canonical: &str,
    level: MiddleEndLevel,
) -> TestRes {
    let src = load_with_main(rel_path, ret_ty, entry_call)?;
    let unit = compile_source_with_mode(label, &src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: compile errors: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let res = unit.residual().ok_or("missing residual unit")?;
    for (stage, module, rc_plan) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let jit = JitModule::compile(
            module,
            rc_plan,
            JitConfig {
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut rt = RtContext::new(4096);
        rt.heap.set_assert_unique_poison(true);
        assert!(rt.heap.assert_unique_poison());
        let out = jit.call_entry_owned(&mut rt)?;
        let canonical = {
            let wref = out.as_ref(&rt.heap)?;
            format_word_canonical(&rt, wref)
        };
        rt.heap.release(out)?;
        assert_eq!(
            canonical, expected_canonical,
            "{label} ({level:?}/{stage}): canonical mismatch"
        );
        let trips = rt.heap.unique_poison_trips();
        if stage == "post_pe" {
            assert_eq!(trips, 0, "{label} ({level:?}/{stage}): poison tripped");
        }
        assert_eq!(
            rt.heap.live_objects(),
            0,
            "{label} ({level:?}/{stage}): leak"
        );
        eprintln!(
            "[ump8j-poison] {label} ({level:?}/{stage}): canonical={canonical} trips={trips} live=0"
        );
    }
    Ok(())
}

struct CompiledCodecBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl CompiledCodecBench {
    fn compile(level: MiddleEndLevel) -> Result<Self, Box<dyn Error>> {
        let src = fs::read_to_string(repo_root().join(CODEC_PMU_REL))?;
        let unit = compile_source_with_mode(
            "r10_ump8j_codec_pmu",
            &src,
            CompileConfig::at(level),
            DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "bench compile errors: {}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual unit")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn resolve_sym(&self, name: &str) -> Result<zed_intern::SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing benchmark symbol `{name}`").into())
    }
}

fn invoke_bench_int(
    suite: &CompiledCodecBench,
    sym: zed_intern::SymId,
    rt: &mut RtContext,
    n: usize,
) -> i64 {
    let arg = OwnedWord::int(n as i64);
    let res = suite.jit.call_by_name_owned(sym, rt, &[&arg]);
    assert!(res.is_ok(), "JIT bench call failed: {:?}", res.err());
    let Ok(out) = res else {
        return i64::MIN;
    };
    let val = out.as_raw_word().as_int().unwrap_or(0);
    let _ = rt.heap.release(out);
    val
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r10_ump8j_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_four_way_parity_opt_off_vs_release_and_stripped_elf() -> TestRes {
    for (tag, level) in [
        ("opt_off", MiddleEndLevel::Off),
        ("opt_release", MiddleEndLevel::Release),
    ] {
        assert_four_way_and_elf(
            &format!("ump8j_codec_fuzz_{tag}"),
            CODEC_FUZZ_REL,
            "int",
            "ump8_codec_fuzz_all_pass()",
            "int:255",
            level,
        )?;
        assert_four_way_and_elf(
            &format!("ump8j_codec_pmu_smoke_{tag}"),
            CODEC_PMU_REL,
            "bool",
            "test_ump8_codec_pmu_smoke()",
            "bool:true",
            level,
        )?;
    }
    Ok(())
}

#[test]
fn test_02_poisoned_heap_uniqueness_oracle_opt_off_and_release() -> TestRes {
    for (tag, level) in [
        ("opt_off", MiddleEndLevel::Off),
        ("opt_release", MiddleEndLevel::Release),
    ] {
        run_poisoned_heap_jit_audit(
            &format!("ump8j_codec_poison_{tag}"),
            CODEC_FUZZ_REL,
            "int",
            "ump8_codec_fuzz_all_pass()",
            "int:255",
            level,
        )?;
    }

    // Fail-closed negative control proving the poisoned-heap oracle catches rc == 2 violations.
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);
    let owned = heap.alloc_rope_str_owned("ump8j_shared_codec_negative_control")?;
    let alias = heap.retain_owned(&owned)?;
    assert!(matches!(
        heap.assert_unique_inner(owned.as_raw_word()),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 1);
    assert!(matches!(
        heap.drop_unique_inner(owned.as_raw_word()),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), 2);
    assert_eq!(heap.live_objects(), 1);
    heap.release(alias)?;
    heap.release(owned)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

fn run_pmu_codec_case(
    suite_rel: &CompiledCodecBench,
    suite_off: &CompiledCodecBench,
    name: &str,
    small_n: usize,
    expect_bytes: BytesExpectation,
    max_work: f64,
) -> TestRes {
    let sym_rel = suite_rel.resolve_sym(name)?;
    let sym_off = suite_off.resolve_sym(name)?;
    let mut rt_cmp = RtContext::new(4096);
    let v_rel = invoke_bench_int(suite_rel, sym_rel, &mut rt_cmp, small_n);
    let v_off = invoke_bench_int(suite_off, sym_off, &mut rt_cmp, small_n);
    assert_eq!(v_rel, v_off, "{name}: --opt release vs --opt off mismatch");
    assert_eq!(rt_cmp.heap.live_objects(), 0);
    let run_checked = |rt: &mut RtContext, n: usize| {
        let v = invoke_bench_int(suite_rel, sym_rel, rt, n);
        assert_eq!(rt.heap.unique_poison_trips(), 0);
        assert_eq!(rt.heap.live_objects(), 0);
        black_box(v)
    };
    let mk_rt = || {
        let mut rt = RtContext::new(4096);
        rt.heap.set_assert_unique_poison(true);
        rt
    };
    let rep = match expect_bytes {
        BytesExpectation::MustAllocate => {
            check_scaling_allocating(name, small_n, 5, |n| n, |&n| run_checked(&mut mk_rt(), n))?
        }
        _ => check_scaling(
            name,
            small_n,
            7,
            |n| (n, RefCell::new(mk_rt())),
            |(n, c)| run_checked(&mut c.borrow_mut(), *n),
        )?,
    };
    assert_scaling_report(&rep, expect_bytes, max_work);
    Ok(())
}

#[test]
fn test_03_core0_pmu_codec_scaling_1x_to_8x() -> TestRes {
    let suite_rel = CompiledCodecBench::compile(MiddleEndLevel::Release)?;
    let suite_off = CompiledCodecBench::compile(MiddleEndLevel::Off)?;
    let cases = [
        (
            "bench_alloc_hex_to_tlv",
            128,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "bench_alloc_rle_to_csv",
            128,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "bench_alloc_utf8_rope_scan",
            128,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "bench_alloc_stream_early_exit",
            128,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
        ),
        (
            "bench_o1_cryptosafe_nibble",
            256,
            BytesExpectation::ExpectZero,
            1.5,
        ),
        (
            "bench_zero_varint_decode",
            512,
            BytesExpectation::ExpectZero,
            PREFERRED_RATIO,
        ),
    ];
    for (name, small_n, expect_bytes, max_work) in cases {
        run_pmu_codec_case(
            &suite_rel,
            &suite_off,
            name,
            small_n,
            expect_bytes,
            max_work,
        )?;
    }
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let suite = CompiledCodecBench::compile(MiddleEndLevel::Release)?;

    // 1. Quadratic TLV scan must exceed HARD_LIMIT_RATIO (10.5x) or fail closed.
    let mk = |n| (n, RefCell::new(RtContext::new(4096)));
    let quad_sym = suite.resolve_sym("bench_neg_quadratic_tlv")?;
    if let Ok(rep) = check_scaling("neg_ctrl_ump8j_quadratic_tlv", 64, 5, mk, |(n, r)| {
        black_box(invoke_bench_int(&suite, quad_sym, &mut r.borrow_mut(), *n))
    }) {
        assert!(
            rep.work_ratio > HARD_LIMIT_RATIO,
            "quadratic {:.2}x <= {:.1}x",
            rep.work_ratio,
            HARD_LIMIT_RATIO
        );
    }

    let alloc_sym = suite.resolve_sym("bench_zero_neg_alloc_codec")?;
    let alloc_rep =
        check_scaling_allocating("neg_ctrl_ump8j_expect_zero", 256, 5, mk, |(n, r)| {
            let mut rt = r.borrow_mut();
            let v = invoke_bench_int(&suite, alloc_sym, &mut rt, *n);
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(v)
        })?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let zero_sym = suite.resolve_sym("bench_zero_varint_decode")?;
    let zero_rep = check_scaling("neg_ctrl_ump8j_must_alloc", 512, 5, mk, |(n, r)| {
        black_box(invoke_bench_int(&suite, zero_sym, &mut r.borrow_mut(), *n))
    })?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}

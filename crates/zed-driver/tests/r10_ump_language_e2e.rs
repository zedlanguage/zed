//! UMP-6C End-to-End Unified Memory Plan Language Parity, Poisoned-Heap Uniqueness Oracle,
//! Stripped `< 1 MB` AOT ELF Audit, and Core-0 Hardware-PMU `1x -> 8x` Scaling Suite
//! (`design/05-compilation-and-runtime/10-unified-memory-plan.md`).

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
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext, RtError, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PERCEUS_SUITE_REL: &str = "zed/tests/ump/ump_perceus_unique_shared_test.zed";
const ALGEBRAIC_SUITE_REL: &str = "zed/tests/ump/ump_algebraic_fusion_test.zed";
const PMU_BENCH_REL: &str = "zed/tests/ump/ump_e2e_pmu_bench.zed";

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
            std::env::temp_dir().join(format!("zed_r10_ump6c_{label}_{}_{id}", std::process::id()));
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

fn load_with_main(rel_path: &str, entry_call: &str) -> Result<String, Box<dyn Error>> {
    let base = fs::read_to_string(repo_root().join(rel_path))?;
    Ok(format!("{base}\nmain() -> int = {entry_call};\n"))
}

fn assert_four_way_and_elf(
    label: &str,
    rel_path: &str,
    entry_call: &str,
    expected_canonical: &str,
) -> TestRes {
    let src = load_with_main(rel_path, entry_call)?;
    let rep = verify_differential_with_mode(label, &src, &OracleConfig::default(), DotAssign)?;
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
    let unit = compile_source_with_mode(label, &src, CompileConfig::default(), DotAssign)?;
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
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{label}: debug sections remained");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{label}: stripped ELF retained RPATH/RUNPATH"
    );

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected_canonical);
    assert_eq!(jit_out.live_objects, 0, "{label}: live_objects() != 0");
    eprintln!(
        "[4way-ump6c] {label}: canonical={} stripped_elf={} B debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

fn run_poisoned_heap_jit_audit(
    label: &str,
    rel_path: &str,
    entry_call: &str,
    expected_canonical: &str,
) -> TestRes {
    let src = load_with_main(rel_path, entry_call)?;
    let unit = compile_source_with_mode(label, &src, CompileConfig::default(), DotAssign)?;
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
            "{label} ({stage}): canonical mismatch"
        );
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "{label} ({stage}): poisoned-heap uniqueness oracle tripped"
        );
        assert_eq!(
            rt.heap.live_objects(),
            0,
            "{label} ({stage}): leaked live objects"
        );
        eprintln!(
            "[ump6c-poison] {label} ({stage}): canonical={canonical} unique_poison_trips=0 live_objects=0"
        );
    }
    Ok(())
}

struct CompiledBenchSuite {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl CompiledBenchSuite {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let src = fs::read_to_string(repo_root().join(PMU_BENCH_REL))?;
        let unit = compile_source_with_mode(
            "r10_ump6c_pmu_bench",
            &src,
            CompileConfig::default(),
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
    suite: &CompiledBenchSuite,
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
        "[r10_ump6c_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_four_way_parity_stripped_aot_elf_and_zero_leaks() -> TestRes {
    assert_four_way_and_elf(
        "ump6c_perceus_unique_shared",
        PERCEUS_SUITE_REL,
        "ump_perceus_all_pass()",
        "int:511",
    )?;
    assert_four_way_and_elf(
        "ump6c_algebraic_fusion",
        ALGEBRAIC_SUITE_REL,
        "ump_algebraic_all_pass()",
        "int:255",
    )?;
    Ok(())
}

#[test]
fn test_02_poisoned_heap_uniqueness_oracle_zero_trips_and_negative_control() -> TestRes {
    run_poisoned_heap_jit_audit(
        "ump6c_perceus_poison",
        PERCEUS_SUITE_REL,
        "ump_perceus_all_pass()",
        "int:511",
    )?;
    run_poisoned_heap_jit_audit(
        "ump6c_algebraic_poison",
        ALGEBRAIC_SUITE_REL,
        "ump_algebraic_all_pass()",
        "int:255",
    )?;

    // Fail-closed negative control proving the poisoned-heap oracle catches rc == 2 violations.
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);
    let owned = heap.alloc_rope_str_owned("ump6c_shared_oracle_negative_control")?;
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

#[test]
fn test_03_core0_pmu_scaling_1x_to_8x() -> TestRes {
    let suite = CompiledBenchSuite::compile()?;

    let alloc_cases = [
        ("bench_alloc_unique_array_loop", 256, PREFERRED_RATIO),
        ("bench_alloc_unique_map_loop", 128, PREFERRED_RATIO),
        (
            "bench_alloc_mixed_unique_shared_helper",
            128,
            PREFERRED_RATIO,
        ),
        ("bench_alloc_m1_distinct_map_fold", 128, PREFERRED_RATIO),
        ("bench_alloc_m2a_overwrite_query", 256, PREFERRED_RATIO),
        ("bench_alloc_m3_set_idempotent", 256, PREFERRED_RATIO),
        ("bench_alloc_m4_zip_dot", 256, PREFERRED_RATIO),
    ];
    for (name, small_n, max_work) in alloc_cases {
        let sym = suite.resolve_sym(name)?;
        let rep = check_scaling_allocating(
            name,
            small_n,
            5,
            |n| n,
            |&n| {
                let mut rt = RtContext::new(4096);
                rt.heap.set_assert_unique_poison(true);
                let v = invoke_bench_int(&suite, sym, &mut rt, n);
                assert_eq!(rt.heap.unique_poison_trips(), 0);
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(v)
            },
        )?;
        assert_scaling_report(&rep, BytesExpectation::MustAllocate, max_work);
    }

    let zero_cases = [
        ("bench_o1_cryptosafe_select", 256, 1.5),
        ("bench_zero_scalar_prefix_sum", 512, PREFERRED_RATIO),
    ];
    for (name, small_n, max_work) in zero_cases {
        let sym = suite.resolve_sym(name)?;
        let rep = check_scaling(
            name,
            small_n,
            7,
            |n| {
                let mut rt = RtContext::new(4096);
                rt.heap.set_assert_unique_poison(true);
                (n, RefCell::new(rt))
            },
            |(n, rt_cell)| {
                let mut rt = rt_cell.borrow_mut();
                let v = invoke_bench_int(&suite, sym, &mut rt, *n);
                assert_eq!(rt.heap.unique_poison_trips(), 0);
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(v)
            },
        )?;
        assert_scaling_report(&rep, BytesExpectation::ExpectZero, max_work);
    }
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let suite = CompiledBenchSuite::compile()?;

    // 1. Quadratic Zed benchmark must exceed HARD_LIMIT_RATIO (10.5x) or fail closed.
    let quad_sym = suite.resolve_sym("bench_neg_quadratic")?;
    let quad_res = check_scaling(
        "neg_ctrl_ump_quadratic",
        64,
        5,
        |n| (n, RefCell::new(RtContext::new(4096))),
        |(n, rt_cell)| {
            let mut rt = rt_cell.borrow_mut();
            black_box(invoke_bench_int(&suite, quad_sym, &mut rt, *n))
        },
    );
    match quad_res {
        Err(_) => {}
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "negative control failed: quadratic work_ratio {:.2}x <= {:.1}x",
                rep.work_ratio,
                HARD_LIMIT_RATIO
            );
        }
    }

    // 2. Allocating Zed benchmark must be rejected by ExpectZero.
    let alloc_sym = suite.resolve_sym("bench_zero_neg_unexpected_alloc")?;
    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_ump_expect_zero_fails_on_alloc",
        256,
        5,
        |n| (n, RefCell::new(RtContext::new(4096))),
        |(n, rt_cell)| {
            let mut rt = rt_cell.borrow_mut();
            let v = invoke_bench_int(&suite, alloc_sym, &mut rt, *n);
            assert_eq!(rt.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating Zed kernel passed ExpectZero"
    );

    // 3. Zero-alloc Zed benchmark must be rejected by MustAllocate.
    let zero_sym = suite.resolve_sym("bench_zero_scalar_prefix_sum")?;
    let zero_rep = check_scaling(
        "neg_ctrl_ump_must_alloc_fails_on_zero",
        512,
        5,
        |n| (n, RefCell::new(RtContext::new(4096))),
        |(n, rt_cell)| {
            let mut rt = rt_cell.borrow_mut();
            black_box(invoke_bench_int(&suite, zero_sym, &mut rt, *n))
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc Zed kernel passed MustAllocate"
    );
    Ok(())
}

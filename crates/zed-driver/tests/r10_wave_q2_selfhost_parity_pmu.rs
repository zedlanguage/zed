//! Wave Q2 Selfhost Mirror Parity, 4-Way `< 1 MB` Stripped AOT ELF & Hardware-PMU
//! `1x -> 8x` Scaling Suite (`design/03-03 §3.4.1`).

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
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SELFHOST_PARITY_REL: &str = "zed/selfhost/check/tests_q2/wave_q2_selfhost_parity.zed";
const EXPECTED_SMOKE: &str = "int:63";
const SCALE_SMALL_N: usize = 256;
const O1_SMALL_N: usize = 1_024;
const SAMPLES: usize = 5;
const O1_SAMPLES: usize = 7;
const FIXED_TOPK: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;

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
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_q2_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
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

fn link_selfhost_entry(extra_main: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let ws = load_workspace_from_file(&root.join(SELFHOST_PARITY_REL), &PackageConfig::default())?;
    let linked = link_workspace_to_source(&ws);
    Ok(format!("{linked}\n{extra_main}\n"))
}

fn compile_jit_with_syms(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let syms: Vec<SymId> = names.iter().map(|n| interner.intern(n)).collect();
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, syms))
}

fn compile_jit_module(src: &str) -> Result<JitModule, Box<dyn Error>> {
    Ok(compile_jit_with_syms(src, &[])?.0)
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r10_q2_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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

fn run_alloc_jit_scaling(name: &str, make_src: impl Fn(usize) -> String) -> TestRes {
    let jit_s = compile_jit_module(&make_src(SCALE_SMALL_N))?;
    let jit_l = compile_jit_module(&make_src(SCALE_SMALL_N * 8))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling_allocating(
        name,
        SCALE_SMALL_N,
        SAMPLES,
        |n| if n == SCALE_SMALL_N { &jit_s } else { &jit_l },
        |jit| {
            let out = jit.call_entry(&mut rt);
            assert!(out.is_ok(), "{name}: JIT failed: {:?}", out.err());
            black_box(out)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "{name}: leaked live objects");
    assert_scaling_report(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO);
    Ok(())
}

fn run_o1_zero_alloc_scaling() -> TestRes {
    let src = "mk_arr(n: int) -> [int] = (0..<n).toArray;\n\
               head_elem(xs: [int]) -> int = xs[0] else #outOfBounds -> -1;\n\
               main() -> int = 0;\n";
    let (jit, syms) = compile_jit_with_syms(src, &["mk_arr", "head_elem"])?;
    let (mk_sym, find_sym) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let inputs: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());
    let rep = check_scaling(
        "wave_q2_head_elem_o1",
        O1_SMALL_N,
        O1_SAMPLES,
        |n| {
            let arg = OwnedWord::int(n as i64);
            let arr = jit.call_by_name_owned(mk_sym, &mut ctx.borrow_mut(), &[&arg]);
            assert!(arr.is_ok(), "mk_arr failed: {:?}", arr.err());
            let idx = inputs.borrow().len();
            if let Ok(w) = arr {
                inputs.borrow_mut().push(w);
            }
            idx
        },
        |&idx| {
            let borrowed = inputs.borrow();
            for _ in 0..256 {
                let out =
                    jit.call_by_name_owned(find_sym, &mut ctx.borrow_mut(), &[&borrowed[idx]]);
                assert!(out.is_ok(), "find_first failed: {:?}", out.err());
                if let Ok(w) = out {
                    black_box(&w);
                    let rel = ctx.borrow_mut().heap.release(w);
                    assert!(rel.is_ok(), "release failed: {:?}", rel.err());
                }
            }
        },
    )?;
    for w in inputs.borrow_mut().drain(..) {
        ctx.borrow_mut().heap.release(w)?;
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0, "early find leaked");
    assert_scaling_report(&rep, BytesExpectation::ExpectZero, O1_MAX_RATIO);
    Ok(())
}

#[test]
fn test_01_wave_q2_selfhost_unit_parity() -> TestRes {
    let linked = link_selfhost_entry("main() -> int = wave_q2_selfhost_smoke();")?;
    let unit = compile_source_with_mode(
        "r10_q2_selfhost_parity",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        out.canonical, EXPECTED_SMOKE,
        "Wave Q2 selfhost smoke mismatch"
    );
    assert_eq!(
        out.live_objects, 0,
        "Wave Q2 selfhost JIT leaked live objects"
    );
    Ok(())
}

#[test]
fn test_02_four_way_stripped_aot_elf_under_1mb_and_zero_leaks() -> TestRes {
    let linked = link_selfhost_entry("main() -> int = wave_q2_selfhost_smoke();")?;
    let rep = verify_differential_with_mode(
        "r10_q2_selfhost_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, EXPECTED_SMOKE, "kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, EXPECTED_SMOKE,
        "pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, EXPECTED_SMOKE,
        "post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, EXPECTED_SMOKE, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("wave_q2_selfhost_smoke");
    let unit = compile_source_with_mode(
        "r10_q2_selfhost_elf",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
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
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] r10_q2_selfhost_4way: canonical={} stripped_elf={} bytes debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn test_03_hardware_pmu_scaling_1x_to_8x() -> TestRes {
    run_alloc_jit_scaling("wave_q2_topk_fixed_k_on", |n| {
        format!(
            "main() -> int = {{\n\
             xs = (0..<{n}).toArray;\n\
             tk = xs.topK({FIXED_TOPK}, by: x -> (x * 73 + 19) mod 100003);\n\
             tk.fold(0, (acc, v) -> acc + v)\n\
             }};\n"
        )
    })?;
    run_alloc_jit_scaling("wave_q2_minmax_foldr_on", |n| {
        format!(
            "main() -> int = {{\n\
             xs = (0..<{n}).toArray;\n\
             mm = xs.minMax else #empty -> (0, 0);\n\
             fr = xs.foldr(0, (x, acc) -> acc + x);\n\
             mm[0] + mm[1] + fr\n\
             }};\n"
        )
    })?;
    run_alloc_jit_scaling("wave_q2_range_find_on", |n| {
        let target = n - 1;
        format!("main() -> int = (0..<{n}).find(x -> x == {target}) else #none -> -1;\n")
    })?;
    run_o1_zero_alloc_scaling()?;
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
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

    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero_fails_on_alloc",
        1_024,
        SAMPLES,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating closure passed ExpectZero"
    );

    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc_fails_on_zero",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control failed: zero-alloc closure passed MustAllocate"
    );
    Ok(())
}

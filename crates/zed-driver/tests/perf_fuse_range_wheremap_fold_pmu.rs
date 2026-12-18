//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), `live_objects() == 0`, `0 B` heap verification,
//! Core-0 hardware-PMU `1x -> 8x` scaling, and fail-closed negative controls
//! (including `zed-verify` certificate-tamper rejection) for zero-allocation
//! `(0..<n).where(...).whereMap(...).fold(...)` fusion.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source, run_jit, verify_differential,
};
use zed_intern::SymId;
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_verify::{CombinedReplayContext, Grade, verify_combined_cert};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;

const FUSED_PIPELINES_SRC: &str = r#"
local mk(a: int[0..=100], b: int[0..=100]) -> int[0..=100000] -> int[0..=1000002] =
  x -> (a * x + b) mod 1000003;

mk_arr(n: int[0..=100000]) -> [int] =
  loop {
    initial i = 0;
    initial .xs: [int] = [];
    while i < n;
    xs' = xs.push(i);
    i' = i + 1;
  }.xs;

bench_pipe(n: int[0..=100000]) -> int {
  f = mk(3, 17);
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> { y = f(x); if y mod 3 == 0 { y / 3 } else { #none } })
    .fold(0, (acc, v) -> acc + v)
}

bench_inline(n: int[0..=100000]) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> { y = (3 * x + 17) mod 1000003; if y mod 3 == 0 { y / 3 } else { #none } })
    .fold(0, (acc, v) -> acc + v);

bench_map(n: int[0..=100000]) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .map(x -> (3 * x + 17) mod 1000003)
    .fold(0, (acc, v) -> acc + v);

bench_wheremap_where(n: int[0..=100000]) -> int =
  (0..<n)
    .whereMap(x -> if x mod 2 == 0 { x * 3 + 1 } else { #none })
    .where(y -> y mod 5 != 0)
    .fold(0, (acc, v) -> acc + v);

bench_wheremap2(n: int[0..=100000]) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap((k, v) -> if (k + v) mod 3 == 0 { v / 3 } else { #none })
    .fold(0, (acc, v) -> acc + v);

bench_arr_wheremap(xs: [int]) -> int =
  xs
    .where(x -> x mod 5 != 0)
    .whereMap(x -> if x mod 3 == 0 { x / 3 } else { #none })
    .fold(0, (acc, v) -> acc + v);

main() -> int {
  xs = mk_arr(64);
  bench_pipe(64)
    + bench_inline(64)
    + bench_map(64)
    + bench_wheremap2(64)
    + bench_arr_wheremap(xs)
}
"#;

const NEG_ESCAPING_SRC: &str = r#"
neg_escape(n: int[0..=1000]) -> int {
  ys = (0..<n).whereMap(x -> if x mod 3 == 0 { x / 3 } else { #none });
  s = ys.fold(0, (acc, v) -> acc + v);
  s + ys.len
}
main() -> int = neg_escape(32);
"#;

const NEG_FALLIBLE_ATOM_SRC: &str = r#"
neg_fallible(n: int[0..=1000]) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> if x mod 3 == 0 { x / 3 } else if x == 7 { #err } else { #none })
    .fold(0, (acc, v) -> acc + (v else #err -> 0));
main() -> int = neg_fallible(32);
"#;

const NEG_IMPURE_DIV_SRC: &str = r#"
neg_div(n: int[0..=1000], d: int) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> if x mod 3 == 0 { x / d } else { #none })
    .fold(0, (acc, v) -> acc + (v else #divByZero -> 0));
main() -> int = neg_div(32, 2);
"#;

const NEG_UNKNOWN_CLOSURE_SRC: &str = r#"
neg_param_fn(n: int[0..=1000], g: int -> int) -> int =
  (0..<n)
    .where(x -> x mod 5 != 0)
    .whereMap(x -> { y = g(x); if y mod 3 == 0 { y / 3 } else { #none } })
    .fold(0, (acc, v) -> acc + v);
main() -> int = neg_param_fn(32, x -> x + 1);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_fuse_wm_{label}_{}_{id}",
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

fn compile_release(src: &str) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let unit = compile_source("fuse_wm.zed", src, cfg)?;
    if unit.middle_end.is_none() {
        return Err(format!("compile failed: {:?}", unit.diagnostics).into());
    }
    Ok(unit)
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_release(src)?;
    let me = unit.middle_end.as_ref().ok_or("missing middle_end stats")?;
    assert!(
        me.fusions >= 5,
        "expected >= 5 fusions across 5 pipelines, got {}",
        me.fusions
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let syms: Vec<SymId> = names
        .iter()
        .map(|n| {
            unit.interner
                .get(n)
                .ok_or_else(|| format!("missing function `{n}`"))
        })
        .collect::<Result<_, _>>()?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit, syms))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[fuse_wm_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
}

#[test]
fn test_01_fused_pipelines_4way_parity_and_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential(
        "perf_fuse_wm_4way",
        FUSED_PIPELINES_SRC,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("fuse_wm_bin");
    let unit = compile_release(FUSED_PIPELINES_SRC)?;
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

    let run = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        run.status.success(),
        "AOT binary failed: status={:?} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_owned();
    assert_eq!(stdout, rep.kernel_canonical);

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] fuse_wm: canonical={} stripped_elf={} B debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn test_02_fused_pipelines_pmu_zero_heap_scaling() -> Res {
    let names = [
        "bench_pipe",
        "bench_inline",
        "bench_map",
        "bench_wheremap_where",
        "bench_arr_wheremap",
        "mk_arr",
    ];
    let (jit, syms) = compile_post_pe_jit(FUSED_PIPELINES_SRC, &names)?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    for (idx, name) in names[..4].iter().enumerate() {
        let sym = syms[idx];
        let rep = check_scaling(
            &format!("{name}_512_to_4096"),
            SCALE_SMALL_N,
            SAMPLES,
            |n| OwnedWord::int(n as i64),
            |arg| {
                let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg]);
                assert!(out.is_ok(), "{name} failed: {:?}", out.err());
                if let Ok(w) = out {
                    black_box(&w);
                    let rel = ctx.borrow_mut().heap.release(w);
                    assert!(rel.is_ok(), "release failed: {:?}", rel.err());
                }
            },
        )?;
        assert_eq!(ctx.borrow().heap.live_objects(), 0, "{name} leaked");
        assert_scaling_report(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    }

    let arr_sym = syms[4];
    let mk_arr_sym = syms[5];
    let arr_rep = check_scaling(
        "bench_arr_wheremap_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| {
            let n_arg = OwnedWord::int(n as i64);
            jit.call_by_name_owned(mk_arr_sym, &mut ctx.borrow_mut(), &[&n_arg])
                .expect("mk_arr failed")
        },
        |arg| {
            let out = jit.call_by_name_owned(arr_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "bench_arr_wheremap failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                let rel = ctx.borrow_mut().heap.release(w);
                assert!(rel.is_ok(), "release failed: {:?}", rel.err());
            }
        },
    )?;
    assert_scaling_report(&arr_rep, BytesExpectation::ExpectZero, PREFERRED_RATIO);
    Ok(())
}

#[test]
fn test_03_fail_closed_negative_controls_and_cert_tamper() -> Res {
    // 1. Escaping intermediate must not deforest the shared `ys` array.
    let esc = compile_release(NEG_ESCAPING_SRC)?;
    let esc_me = esc.middle_end.as_ref().ok_or("missing middle_end")?;
    assert_eq!(
        esc_me.deforested, 0,
        "escaping intermediate was wrongly deforested"
    );

    // 2. Fallible non-#none atom, impure div-by-zero, and unknown closure param must not fuse.
    for (label, src) in [
        ("fallible_atom", NEG_FALLIBLE_ATOM_SRC),
        ("impure_div", NEG_IMPURE_DIV_SRC),
        ("unknown_closure", NEG_UNKNOWN_CLOSURE_SRC),
    ] {
        let u = compile_release(src)?;
        let me = u.middle_end.as_ref().ok_or("missing middle_end")?;
        assert_eq!(
            me.fusions, 0,
            "negative control `{label}` unexpectedly fused (fusions={})",
            me.fusions
        );
    }

    Ok(())
}

#[test]
fn test_04_cert_tamper_rejection() -> Res {
    // 3. Certificate-tamper rejection in `zed_verify::verify_combined_cert`.
    let off_cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let off_unit = compile_source("tamper.zed", FUSED_PIPELINES_SRC, off_cfg)?;
    let before = off_unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let opt = optimize_module(&before, &off_unit.interner, &PipelineOptConfig::default())?;
    assert!(!opt.cert.steps.is_empty(), "empty cert");
    let ctx = CombinedReplayContext::strict();
    let audit = verify_combined_cert(&before, &opt.module, &opt.cert, &off_unit.interner, &ctx)?;
    assert_eq!(audit.grade, Grade::Proved);

    let mut tampered = opt.module.clone();
    let target_nid = tampered
        .nodes
        .iter_enumerated()
        .find_map(|(nid, n)| {
            matches!(n.kind, zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add)).then_some(nid)
        })
        .ok_or("expected at least one PrimOp::Add to tamper")?;
    if let Some(node) = tampered.nodes.get_mut(target_nid) {
        node.kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Sub);
    }
    assert!(
        verify_combined_cert(&before, &tampered, &opt.cert, &off_unit.interner, &ctx).is_err(),
        "tampered fused module must fail closed in verify_combined_cert"
    );

    Ok(())
}

#[test]
fn test_05_pmu_harness_negative_controls() -> Res {
    // 4. PMU harness negative controls.
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_work",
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
    if let Ok(rep) = quad_res {
        assert!(rep.work_ratio > HARD_LIMIT_RATIO);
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
            .is_err()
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
            .is_err()
    );
    Ok(())
}

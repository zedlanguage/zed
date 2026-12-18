//! §9.2 Core Minimization Phase 2 (`zed_opt::primop_desugar_p2`) verification:
//! residual-ZIR derived `PrimOp` desugaring & canonical comparison CSE, 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//! ELF < 1 MB`), `live_objects() == 0`, Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`<= 9.0x`, `ExpectZero`) + Off-vs-Release instruction reduction, and all 3
//! fail-closed negative controls.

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
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PRIMOP_DESUGAR_P2_SRC: &str = r#"
desugar_mix(a: int, b: int, flag: bool, s: Utf8String) -> int {
  c1 = a < b;
  c2 = b > a;
  c3 = !(a == b);
  c4 = !(b < a);
  c5 = !!flag;
  c6 = (flag && true) || false;
  sq = a ^ 2;
  dn = -(-b);
  bl = s.bytes().len;
  lit_len = [10, 20, 30].len + "zedpl".byte_len;
  score = (if c1 && c2 { 1 } else { 0 })
    + (if c3 && c4 { 2 } else { 0 })
    + (if c5 && c6 { 4 } else { 0 });
  score + sq + dn + bl + lit_len
}

ieee_nan_guard(x: f64, y: f64) -> int {
  if !(x < y) { 1 } else { 0 }
}

bench_p2_desugar_loop(s: Utf8String, n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    c1 = i < n;
    c2 = n > i;
    c3 = !(i == n);
    bl = s.bytes().len;
    step = (if c1 && c2 && c3 { bl + (i mod 7) } else { 0 }) + -(-(i mod 5));
    acc' = acc + step;
  }.acc
}

@cryptosafe
crypto_cmp_barrier(a: int, b: int) -> int {
  if a > b && !(a == b) { 1 } else { 0 }
}

make_str() -> Utf8String = "zedpl-phase2";

main() -> int {
  m1 = desugar_mix(4, 9, true, "zedpl-phase2");
  m2 = desugar_mix(9, 4, false, "hi");
  n1 = ieee_nan_guard(0.0 / 0.0, 1.0);
  n2 = ieee_nan_guard(1.0, 2.0);
  l1 = bench_p2_desugar_loop("zedpl-phase2", 16);
  c1 = crypto_cmp_barrier(7, 3);
  m1 + m2 + n1 + n2 + l1 + c1
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_primop_desugar_p2_{label}_{}_{id}",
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

fn count_prims_in_fn(
    module: &ZirModule,
    interner: &zed_intern::Interner,
    fn_name: &str,
) -> Result<(usize, usize), Box<dyn Error>> {
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(fn_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing function `{fn_name}`"))?;
    let body = module.funcs.get(fid).ok_or("missing fn")?.body;
    let mut stack = vec![body];
    let mut derived_cmps = 0usize;
    let mut bytes_len = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::Gt | PrimOp::Ge) => derived_cmps += 1,
                NodeKind::Prim(PrimOp::BytesLen) => bytes_len += 1,
                NodeKind::Theta { body: b } | NodeKind::Lambda { body: b, .. } => stack.push(b),
                NodeKind::Gamma { branches }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::ParBool { branches, .. } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    Ok((derived_cmps, bytes_len))
}

fn compile_jit_with_level(
    src: &str,
    level: MiddleEndLevel,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_primop_desugar_p2_jit",
        src,
        CompileConfig::at(level),
        DotAssign,
    )?;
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
        "[perf_primop_desugar_p2_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_primop_desugar_p2_rewrites_and_cse_in_residual_zir() -> Res {
    let off_unit = compile_source_with_mode(
        "primop_desugar_p2_off",
        PRIMOP_DESUGAR_P2_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let rel_unit = compile_source_with_mode(
        "primop_desugar_p2_rel",
        PRIMOP_DESUGAR_P2_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let off_zir = &off_unit
        .residual()
        .ok_or("missing off residual")?
        .residual_module;
    let rel_zir = &rel_unit
        .residual()
        .ok_or("missing rel residual")?
        .residual_module;

    let mut standalone = off_zir.clone();
    let p2_rep = zed_opt::primop_desugar_p2(&mut standalone)?;
    assert!(
        p2_rep.scalar_desugared > 0,
        "expected scalar rewrites: {p2_rep:?}"
    );
    assert!(
        p2_rep.cmp_canonicalized > 0,
        "expected cmp rewrites: {p2_rep:?}"
    );
    assert!(
        p2_rep.bool_bit_desugared > 0,
        "expected bool/bit rewrites: {p2_rep:?}"
    );
    assert!(
        p2_rep.coll_str_desugared > 0,
        "expected coll/str rewrites: {p2_rep:?}"
    );
    assert!(
        p2_rep.cmp_cse_eliminated > 0,
        "expected cmp CSE hits: {p2_rep:?}"
    );
    assert!(
        p2_rep.cryptosafe_skipped > 0,
        "expected @cryptosafe skip: {p2_rep:?}"
    );

    let (off_gt, off_bl) = count_prims_in_fn(off_zir, &off_unit.interner, "desugar_mix")?;
    let (rel_gt, rel_bl) = count_prims_in_fn(rel_zir, &rel_unit.interner, "desugar_mix")?;
    assert!(
        off_gt > 0 && rel_gt == 0,
        "expected Release to eliminate Gt/Ge in desugar_mix: off={off_gt} rel={rel_gt}"
    );
    assert!(
        off_bl > 0 && rel_bl == 0,
        "expected Release to desugar BytesLen(StrBytes) in desugar_mix: off={off_bl} rel={rel_bl}"
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential_with_mode(
        "perf_primop_desugar_p2_4way",
        PRIMOP_DESUGAR_P2_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("primop_desugar_p2_bin");
    let unit = compile_source_with_mode(
        "perf_primop_desugar_p2_elf",
        PRIMOP_DESUGAR_P2_SRC,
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
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let run = Command::new(&elf_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success(), "AOT binary failed: {:?}", run.status);
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        rep.kernel_canonical
    );

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    Ok(())
}

#[test]
fn test_03_core0_pmu_1x_to_8x_scaling_and_baseline_no_regression() -> Res {
    let (rel_jit, rel_syms) = compile_jit_with_level(
        PRIMOP_DESUGAR_P2_SRC,
        MiddleEndLevel::Release,
        &["bench_p2_desugar_loop", "make_str"],
    )?;
    let (off_jit, off_syms) = compile_jit_with_level(
        PRIMOP_DESUGAR_P2_SRC,
        MiddleEndLevel::Off,
        &["bench_p2_desugar_loop", "make_str"],
    )?;

    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let s_rel = rel_jit.call_by_name_owned(rel_syms[1], &mut ctx.borrow_mut(), &[])?;
    let rel_rep = check_scaling(
        "primop_desugar_p2_release_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out =
                rel_jit.call_by_name_owned(rel_syms[0], &mut ctx.borrow_mut(), &[&s_rel, arg]);
            assert!(out.is_ok(), "release bench call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    ctx.borrow_mut().heap.release(s_rel)?;

    let s_off = off_jit.call_by_name_owned(off_syms[1], &mut ctx.borrow_mut(), &[])?;
    let off_rep = check_scaling(
        "primop_desugar_p2_off_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out =
                off_jit.call_by_name_owned(off_syms[0], &mut ctx.borrow_mut(), &[&s_off, arg]);
            assert!(out.is_ok(), "off bench call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    ctx.borrow_mut().heap.release(s_off)?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);

    assert_scaling_report(&rel_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);
    eprintln!(
        "[perf_primop_desugar_p2_pmu] Off vs Release at N={}: off_work={} rel_work={} speedup={:.2}x",
        SCALE_SMALL_N * 8,
        off_rep.work_large,
        rel_rep.work_large,
        (off_rep.work_large as f64) / (rel_rep.work_large.max(1) as f64),
    );
    assert!(
        (rel_rep.work_large as f64) <= (off_rep.work_large as f64) * 1.02,
        "Release regressed vs Off: rel={} off={}",
        rel_rep.work_large,
        off_rep.work_large
    );
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_quad_primop_desugar_p2",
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
        Ok(rep) => assert!(rep.work_ratio > HARD_LIMIT_RATIO, "neg_quad failed"),
    }

    let alloc_rep = check_scaling_allocating(
        "neg_alloc_fails_expect_zero",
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

    let sub_rep = check_scaling(
        "neg_sub_lcg_fails_must_allocate",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        sub_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}

//! Residual-ZIR `Gamma` tuple/record scalarization & refinement verification,
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), `live_objects() == 0`, Core-0 Hardware-PMU
//! `1x -> 8x` `ExpectZero` heap scaling (`<= 9.0x`), and all 3 fail-closed
//! negative controls for `gamma_refine` & `gamma_tuple_split`.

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

const GAMMA_SPLIT_REFINE_SRC: &str = r#"
type Pair = { a: int, b: int };

nested_tuple_gamma_loop(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    m = i mod 3;
    (dx, dy) = if m == 0 {
      (i + 1, i + 2)
    } else if m == 1 {
      (i + 3, i + 4)
    } else {
      (i + 5, i + 6)
    };
    acc' = acc + dx + dy;
  }.acc
}

record_gamma_loop(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    p: Pair = if (i mod 2) == 0 {
      { .a = i + 1; .b = i * 2; }
    } else {
      { .a = i * 3; .b = i + 4; }
    };
    acc' = acc + p.a + p.b;
  }.acc
}

nested_refine_gamma(x: int, y: int) -> int {
  if x == 5 {
    if x > 0 { x + y } else { -1 }
  } else {
    y
  }
}

@cryptosafe
crypto_tuple_gamma(flag: bool, x: int, y: int) -> int {
  (a, b) = if flag { (x, y) } else { (y, x) };
  a + b
}

bench_gamma_split_loop(n: int) -> int {
  nested_tuple_gamma_loop(n) + record_gamma_loop(n)
}

main() -> int {
  t = nested_tuple_gamma_loop(32);
  r = record_gamma_loop(32);
  nr = nested_refine_gamma(5, 10) + nested_refine_gamma(3, 10);
  cs = crypto_tuple_gamma(true, 7, 9);
  t + r + nr + cs
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_gamma_split_{label}_{}_{id}",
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

fn count_makes_in_fn(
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
    let mut tuple_makes = 0usize;
    let mut record_makes = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::TupleMake) => tuple_makes += 1,
                NodeKind::Prim(PrimOp::RecordMake) => record_makes += 1,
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
    Ok((tuple_makes, record_makes))
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_gamma_split_jit",
        src,
        CompileConfig::default(),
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
        "[perf_gamma_refine_tuple_split_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_residual_zir_eliminates_gamma_tuple_and_record_boxing() -> Res {
    let off_unit = compile_source_with_mode(
        "gamma_split_off",
        GAMMA_SPLIT_REFINE_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let rel_unit = compile_source_with_mode(
        "gamma_split_rel",
        GAMMA_SPLIT_REFINE_SRC,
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

    let (off_tm, _) = count_makes_in_fn(off_zir, &off_unit.interner, "nested_tuple_gamma_loop")?;
    let (rel_tm, _) = count_makes_in_fn(rel_zir, &rel_unit.interner, "nested_tuple_gamma_loop")?;
    assert!(
        rel_tm < off_tm,
        "expected Release gamma_tuple_split to eliminate nested TupleMake: off={off_tm} rel={rel_tm}"
    );

    let (_, off_rm) = count_makes_in_fn(off_zir, &off_unit.interner, "record_gamma_loop")?;
    let (_, rel_rm) = count_makes_in_fn(rel_zir, &rel_unit.interner, "record_gamma_loop")?;
    assert!(
        rel_rm < off_rm,
        "expected Release gamma_tuple_split to eliminate RecordMake: off={off_rm} rel={rel_rm}"
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential_with_mode(
        "perf_gamma_split_4way",
        GAMMA_SPLIT_REFINE_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("gamma_split_bin");
    let unit = compile_source_with_mode(
        "perf_gamma_split_elf",
        GAMMA_SPLIT_REFINE_SRC,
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
fn test_03_core0_pmu_1x_to_8x_expect_zero_scaling() -> Res {
    let (jit, syms) = compile_post_pe_jit(GAMMA_SPLIT_REFINE_SRC, &["bench_gamma_split_loop"])?;
    let loop_sym = syms[0];
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let rep = check_scaling(
        "gamma_split_tuple_and_record_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(loop_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "bench call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_quad_gamma_split",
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

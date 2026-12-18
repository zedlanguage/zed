//! Residual-ZIR 2-variant scalar+atom union SROA verification (`int | #none`,
//! `f64 | #none`, `bool | #none`, `int | #eof`, `int | #err`), 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`), `live_objects() == 0`, Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`<= 9.0x`, `ExpectZero`), and all 3 fail-closed negative controls
//! for `zed_opt::union_tag_sroa`.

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

const UNION_TAG_SROA_SRC: &str = r#"
opt_max_loop(n: int) -> int {
  best = loop i {
    initial .acc: int | #none = #none;
    while i < n;
    cand = (i * 37 + 13) mod 1009;
    acc' = if acc is #none {
      cand
    } else {
      if cand > acc { cand } else { acc }
    };
  }.acc;
  if best is #none { -1 } else { best }
}

scanner_state_loop(n: int) -> int {
  res = loop i {
    initial .tok: int | #eof = #eof;
    initial .hits = 0;
    while i < n;
    byte = (i * 19 + 5) mod 29;
    hits' = if tok is #eof { hits } else { hits + (tok mod 7) };
    tok' = if byte == 0 {
      #eof
    } else {
      if tok is #eof { byte } else { (tok + byte) mod 251 }
    };
  };
  tok = res.tok;
  tail = if tok is #eof { 0 } else { tok };
  res.hits + tail
}

opt_f64_loop(n: int) -> int {
  best = loop i {
    initial .acc: f64 | #none = #none;
    while i < n;
    v = if (i mod 3) == 0 { 1.5 } else { 0.25 };
    acc' = if acc is #none { v } else { acc + v };
  }.acc;
  if best is #none { 0 } else { if best > 1.0 { 1 } else { 0 } }
}

opt_bool_gamma(x: int) -> int {
  flag: bool | #none = if (x mod 2) == 0 { true } else { #none };
  if flag is #none { 0 } else { if flag { 7 } else { 3 } }
}

@cryptosafe
crypto_union_barrier(n: int) -> int {
  v = loop i {
    initial .acc: int | #err = #err;
    while i < n;
    acc' = if acc is #err { i } else { acc + 1 };
  }.acc;
  if v is #err { 0 } else { v }
}

main() -> int {
  a = opt_max_loop(32);
  b = scanner_state_loop(32);
  c = opt_f64_loop(16);
  d = opt_bool_gamma(4) + opt_bool_gamma(5);
  e = crypto_union_barrier(8);
  a + b + c + d + e
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_union_tag_sroa_{label}_{}_{id}",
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

fn count_atom_tests_in_fn(
    module: &ZirModule,
    interner: &zed_intern::Interner,
    fn_name: &str,
) -> Result<usize, Box<dyn Error>> {
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(fn_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing function `{fn_name}`"))?;
    let body = module.funcs.get(fid).ok_or("missing fn")?.body;
    let mut stack = vec![body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom) => count += 1,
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
    Ok(count)
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_union_tag_sroa_jit",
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
        "[perf_union_tag_sroa_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_union_tag_sroa_eliminates_loop_atom_checks_and_skips_cryptosafe() -> Res {
    let off_unit = compile_source_with_mode(
        "union_tag_sroa_off",
        UNION_TAG_SROA_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let rel_unit = compile_source_with_mode(
        "union_tag_sroa_rel",
        UNION_TAG_SROA_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let off_zir = &off_unit.residual().ok_or("missing off")?.residual_module;
    let rel_zir = &rel_unit.residual().ok_or("missing rel")?.residual_module;

    let mut standalone = off_zir.clone();
    let rep = zed_opt::sroa_union_tags(&mut standalone)?;
    assert!(
        rep.theta_slots_split > 0,
        "expected Theta scalar+atom union slots split: {rep:?}"
    );
    assert!(
        rep.tag_checks_folded > 0,
        "expected AtomIs/IsAnyAtom tag checks folded: {rep:?}"
    );
    assert!(
        rep.cryptosafe_skipped > 0,
        "expected @cryptosafe function skipped: {rep:?}"
    );

    let off_max = count_atom_tests_in_fn(off_zir, &off_unit.interner, "opt_max_loop")?;
    let rel_max = count_atom_tests_in_fn(rel_zir, &rel_unit.interner, "opt_max_loop")?;
    assert!(
        rel_max < off_max,
        "expected Release union_tag_sroa to reduce AtomIs in opt_max_loop: off={off_max} rel={rel_max}"
    );

    let off_crypto = count_atom_tests_in_fn(off_zir, &off_unit.interner, "crypto_union_barrier")?;
    let rel_crypto = count_atom_tests_in_fn(rel_zir, &rel_unit.interner, "crypto_union_barrier")?;
    assert_eq!(
        off_crypto, rel_crypto,
        "@cryptosafe function must remain untouched"
    );
    Ok(())
}

#[test]
fn test_02_four_way_differential_parity_and_standalone_stripped_elf() -> Res {
    let rep = verify_differential_with_mode(
        "perf_union_tag_sroa_parity",
        UNION_TAG_SROA_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    let unit = compile_source_with_mode(
        "perf_union_tag_sroa_aot",
        UNION_TAG_SROA_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let td = TempDirGuard::new("aot")?;
    let elf_path = td.0.join("union_tag_sroa_bin");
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
fn test_03_core0_pmu_scaling_expect_zero_heap() -> Res {
    let (jit, syms) =
        compile_post_pe_jit(UNION_TAG_SROA_SRC, &["opt_max_loop", "scanner_state_loop"])?;
    let (f_max, f_scan) = (syms[0], syms[1]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let rep_max = check_scaling(
        "union_tag_sroa_opt_max_loop",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(f_max, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "opt_max_loop failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&rep_max, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);

    let rep_scan = check_scaling(
        "union_tag_sroa_scanner_state_loop",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(f_scan, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "scanner_state_loop failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&rep_scan, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_quad_union_tag_sroa",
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

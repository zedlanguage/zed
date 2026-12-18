//! Total singleton-key constant map synthesis (`guarantee = K`), wider/non-singleton
//! `#notFound` preservation, Post-PE zero-`MapMake`/`MapGet` `.rodata`/immediate
//! folding, 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed
//! negative controls.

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
use zed_check::check_module_source;
use zed_check::diag::{E_UNHANDLED_FAILURE, W_UNREACHABLE_HANDLER};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 512;
const SAMPLES: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const TOTAL_SINGLETON_MAP_SRC: &str = r#"
local K = { #bic -> 0, #orn -> 1, #eon -> 2 };
local INT_LUT = { 0 -> 10, 1 -> 20, 2 -> 30, 3 -> 40 };
local BOOL_LUT = { true -> 7, false -> 3 };
local TUPLE_LUT = { (0, #bic) -> 100, (1, #orn) -> 200 };
local HTTP_LUT = { "GET" -> 1, "POST" -> 2 };

type LogicKey = #bic | #orn | #eon;
type WiderKey = LogicKey | #other;

pick_logic(i: int) -> LogicKey {
  r = i mod 3;
  if r == 0 { #bic } else if r == 1 { #orn } else { #eon }
}

pick_wider(i: int) -> WiderKey = if i mod 4 == 3 { #other } else { pick_logic(i) };

bench_total_singleton_loop(n: int) -> int {
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    op = pick_logic(i);
    k = i mod 4;
    b = (i mod 2) == 0;
    v_atom = K[op];
    v_const = K[#bic] + HTTP_LUT["GET"] + HTTP_LUT.get("POST");
    v_int = INT_LUT[k];
    v_bool = BOOL_LUT[b];
    acc' = acc + v_atom + v_const + v_int + v_bool;
    i' = i + 1;
  }.acc
}

bench_total_singleton_o1(n: int) -> int {
  _ = n;
  K[#eon] + INT_LUT[3] + BOOL_LUT[true] + TUPLE_LUT[(1, #orn)] + HTTP_LUT["POST"]
}

bench_dynamic_map_alloc(n: int) -> int {
  loop {
    initial i = 0;
    initial .acc = 0;
    while i < n;
    m = { i -> i + 1, i + 1 -> i + 2 };
    v = m[i] else #notFound -> 0;
    acc' = acc + v;
    i' = i + 1;
  }.acc
}

eval_parity(n: int) -> int {
  t_hit = TUPLE_LUT[(0, #bic)] + TUPLE_LUT[(1, #orn)];
  s_miss = HTTP_LUT["DELETE"] else #notFound -> 9;
  loop {
    initial i = 0;
    initial .acc = t_hit + s_miss;
    while i < n;
    op = pick_logic(i);
    wop = pick_wider(i);
    v1 = K[op];
    v2 = K[wop] else #notFound -> 7;
    v3 = INT_LUT[i mod 4];
    v4 = BOOL_LUT[(i mod 2) == 0];
    acc' = acc + v1 + v2 + v3 + v4;
    i' = i + 1;
  }.acc
}

main() -> int = eval_parity(12);
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_total_singleton_map_{label}_{}_{id}",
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

fn check_clean(src: &str) -> Res {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    let errs: Vec<_> = out
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "expected 0 check errors, got: {errs:#?}");
    Ok(())
}

fn check_has_diag(src: &str, code: &str) -> Res {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    assert!(
        out.diags.as_slice().iter().any(|d| d.code == code),
        "expected diagnostic {code}, got: {:#?}",
        out.diags
    );
    Ok(())
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "feature_total_singleton_map_jit",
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

fn count_fn_map_ops(
    unit: &zed_driver::CompiledUnit,
    fn_name: &str,
) -> Result<usize, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(fn_name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing residual function `{fn_name}`"))?;
    let body = res.residual_module.funcs.get(fid).ok_or("missing fn")?.body;
    let mut stack = vec![body];
    let mut map_ops = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = res.residual_module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = res.residual_module.nodes.get(nid) else {
                continue;
            };
            if matches!(
                node.kind,
                NodeKind::Prim(
                    PrimOp::MapMake | PrimOp::MapGet | PrimOp::MapContains | PrimOp::MapLen
                )
            ) {
                map_ops += 1;
            }
            match node.kind {
                NodeKind::Theta { body: b } | NodeKind::Lambda { body: b, .. } => stack.push(b),
                NodeKind::Gamma { branches }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::ParBool { branches, .. } => {
                    stack.extend_from_slice(
                        res.residual_module.gamma_branches(branches).unwrap_or(&[]),
                    );
                }
                _ => {}
            }
        }
    }
    Ok(map_ops)
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[total_singleton_map_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_total_singleton_map_typing_and_wider_key_fail_closed() -> Res {
    check_clean(TOTAL_SINGLETON_MAP_SRC)?;
    check_has_diag(
        "local K = { #bic -> 0, #orn -> 1, #eon -> 2 };\nmain() -> int = K[#bic] else #notFound -> 99;",
        W_UNREACHABLE_HANDLER,
    )?;
    check_has_diag(
        "local K = { #bic -> 0, #orn -> 1, #eon -> 2 };\nf(k: #bic | #orn | #eon | #other) -> int = K[k];\nmain() -> int = f(#bic);",
        E_UNHANDLED_FAILURE,
    )?;
    check_has_diag(
        "f(dyn_k: int) -> int { m = { dyn_k -> 1, #bic -> 2 }; m[dyn_k] }\nmain() -> int = f(42);",
        E_UNHANDLED_FAILURE,
    )?;
    check_has_diag(
        "main() -> int = { 1.5 -> 0, 1.5 -> 1 }[1.5];",
        "E_DUP_MAP_KEY",
    )?;
    check_has_diag(
        "main() -> int = { 0.0 -> 0, -0.0 -> 1 }[0.0];",
        "E_DUP_MAP_KEY",
    )?;
    Ok(())
}

#[test]
fn test_02_post_pe_zero_map_ops_and_4way_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential_with_mode(
        "feature_total_singleton_map_4way",
        TOTAL_SINGLETON_MAP_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "feature_total_singleton_map_elf",
        TOTAL_SINGLETON_MAP_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert_eq!(count_fn_map_ops(&unit, "bench_total_singleton_loop")?, 0);
    assert_eq!(count_fn_map_ops(&unit, "bench_total_singleton_o1")?, 0);

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("total_singleton_map_bin");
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
fn test_03_core0_pmu_zero_heap_scaling_1x_to_8x() -> Res {
    let (jit, syms) = compile_post_pe_jit(
        TOTAL_SINGLETON_MAP_SRC,
        &[
            "bench_total_singleton_loop",
            "bench_total_singleton_o1",
            "bench_dynamic_map_alloc",
        ],
    )?;
    let (loop_sym, o1_sym, dyn_sym) = (syms[0], syms[1], syms[2]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let linear_rep = check_scaling(
        "total_singleton_map_loop_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(loop_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "loop call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&linear_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);

    let o1_rep = check_scaling(
        "total_singleton_map_o1_const_fold",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            for _ in 0..256 {
                let out = jit.call_by_name_owned(o1_sym, &mut ctx.borrow_mut(), &[arg]);
                assert!(out.is_ok(), "o1 call failed: {:?}", out.err());
                if let Ok(w) = out {
                    black_box(&w);
                    assert!(ctx.borrow_mut().heap.release(w).is_ok());
                }
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&o1_rep, BytesExpectation::ExpectZero, O1_MAX_RATIO);

    let dyn_rep = check_scaling(
        "dynamic_map_alloc_linear_256_to_2048",
        256,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(dyn_sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "dyn call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&dyn_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP);
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_quad_total_singleton_map",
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

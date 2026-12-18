//! Residual-ZIR duplicate `RecordGet`/`ArrayLen`/`StrLen`/`BytesLen` CSE &
//! `Theta` hoisting verification, 4-way differential parity (`zed-kernel ==
//! Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`), `live_objects() == 0`,
//! Core-0 Hardware-PMU `1x -> 8x` scaling (`<= 9.0x`, `ExpectZero`), and all 3
//! fail-closed negative controls for `zed_opt::cse_record_len`.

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

const CSE_RECORD_LEN_SRC: &str = r#"
type Header = { stride: int, bias: int, scale: int };

dup_record_and_len(h: Header, xs: [int], s: Utf8String, bs: Bytes, flag: bool) -> int {
  a = h.stride + h.stride + h.bias + h.bias;
  b = xs.len + xs.len + s.byte_len + s.byte_len + bs.len + bs.len;
  c = if flag { h.stride + xs.len + s.byte_len } else { h.bias + bs.len };
  a + b + c
}

loop_invariant_record_and_len(h: Header, xs: [int], bs: Bytes, n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    step = h.stride + h.stride + xs.len + xs.len + bs.len + bs.len;
    acc' = acc + step + (i mod 7);
  }.acc
}

@cryptosafe
crypto_proj_barrier(h: Header, bs: Bytes) -> int {
  h.stride + h.stride + bs.len + bs.len
}

make_header() -> Header = { .stride = 3; .bias = 5; .scale = 2; };
make_xs() -> [int] = [10, 20, 30, 40];
make_bs() -> Bytes = Bytes(1, 2, 3, 4, 5);

bench_cse_record_len_loop(n: int) -> int {
  h = make_header();
  xs = make_xs();
  bs = make_bs();
  loop_invariant_record_and_len(h, xs, bs, n)
}

main() -> int {
  h: Header = { .stride = 3; .bias = 5; .scale = 2; };
  xs = [10, 20, 30, 40];
  bs = Bytes(1, 2, 3, 4, 5);
  d1 = dup_record_and_len(h, xs, "zedpl", bs, true);
  d2 = dup_record_and_len(h, xs, "zedpl", bs, false);
  l1 = loop_invariant_record_and_len(h, xs, bs, 16);
  c1 = crypto_proj_barrier(h, bs);
  d1 + d2 + l1 + c1
}
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_perf_cse_record_len_{label}_{}_{id}",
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

fn count_proj_ops_in_fn(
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
    let mut rec_gets = 0usize;
    let mut len_ops = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::RecordGet(_) | PrimOp::TupleGet(_)) => rec_gets += 1,
                NodeKind::Prim(PrimOp::ArrayLen | PrimOp::StrLen | PrimOp::BytesLen) => {
                    len_ops += 1;
                }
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
    Ok((rec_gets, len_ops))
}

fn compile_post_pe_jit(
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "perf_cse_record_len_jit",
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
        "[perf_cse_record_len_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
fn test_01_duplicate_record_get_and_array_len_eliminated_in_residual_zir() -> Res {
    let off_unit = compile_source_with_mode(
        "cse_record_len_off",
        CSE_RECORD_LEN_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    let rel_unit = compile_source_with_mode(
        "cse_record_len_rel",
        CSE_RECORD_LEN_SRC,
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

    // Directly run cse_record_len on the Off ZIR to verify standalone pass elimination & hoisting.
    let mut standalone = off_zir.clone();
    let cse_rep = zed_opt::cse_record_len(&mut standalone)?;
    assert!(
        cse_rep.loads_eliminated > 0,
        "expected cse_record_len to eliminate duplicate RecordGet/ArrayLen/StrLen/BytesLen: {cse_rep:?}"
    );
    assert!(
        cse_rep.loads_hoisted > 0,
        "expected cse_record_len to hoist invariant Theta projections: {cse_rep:?}"
    );
    assert!(
        cse_rep.cryptosafe_skipped > 0,
        "expected @cryptosafe function to be skipped: {cse_rep:?}"
    );

    let (off_rec, off_len) =
        count_proj_ops_in_fn(off_zir, &off_unit.interner, "dup_record_and_len")?;
    let (rel_rec, rel_len) =
        count_proj_ops_in_fn(rel_zir, &rel_unit.interner, "dup_record_and_len")?;
    assert!(
        rel_rec < off_rec && rel_len < off_len,
        "expected Release CSE to reduce projections: off=({off_rec},{off_len}) rel=({rel_rec},{rel_len})"
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> Res {
    let rep = verify_differential_with_mode(
        "perf_cse_record_len_4way",
        CSE_RECORD_LEN_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("cse_record_len_bin");
    let unit = compile_source_with_mode(
        "perf_cse_record_len_elf",
        CSE_RECORD_LEN_SRC,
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
    let (jit, syms) = compile_post_pe_jit(
        CSE_RECORD_LEN_SRC,
        &[
            "loop_invariant_record_and_len",
            "make_header",
            "make_xs",
            "make_bs",
        ],
    )?;
    let (loop_sym, h_sym, xs_sym, bs_sym) = (syms[0], syms[1], syms[2], syms[3]);
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let h = jit.call_by_name_owned(h_sym, &mut ctx.borrow_mut(), &[])?;
    let xs = jit.call_by_name_owned(xs_sym, &mut ctx.borrow_mut(), &[])?;
    let bs = jit.call_by_name_owned(bs_sym, &mut ctx.borrow_mut(), &[])?;

    let rep = check_scaling(
        "cse_record_len_loop_512_to_4096",
        SCALE_SMALL_N,
        SAMPLES,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(loop_sym, &mut ctx.borrow_mut(), &[&h, &xs, &bs, arg]);
            assert!(out.is_ok(), "bench call failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                assert!(ctx.borrow_mut().heap.release(w).is_ok());
            }
        },
    )?;
    {
        let mut guard = ctx.borrow_mut();
        guard.heap.release(h)?;
        guard.heap.release(xs)?;
        guard.heap.release(bs)?;
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_scaling_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP);
    Ok(())
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> Res {
    let quad_res = check_scaling(
        "neg_quad_cse_record_len",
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

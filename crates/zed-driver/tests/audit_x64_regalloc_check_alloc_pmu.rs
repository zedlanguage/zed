//! Rideau–Leroy `O(N log N)` equational register-allocation translation validator (`check_alloc`)
//! audit for `zed/backend/x64_full/check_alloc.zed` + standalone Lean 4 soundness proof
//! `verify/lean/RegAllocCheck.lean`: hygiene, canonical formatting, 4-way `< 1 MB` stripped AOT ELF
//! parity (`debug_bytes == 0`, `0` compiler symbols, `live_objects() == 0`), Core-0 Hardware-PMU
//! `1x -> 8x` scaling, and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;

const PARITY_DRIVER_ZED: &str = r#"
import bytes_util.{gi, si};
import check_alloc.{check_alloc, check_par_copy_equiv};
import inst.{REG};
import ir.{IR, IrFunc, RegAllocPlan, TY};
import ir_validate.{ir_build_block_map};
import pipeline.{build_scaling_cfg};
import regalloc.{regalloc_fn};

local build_call_cfg() -> IrFunc = IrFunc(
  cryptosafe: false, host_features: 0, num_blocks: 1, block_start: [0], block_len: [5],
  ops: [IR[#param], IR[#const_i64], IR[#call], IR[#add], IR[#ret]],
  types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
  a0: [0, 0, 0, 0, 3], a1: [0, 0, 0, 2, 0], a2: [0, 0, 1, 0, 0],
  imm: [0, 7, 1, 0, 0], secret: [0, 0, 0, 0, 0],
  call_args: [1], phi_dsts: [], phi_srcs: [],
);

local build_two_phi_cfg() -> IrFunc = IrFunc(
  cryptosafe: false, host_features: 0, num_blocks: 2, block_start: [0, 3], block_len: [3, 4],
  ops: [IR[#const_i64], IR[#const_i64], IR[#jmp], IR[#block_param], IR[#block_param], IR[#add], IR[#ret]],
  types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
  a0: [0, 0, 1, 0, 1, 3, 5], a1: [0, 0, 0, 0, 0, 4, 0], a2: [0, 0, 2, 0, 0, 0, 0],
  imm: [10, 20, 0, 0, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0],
  call_args: [], phi_dsts: [3, 4], phi_srcs: [0, 1],
);

local check_code(fn: IrFunc, vblk: [int], ra: RegAllocPlan) -> int = match check_alloc(fn, vblk, ra) {
  #invalidPlan -> 1, #clobberViolation -> 2, #allocMismatch -> 3, _rep -> 0,
};

main() -> int {
  f_sc = build_scaling_cfg(12);
  v_sc = ir_build_block_map(f_sc) else #invalidIr -> [];
  c_ok = check_code(f_sc, v_sc, regalloc_fn(f_sc, v_sc, 5, 4, 13));
  c_sp = check_code(f_sc, v_sc, regalloc_fn(f_sc, v_sc, 1, 1, 2));

  f_call = build_call_cfg();
  v_call = ir_build_block_map(f_call) else #invalidIr -> [];
  ra_call = regalloc_fn(f_call, v_call, 5, 4, 13);
  c_call_ok = check_code(f_call, v_call, ra_call);
  c_call_clob = check_code(f_call, v_call, ra_call with {
    vreg_reg = si(ra_call.vreg_reg, 0, REG[#rdi]), vreg_spill = si(ra_call.vreg_spill, 0, -1),
  });
  c_resv = check_code(f_call, v_call, ra_call with {
    vreg_reg = si(ra_call.vreg_reg, 0, REG[#rsp]), vreg_spill = si(ra_call.vreg_spill, 0, -1),
  });
  c_unalign = check_code(f_call, v_call, ra_call with { sub_rsp = ra_call.sub_rsp + 8 });
  c_unsaved = check_code(f_call, v_call, ra_call with { callee_regs = [], callee_count = 0 });

  f_phi = build_two_phi_cfg();
  v_phi = ir_build_block_map(f_phi) else #invalidIr -> [];
  ra_phi = regalloc_fn(f_phi, v_phi, 5, 4, 13);
  c_phi_ok = check_code(f_phi, v_phi, ra_phi);
  r3 = gi(ra_phi.vreg_reg, 3, REG[#rbx]);
  c_phi_alias = check_code(f_phi, v_phi, ra_phi with {
    vreg_reg = si(ra_phi.vreg_reg, 4, r3), vreg_spill = si(ra_phi.vreg_spill, 4, -1),
  });
  c_live_clob = check_code(f_phi, v_phi, ra_phi with {
    vreg_reg = si(si(ra_phi.vreg_reg, 0, REG[#r12]), 1, REG[#r12]),
    vreg_spill = si(si(ra_phi.vreg_spill, 0, -1), 1, -1),
    callee_regs = [REG[#rbx], REG[#r12]], callee_count = 2, sub_rsp = 16,
  });

  pc_acyc = check_par_copy_equiv([1, 2], [0, 1], [2, 1], [1, 0], 10);
  pc_swap_ok = check_par_copy_equiv([0, 1], [1, 0], [10, 0, 1], [0, 1, 10], 10);
  pc_swap_bad = !check_par_copy_equiv([0, 1], [1, 0], [0, 1], [1, 0], 10);
  pc_3cyc_ok = check_par_copy_equiv([0, 1, 2], [1, 2, 0], [10, 0, 1, 2], [0, 1, 2, 10], 10);
  pc_clob_bad = !check_par_copy_equiv([0, 1], [1, 0], [5, 10, 0, 1], [0, 0, 1, 10], 10);

  ok_all = c_ok == 0 && c_sp == 0 && c_call_ok == 0 && c_call_clob == 2 && c_resv == 1
    && c_unalign == 1 && c_unsaved == 1 && c_phi_ok == 0 && c_phi_alias == 3 && c_live_clob == 2
    && pc_acyc && pc_swap_ok && pc_swap_bad && pc_3cyc_ok && pc_clob_bad;
  if ok_all then 15 else 0
}
"#;

const PMU_SCALING_DRIVER_ZED: &str = r#"
import check_alloc.{check_alloc, check_par_copy_equiv};
import ir.{IrFunc, RegAllocPlan};
import ir_validate.{ir_build_block_map};
import pipeline.{build_scaling_cfg};
import regalloc.{regalloc_fn};

struct BenchInput { fn: IrFunc, vblk: [int], ra: RegAllocPlan }

build_fixture(n: int) -> BenchInput {
  fn = build_scaling_cfg(n);
  vblk = ir_build_block_map(fn) else #invalidIr -> [];
  BenchInput(fn:, vblk:, ra: regalloc_fn(fn, vblk, 5, 4, 13))
}

run_check_alloc(inp: BenchInput) -> int = match check_alloc(inp.fn, inp.vblk, inp.ra) {
  #invalidPlan -> -1, #clobberViolation -> -2, #allocMismatch -> -3,
  rep -> rep.checked_insts + rep.checked_uses + rep.checked_phis,
};

struct ParCopyInput { dsts: [int], srcs: [int], seq_dsts: [int], seq_srcs: [int] }

build_par_copy_fixture(k: int) -> ParCopyInput {
  res = loop i {
    initial .ds: [int] = [];
    initial .ss: [int] = [];
    initial .sd: [int] = [];
    initial .sr: [int] = [];
    while i < k;
    ds' = ds.push(100 + i);
    ss' = ss.push(101 + i);
    sd' = sd.push(100 + i);
    sr' = sr.push(101 + i);
  };
  ParCopyInput(dsts: res.ds, srcs: res.ss, seq_dsts: res.sd, seq_srcs: res.sr)
}

run_par_copy_check(inp: ParCopyInput) -> int =
  if check_par_copy_equiv(inp.dsts, inp.srcs, inp.seq_dsts, inp.seq_srcs, 9) then inp.dsts.len else -1;

main() -> int = run_check_alloc(build_fixture(8)) + run_par_copy_check(build_par_copy_fixture(8));
"#;

fn verify_four_way_unit(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "[{tag}] pre-PE mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "[{tag}] post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "{tag}: 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes,
    );
    Ok(())
}

struct CompiledJitPair {
    jit: JitModule,
    build_fid: zed_zir::FuncId,
    run_fid: zed_zir::FuncId,
}

fn compile_jit_pair(
    tag: &str,
    src: &str,
    build_name: &str,
    run_name: &str,
) -> Result<CompiledJitPair, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mcfg = MixConfig {
        budget_policy: zed_stage::MixBudgetPolicy::ResidualizeOnLimit,
        ..MixConfig::default()
    };
    let mixed = mix_staged_unit(&cu.staged, &mut interner, mcfg, &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let find_fn = |name: &str| {
        module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| interner.resolve(f.name) == Some(name))
            .map(|(id, _)| id)
            .ok_or_else(|| format!("missing `{name}` in `{tag}`"))
    };
    let build_fid = find_fn(build_name)?;
    let run_fid = find_fn(run_name)?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok(CompiledJitPair {
        jit,
        build_fid,
        run_fid,
    })
}

struct PrebuiltArgFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
    live_baseline: u64,
}

impl Drop for PrebuiltArgFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let owned = std::mem::replace(&mut self.arg, OwnedWord::int(0));
        let _ = ctx.heap.release(owned);
        assert_eq!(ctx.heap.live_objects(), 0, "RC leak dropping fixture");
    }
}

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "{}: {:.2}x > {:.1}x (preferred {:.1}x)",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

fn run_prebuilt_pmu(
    label: &str,
    pair: &CompiledJitPair,
    small_n: usize,
    min_ratio: f64,
) -> TestRes {
    let rep = check_scaling_fresh(
        label,
        small_n,
        PMU_RUNS,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(i64::try_from(n).unwrap_or(i64::MAX));
            let arg_res = pair
                .jit
                .call_func_owned(pair.build_fid, &mut ctx, &[&n_arg]);
            assert!(
                arg_res.is_ok(),
                "{label}: build_fixture failed: {arg_res:?}"
            );
            let arg = arg_res.unwrap_or_else(|_| OwnedWord::int(0));
            let live_baseline = ctx.heap.live_objects();
            PrebuiltArgFixture {
                ctx: RefCell::new(ctx),
                arg,
                live_baseline,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out_res = pair.jit.call_func_owned(pair.run_fid, &mut ctx, &[&fx.arg]);
            assert!(out_res.is_ok(), "{label}: run_fn failed: {out_res:?}");
            let out = out_res.unwrap_or_else(|_| OwnedWord::int(0));
            let val = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(val > 0, "{label}: unexpected validator failure {val}");
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(
                ctx.heap.live_objects(),
                fx.live_baseline,
                "{label}: RC leak"
            );
            drop(ctx);
            keep(&val.cast_unsigned());
            drop(fx);
        },
    )?;
    assert_pmu_linear(&rep, min_ratio)
}

#[test]
fn t01_hygiene_check_alloc_zed_and_lean_proof() -> TestRes {
    let zed_path = repo_root().join("zed/backend/x64_full/check_alloc.zed");
    let src = fs::read_to_string(&zed_path)?;
    assert!(src.lines().count() <= 500, "check_alloc.zed > 500 LOC");
    let max_col = src.lines().map(str::len).max().unwrap_or(0);
    assert!(max_col <= 110, "check_alloc.zed > 110 cols ({max_col})");
    assert!(!src.contains(concat!(".filt", "er(")), "forbid filter");
    assert!(!src.to_ascii_lowercase().contains(concat!("zed", "lang")));
    assert!(!src.contains(concat!("/", "home/")) && !src.contains(concat!("/", "working_dir/")));

    let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("canon fmt err: {e:?}"))?;
    let mut it = zed_intern::Interner::new();
    let m_orig = parse_module_with_mode(FileId(0), &src, &mut it, DotAssign);
    let m_canon = parse_module_with_mode(FileId(0), &canon.formatted, &mut it, DotAssign);
    assert!(m_orig.errors.is_empty() && m_canon.errors.is_empty());
    check_modules_structurally_equal_with_mode(
        &m_orig.arena,
        &it,
        &m_orig.top_decls,
        &m_canon.arena,
        &it,
        &m_canon.top_decls,
        DotAssign,
    )
    .map_err(|e| format!("AST mismatch: {e:?}"))?;

    let lean = fs::read_to_string(repo_root().join("verify/lean/RegAllocCheck.lean"))?;
    assert!(!lean.contains("sorry") && !lean.contains("\naxiom "));
    assert!(lean.contains("theorem check_alloc_live_out_sound"));
    assert!(lean.contains("#guard_msgs in"));
    Ok(())
}

#[test]
fn t02_four_way_parity_and_under_1mb_elf_check_alloc() -> TestRes {
    let (_tmp_d, entry) = stage_backend_driver(
        "zed/backend/x64_full",
        "check_alloc_parity",
        PARITY_DRIVER_ZED,
    )?;
    let (linked, cu) = link_and_compile_dot("check_alloc_parity", &entry)?;
    verify_four_way_unit("check_alloc_parity", &linked, &cu, "int:15")
}

#[test]
fn t03_pmu_scaling_1x_to_8x_check_alloc_and_par_copy() -> TestRes {
    let (_tmp_d, entry) = stage_backend_driver(
        "zed/backend/x64_full",
        "check_alloc_pmu",
        PMU_SCALING_DRIVER_ZED,
    )?;
    let (linked, _cu) = link_and_compile_dot("check_alloc_pmu", &entry)?;
    let alloc_pair = compile_jit_pair(
        "check_alloc_pmu_cfg",
        &linked,
        "build_fixture",
        "run_check_alloc",
    )?;
    run_prebuilt_pmu("x64_check_alloc_64_to_512_blocks", &alloc_pair, 64, 5.0)?;
    let pc_pair = compile_jit_pair(
        "check_alloc_pmu_pc",
        &linked,
        "build_par_copy_fixture",
        "run_par_copy_check",
    )?;
    run_prebuilt_pmu("x64_check_par_copy_128_to_1024_moves", &pc_pair, 128, 5.0)
}

#[test]
fn t04_pmu_fail_closed_negative_controls() -> TestRes {
    let neg_super = check_scaling(
        "neg_super_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_sub_lcg_const",
        1_024,
        3,
        |n| n,
        |&_n| {
            let mut s = 0x9E37_79B9_7F4A_7C15u64;
            for _ in 0..64 {
                s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_alloc_unexpected",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

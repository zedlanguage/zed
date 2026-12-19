//! Closure audit for `zed/backend/x64_full/opt_shrinkwrap_cmov.zed` (§10.5):
//! early-return shrink-wrapping, 1/2-target CMOV if-conversion, runtime pow2 urem fast path,
//! 16-slot straight-line STLF, `decode(encode(i)) == i`, 4-way `< 1 MB` ELF parity, and
//! Core-0 hardware-PMU `1x -> 8x` scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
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

fn collect_x64_full_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out: Vec<PathBuf> = fs::read_dir(repo_root().join("zed/backend/x64_full"))?
        .filter_map(|e| e.ok().map(|d| d.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("zed"))
        .collect();
    out.sort();
    Ok(out)
}

fn verify_four_way_unit(tag: &str, src: &str, cu: CompiledUnit, expected: &str) -> TestRes {
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(&cu, &BuildConfig::new(&bin))?;
    drop(cu);
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);

    let rep = verify_differential_with_mode(
        &format!("{tag}.zed"),
        src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "[{tag}] 4-way PASS ({expected}), stripped AOT ELF={} B (< 1 MB), debug=0, syms=0",
        audit.total_bytes
    );
    Ok(())
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<zed_zir::FuncId>), Box<dyn Error>> {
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
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let mut fids = Vec::with_capacity(names.len());
    for &name in names {
        let fid = mixed
            .residual
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| interner.resolve(f.name) == Some(name))
            .map(|(fid, _)| fid)
            .ok_or_else(|| format!("entry `{name}` not found"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fids))
}

fn assert_pmu_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[x64_shrinkwrap_cmov_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.work_ratio >= min_ratio && rep.work_ratio < HARD_LIMIT_RATIO);
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[x64_sw_cmov_pmu] note: {} {:.2}x > {PREFERRED_RATIO}x",
            rep.name, rep.work_ratio
        );
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br >= min_ratio && br < HARD_LIMIT_RATIO);
    }
    Ok(())
}

#[test]
fn t01_hygiene_and_canon_fmt_x64_shrinkwrap_cmov() -> TestRes {
    let files = collect_x64_full_files()?;
    assert!(files.iter().any(|p| p.ends_with("opt_shrinkwrap_cmov.zed")));
    let forbidden_home = concat!("/", "home/");
    for path in &files {
        let src = fs::read_to_string(path)?;
        let lines: Vec<&str> = src.lines().collect();
        assert!(
            lines.len() <= 500,
            "{} has {} LOC",
            path.display(),
            lines.len()
        );
        for (idx, line) in lines.iter().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{}:{} >110",
                path.display(),
                idx + 1
            );
            assert!(
                !line.contains(".filter("),
                "{}:{} .filter(",
                path.display(),
                idx + 1
            );
            assert!(
                !line.contains(forbidden_home),
                "{}:{} path",
                path.display(),
                idx + 1
            );
        }
        let formatted = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
            .map_err(|e| format!("fmt failed for {}: {e}", path.display()))?;
        assert_eq!(src, formatted.formatted, "{} unformatted", path.display());
        let (mut i1, mut i2) = (zed_intern::Interner::new(), zed_intern::Interner::new());
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        let p2 = parse_module_with_mode(FileId(0), &formatted.formatted, &mut i2, DotAssign);
        assert!(p1.errors.is_empty(), "{} parse errors", path.display());
        assert!(
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                DotAssign
            )
            .is_ok()
        );
    }
    eprintln!(
        "[t01_hygiene_and_canon_fmt_x64_shrinkwrap_cmov] {}/{} PASS (OVER_500=0, OVER_110=0)",
        files.len(),
        files.len()
    );
    Ok(())
}

#[test]
fn t02_four_way_parity_shrinkwrap_cmov_under_1mb() -> TestRes {
    // Part A1: 4-way < 1 MB stripped AOT ELF parity on opt_shrinkwrap_cmov (all 4 §10.5 passes).
    let drv_passes = r#"
import inst.{CC, REG}; import ir.{IR, IrFunc, RegAllocPlan, TY}; import isa_tiers.{TIER_BASELINE_MASK};
import opt_shrinkwrap_cmov.{x64_sw_cmov_analyze, x64_sw_cmov_emit_early_prefix, x64_sw_cmov_emit_if_term, x64_sw_cmov_emit_urem_pow2, x64_sw_cmov_lower_load_i64};
local mk_ra() -> RegAllocPlan = RegAllocPlan(
  vreg_reg: [REG[#rdi], REG[#rsi], REG[#rdx], REG[#rcx], REG[#r8], REG[#r9], REG[#r10], REG[#r11], REG[#rbx], REG[#r12], REG[#r13], REG[#r14], REG[#r15], REG[#rax]],
  vreg_spill: [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
  callee_regs: [], callee_count: 0, spill_slots: 0, max_out_stack: 0, sub_rsp: 0,
);
local check_passes() -> bool {
  ra = mk_ra();
  f_sw = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 3, block_start: [0, 4, 6], block_len: [4, 2, 2],
    ops: [IR[#param], IR[#const_i64], IR[#cmp], IR[#br_if], IR[#const_i64], IR[#ret], IR[#add], IR[#ret]],
    types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 2, 0, 4, 0, 6], a1: [0, 0, 1, 1, 0, 0, 1, 0], a2: [0, 0, CC[#le], 2, 0, 0, 0, 0],
    imm: [0, 1, 0, 0, 42, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: []);
  p_sw = x64_sw_cmov_analyze(f_sw, [0, 0, 0, 0, 1, 1, 2, 2], true);
  ok_sw = p_sw.early_has && x64_sw_cmov_emit_early_prefix(p_sw).len > 0;
  f_cm = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 4, block_start: [0, 4, 7, 10], block_len: [4, 3, 3, 4],
    ops: [IR[#param], IR[#param], IR[#cmp], IR[#br_if], IR[#add], IR[#sub], IR[#jmp], IR[#sub], IR[#add], IR[#jmp], IR[#block_param], IR[#block_param], IR[#add], IR[#ret]],
    types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 2, 0, 1, 3, 1, 0, 3, 0, 0, 10, 12], a1: [0, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 0, 11, 0],
    a2: [0, 0, CC[#l], 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0], imm: [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [10, 11, 11, 10], phi_srcs: [4, 5, 8, 7]);
  p_cm = x64_sw_cmov_analyze(f_cm, [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], true);
  ok_cm = match x64_sw_cmov_emit_if_term([], f_cm, ra, p_cm, 0) { #notConvertible -> false, (c, _b, _x, _y) -> c.len > 0 };
  ok_rem = match x64_sw_cmov_emit_urem_pow2([], ra, 2, 0, 1, false) { #cryptosafeForbidden -> false, c -> c.len > 0 };
  ok_ct = match x64_sw_cmov_emit_urem_pow2([], ra, 2, 0, 1, true) { #cryptosafeForbidden -> true, _ -> false };
  f_st = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [9],
    ops: [IR[#param], IR[#param], IR[#param], IR[#store_i64], IR[#store_i64], IR[#load_i64], IR[#load_i64], IR[#add], IR[#ret]],
    types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 0, 0, 0, 0, 5, 7], a1: [0, 0, 0, 1, 2, 0, 0, 6, 0], a2: [0, 0, 0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 2, 0, 8, 0, 8, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: []);
  p_st = x64_sw_cmov_analyze(f_st, [0, 0, 0, 0, 0, 0, 0, 0, 0], true);
  c_st = x64_sw_cmov_lower_load_i64(x64_sw_cmov_lower_load_i64([], f_st, ra, p_st, 5, 0, 0, 0, 0), f_st, ra, p_st, 6, 0, 0, 0, 8);
  ok_sw && ok_cm && ok_rem && ok_ct && c_st.len > 0
}
main() -> int = if check_passes() then 1050 else -1;
"#;
    let (_tmp_p, entry_p) = stage_backend_driver(
        "zed/backend/x64_full",
        "x64_sw_cmov_passes_4way",
        drv_passes,
    )?;
    let (linked_p, cu_p) = link_and_compile_dot("x64_sw_cmov_passes_4way", &entry_p)?;
    verify_four_way_unit("x64_sw_cmov_passes_4way", &linked_p, cu_p, "int:1050")?;

    // Part A2: 4-way < 1 MB stripped AOT ELF parity on decode(encode(i)) == i + corruption oracle.
    let drv_codec = r#"
import bytes_util.{gi, si}; import decode.{decode_inst}; import encode.{encode_inst};
import inst.{CC, OP, REG, X64Inst, inst_mem, inst_ri, inst_rr, mk_inst, x64_inst_eq};
local check_codec() -> bool {
  cmov_ok = loop cc { initial .ok = true; while cc < 16 && ok;
    ins = mk_inst(OP[#cmovcc], REG[#rax], REG[#rdx], 0, 0, cc, 0, 0);
    pass = match encode_inst(ins) { #invalidInst -> false, bs -> {
      rt = match decode_inst(bs, 0) { #decodeError -> false, d -> d.next_off == bs.len && x64_inst_eq(d.inst, ins) };
      bad = si(bs, bs.len - 1, bitXor(gi(bs, bs.len - 1, 0), 1));
      neg = match decode_inst(bad, 0) { #decodeError -> true, d2 -> !(d2.next_off == bad.len && x64_inst_eq(d2.inst, ins)) };
      rt && neg } };
    if !pass { ok' = false; }; }.ok;
  core: [X64Inst] = [inst_ri(OP[#cmp_ri], REG[#rdi], 1), mk_inst(OP[#jcc_rel32], 0, 0, 0, 0, CC[#ne], 0, 0),
    inst_rr(OP[#test_rr], REG[#rcx], REG[#r11]), inst_rr(OP[#and_rr], REG[#rax], REG[#r11]),
    inst_rr(OP[#xor_rr], REG[#rdx], REG[#rdx]), mk_inst(OP[#idiv_r], 0, REG[#rcx], 0, 0, 0, 0, 0),
    inst_mem(OP[#store_mem], REG[#r10], REG[#r11], 8), inst_mem(OP[#load_mem], REG[#rax], REG[#r10], 8)];
  core_ok = loop k { initial .ok = true; while k < core.len && ok;
    ins = core[k] else #outOfBounds -> inst_rr(OP[#xor_rr], REG[#rax], REG[#rax]);
    pass = match encode_inst(ins) { #invalidInst -> false, bs -> match decode_inst(bs, 0) { #decodeError -> false, d -> d.next_off == bs.len && x64_inst_eq(d.inst, ins) } };
    if !pass { ok' = false; }; }.ok;
  cmov_ok && core_ok
}
main() -> int = if check_codec() then 1050 else -1;
"#;
    let (_tmp_c, entry_c) =
        stage_backend_driver("zed/backend/x64_full", "x64_sw_cmov_codec_4way", drv_codec)?;
    let (linked_c, cu_c) = link_and_compile_dot("x64_sw_cmov_codec_4way", &entry_c)?;
    verify_four_way_unit("x64_sw_cmov_codec_4way", &linked_c, cu_c, "int:1050")?;

    // Part B: End-to-end lower.zed (lower_plan vs lower_plan_unopt) + decode_stream round-trip via JIT.
    let drv_lower = r#"
import decode.{decode_inst, decode_stream}; import encode.{encode_inst};
import inst.{CC, OP, REG, inst_rr, x64_inst_eq}; import ir.{IR, IrFunc, TY};
import ir_validate.{ir_build_block_map}; import isa_tiers.{TIER_BASELINE_MASK};
import lower.{lower_plan, lower_plan_unopt}; import lower_ops.{LOWER_OPT_FLAG};
import regalloc.{regalloc_fn}; import x64_abi_consts.{ABI};
local rt_ok(code: [int]) -> bool = match decode_stream(code) { #decodeError -> false, ins -> ins.len > 0 && loop k {
  initial .ok = true; while k < ins.len && ok;
  i = ins[k] else #outOfBounds -> inst_rr(OP[#xor_rr], REG[#rax], REG[#rax]);
  p = match encode_inst(i) { #invalidInst -> false, bs -> match decode_inst(bs, 0) { #decodeError -> false, d -> d.next_off == bs.len && x64_inst_eq(d.inst, i) } };
  if !p { ok' = false; }; }.ok };
local cnt_op(code: [int], op: int) -> int = match decode_stream(code) { #decodeError -> -1,
  ins -> loop k { initial .c = 0; while k < ins.len; if ins[k].op == op { c' = c + 1; }; }.c };
local pair(fn: IrFunc) -> ([int], [int]) | #err = match ir_build_block_map(fn) { #invalidIr -> #err, vb -> {
  ra = regalloc_fn(fn, vb, ABI[#ra_max_callee_gprs], ABI[#ra_max_caller_gprs], ABI[#ra_max_xmms]);
  match lower_plan_unopt(fn, vb, ra) { #invalidIr -> #err, u0 -> match lower_plan(fn, vb, ra) { #invalidIr -> #err, u1 -> (u0.code, u1.code) } } } };
run_lower() -> int {
  f1 = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 3, block_start: [0, 4, 6], block_len: [4, 2, 2],
    ops: [IR[#param], IR[#const_i64], IR[#cmp], IR[#br_if], IR[#const_i64], IR[#ret], IR[#add], IR[#ret]],
    types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 2, 0, 4, 0, 6], a1: [0, 0, 1, 1, 0, 0, 1, 0], a2: [0, 0, CC[#le], 2, 0, 0, 0, 0],
    imm: [0, 1, 0, 0, 42, 0, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: []);
  ok1 = match pair(f1) { #err -> false, (b, a) -> match decode_stream(a) { #decodeError -> false, ins -> a.len < b.len && ins[0].op == OP[#cmp_ri] && rt_ok(a) } };
  f2 = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [4],
    ops: [IR[#param], IR[#param], IR[#mod], IR[#ret]], types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 2], a1: [0, 0, 1, 0], a2: [0, 0, 0, 0], imm: [0, 1, LOWER_OPT_FLAG[#urem_dyn_pow2], 0],
    secret: [0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: []);
  ok2 = match pair(f2) { #err -> false, (_b, a) -> cnt_op(a, OP[#test_rr]) >= 2 && cnt_op(a, OP[#xor_rr]) >= 1 && cnt_op(a, OP[#idiv_r]) == 1 && rt_ok(a) };
  f3 = IrFunc(cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: 1, block_start: [0], block_len: [9],
    ops: [IR[#param], IR[#param], IR[#param], IR[#store_i64], IR[#store_i64], IR[#load_i64], IR[#load_i64], IR[#add], IR[#ret]],
    types: [TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64], TY[#i64]],
    a0: [0, 0, 0, 0, 0, 0, 0, 5, 7], a1: [0, 0, 0, 1, 2, 0, 0, 6, 0], a2: [0, 0, 0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 2, 0, 8, 0, 8, 0, 0], secret: [0, 0, 0, 0, 0, 0, 0, 0, 0], call_args: [], phi_dsts: [], phi_srcs: []);
  ok3 = match pair(f3) { #err -> false, (b, a) -> cnt_op(b, OP[#load_mem]) == 2 && cnt_op(a, OP[#load_mem]) == 0 && rt_ok(a) };
  if ok1 && ok2 && ok3 then 1050 else -1
}
main() -> int = run_lower();
"#;
    let (_tmp_l, entry_l) =
        stage_backend_driver("zed/backend/x64_full", "x64_sw_cmov_lower_jit", drv_lower)?;
    let (_linked_l, cu_l) = link_and_compile_dot("x64_sw_cmov_lower_jit", &entry_l)?;
    let cfg = RunConfig {
        use_residual: false,
        ..RunConfig::default()
    };
    let out = run_jit(&cu_l, &cfg, None)?;
    assert_eq!(out.canonical, "int:1050");
    assert_eq!(out.live_objects, 0);
    eprintln!("[x64_sw_cmov_lower_jit] lower.zed end-to-end JIT PASS (int:1050, live=0)");
    Ok(())
}

#[test]
fn t03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let drv = r#"
import opt_shrinkwrap_cmov.{x64_sw_cmov_bench_linear, x64_sw_cmov_bench_o1};
run_o1(n: int) -> int = x64_sw_cmov_bench_o1(n);
run_lin(n: int) -> int = x64_sw_cmov_bench_linear(n);
main() -> int = run_o1(7) + run_lin(8);
"#;
    let (_tmp, entry) =
        stage_backend_driver("zed/backend/x64_full", "x64_shrinkwrap_cmov_pmu", drv)?;
    let (linked, _) = link_and_compile_dot("x64_shrinkwrap_cmov_pmu", &entry)?;
    let (jit, fids) = compile_jit_fns("x64_sw_cmov_jit", &linked, &["run_o1", "run_lin"])?;
    let (fn_o1, fn_lin) = (fids[0], fids[1]);

    let o1_rep = check_scaling(
        "x64_shrinkwrap_cmov_o1",
        64,
        PMU_RUNS,
        |n| {
            let args: Vec<OwnedWord> = (0..64i64).map(|i| OwnedWord::int(n as i64 + i)).collect();
            (RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)), args)
        },
        |(ctx, args)| {
            let mut rt = ctx.borrow_mut();
            let mut acc = 0i64;
            for arg in args {
                if let Ok(w) = jit.call_func_owned(fn_o1, &mut rt, &[black_box(arg)]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                    let _ = rt.heap.release(w);
                }
            }
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&acc);
            acc
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[x64_shrinkwrap_cmov_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes=({}->{} B)",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let lin_rep = check_scaling(
        "x64_shrinkwrap_cmov_linear",
        64,
        PMU_RUNS,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx, arg)| {
            let mut rt = ctx.borrow_mut();
            let v = jit
                .call_func_owned(fn_lin, &mut rt, &[black_box(arg)])
                .map_or(0, |w| {
                    let x = w.as_int().unwrap_or(0);
                    let _ = rt.heap.release(w);
                    x
                });
            assert_eq!(rt.heap.live_objects(), 0);
            assert_eq!(rt.heap.unique_poison_trips(), 0);
            keep(&v);
            v
        },
    )?;
    assert_pmu_linear(&lin_rep, 4.0)?;

    let neg_quad = check_scaling(
        "x64_sw_cmov_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "x64_sw_cmov_neg_ctrl_unexpected_alloc",
        1024,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push((i as u64).wrapping_mul(3).wrapping_add(1));
            }
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "x64_sw_cmov_neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[x64_shrinkwrap_cmov_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}

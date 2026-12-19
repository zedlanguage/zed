//! Staged 2D Levenshtein DP & Anti-Diagonal Wavefront `O(min(m, n))` Ring-2 Dispatch:
//! zero dead `zed_wf_auto_*` stubs, real `zed_rt_wavefront_tiled_2d_run` dispatch,
//! `tile_middle_unswitch_boundaries_2d` unswitching, 4-way `< 1 MB` stripped ELF parity,
//! `O(min(m, n))` memory scaling, Core-0 PMU speedup vs `--opt off`, and 3 negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    assert_bytes_ratio, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::wavefront_tiled::{
    WavefrontTileRegion, classify_tile_region_in_grid, extract_wavefront_2d_families,
    plan_wavefront_tile_regions_2d, unswitch_wavefront_2d_interior_body,
};
use zed_codegen::{
    AotConfig, AotOutputMode, BodyBinOp, BodyInst, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, LoopBodyKind, LoopBodyProgram, OptLevel, compute_loop_body_digest,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LEV_AND_STENCIL_SRC: &str = "\
local type Sym = int[0..=3]; local type U31 = int[0..=2147483647];
gen_seq(len: int[0..=100000], seed: U31) -> [Sym] = loop i {
  initial .syms: [Sym] = []; initial .state: U31 = seed; while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647); state' = s; syms' = syms.push(bitAnd(shr(s, 16), 3));
}.syms;
lev_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1] + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1))
    with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i; d[m][n] else #notFound -> 0
}
lev_rec(a: [Sym], b: [Sym], i: int, j: int) -> int =
  if i <= 0 then j else if j <= 0 then i else min(min(lev_rec(a, b, i - 1, j) + 1, lev_rec(a, b, i, j - 1) + 1),
    lev_rec(a, b, i - 1, j - 1) + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1));
make_grid(n: int) -> [f64] = loop idx {
  initial .xs: [f64] = []; while idx < n * n;
  xs' = xs.push(if (idx mod 3) == 0 then 1.25 else 0.75);
}.xs;
stencil_5pt(grid: [f64], n: int) -> f64 = loop i {
  initial .acc = 0.0; while i < n - 2;
  row_acc = loop j {
    initial .rs = 0.0; while j < n - 2; r = i + 1; c = j + 1;
    ctr = grid[r * n + c] else #outOfBounds -> 0.0; up = grid[(r - 1) * n + c] else #outOfBounds -> 0.0;
    dn = grid[(r + 1) * n + c] else #outOfBounds -> 0.0; lf = grid[r * n + c - 1] else #outOfBounds -> 0.0;
    rt = grid[r * n + c + 1] else #outOfBounds -> 0.0;
    rs' = rs + 0.5 * ctr + 0.125 * (up + dn + lf + rt);
  }.rs; acc' = acc + row_acc;
}.acc;
main() -> int {
  sa = gen_seq(12, 42); sb = gen_seq(7, 99); st = stencil_5pt(make_grid(10), 10);
  lev_2d(sa, sb, 12, 7) + lev_rec(sa, sb, 12, 7) + lev_rec(sb, sa, 7, 12) + (if st > 0.0 then 1 else 0)
}";

fn compile_at(level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "wf_lev_ring2.zed",
        LEV_AND_STENCIL_SRC,
        CompileConfig::at(level),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn aot_cfg(u: &CompiledUnit) -> AotConfig {
    AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: u.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    }
}

fn compile_jit(u: &CompiledUnit, opt: OptLevel, proof: bool) -> Result<JitModule, Box<dyn Error>> {
    let r = u.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        enable_proof_opts: proof,
        atoms: u.atoms,
    };
    Ok(JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        cfg,
    )?)
}

fn find_fn(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let r = cu.residual().ok_or("missing residual")?;
    r.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

fn call_i64(
    j: &JitModule,
    f: zed_zir::FuncId,
    c: &mut RtContext,
    a: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let out = j.call_func_owned(f, c, a)?;
    let val = out.as_int().ok_or("expected int")?;
    c.heap.release(out)?;
    Ok(val)
}

fn call_f64(
    j: &JitModule,
    f: zed_zir::FuncId,
    c: &mut RtContext,
    a: &[&OwnedWord],
) -> Result<f64, Box<dyn Error>> {
    let out = j.call_func_owned(f, c, a)?;
    let val = out.as_f64().ok_or("expected f64")?;
    c.heap.release(out)?;
    Ok(val)
}

fn build_boundary_guarded_body() -> LoopBodyProgram {
    use BodyBinOp::{Add, Le, Lt, Ne, Or};
    use BodyInst::{Bin, ConstInt, Param, Select};
    let s = |cond, then_val, else_val| Select {
        cond,
        then_val,
        else_val,
    };
    let mut insts: Vec<BodyInst> = (0..7).map(Param).collect();
    insts.push(ConstInt(1));
    for (op, a, b) in [
        (Le, 5, 7),
        (Le, 6, 7),
        (Or, 8, 9),
        (Ne, 0, 1),
        (Add, 4, 11),
        (Lt, 2, 3),
    ] {
        insts.push(Bin(op, a, b));
    }
    insts.extend([
        s(13, 2, 3),
        Bin(Add, 14, 7),
        Bin(Lt, 12, 15),
        s(16, 12, 15),
        ConstInt(2),
        Bin(Add, 17, 18),
        s(10, 19, 17),
    ]);
    let digest = compute_loop_body_digest(
        LoopBodyKind::Wavefront2D,
        7,
        &insts,
        20,
        false,
        Digest::ZERO,
    );
    LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot: 20,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest,
    }
}

#[test]
fn t01_zero_dead_stubs_real_dispatch_and_unswitch_regions() -> TestRes {
    let unit = compile_at(MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert!(!extract_wavefront_2d_families(&res.residual_module, &opt).is_empty());

    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &aot_cfg(&unit),
    )?;
    let text = String::from_utf8_lossy(&obj.bytes);
    assert!(!text.contains("zed_wf_auto_"));
    assert!(text.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(text.contains("zed_wf_fam_t"));

    let regs = plan_wavefront_tile_regions_2d(64, 64, 1, 1, 1, 1);
    assert_eq!(
        classify_tile_region_in_grid(1, 32, 1, 32, &regs),
        WavefrontTileRegion::Interior
    );
    assert_eq!(
        classify_tile_region_in_grid(0, 32, 1, 32, &regs),
        WavefrontTileRegion::Border
    );
    let unsw = unswitch_wavefront_2d_interior_body(&build_boundary_guarded_body());
    assert!(unsw.interior_body.is_some());
    assert!(unsw.eliminated_boundary_cmps >= 2 && unsw.eliminated_selects >= 1);
    Ok(())
}

#[test]
fn t02_four_way_parity_and_stripped_elf_levenshtein_and_stencil() -> TestRes {
    let rep = verify_differential_with_mode(
        "wf_lev_ring2_parity",
        LEV_AND_STENCIL_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_at(MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = compile_jit(&unit, OptLevel::Speed, true)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_v = call_i64(&jit, find_fn(&unit, "main")?, &mut ctx, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(rep.kernel_canonical, format!("int:{main_v}"));

    let out_dir = std::env::temp_dir().join(format!("zed_wf_lev_ring2_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe = out_dir.join("wf_lev_ring2_elf");
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &aot_cfg(&unit),
    )?;
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    link_executable(&obj, &lcfg)?;
    let elf_bytes = fs::read(&exe)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        assert!(!sym.name.contains("zed_wf_auto_"));
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied), "leaked `{}`", sym.name);
        }
    }
    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn measure_i64(
    name: &str,
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &RefCell<RtContext>,
    args: &[&OwnedWord],
) -> Result<(i64, u64), Box<dyn Error>> {
    let val = call_i64(jit, fid, &mut ctx.borrow_mut(), args)?;
    let rep = check_scaling(
        name,
        1,
        3,
        |sz| sz,
        |&sz| {
            let (mut acc, mut c) = (0i64, ctx.borrow_mut());
            for _ in 0..sz {
                acc = acc.wrapping_add(call_i64(jit, fid, &mut c, args).unwrap_or(0));
            }
            keep(&acc);
            acc
        },
    )?;
    Ok((val, rep.work_small))
}

fn measure_f64(
    name: &str,
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &RefCell<RtContext>,
    args: &[&OwnedWord],
) -> Result<(f64, u64), Box<dyn Error>> {
    let val = call_f64(jit, fid, &mut ctx.borrow_mut(), args)?;
    let rep = check_scaling(
        name,
        1,
        3,
        |sz| sz,
        |&sz| {
            let (mut acc, mut c) = (0.0f64, ctx.borrow_mut());
            for _ in 0..sz {
                acc += call_f64(jit, fid, &mut c, args).unwrap_or(0.0);
            }
            keep(&acc);
            acc
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok((val, rep.work_small))
}

fn run_negative_controls() -> TestRes {
    let neg_super = check_scaling(
        "neg_super",
        64,
        3,
        |sz| sz,
        |&sz| {
            let mut acc = 0u64;
            for i in 0..sz {
                for j in 0..sz {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_sub",
        64,
        3,
        |sz| sz,
        |&_sz| {
            let mut s = 1u64;
            for i in 0..4096usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err()
    );

    let neg_alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |sz| sz,
        |&sz| {
            let len = black_box((0..sz as u64).collect::<Vec<_>>()).len() as u64;
            keep(&len);
        },
    )?;
    assert!(assert_bytes_ratio(&neg_alloc, BytesExpectation::ExpectZero).is_err());
    Ok(())
}

#[test]
fn t03_core0_pmu_min_mn_memory_speedup_and_negative_controls() -> TestRes {
    let (u_off, u_rel) = (
        compile_at(MiddleEndLevel::Off)?,
        compile_at(MiddleEndLevel::Release)?,
    );
    let j_off = compile_jit(&u_off, OptLevel::Fast, false)?;
    let j_rel = compile_jit(&u_rel, OptLevel::Speed, true)?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let [w256, w64, w48, s42, s99] = [256, 64, 48, 42, 99].map(OwnedWord::int);
    let seq_a = j_rel.call_func_owned(
        find_fn(&u_rel, "gen_seq")?,
        &mut ctx.borrow_mut(),
        &[&w256, &s42],
    )?;
    let seq_b = j_rel.call_func_owned(
        find_fn(&u_rel, "gen_seq")?,
        &mut ctx.borrow_mut(),
        &[&w256, &s99],
    )?;
    let g48 = j_rel.call_func_owned(
        find_fn(&u_rel, "make_grid")?,
        &mut ctx.borrow_mut(),
        &[&w48],
    )?;

    let lev_args = [&seq_a, &seq_b, &w64, &w64];
    let (d0, ins_l0) = measure_i64(
        "lev_off",
        &j_off,
        find_fn(&u_off, "lev_2d")?,
        &ctx,
        &lev_args,
    )?;
    let (d1, ins_l1) = measure_i64(
        "lev_rel",
        &j_rel,
        find_fn(&u_rel, "lev_2d")?,
        &ctx,
        &lev_args,
    )?;
    assert_eq!(d0, d1);
    eprintln!(
        "[PMU] lev_2d(64x64): {ins_l0} -> {ins_l1} ({:.2}x)",
        ins_l0 as f64 / ins_l1.max(1) as f64
    );
    assert!(ins_l1 < ins_l0);

    let st_args = [&g48, &w48];
    let (st0, ins_s0) = measure_f64(
        "st_off",
        &j_off,
        find_fn(&u_off, "stencil_5pt")?,
        &ctx,
        &st_args,
    )?;
    let (st1, ins_s1) = measure_f64(
        "st_rel",
        &j_rel,
        find_fn(&u_rel, "stencil_5pt")?,
        &ctx,
        &st_args,
    )?;
    assert_eq!(st0.to_bits(), st1.to_bits());
    eprintln!(
        "[PMU] stencil_5pt(48x48): {ins_s0} -> {ins_s1} ({:.2}x)",
        ins_s0 as f64 / ins_s1.max(1) as f64
    );
    assert!(ins_s1 < ins_s0);

    let rec_fid = find_fn(&u_rel, "lev_rec")?;
    let small = OwnedWord::int(6);
    for (label, tall) in [("lev_rec_tall", true), ("lev_rec_wide", false)] {
        let rep = check_scaling(
            label,
            16,
            5,
            |sz| OwnedWord::int(sz as i64),
            |big| {
                let mut c = ctx.borrow_mut();
                let a = if tall {
                    [&seq_a, &seq_b, big, &small]
                } else {
                    [&seq_a, &seq_b, &small, big]
                };
                let v = call_i64(&j_rel, rec_fid, &mut c, &a).unwrap_or(0);
                keep(&v);
                v
            },
        )?;
        eprintln!(
            "[PMU] {label}: work={:.2}x bytes={:?} ({}->{})",
            rep.work_ratio, rep.bytes_ratio, rep.bytes_small, rep.bytes_large
        );
        assert!(rep.work_ratio <= PREFERRED_RATIO);
        if let Some(br) = rep.bytes_ratio {
            assert!(br <= 1.5, "{label}: O(min(m, n)) heap ratio {br:.2}x");
        }
    }
    run_negative_controls()?;

    let mut c = ctx.borrow_mut();
    for w in [seq_a, seq_b, g48] {
        c.heap.release(w)?;
    }
    assert_eq!(c.heap.live_objects(), 0);
    Ok(())
}

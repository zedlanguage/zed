//! Strict-IEEE Horizontal SLP Planner audit (`spectral_norm`, `mandelbrot`, `nbody`,
//! `linalg_dense_matmul`), 4-way `< 1 MB` ELF parity, Core-0 PMU scaling, and negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::intrinsic_vec::{plan_tier_vectorization, slp_config_for_tier};
use zed_opt::{SimdElemKind, SimdTargetSpec, SlpConfig, SlpOp, plan_strict_ieee_slp};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, CpuTierSpec, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueId, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const FOUR_WORKLOADS_SRC: &str = r#"
make_buf(n: int, bias: f64) -> [f64] = loop i {
    initial .xs: [f64] = []; while i < n;
    xs' = xs.push(if (i mod 2) == 0 then bias + 0.25 else bias - 0.125);
}.xs;

spectral_4x(u: [f64], i_f: f64, j0: int, j_f: f64) -> f64 {
    s0 = i_f + j_f; s1 = s0 + 1.0; s2 = s0 + 2.0; s3 = s0 + 3.0;
    d0 = s0 * (s0 + 1.0) * 0.5 + i_f + 1.0; d1 = s1 * (s1 + 1.0) * 0.5 + i_f + 1.0;
    d2 = s2 * (s2 + 1.0) * 0.5 + i_f + 1.0; d3 = s3 * (s3 + 1.0) * 0.5 + i_f + 1.0;
    u0 = u[j0] else #outOfBounds -> 0.0; u1 = u[j0 + 1] else #outOfBounds -> 0.0;
    u2 = u[j0 + 2] else #outOfBounds -> 0.0; u3 = u[j0 + 3] else #outOfBounds -> 0.0;
    (u0 / d0) + (u1 / d1) + (u2 / d2) + (u3 / d3)
}
mandel_quad4(
    zr0: f64, zi0: f64, cr0: f64, ci0: f64,
    zr1: f64, zi1: f64, cr1: f64, ci1: f64,
    zr2: f64, zi2: f64, cr2: f64, ci2: f64,
    zr3: f64, zi3: f64, cr3: f64, ci3: f64,
) -> f64 {
    r2_0 = zr0 * zr0; i2_0 = zi0 * zi0; xy_0 = zr0 * zi0;
    r2_1 = zr1 * zr1; i2_1 = zi1 * zi1; xy_1 = zr1 * zi1;
    r2_2 = zr2 * zr2; i2_2 = zi2 * zi2; xy_2 = zr2 * zi2;
    r2_3 = zr3 * zr3; i2_3 = zi3 * zi3; xy_3 = zr3 * zi3;
    nr0 = (r2_0 - i2_0) + cr0; ni0 = (xy_0 + xy_0) + ci0;
    nr1 = (r2_1 - i2_1) + cr1; ni1 = (xy_1 + xy_1) + ci1;
    nr2 = (r2_2 - i2_2) + cr2; ni2 = (xy_2 + xy_2) + ci2;
    nr3 = (r2_3 - i2_3) + cr3; ni3 = (xy_3 + xy_3) + ci3;
    (nr0 * nr0 + ni0 * ni0) + (nr1 * nr1 + ni1 * ni1)
        + (nr2 * nr2 + ni2 * ni2) + (nr3 * nr3 + ni3 * ni3)
}
nbody_pair(
    x0: f64, y0: f64, z0: f64, x1: f64, y1: f64, z1: f64,
    vx0: f64, vy0: f64, vz0: f64, vx1: f64, vy1: f64, vz1: f64,
    m0: f64, m1: f64, dt: f64,
) -> f64 {
    dx = x0 - x1; dy = y0 - y1; dz = z0 - z1;
    d2 = dx * dx + dy * dy + dz * dz + 0.01;
    mag = dt / (d2 * d2);
    fx = dx * mag; fy = dy * mag; fz = dz * mag;
    nvx0 = vx0 - fx * m1; nvx1 = vx1 + fx * m0;
    nvy0 = vy0 - fy * m1; nvy1 = vy1 + fy * m0;
    nvz0 = vz0 - fz * m1; nvz1 = vz1 + fz * m0;
    (nvx0 + nvx1) + (nvy0 + nvy1) + (nvz0 + nvz1)
}
matmul_dot4(a: [f64], b: [f64], row: int, col: int, k: int) -> f64 {
    a0 = a[row + k] else #outOfBounds -> 0.0; a1 = a[row + (k + 1)] else #outOfBounds -> 0.0;
    a2 = a[row + (k + 2)] else #outOfBounds -> 0.0; a3 = a[row + (k + 3)] else #outOfBounds -> 0.0;
    b0 = b[col + k] else #outOfBounds -> 0.0; b1 = b[col + (k + 1)] else #outOfBounds -> 0.0;
    b2 = b[col + (k + 2)] else #outOfBounds -> 0.0; b3 = b[col + (k + 3)] else #outOfBounds -> 0.0;
    p0 = a0 * b0; p1 = a1 * b1; p2 = a2 * b2; p3 = a3 * b3;
    (p0 + p1) + (p2 + p3)
}
no_fma_check() -> f64 {
    eps = 1.0 / 134217728.0; a = 1.0 + eps; b = 1.0 - eps;
    p0 = a * b; p1 = a * b; p2 = a * b; p3 = a * b;
    s0 = p0 + (-1.0); s1 = p1 + (-1.0); s2 = p2 + (-1.0); s3 = p3 + (-1.0);
    s0 + s1 + s2 + s3
}
main() -> f64 {
    u = make_buf(16, 1.5); v = make_buf(16, 0.75); s = spectral_4x(u, 2.0, 4, 4.0);
    m = mandel_quad4(0.2, -0.3, 0.1, 0.2, -0.25, 0.4, -0.1, 0.15,
        0.3, 0.1, -0.2, -0.1, -0.15, -0.2, 0.05, -0.25);
    nb = nbody_pair(1.5, -2.0, 0.5, -0.5, 1.0, -0.25,
        0.1, -0.2, 0.3, -0.1, 0.2, -0.3, 0.75, 0.5, 0.01);
    mm = matmul_dot4(u, v, 4, 8, 0); nf = no_fma_check(); s + m + nb + mm + nf
}
"#;

const PMU_LOOP_SRC: &str = r#"
make_buf(n: int, bias: f64) -> [f64] = loop i {
    initial .xs: [f64] = []; while i < n;
    xs' = xs.push(if (i mod 2) == 0 then bias + 0.25 else bias - 0.125);
}.xs;
matmul_unrolled_loop(a: [f64], b: [f64], n: int) -> f64 = loop k {
    initial .acc = 0.0; while k < n; idx = k * 4;
    a0 = a[idx] else #outOfBounds -> 0.0; a1 = a[idx + 1] else #outOfBounds -> 0.0;
    a2 = a[idx + 2] else #outOfBounds -> 0.0; a3 = a[idx + 3] else #outOfBounds -> 0.0;
    b0 = b[idx] else #outOfBounds -> 0.0; b1 = b[idx + 1] else #outOfBounds -> 0.0;
    b2 = b[idx + 2] else #outOfBounds -> 0.0; b3 = b[idx + 3] else #outOfBounds -> 0.0;
    p0 = a0 * b0; p1 = a1 * b1; p2 = a2 * b2; p3 = a3 * b3;
    acc' = acc + ((p0 + p1) + (p2 + p3));
}.acc;
main() -> f64 = 0.0;
"#;

fn compile_at(src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode("slp_planner.zed", src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

fn call_f64(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<f64, Box<dyn Error>> {
    let out = jit.call_func_owned(fid, ctx, args)?;
    let val = out.as_f64().ok_or("expected f64")?;
    ctx.heap.release(out)?;
    Ok(val)
}

fn build_synth_slp_module(
    quads: usize,
    secret_first: bool,
) -> Result<(zed_zir::ZirModule, ValueId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (f64_f, arr_f, int_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Unknown),
        EdgeFact::typed(ZirType::Int),
    );
    let ps = [
        ParamSpec {
            name: Some(interner.intern("a")),
            fact: arr_f.clone(),
        },
        ParamSpec {
            name: Some(interner.intern("b")),
            fact: arr_f,
        },
        ParamSpec {
            name: Some(interner.intern("base")),
            fact: int_f.clone(),
        },
    ];
    let (fid, rid, params) = b.begin_function(interner.intern("slp_synth"), &ps, true, sp)?;
    b.set_entry(fid);
    let (p_a, p_b, p_base) = (params[0], params[1], params[2]);
    let mut acc: Option<ValueId> = None;
    for q in 0..quads {
        let off = (q * 4) as i64;
        let mut prods = Vec::with_capacity(4);
        for lane in 0..4i64 {
            let (_, c) =
                b.emit_const(rid, ConstVal::Int(Int::from(off + lane)), int_f.clone(), sp)?;
            let (_, idx) = b.emit_prim(rid, PrimOp::Add, &[p_base, c], int_f.clone(), sp)?;
            let (_, va) = b.emit_prim(rid, PrimOp::ArrayGet, &[p_a, idx], f64_f.clone(), sp)?;
            let (_, vb) = b.emit_prim(rid, PrimOp::ArrayGet, &[p_b, idx], f64_f.clone(), sp)?;
            let (_, p) = b.emit_prim(rid, PrimOp::Mul, &[va, vb], f64_f.clone(), sp)?;
            prods.push(p);
        }
        let s01 = b
            .emit_prim(rid, PrimOp::Add, &[prods[0], prods[1]], f64_f.clone(), sp)?
            .1;
        let s23 = b
            .emit_prim(rid, PrimOp::Add, &[prods[2], prods[3]], f64_f.clone(), sp)?
            .1;
        let sum = b
            .emit_prim(rid, PrimOp::Add, &[s01, s23], f64_f.clone(), sp)?
            .1;
        acc = Some(match acc {
            None => sum,
            Some(prev) => {
                b.emit_prim(rid, PrimOp::Add, &[prev, sum], f64_f.clone(), sp)?
                    .1
            }
        });
    }
    let res = match acc {
        Some(v) => v,
        None => {
            b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f64_f, sp)?
                .1
        }
    };
    b.set_region_results(rid, &[res])?;
    Ok((b.finish(), if secret_first { p_base } else { p_a }))
}

#[test]
fn slp_planner_four_workloads_pack_rate_and_strict_ieee() -> TestRes {
    let unit = compile_at(FOUR_WORKLOADS_SRC, MiddleEndLevel::Release)?;
    let module = &unit.residual().ok_or("missing residual")?.residual_module;

    let plan_128 = plan_strict_ieee_slp(module, &SlpConfig::for_target(SimdTargetSpec::neon()))?;
    let plan_256 = plan_strict_ieee_slp(module, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    eprintln!(
        "[SLP AUDIT] SSE2-128: packs={} packed={} | AVX2-256: packs={} packed={}",
        plan_128.packs.len(),
        plan_128.packed_nodes,
        plan_256.packs.len(),
        plan_256.packed_nodes,
    );
    assert!(plan_128.packed_nodes >= 16);
    assert!(plan_256.packed_nodes >= 16);
    assert!(plan_256.packs.len() < plan_128.packs.len());
    assert!(
        plan_256
            .packs
            .iter()
            .any(|p| matches!(p.op, SlpOp::Mul | SlpOp::Add | SlpOp::Sub) && p.lanes == 4)
    );
    let (synth_mod, _) = build_synth_slp_module(4, false)?;
    let synth_256 =
        plan_strict_ieee_slp(&synth_mod, &SlpConfig::for_target(SimdTargetSpec::avx2()))?;
    assert!(
        synth_256
            .packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.lanes == 4)
    );
    assert!(
        synth_256
            .packs
            .iter()
            .any(|p| p.op == SlpOp::Mul && p.lanes == 4)
    );
    let tier_v3 = CpuTierSpec::from_name("v3", zed_zir::TargetArch::X86_64)?;
    let tier_plan = plan_tier_vectorization(module, &tier_v3, None, SimdElemKind::F64, false)?;
    let strict = tier_plan.strict_slp_plan.as_ref().ok_or("missing strict")?;
    assert_eq!(strict.plan_digest, plan_256.plan_digest);
    assert!(plan_tier_vectorization(module, &tier_v3, None, SimdElemKind::F64, true).is_err());
    let crypto_i64 = plan_tier_vectorization(module, &tier_v3, None, SimdElemKind::I64, true)?;
    assert!(
        crypto_i64
            .strict_slp_plan
            .as_ref()
            .is_none_or(|p| p.packs.iter().all(|x| !x.elem.is_float()))
    );
    Ok(())
}

#[test]
fn slp_four_way_bit_exact_ieee_parity_and_tiny_stripped_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "slp_four_workloads",
        FOUR_WORKLOADS_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_at(FOUR_WORKLOADS_SRC, MiddleEndLevel::Release)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_fid = find_func(&unit, "main")?;
    let fval = call_f64(&jit, main_fid, &mut ctx, &[])?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(
        rep.kernel_canonical,
        format!("f64:0x{:016x}", fval.to_bits())
    );
    let out_dir = std::env::temp_dir().join(format!("zed_perf_slp_vec_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("slp_four_workloads_elf");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF leaked debug bytes");
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied), "leaked symbol {}", sym.name);
        }
    }
    let aot_out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(aot_out.status.success());
    assert_eq!(
        String::from_utf8(aot_out.stdout)?.trim(),
        rep.kernel_canonical
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn slp_core0_pmu_scaling_speedup_and_negative_controls() -> TestRes {
    let unit_off = compile_at(PMU_LOOP_SRC, MiddleEndLevel::Off)?;
    let unit_rel = compile_at(PMU_LOOP_SRC, MiddleEndLevel::Release)?;

    let mk_jit = |cu: &CompiledUnit| -> Result<JitModule, Box<dyn Error>> {
        let r = cu.residual().ok_or("missing residual")?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        };
        Ok(JitModule::compile(
            &r.residual_module,
            &r.residual_rc_plan,
            cfg,
        )?)
    };
    let jit_off = mk_jit(&unit_off)?;
    let jit_rel = mk_jit(&unit_rel)?;
    let (make_off, loop_off, loop_rel) = (
        find_func(&unit_off, "make_buf")?,
        find_func(&unit_off, "matmul_unrolled_loop")?,
        find_func(&unit_rel, "matmul_unrolled_loop")?,
    );

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (w_buf_len, w_b1, w_b2) = (
        OwnedWord::int(8192),
        OwnedWord::f64(1.25),
        OwnedWord::f64(0.75),
    );
    let buf_a = jit_off.call_func_owned(make_off, &mut ctx, &[&w_buf_len, &w_b1])?;
    let buf_b = jit_off.call_func_owned(make_off, &mut ctx, &[&w_buf_len, &w_b2])?;
    let w_256 = OwnedWord::int(256);
    assert_eq!(
        call_f64(&jit_off, loop_off, &mut ctx, &[&buf_a, &buf_b, &w_256])?.to_bits(),
        call_f64(&jit_rel, loop_rel, &mut ctx, &[&buf_a, &buf_b, &w_256])?.to_bits()
    );

    let rep_rel = check_scaling(
        "slp_matmul_4x_release_o_n",
        128,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_f64(&jit_rel, loop_rel, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0);
            black_box(v)
        },
    )?;
    rep_rel.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_rel.work_ratio <= PREFERRED_RATIO);
    rep_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    let rep_off = check_scaling(
        "slp_matmul_4x_off_baseline",
        128,
        5,
        |n| n as i64,
        |&n| {
            let wn = OwnedWord::int(black_box(n));
            let v = call_f64(&jit_off, loop_off, &mut ctx, &[&buf_a, &buf_b, &wn]).unwrap_or(0.0);
            black_box(v)
        },
    )?;
    eprintln!(
        "[PMU BEFORE->AFTER matmul_4x] Off={} -> Release={} ({:.2}x speedup), bytes={} -> {}",
        rep_off.work_large,
        rep_rel.work_large,
        rep_off.work_large as f64 / rep_rel.work_large.max(1) as f64,
        rep_rel.bytes_small,
        rep_rel.bytes_large,
    );
    assert!(rep_rel.work_large < rep_off.work_large);
    ctx.heap.release(buf_a)?;
    ctx.heap.release(buf_b)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");

    // Planner O(V + E) Core-0 PMU scaling on 1x -> 8x synthetic 4-wide SLP DAGs.
    let slp_cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    let rep_plan = check_scaling(
        "slp_planner_o_v_plus_e",
        16,
        5,
        |n| build_synth_slp_module(n, false).map(|x| x.0).ok(),
        |m| {
            let p = m
                .as_ref()
                .and_then(|mm| plan_strict_ieee_slp(black_box(mm), &slp_cfg).ok());
            black_box(p.map_or(0, |x| x.packed_nodes))
        },
    )?;
    rep_plan.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_plan.work_ratio <= PREFERRED_RATIO);
    rep_plan.assert_bytes(BytesExpectation::MustAllocate)?;
    // O(1) tier config lookup (<= 1.5x, 0 -> 0 B).
    let tier = CpuTierSpec::from_name("v3", zed_zir::TargetArch::X86_64)?;
    let rep_o1 = check_scaling(
        "slp_config_for_tier_o_1",
        64,
        5,
        |n| n,
        |&_n| {
            let c = slp_config_for_tier(black_box(&tier), false);
            black_box(c.target.vector_bits)
        },
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative controls: #secret gather, quadratic work, unexpected alloc.
    let (sec_mod, sec_val) = build_synth_slp_module(4, true)?;
    let mut sec_cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    sec_cfg.secret_values.insert(sec_val);
    let sec_plan = plan_strict_ieee_slp(&sec_mod, &sec_cfg)?;
    assert!(sec_plan.packs.is_empty());
    assert!(sec_plan.rejected_cryptosafe > 0);
    let neg_quad = check_scaling(
        "neg_slp_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(neg_quad.is_err());
    let neg_alloc = check_scaling(
        "neg_slp_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}

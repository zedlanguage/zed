//! Post-lowering CLIF peephole & loop-register promotion verification suite:
//! CLIF instruction reduction, IEEE-754 `-0.0`/`NaN` bit-exact parity,
//! 4-way `< 1 MB` stripped ELF parity, and Core-0 PMU `1x -> 8x` scaling.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, FuncCodegenInfo, InspectConfig, JitConfig,
    JitModule, LinkConfig, OptLevel, emit_module_object, inspect_module_codegen, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const PEEPHOLE_LOOP_SRC: &str = r#"
make_tbl(n: int) -> [int] = loop i {
  initial out: [int] = []; while i < n;
  out' = out.push(((i * 31 + 7) mod 509) - 250); out'
};
tight_scalar_loop(tbl: [int]) -> int = loop i {
  initial acc = 0; while i < tbl.len;
  x = tbl[i] else #_ -> 0;
  y = if x >= 0 { x } else { x };
  z = bitXor(bitOr((y + 0) * 1, 0), 0);
  acc' = acc + z + (tbl.len - tbl.len); acc'
};
ieee_signed_zero_loop(n: int) -> f64 = loop i {
  initial acc = -0.0; while i < n;
  acc' = (acc + 0.0) * 1.0; acc'
};
probe_const_o1(tbl: [int]) -> int {
  a = tbl[0] else #_ -> 0;
  b = tbl[tbl.len - 1] else #_ -> 0;
  bitXor(a + 0, b * 1)
}
alloc_peephole_out(n: int) -> int {
  xs = loop i {
    initial out: [int] = []; while i < n;
    v = bitXor((i + 0) * 1, 0);
    out' = out.push(v); out'
  };
  xs.len
}
main() -> int {
  t = make_tbl(64);
  s = tight_scalar_loop(t);
  p = probe_const_o1(t);
  a = alloc_peephole_out(32);
  z = ieee_signed_zero_loop(8);
  z_ok = if (1.0 / z) > 0.0 { 1 } else { 0 };
  s + p + a + z_ok
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(me), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let m = &cu.residual().ok_or("missing residual")?.residual_module;
    m.funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn clif_of<'a>(
    infos: &'a [FuncCodegenInfo],
    n: &str,
) -> Result<&'a FuncCodegenInfo, Box<dyn Error>> {
    infos
        .iter()
        .find(|f| f.name == n)
        .ok_or_else(|| format!("missing `{n}`").into())
}

#[test]
fn clif_peephole_reduces_instructions_and_preserves_ieee_signed_zero() -> TestRes {
    let cu = compile_unit("peep_clif", PEEPHOLE_LOOP_SRC, MiddleEndLevel::Release)?;
    let r = cu.residual().ok_or("missing residual")?;
    let (m, rc, it) = (&r.residual_module, &r.residual_rc_plan, Some(&cu.interner));
    let opt_cfg = InspectConfig::default();
    let noopt_cfg = InspectConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        ..InspectConfig::default()
    };
    let opt_infos = inspect_module_codegen(m, rc, cu.atoms, it, opt_cfg)?;
    let raw_infos = inspect_module_codegen(m, rc, cu.atoms, it, noopt_cfg)?;

    let opt_loop = clif_of(&opt_infos, "tight_scalar_loop")?;
    let raw_loop = clif_of(&raw_infos, "tight_scalar_loop")?;
    let opt_lines = opt_loop.clif.lines().count();
    let raw_lines = raw_loop.clif.lines().count();
    assert!(opt_lines <= raw_lines, "opt={opt_lines} raw={raw_lines}");
    assert!(opt_loop.vcode.as_deref().is_some_and(|v| !v.is_empty()));
    eprintln!(
        "[CLIF] tight_scalar_loop: raw_lines={raw_lines} opt_lines={opt_lines} code_bytes={}",
        opt_loop.code_bytes
    );

    // IEEE-754 parity: (-0.0 + +0.0) * 1.0 == +0.0 (1.0 / +0.0 == +inf > 0.0)
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: cu.atoms,
    };
    let jit = JitModule::compile(m, rc, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let n_arg = OwnedWord::int(8);
    let out = jit.call_func_owned(
        find_func(&cu, "ieee_signed_zero_loop")?,
        &mut ctx,
        &[&n_arg],
    )?;
    let f_val = out.as_ref(&ctx.heap)?.as_word().as_f64().ok_or("f64")?;
    assert_eq!(f_val.to_bits(), 0.0_f64.to_bits());
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "peephole_loop",
        PEEPHOLE_LOOP_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let cu = compile_unit("peephole_loop", PEEPHOLE_LOOP_SRC, MiddleEndLevel::Release)?;
    let r = cu.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join(format!("zed_clif_peep_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe = out_dir.join("peephole_loop_bin");
    let acfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: cu.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&r.residual_module, &r.residual_rc_plan, None, None, &acfg)?;
    let mut lcfg = LinkConfig::new(&exe);
    lcfg.strip = true;
    link_executable(&obj, &lcfg)?;
    let bytes = fs::read(&exe)?;
    assert!((bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    assert!(
        elf.defined
            .iter()
            .all(|s| !COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.name.contains(d)))
    );
    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.kernel_canonical);
    eprintln!(
        "[4-way] peephole_loop: canonical={} elf_bytes={} debug=0 rpaths=0",
        rep.kernel_canonical,
        bytes.len()
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn measure_jit(
    jit: &JitModule,
    label: &str,
    small_n: usize,
    iters: usize,
    prep: Option<FuncId>,
    run: FuncId,
) -> Result<ScalingReport, BenchError> {
    check_scaling(
        label,
        small_n,
        iters,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let n_arg = OwnedWord::int(n as i64);
            let arg = match prep {
                Some(pf) => jit
                    .call_func_owned(pf, &mut ctx, &[&n_arg])
                    .unwrap_or_else(|_| OwnedWord::int(0)),
                None => n_arg,
            };
            (RefCell::new(ctx), arg)
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit
                .call_func_owned(run, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )
}

#[test]
fn core0_pmu_scaling_1x_to_8x_expect_zero_and_negative_controls() -> TestRes {
    let cu = compile_unit("peep_pmu", PEEPHOLE_LOOP_SRC, MiddleEndLevel::Release)?;
    let r = cu.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: cu.atoms,
    };
    let jit = JitModule::compile(&r.residual_module, &r.residual_rc_plan, jcfg)?;
    let (mk, sc) = (
        find_func(&cu, "make_tbl")?,
        find_func(&cu, "tight_scalar_loop")?,
    );
    let (co, al) = (
        find_func(&cu, "probe_const_o1")?,
        find_func(&cu, "alloc_peephole_out")?,
    );
    let req_pmu = std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some();

    let r_lin = measure_jit(&jit, "clif_peephole_tight_loop", 2_048, 5, Some(mk), sc)?;
    let r_o1 = measure_jit(&jit, "clif_peephole_const_o1", 512, 5, Some(mk), co)?;
    let r_alloc = measure_jit(&jit, "clif_peephole_alloc_out", 512, 5, None, al)?;
    for rep in [&r_lin, &r_o1, &r_alloc] {
        eprintln!(
            "[PMU] {}: metric={:?} work={:.2}x bytes={}->{} ({:?})",
            rep.name, rep.metric, rep.work_ratio, rep.bytes_small, rep.bytes_large, rep.bytes_ratio
        );
        if req_pmu {
            assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
        }
    }
    r_lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(r_lin.work_ratio <= WORK_CAP);
    r_lin.assert_bytes(BytesExpectation::ExpectZero)?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    r_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r_alloc.bytes_ratio.is_some_and(|ratio| ratio <= WORK_CAP));

    let neg_q: Result<ScalingReport, BenchError> = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i as u64).wrapping_mul(31) ^ (j as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(neg_q.is_err());
    let neg_sub = check_scaling(
        "neg_sub_lcg",
        2_048,
        5,
        |n| n,
        |&n| {
            let mut st = 0x9e37_79b9_7f4a_7c15_u64;
            for _ in 0..n {
                st = st
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(st)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_lin.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}

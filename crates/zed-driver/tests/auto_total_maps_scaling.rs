//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! auto-total map literals and S0 constant-map folding:
//!
//! 1. `folded_const_map_loop_zero_alloc_pmu_scaling`: `BytesExpectation::ExpectZero`
//!    (`0 -> 0` bytes) + linear `RetiredInstructions` for a loop over a folded
//!    constant map literal `{ #bic -> 0, #orr -> 1, #orn -> 2 }`.
//! 2. `dynamic_map_loop_must_allocate_pmu_scaling`: `BytesExpectation::MustAllocate`
//!    + linear `RetiredInstructions` for a dynamic-key map loop.
//! 3. `scaling_negative_controls_expect_zero_and_quadratic`: verifies
//!    `ExpectZero` catches allocations and `Linear` catches quadratic work.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
};
use zed_rt::{OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn compile_jit(
    src: &str,
    entry_name: &str,
    expect_zero_maps: bool,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "auto_total_maps_scaling.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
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
    if expect_zero_maps {
        let makes = module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
            .count();
        let gets = module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)))
            .count();
        assert_eq!(makes, 0, "expected 0 residual MapMake, got {makes}");
        assert_eq!(gets, 0, "expected 0 residual MapGet, got {gets}");
    }
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn folded_const_map_loop_zero_alloc_pmu_scaling() -> TestRes {
    let src = r#"
hot(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    m = { #bic -> 0, #orr -> 1, #orn -> 2 };
    acc' = acc + m[#bic] + m.get(#orr) + m[#orn];
}.acc;

main(m: MainArgs) -> int = hot(m.args.len + 16);
"#;
    let (jit, fid) = compile_jit(src, "hot", true)?;
    let mut warm_ctx = RtContext::new(256);
    let warm_arg = OwnedWord::int(64);
    let w0 = jit.call_func_owned(fid, &mut warm_ctx, &[&warm_arg])?;
    assert_eq!(w0.as_int(), Some(192));
    warm_ctx.heap.release(w0)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "folded_const_map_loop_zero_alloc",
        4_096,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn dynamic_map_loop_must_allocate_pmu_scaling() -> TestRes {
    let src = r#"
dyn_loop(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    m = { i -> i + 1, i + 1 -> i + 2 };
    v = m[i] else #notFound -> 0;
    acc' = acc + v;
}.acc;

main(m: MainArgs) -> int = dyn_loop(m.args.len + 8);
"#;
    let (jit, fid) = compile_jit(src, "dyn_loop", false)?;
    let mut warm_ctx = RtContext::new(256);
    let warm_arg = OwnedWord::int(16);
    let w0 = jit.call_func_owned(fid, &mut warm_ctx, &[&warm_arg])?;
    assert_eq!(w0.as_int(), Some(136));
    warm_ctx.heap.release(w0)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "dynamic_map_loop_must_allocate",
        256,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(256);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn scaling_negative_controls_expect_zero_and_quadratic() -> TestRes {
    let alloc_rep = check_scaling(
        "neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

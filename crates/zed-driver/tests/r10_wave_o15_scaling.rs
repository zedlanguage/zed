//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Wave O15-B
//! (`leaf_inline`, `ssa_o15b_fast`, `ssa_o15b_push`, `ssa_prim_boxed_f64`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn compile_jit(
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "o15b_scaling.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let res = cu.staged.residual.as_ref().ok_or("missing residual")?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn wave_o15b_leaf_inline_f64_loop_zero_alloc_pmu_scaling() -> TestRes {
    let src = r#"
step_f(a: f64, b: f64) -> f64 = a * 0.5 + b * 0.25 + 1.0;
hot(n: int) -> int = {
    res = loop i {
        initial .acc: f64 = 1.0;
        initial .step: f64 = 0.25;
        while i < n;
        acc' = step_f(acc, step);
        step' = step * 0.999 + 0.001;
    }.acc;
    if res > 0.0 { 1 } else { 0 }
};
main(m: MainArgs) -> int = hot(m.args.len + 16);
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let mut warm_ctx = RtContext::new(256);
    let warm_arg = OwnedWord::int(64);
    let w0 = jit.call_func_owned(fid, &mut warm_ctx, &[&warm_arg])?;
    warm_ctx.heap.release(w0)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "wave_o15b_leaf_inline_f64_loop",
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
fn wave_o15b_seeded_prealloc_push_linear_alloc_pmu_scaling() -> TestRes {
    let src = r#"
push_n(n: int) -> int = {
    xs = loop i {
        initial .arr = [0];
        while i < n;
        arr' = arr.push(i + 1);
    }.arr;
    xs.len
};
main(m: MainArgs) -> int = push_n(m.args.len + 16);
"#;
    let (jit, fid) = compile_jit(src, "push_n")?;
    let mut warm_ctx = RtContext::new(256);
    let warm_arg = OwnedWord::int(64);
    let w0 = jit.call_func_owned(fid, &mut warm_ctx, &[&warm_arg])?;
    assert_eq!(w0.as_int(), Some(65));
    warm_ctx.heap.release(w0)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "wave_o15b_seeded_prealloc_push",
        2_048,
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
fn wave_o15b_scaling_negative_controls() -> TestRes {
    // 1. Quadratic work must fail `check_scaling` (`WorkLimitExceeded`).
    let quad = check_scaling(
        "wave_o15b_neg_quadratic",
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
    assert!(
        quad.is_err(),
        "quadratic work must fail linear scaling check"
    );

    // 2. Heap allocation must fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "wave_o15b_neg_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}

//! Hardware-counter and heap scaling for session execution, probes and verdicts.
#![forbid(unsafe_code)]
use anyhow::Result;
use std::fmt::Write;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::{CompiledUnit, compile_source};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn source(n: usize) -> Result<CompiledUnit> {
    let mut source = String::new();
    for i in 0..n {
        writeln!(
            source,
            "f{i}(x: int) -> int = if x > {i} {{ 1 }} else {{ 0 }};"
        )?;
    }
    Ok(compile_source("scale.zed", &source, Default::default())?)
}

fn linear(rep: ScalingReport) -> Result<()> {
    println!("{rep:?}");
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    Ok(())
}

#[test]
fn linear_and_constant_scaling() -> Result<()> {
    let cached = check_scaling_fresh(
        "cached REPL evaluations",
        32,
        4,
        |n| {
            (
                n,
                zedc::bench_repl_session().unwrap(),
                Vec::with_capacity(n),
            )
        },
        |(n, mut session, mut outputs)| {
            for _ in 0..n {
                outputs.push(session().unwrap());
            }
            (session, outputs)
        },
    )?;
    linear(cached)?;
    linear(check_scaling(
        "kernel branch probes",
        32,
        4,
        |n| source(n).unwrap(),
        |unit| zedc::bench_cover_probes(black_box(unit)).unwrap(),
    )?)?;
    linear(check_scaling(
        "alpha-ZIR verdict index",
        32,
        4,
        |n| source(n).unwrap(),
        |unit| zedc::bench_verdict_index(black_box(unit)).unwrap(),
    )?)?;
    let dir = std::env::temp_dir().join(format!("zedc-verdict-pmu-{}", std::process::id()));
    let result = check_scaling(
        "on-disk verdict lookup",
        32,
        7,
        |n| zedc::bench_verdict_lookup(dir.join(format!("{n:04}")), n).unwrap(),
        |lookup| black_box(lookup().unwrap()),
    );
    std::fs::remove_dir_all(dir)?;
    let one = result?;
    println!("{one:?}");
    assert_eq!(one.bytes_small, one.bytes_large);
    one.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn quadratic_control_exceeds_budget() {
    let result = check_scaling(
        "quadratic negative control",
        64,
        4,
        |n| n,
        |&n| {
            let mut sum = 0;
            for i in 0..n {
                for j in 0..n {
                    sum += black_box(i ^ j);
                }
            }
            black_box(sum)
        },
    );
    println!("{result:?}");
    assert!(matches!(result, Err(BenchError::WorkLimitExceeded { .. })));
}

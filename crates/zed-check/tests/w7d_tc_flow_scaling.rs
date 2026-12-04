//! Functional and strict `O(k)` hardware-PMU scaling tests for `C4-24`
//! (`cone::check_guard_frontier` / `probe_branch` walking `&env.narrowed_stack[narrow_base..]`
//! instead of scanning all `O(|Defs|)` dense `env.narrowed` slots).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_check::cone::{GuardDecision, KnownFacts, PendingPeBarrier, check_guard_frontier};
use zed_check::{CheckInputs, TypeEnv};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_scaling(report: &ScalingReport) -> TestRes {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

struct PreparedFrontier {
    src: String,
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    interner: Interner,
    env: TypeEnv,
    known: KnownFacts,
    barrier: PendingPeBarrier,
    /// `(guard_expr, param_def)` ordered from highest `DefId` down so the very first
    /// `check_guard_frontier` call resizes `env.narrowed` to `O(|Defs|)`.
    guards: Vec<(ExprId, zed_resolve::DefId)>,
}

fn build_prepared_frontier(n: usize) -> PreparedFrontier {
    let mut src = String::with_capacity(n * 44);
    for i in 0..n {
        let _ = writeln!(src, "f_{i}(x: int) -> int = if x > 0 {{ 1 }} else {{ 2 }};");
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let x_sym = interner.intern("x");
    let int_ty = env.arena.int_ty;
    let mut guards = Vec::with_capacity(n);
    for &did in parsed.top_decls.iter().rev() {
        if let Some(Decl::Function { params, body, .. }) = parsed.arena.decl(did)
            && let Some(p0) = params.first()
            && let Some(pdef) = env.binder_def(x_sym, p0.span)
        {
            env.set_def_type(pdef, int_ty);
            guards.push((*body, pdef));
        }
    }
    assert_eq!(guards.len(), n);
    PreparedFrontier {
        src,
        parsed,
        resolved,
        interner,
        env,
        known: KnownFacts::new(),
        barrier: PendingPeBarrier::new(),
        guards,
    }
}

#[test]
fn c4_24_probe_branch_o_k_scaling_over_growing_def_table() -> TestRes {
    let rep = check_scaling_fresh(
        "cone_probe_branch_o_k_n256_vs_n2048",
        256,
        3,
        build_prepared_frontier,
        |mut fx| {
            let inputs = CheckInputs {
                ast: &fx.parsed.arena,
                resolved: &fx.resolved,
                interner: &fx.interner,
                source: Some(&fx.src),
            };
            let mut results = Vec::with_capacity(fx.guards.len());
            for &(guard_expr, pdef) in &fx.guards {
                let res =
                    check_guard_frontier(&mut fx.env, &inputs, &fx.known, &fx.barrier, guard_expr);
                let GuardDecision::BothLive {
                    ref then_narrowed,
                    ref else_narrowed,
                    ..
                } = res
                else {
                    assert!(
                        matches!(res, GuardDecision::BothLive { .. }),
                        "expected BothLive, got {res:?}"
                    );
                    continue;
                };
                assert!(
                    then_narrowed.iter().any(|&(d, _)| d == pdef),
                    "expected narrowed fact for param def"
                );
                assert!(
                    else_narrowed.iter().any(|&(d, _)| d == pdef),
                    "expected else narrowed fact for param def"
                );
                results.push(res);
            }
            // Return `(fx, results)` so all Drops execute outside the timed/counted region.
            black_box((fx, results))
        },
    )
    .map_err(|e| format!("check_scaling_fresh failed: {e:?}"))?;
    assert_scaling(&rep)?;

    // Negative control proving `zed_benchkit` catches an `O(n^2)` dense-slot scan.
    let neg = check_scaling(
        "neg_ctrl_quadratic_dense_slot_scan",
        128,
        2,
        |n| vec![1u64; n],
        |slots| {
            let mut acc = 0u64;
            for i in 0..slots.len() {
                for &v in slots {
                    acc = acc.wrapping_add(v ^ (i as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg:?}"
    );
    Ok(())
}

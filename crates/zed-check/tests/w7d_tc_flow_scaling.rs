//! Functional and strict `O(k)` hardware-PMU scaling tests for `C4-24`
//! (`cone::check_guard_frontier` / `probe_branch` walking `&env.narrowed_stack[narrow_base..]`
//! instead of scanning all `O(|Defs|)` dense `env.narrowed` slots).

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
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

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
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
}

struct FrontierFixture {
    src: String,
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    interner: Interner,
    /// `(guard_expr, param_def)` ordered from highest `DefId` down so the very first
    /// `check_guard_frontier` call resizes `env.narrowed` to `O(|Defs|)`.
    guards: Vec<(ExprId, zed_resolve::DefId)>,
}

fn build_fixture(n: usize) -> FrontierFixture {
    let mut src = String::with_capacity(n * 44);
    for i in 0..n {
        let _ = writeln!(src, "f_{i}(x: int) -> int = if x > 0 {{ 1 }} else {{ 2 }};");
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let env_probe = TypeEnv::new(&resolved, &mut interner);
    let x_sym = interner.intern("x");
    let mut guards = Vec::with_capacity(n);
    for &did in parsed.top_decls.iter().rev() {
        if let Some(Decl::Function { params, body, .. }) = parsed.arena.decl(did)
            && let Some(p0) = params.first()
            && let Some(pdef) = env_probe.binder_def(x_sym, p0.span)
        {
            guards.push((*body, pdef));
        }
    }
    let _ = env_probe.arena.int_ty;
    FrontierFixture {
        src,
        parsed,
        resolved,
        interner,
        guards,
    }
}

#[test]
fn c4_24_probe_branch_o_k_scaling_over_growing_def_table() -> TestRes {
    let rep = check_scaling(
        "cone_probe_branch_o_k_n256_vs_n2048",
        256,
        3,
        build_fixture,
        |fx| {
            let mut interner = fx.interner.clone();
            let mut env = TypeEnv::new(&fx.resolved, &mut interner);
            let int_ty = env.arena.int_ty;
            for &(_, pdef) in &fx.guards {
                env.set_def_type(pdef, int_ty);
            }
            let known = KnownFacts::new();
            let barrier = PendingPeBarrier::new();
            let inputs = CheckInputs {
                ast: &fx.parsed.arena,
                resolved: &fx.resolved,
                interner: &interner,
                source: Some(&fx.src),
            };
            let mut narrowed_count = 0usize;
            for &(guard_expr, pdef) in &fx.guards {
                let res = check_guard_frontier(&mut env, &inputs, &known, &barrier, guard_expr);
                let GuardDecision::BothLive {
                    then_narrowed,
                    else_narrowed,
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
                narrowed_count += then_narrowed.len() + else_narrowed.len();
            }
            black_box(narrowed_count);
        },
    )
    .map_err(|e| format!("check_scaling failed: {e:?}"))?;
    assert_scaling(&rep);
    Ok(())
}

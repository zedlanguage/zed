#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmark for `P01 / P0-1`:
//! `N = 256 -> 2048` unused `x div (i + 2)` nodes must collapse in a single
//! `LawMulti` step and replay in linear `O(N)` instructions and heap bytes.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, optimize_laws};
use zed_span::Span;
use zed_verify::{AlgebraLawId, Grade, LawReplayContext, replay_law_cert};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct DivFixture {
    module: ZirModule,
    interner: Interner,
    cfg: LawConfig,
    ctx: LawReplayContext,
}

fn build_distinct_divisors(n: usize) -> Result<DivFixture, Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("distinct_divs"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    for i in 0..n {
        let (_, cd) = b.emit_const(
            root,
            ConstVal::Int(Int::from((i as i64) + 2)),
            f_int.clone(),
            sp,
        )?;
        let _ = b.emit_prim(root, PrimOp::Div, &[ps[0], cd], f_int.clone(), sp)?;
    }
    b.set_region_results(root, &[ps[0]])?;
    Ok(DivFixture {
        module: b.finish(),
        interner,
        cfg: LawConfig::release().only_law(AlgebraLawId::DeadPruning),
        ctx: LawReplayContext::default(),
    })
}

fn assert_linear(label: &str, report: &ScalingReport) -> BenchRes {
    let br = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        br,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(report.work_ratio < HARD_LIMIT_RATIO);
    assert!(report.work_ratio <= PREFERRED_RATIO);
    assert!(br <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn law11_distinct_divisors_1x_to_8x_scales_linearly_with_controls() -> BenchRes {
    let report = check_scaling(
        "law11_distinct_divisors",
        256,
        3,
        build_distinct_divisors,
        |fixture| {
            assert!(fixture.is_ok());
            if let Ok(fix) = fixture {
                let opt = optimize_laws(&fix.module, &fix.interner, &fix.cfg);
                assert!(opt.is_ok());
                if let Ok(res) = opt {
                    assert_eq!(res.stats.cert_steps, 1);
                    let rep = replay_law_cert(
                        &fix.module,
                        &res.module,
                        &res.cert,
                        &fix.interner,
                        &fix.ctx,
                    );
                    assert_eq!(rep, Ok(Grade::Proved));
                    let _ = black_box((res.stats.cert_steps, rep));
                }
            }
        },
    )?;
    assert_linear("law11_distinct_divisors", &report)?;
    assert!(
        report.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject allocating Law-11 benchmark"
    );

    // Quadratic O(N^2) negative control proving check_scaling rejects superlinear regressions.
    let quad = check_scaling(
        "law11_quad_negative_control",
        64,
        3,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_add(2))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "check_scaling must reject O(N^2) negative control, got {quad:?}"
    );
    Ok(())
}

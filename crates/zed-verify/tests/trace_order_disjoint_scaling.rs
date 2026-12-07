#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmark for `PB14 / P0-2`:
//! `N = 1024 -> 8192` chained `MapSet`s on distinct constant keys `0..N` in a
//! single region must verify in linear `O(N)` instructions and heap bytes.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{DisjointWriteWitness, Grade, TraceOrderCert, verify_trace_order_cert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
type FixtureRes = Result<(ZirModule, Interner, TraceOrderCert), Box<dyn Error>>;

fn build_disjoint_chain(n: usize) -> FixtureRes {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_any = EdgeFact::typed(ZirType::Unknown);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(
        interner.intern("disjoint_scale"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    let (_, mut cur) = b.emit_prim(body, PrimOp::MapMake, &[], f_any.clone(), sp)?;
    let mut ranks = Vec::with_capacity(n * 2 + 2);
    let t1 = DdgEdgeRank::Tier1Static;
    ranks.push(ValueDdgRank::new(ps[0], None, t1, VersionRank::new(0, 0)));
    ranks.push(ValueDdgRank::new(cur, None, t1, VersionRank::new(0, 1)));
    for i in 0..n {
        let (_, k) = b.emit_const(body, ConstVal::Int(Int::from(i as i64)), f_int.clone(), sp)?;
        let (_, nxt) = b.emit_prim(body, PrimOp::MapSet, &[cur, k, ps[0]], f_any.clone(), sp)?;
        let st = (i as u64) + 2;
        ranks.push(ValueDdgRank::new(k, None, t1, VersionRank::new(0, 1)));
        let edge = if i + 1 == n {
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 }
        } else {
            t1
        };
        ranks.push(ValueDdgRank::new(
            nxt,
            Some(cur),
            edge,
            VersionRank::new(0, st),
        ));
        cur = nxt;
    }
    b.set_region_results(body, &[cur])?;
    let mut m = b.finish();
    m.ddg_ranks = ranks;
    let alpha = alpha_hash_module(&m, &interner)?;
    let cert = TraceOrderCert::new(
        alpha,
        vec![DisjointWriteWitness {
            witness_id: 7,
            target_value: cur,
            region: body,
            partition_keys: (0..n as u64).collect(),
        }],
        vec![],
        vec![],
    );
    Ok((m, interner, cert))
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
fn disjoint_write_grounding_1024_to_8192_scales_linearly_with_controls() -> BenchRes {
    let report = check_scaling(
        "disjoint_write_grounding_1024_to_8192",
        1024,
        3,
        build_disjoint_chain,
        |fix| {
            assert!(fix.is_ok());
            if let Ok((m, interner, cert)) = fix {
                let rep = verify_trace_order_cert(m, cert, interner);
                assert!(matches!(rep, Ok(ref r) if r.grade == Grade::Proved));
                let _ = black_box(rep);
            }
        },
    )?;
    assert_linear("disjoint_write_grounding_1024_to_8192", &report)?;
    assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // Quadratic O(N^2) rescan negative control proving check_scaling rejects quadratic regressions.
    let quad = check_scaling(
        "disjoint_rescan_quad_negative_control",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |keys| {
            let mut pairs = 0u64;
            for &a in keys {
                for &b in keys {
                    if a < b {
                        pairs = pairs.wrapping_add(1);
                    }
                }
            }
            black_box(pairs)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "check_scaling must reject O(N^2) rescan control, got {quad:?}"
    );
    Ok(())
}

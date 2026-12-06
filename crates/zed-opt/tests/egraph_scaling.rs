//! Hardware-PMU `1x -> 8x` scaling benchmarks for the complete Tier-2 e-graph
//! convergence pipeline (`R7-02a/egraph-scale`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies:
//! 1. `O(N)` end-to-end `saturate -> extract_acyclic -> emit_egraph_cert_for_extracted
//!    -> verify_egraph_cert` over a single `N = 32 -> 256`-node algebraic DAG
//!    (`MustAllocate`, `<= 9.0x`),
//! 2. `O(N)` multi-spelling ZIR convergence batch (`N = 16 -> 128` pairs lowered
//!    via `converge_zir_func` and verified via `verify_egraph_cert` to identical
//!    α-invariant BLAKE3 `ZirModule` digests, `MustAllocate`, `<= 9.0x`),
//! 3. `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) canonical digest and policy
//!    queries over pre-saturated `N = 128 -> 1,024`-node e-graphs.
//!
//! Includes explicit quadratic (`WorkLimitExceeded`) and `ExpectZero`
//! (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::cert::{CertEmitConfig, emit_egraph_cert_for_extracted};
use zed_opt::egraph::zir_bridge::{ZirConvergeConfig, converge_zir_func};
use zed_opt::egraph::{
    BackoffScheduler, CanonicalDigests, DefaultCostModel, EAcOp, EBinOp, EClassId, EGraph,
    EGraphLimits, EGraphRewriteRule, ENode, EUnaryOp, ExtractConfig, SchedulerConfig,
    compute_canonical_digests, extract_acyclic, standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::Grade;
use zed_verify::egraph_verify::{CertLawFlags, VerifyPolicy, verify_egraph_cert};
use zed_zir::{ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn log_report(report: &ScalingReport) {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(report);
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_o1_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    log_report(report);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        report.work_ratio <= 1.5,
        "{} O(1) work {:.2}x exceeded 1.5x",
        report.name,
        report.work_ratio
    );
    Ok(())
}

struct EndToEndFixture {
    eg: EGraph,
    root: EClassId,
    rules: Vec<EGraphRewriteRule>,
    sched: BackoffScheduler,
}

fn build_end_to_end_fixture(n: usize) -> Result<EndToEndFixture, Box<dyn Error>> {
    let limits = EGraphLimits {
        max_nodes: n * 32 + 256,
        max_classes: n * 32 + 256,
        max_rebuild_steps: n * 64 + 512,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 12 + 64, limits)?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;
    let cond = eg.add(ENode::Var(u32::MAX - 1))?;

    let mut acc = zero;
    for i in 0..n {
        let base = u32::try_from(i * 2).unwrap_or(u32::MAX);
        let x = eg.add(ENode::Var(base))?;
        let y = eg.add(ENode::Var(base + 1))?;
        let term = match i % 4 {
            0 => {
                let nx = eg.add(ENode::Unary(EUnaryOp::Neg, x))?;
                let nnx = eg.add(ENode::Unary(EUnaryOp::Neg, nx))?;
                eg.add(ENode::AcMulti(EAcOp::Add, vec![nnx, zero]))?
            }
            1 => eg.add(ENode::AcMulti(EAcOp::Mul, vec![y, one]))?,
            2 => {
                let sub = eg.add(ENode::Binary(EBinOp::Sub, y, y))?;
                eg.add(ENode::AcMulti(EAcOp::Add, vec![x, sub]))?
            }
            _ => eg.add(ENode::CtSelect {
                cond,
                then_val: x,
                else_val: x,
            })?,
        };
        acc = eg.add(ENode::Op {
            tag: 901,
            args: vec![acc, term],
        })?;
    }
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig {
        max_iterations: 8,
        default_match_limit: n * 16 + 128,
        max_vm_steps: n * 128 + 2_048,
        ..SchedulerConfig::default()
    })?;
    Ok(EndToEndFixture {
        eg,
        root: acc,
        rules,
        sched,
    })
}

struct ZirPairBatch {
    interner: Interner,
    pairs: Vec<(ZirModule, FuncId, ZirModule, FuncId)>,
}

fn build_spelling_pair(
    interner: &mut Interner,
    variant: usize,
) -> Result<(ZirModule, FuncId, ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fname = interner.intern("expr");
    let specs3 = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let mut ba = ModuleBuilder::new();
    let (fa, ra, pa) = ba.begin_function(fname, &specs3, false, sp)?;
    ba.set_entry(fa);
    let mut bb = ModuleBuilder::new();
    let (fb, rb, pb) = bb.begin_function(fname, &specs3, false, sp)?;
    bb.set_entry(fb);

    match variant % 4 {
        0 => {
            // (a + b) + c  vs  c + (b + a)
            let ab = ba
                .emit_prim(ra, PrimOp::Add, &[pa[0], pa[1]], int_f.clone(), sp)?
                .1;
            let abc = ba
                .emit_prim(ra, PrimOp::Add, &[ab, pa[2]], int_f.clone(), sp)?
                .1;
            ba.set_region_results(ra, &[abc])?;
            let ba_s = bb
                .emit_prim(rb, PrimOp::Add, &[pb[1], pb[0]], int_f.clone(), sp)?
                .1;
            let cba = bb.emit_prim(rb, PrimOp::Add, &[pb[2], ba_s], int_f, sp)?.1;
            bb.set_region_results(rb, &[cba])?;
        }
        1 => {
            // a*b + a*c  vs  a * (c + b)
            let ab = ba
                .emit_prim(ra, PrimOp::Mul, &[pa[0], pa[1]], int_f.clone(), sp)?
                .1;
            let ac = ba
                .emit_prim(ra, PrimOp::Mul, &[pa[0], pa[2]], int_f.clone(), sp)?
                .1;
            let sum = ba
                .emit_prim(ra, PrimOp::Add, &[ab, ac], int_f.clone(), sp)?
                .1;
            ba.set_region_results(ra, &[sum])?;
            let cb = bb
                .emit_prim(rb, PrimOp::Add, &[pb[2], pb[1]], int_f.clone(), sp)?
                .1;
            let prod = bb.emit_prim(rb, PrimOp::Mul, &[pb[0], cb], int_f, sp)?.1;
            bb.set_region_results(rb, &[prod])?;
        }
        2 => {
            // --((a + 0) * 1) + (b - b)  vs  a
            let z = ba
                .emit_const(ra, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1;
            let one = ba
                .emit_const(ra, ConstVal::Int(Int::one()), int_f.clone(), sp)?
                .1;
            let az = ba
                .emit_prim(ra, PrimOp::Add, &[pa[0], z], int_f.clone(), sp)?
                .1;
            let m1 = ba
                .emit_prim(ra, PrimOp::Mul, &[az, one], int_f.clone(), sp)?
                .1;
            let n1 = ba.emit_prim(ra, PrimOp::Neg, &[m1], int_f.clone(), sp)?.1;
            let n2 = ba.emit_prim(ra, PrimOp::Neg, &[n1], int_f.clone(), sp)?.1;
            let bb0 = ba
                .emit_prim(ra, PrimOp::Sub, &[pa[1], pa[1]], int_f.clone(), sp)?
                .1;
            let out = ba.emit_prim(ra, PrimOp::Add, &[n2, bb0], int_f, sp)?.1;
            ba.set_region_results(ra, &[out])?;
            bb.set_region_results(rb, &[pb[0]])?;
        }
        _ => {
            // (a & a) | (b & b)  vs  b | a
            let aa = ba
                .emit_prim(ra, PrimOp::BitAnd, &[pa[0], pa[0]], int_f.clone(), sp)?
                .1;
            let b_b = ba
                .emit_prim(ra, PrimOp::BitAnd, &[pa[1], pa[1]], int_f.clone(), sp)?
                .1;
            let or_a = ba
                .emit_prim(ra, PrimOp::BitOr, &[aa, b_b], int_f.clone(), sp)?
                .1;
            ba.set_region_results(ra, &[or_a])?;
            let or_b = bb
                .emit_prim(rb, PrimOp::BitOr, &[pb[1], pb[0]], int_f, sp)?
                .1;
            bb.set_region_results(rb, &[or_b])?;
        }
    }
    Ok((ba.finish(), fa, bb.finish(), fb))
}

fn build_zir_pair_batch(n: usize) -> Result<ZirPairBatch, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut pairs = Vec::with_capacity(n);
    for i in 0..n {
        pairs.push(build_spelling_pair(&mut interner, i)?);
    }
    Ok(ZirPairBatch { interner, pairs })
}

struct DigestQueryFixture {
    eg: EGraph,
    digests: CanonicalDigests,
    mid_cls: EClassId,
}

fn build_digest_query_fixture(n: usize) -> Result<DigestQueryFixture, Box<dyn Error>> {
    let mut fx = build_end_to_end_fixture(n)?;
    let _ = fx.sched.saturate(&mut fx.eg, &fx.rules)?;
    let digests = compute_canonical_digests(&fx.eg);
    let mid_cls = fx.root;
    Ok(DigestQueryFixture {
        eg: fx.eg,
        digests,
        mid_cls,
    })
}

#[test]
fn egraph_scale_pmu_suite() -> BenchRes {
    let policy = VerifyPolicy::strict_default();
    let cost = DefaultCostModel::default();
    let ext_cfg = ExtractConfig::default();
    let emit_cfg = CertEmitConfig::default();
    let conv_cfg = ZirConvergeConfig::default();

    // Pre-assert end-to-end correctness outside measured closures.
    {
        let mut fx = build_end_to_end_fixture(32)?;
        let _ = fx.sched.saturate(&mut fx.eg, &fx.rules)?;
        let ext = extract_acyclic(&fx.eg, fx.root, &cost, ext_cfg)?;
        let cert = emit_egraph_cert_for_extracted(&fx.eg, fx.root, &ext, &fx.rules, &emit_cfg)?;
        assert_eq!(verify_egraph_cert(&cert, &policy)?.grade, Grade::Proved);

        let batch = build_zir_pair_batch(4)?;
        for (ma, fa, mb, fb) in &batch.pairs {
            let ra = converge_zir_func(ma, *fa, &conv_cfg, &batch.interner)?;
            let rb = converge_zir_func(mb, *fb, &conv_cfg, &batch.interner)?;
            assert_eq!(ra.canonical_digest, rb.canonical_digest);
            assert_eq!(verify_egraph_cert(&ra.cert, &policy)?.grade, Grade::Proved);
            assert_eq!(verify_egraph_cert(&rb.cert, &policy)?.grade, Grade::Proved);
        }
    }

    // 1. O(N) end-to-end saturate -> extract -> emit_cert -> verify_cert (N = 32 -> 256).
    let rep_e2e = check_scaling_fresh(
        "egraph_e2e_sat_extract_cert_verify",
        32,
        3,
        |n| build_end_to_end_fixture(n).ok(),
        |maybe_fx| {
            let mut fx = maybe_fx?;
            let sat = fx.sched.saturate(&mut fx.eg, &fx.rules).ok()?;
            let ext = extract_acyclic(&fx.eg, fx.root, &cost, ext_cfg).ok()?;
            let cert =
                emit_egraph_cert_for_extracted(&fx.eg, fx.root, &ext, &fx.rules, &emit_cfg).ok()?;
            let rep = verify_egraph_cert(&cert, &policy).ok()?;
            Some(black_box((fx, sat, ext, cert, rep)))
        },
    )?;
    assert_linear(&rep_e2e, BytesExpectation::MustAllocate)?;

    // 2. O(N) multi-spelling ZIR convergence batch (N = 16 -> 128 pairs).
    let rep_batch = check_scaling(
        "egraph_multi_spelling_zir_convergence",
        16,
        3,
        |n| build_zir_pair_batch(n).ok(),
        |maybe_batch| {
            let batch = maybe_batch.as_ref()?;
            let mut results = Vec::with_capacity(batch.pairs.len());
            let mut converged = 0usize;
            for (ma, fa, mb, fb) in &batch.pairs {
                let ra = converge_zir_func(ma, *fa, &conv_cfg, &batch.interner).ok()?;
                let rb = converge_zir_func(mb, *fb, &conv_cfg, &batch.interner).ok()?;
                let va = verify_egraph_cert(&ra.cert, &policy).ok()?;
                let vb = verify_egraph_cert(&rb.cert, &policy).ok()?;
                if ra.canonical_digest == rb.canonical_digest {
                    converged += 1;
                }
                results.push((ra, rb, va, vb));
            }
            Some(black_box((results, converged)))
        },
    )?;
    assert_linear(&rep_batch, BytesExpectation::MustAllocate)?;

    // 3. O(1) zero-allocation canonical digest & policy queries over 128 -> 1,024-node e-graphs.
    let rep_o1 = check_scaling(
        "egraph_o1_canonical_digest_query",
        128,
        5,
        |n| build_digest_query_fixture(n).ok(),
        |maybe_fx| {
            let Some(fx) = maybe_fx.as_ref() else {
                return 0u64;
            };
            let mut acc = 0u64;
            for _ in 0..256 {
                let gd = fx.digests.graph_digest();
                let cd = fx.digests.class_digest(&fx.eg, fx.mid_cls).unwrap_or(gd);
                let live = fx.digests.live_class_count() as u64;
                let exact = u64::from(
                    policy
                        .permitted_flags
                        .contains_bits(CertLawFlags::EXACT_INTEGER_BIT),
                );
                acc = acc
                    .wrapping_add(u64::from(cd.as_bytes()[0]))
                    .wrapping_add(live)
                    .wrapping_add(exact);
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep_o1)?;

    // 4. Negative control: quadratic work must fail with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_egraph_scale",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x55aa);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Negative control: ExpectZero must reject unexpected heap allocation.
    let rep_alloc = check_scaling(
        "neg_ctrl_expect_zero_egraph_scale",
        128,
        3,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    log_report(&rep_alloc);
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_verify::egraph_verify`
//! (`R7-02a/egraph-cert`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies:
//! 1. `O(N)` `verify_egraph_cert` replay across `N = 128 -> 1,024` chained
//!    congruence/rule/fold steps (`MustAllocate`, `<= 9.0x`),
//! 2. `O(N)` canonical `encode_egraph_cert` + `decode_egraph_cert` roundtrip
//!    (`N = 128 -> 1,024`, `MustAllocate`, `<= 9.0x`),
//! 3. `O(N)` `verify_egraph_cert_with_trace_order` across `N = 64 -> 512`
//!    DDG-ranked SSA values (`MustAllocate`, `<= 9.0x`),
//! 4. `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) `CertNode::arity` +
//!    `CertLawFlags::contains_bits` lookup over pre-built `128 -> 1,024`-node certs.
//!
//! Includes explicit quadratic (`WorkLimitExceeded`) and `ExpectZero`
//! (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::TraceOrderCert;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertStep, CertTermId,
    CertUnaryOp, EGraphCert, SELF_EQUAL_STEP, TraceOrderPreservationWitness, VerifyPolicy,
    VersionPreservationEntry, decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank,
    ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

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
        "{} O(1) work {:.2}x exceeded 1.5x ({:?})",
        report.name,
        report.work_ratio,
        report.metric
    );
    Ok(())
}

/// Builds a valid `N`-layer congruence + `add_zero` certificate (`O(N)` terms & steps).
fn build_congruence_cert(n: usize) -> EGraphCert {
    let mut terms = Vec::with_capacity(2 * n + 4);
    let mut steps = Vec::with_capacity(n + 2);
    terms.push(CertNode::Var(0)); // t0 = x
    terms.push(CertNode::ConstInt(Int::zero())); // t1 = 0
    terms.push(CertNode::AcMulti(
        CertAcOp::Add,
        vec![CertTermId(0), CertTermId(1)],
    )); // t2 = x + 0
    steps.push(CertStep {
        lhs: CertTermId(2),
        rhs: CertTermId(0),
        justification: CertJustification::Rule {
            rule_id: 1,
            forward: true,
            safety: CertRewriteSafety::SecretSafe,
        },
    });
    let mut cur_lhs = CertTermId(2);
    let mut cur_rhs = CertTermId(0);
    let mut prev_step = 0u32;
    for _ in 0..n {
        let next_lhs = CertTermId(u32::try_from(terms.len()).unwrap_or(u32::MAX));
        terms.push(CertNode::Unary(CertUnaryOp::Neg, cur_lhs));
        let next_rhs = CertTermId(u32::try_from(terms.len()).unwrap_or(u32::MAX));
        terms.push(CertNode::Unary(CertUnaryOp::Neg, cur_rhs));
        let sid = u32::try_from(steps.len()).unwrap_or(u32::MAX);
        steps.push(CertStep {
            lhs: next_lhs,
            rhs: next_rhs,
            justification: CertJustification::Congruence {
                child_proofs: vec![prev_step],
            },
        });
        cur_lhs = next_lhs;
        cur_rhs = next_rhs;
        prev_step = sid;
    }
    EGraphCert::new(terms, cur_lhs, cur_rhs, steps)
}

struct TraceFixture {
    cert: EGraphCert,
    before_mod: ZirModule,
    before_trace: TraceOrderCert,
    after_mod: ZirModule,
    after_trace: TraceOrderCert,
    interner: Interner,
}

fn build_trace_fixture(n: usize) -> Result<TraceFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (before_mod, before_trace, b_vals) = build_ranked_chain(&mut interner, n, true)?;
    let (after_mod, after_trace, a_vals) = build_ranked_chain(&mut interner, n, false)?;
    let preserved: Vec<VersionPreservationEntry> = a_vals
        .iter()
        .enumerate()
        .map(|(i, &av)| VersionPreservationEntry {
            after_value: av,
            before_value: b_vals[i],
            expected_rank: if i == 0 {
                VersionRank::new(0, 0)
            } else {
                VersionRank::new(1, (i - 1) as u64)
            },
        })
        .collect();
    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: before_trace.module_alpha_hash,
        before_trace_cert_digest: before_trace.cert_digest,
        after_module_alpha_hash: after_trace.module_alpha_hash,
        after_trace_cert_digest: after_trace.cert_digest,
        preserved_versions: preserved,
    };
    let cert = build_congruence_cert(n).with_trace_preservation(Some(witness));
    Ok(TraceFixture {
        cert,
        before_mod,
        before_trace,
        after_mod,
        after_trace,
        interner,
    })
}

fn build_ranked_chain(
    interner: &mut Interner,
    n: usize,
    with_add_zero: bool,
) -> Result<(ZirModule, TraceOrderCert, Vec<ValueId>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, params) = b.begin_function(
        interner.intern("trace_scale"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let mut vals = Vec::with_capacity(n + 2);
    let mut ddg = Vec::with_capacity(n + 4);
    vals.push(params[0]);
    ddg.push(ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    let mut cur = params[0];
    if with_add_zero {
        let (_, v_zero) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        ddg.push(ValueDdgRank::new(
            v_zero,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        let (_, v_add) = b.emit_prim(body, PrimOp::Add, &[params[0], v_zero], int_f.clone(), sp)?;
        ddg.push(ValueDdgRank::new(
            v_add,
            Some(v_zero),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ));
        cur = v_add;
    }
    for i in 0..n {
        let (_, next) = b.emit_prim(body, PrimOp::Neg, &[cur], int_f.clone(), sp)?;
        vals.push(next);
        ddg.push(ValueDdgRank::new(
            next,
            Some(cur),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(1, i as u64),
        ));
        cur = next;
    }
    b.set_region_results(body, &[cur])?;
    let mut module = b.finish();
    module.ddg_ranks = ddg;
    let alpha = alpha_hash_module(&module, interner)?;
    let trace = TraceOrderCert::new(alpha, vec![], vec![], vec![]);
    Ok((module, trace, vals))
}

fn build_wide_apply_mod(
    n: usize,
    with_add_zero: bool,
    interner: &mut Interner,
) -> Result<(ZirModule, TraceOrderCert, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let ps: Vec<ParamSpec> = (0..n).map(|_| ParamSpec::new(int_f.clone())).collect();
    let (h, rh, ph) = b.begin_function(interner.intern("h"), &ps, false, sp)?;
    b.set_region_results(rh, &[ph[0]])?;
    let (_, rg, pg) = b.begin_function(interner.intern("g_rev"), &ps, false, sp)?;
    let rev: Vec<ValueId> = pg.iter().copied().rev().collect();
    let (_, go) = b.emit_apply(
        rg,
        ApplyTarget::Direct(h),
        &rev,
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(rg, &[go[0]])?;
    let (_, rm, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let res = if with_add_zero {
        let (_, z) = b.emit_const(rm, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, a) = b.emit_prim(rm, PrimOp::Add, &[pm[0], z], int_f, sp)?;
        a
    } else {
        pm[0]
    };
    b.set_region_results(rm, &[res])?;
    let mut m = b.finish();
    m.ddg_ranks = vec![ValueDdgRank::new(
        pm[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let tc = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tc, pm[0]))
}

fn build_wide_apply_fixture(n: usize) -> Result<TraceFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (before_mod, before_trace, bp) = build_wide_apply_mod(n, true, &mut interner)?;
    let (after_mod, after_trace, ap) = build_wide_apply_mod(n, false, &mut interner)?;
    let witness = TraceOrderPreservationWitness {
        before_module_alpha_hash: before_trace.module_alpha_hash,
        before_trace_cert_digest: before_trace.cert_digest,
        after_module_alpha_hash: after_trace.module_alpha_hash,
        after_trace_cert_digest: after_trace.cert_digest,
        preserved_versions: vec![VersionPreservationEntry {
            after_value: ap,
            before_value: bp,
            expected_rank: VersionRank::new(0, 0),
        }],
    };
    let cert = EGraphCert::new(
        vec![
            CertNode::Var(0),
            CertNode::ConstInt(Int::zero()),
            CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(1)]),
        ],
        CertTermId(2),
        CertTermId(0),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_trace_preservation(Some(witness));
    Ok(TraceFixture {
        cert,
        before_mod,
        before_trace,
        after_mod,
        after_trace,
        interner,
    })
}

#[test]
fn egraph_verify_scaling_suite() -> BenchRes {
    let policy = VerifyPolicy::strict_default();

    // Pre-validate non-vacuous Ok outcomes outside measured closures.
    let sanity_cert = build_congruence_cert(128);
    let _ = verify_egraph_cert(&sanity_cert, &policy)?;
    let _ = decode_egraph_cert(&encode_egraph_cert(&sanity_cert))?;
    let sanity_tf = build_trace_fixture(64)?;
    let _ = verify_egraph_cert_with_trace_order(
        &sanity_tf.cert,
        &policy,
        &sanity_tf.before_mod,
        &sanity_tf.before_trace,
        &sanity_tf.after_mod,
        &sanity_tf.after_trace,
        &sanity_tf.interner,
    )?;

    // 1. O(N) independent replay verification (128 -> 1,024 steps).
    let rep_verify = check_scaling(
        "verify_egraph_cert_linear",
        128,
        3,
        build_congruence_cert,
        |cert| black_box(verify_egraph_cert(cert, &policy)),
    )?;
    assert_linear(&rep_verify, BytesExpectation::MustAllocate)?;

    // 2. O(N) canonical binary encode + decode roundtrip (128 -> 1,024 steps).
    let rep_codec = check_scaling(
        "egraph_cert_codec_roundtrip",
        128,
        3,
        build_congruence_cert,
        |cert| {
            let encoded = encode_egraph_cert(cert);
            let decoded = decode_egraph_cert(&encoded);
            black_box((encoded, decoded))
        },
    )?;
    assert_linear(&rep_codec, BytesExpectation::MustAllocate)?;

    // 3. O(N) combined EGraphCert + TraceOrderCert verification (64 -> 512 ranked values).
    let rep_trace = check_scaling(
        "verify_egraph_cert_with_trace_order",
        64,
        2,
        |n| build_trace_fixture(n).ok(),
        |maybe_tf| {
            maybe_tf.as_ref().map(|tf| {
                verify_egraph_cert_with_trace_order(
                    &tf.cert,
                    &policy,
                    &tf.before_mod,
                    &tf.before_trace,
                    &tf.after_mod,
                    &tf.after_trace,
                    &tf.interner,
                )
            })
        },
    )?;
    assert_linear(&rep_trace, BytesExpectation::MustAllocate)?;

    // 3b. O(N) wide-arity direct `Apply` module binding (128 -> 1,024 args, Fable B5).
    let sanity_wa = build_wide_apply_fixture(64)?;
    let _ = verify_egraph_cert_with_trace_order(
        &sanity_wa.cert,
        &policy,
        &sanity_wa.before_mod,
        &sanity_wa.before_trace,
        &sanity_wa.after_mod,
        &sanity_wa.after_trace,
        &sanity_wa.interner,
    )?;
    let rep_wide = check_scaling(
        "verify_egraph_wide_apply_128_to_1024",
        128,
        3,
        |n| build_wide_apply_fixture(n).ok(),
        |opt| {
            opt.as_ref().map(|tf| {
                verify_egraph_cert_with_trace_order(
                    &tf.cert,
                    &policy,
                    &tf.before_mod,
                    &tf.before_trace,
                    &tf.after_mod,
                    &tf.after_trace,
                    &tf.interner,
                )
            })
        },
    )?;
    assert_linear(&rep_wide, BytesExpectation::MustAllocate)?;

    // 4. O(1) zero-allocation n-dependent metadata & flag queries over 128 -> 1,024-node certs.
    let rep_o1 = check_scaling(
        "egraph_cert_o1_metadata_query",
        128,
        5,
        build_congruence_cert,
        |cert| {
            let len = cert.terms.len();
            let mut acc = 0usize;
            for i in 0..256usize {
                let idx = (i * 17 + len / 3) % len;
                let node = &cert.terms[idx];
                let flag = cert
                    .active_flags
                    .contains_bits(CertLawFlags::EXACT_INTEGER_BIT);
                acc = acc.wrapping_add(node.arity() + usize::from(flag));
            }
            black_box((acc, SELF_EQUAL_STEP))
        },
    )?;
    assert_o1_zero_alloc(&rep_o1)?;

    // 5. Complete 5-control negative block proving every scaling & bytes check can fail.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_egraph_verify",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(
        rep_o1
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(
        rep_verify
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(rep_o1.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(matches!(
        rep_verify.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

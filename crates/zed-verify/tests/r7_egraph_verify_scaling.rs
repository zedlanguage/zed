//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_verify::egraph_verify`
//! (`R7-02a/egraph-cert`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies linear `O(N)` replay, codec, trace-order
//! binding, wide-arity Apply, linear `Add` chain, shared SSA DAG, multi-function
//! matching, `O(1)` zero-allocation metadata queries, and 5 negative controls.

#![forbid(unsafe_code)]

use std::cell::Cell;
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
type ModSide = (ZirModule, TraceOrderCert, ValueId);

fn log_report(r: &ScalingReport) {
    println!(
        "[scaling] {}: {:?} n={}..{} w={}->{} ({:.2}x) b={}->{} ({:?})",
        r.name,
        r.metric,
        r.small_n,
        r.large_n,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
}

fn assert_linear(r: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    r.assert_bytes(bytes)?;
    assert!(r.work_ratio < HARD_LIMIT_RATIO && !r.above_preferred);
    if let Some(br) = r.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "{} bytes {:.2}x", r.name, br);
    }
    Ok(())
}

fn assert_o1_zero_alloc(r: &ScalingReport) -> Result<(), BenchError> {
    log_report(r);
    r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r.work_ratio <= 1.5,
        "{} O(1) work {:.2}x",
        r.name,
        r.work_ratio
    );
    Ok(())
}

fn build_congruence_cert(n: usize) -> EGraphCert {
    let (mut terms, mut steps) = (Vec::with_capacity(2 * n + 4), Vec::with_capacity(n + 2));
    terms.push(CertNode::Var(0));
    terms.push(CertNode::ConstInt(Int::zero()));
    terms.push(CertNode::AcMulti(
        CertAcOp::Add,
        vec![CertTermId(0), CertTermId(1)],
    ));
    let safety = CertRewriteSafety::SecretSafe;
    steps.push(CertStep {
        lhs: CertTermId(2),
        rhs: CertTermId(0),
        justification: CertJustification::Rule {
            rule_id: 1,
            forward: true,
            safety,
        },
    });
    let (mut cur_lhs, mut cur_rhs, mut prev) = (CertTermId(2), CertTermId(0), 0u32);
    for _ in 0..n {
        let nl = CertTermId(u32::try_from(terms.len()).unwrap_or(u32::MAX));
        terms.push(CertNode::Unary(CertUnaryOp::Neg, cur_lhs));
        let nr = CertTermId(u32::try_from(terms.len()).unwrap_or(u32::MAX));
        terms.push(CertNode::Unary(CertUnaryOp::Neg, cur_rhs));
        let sid = u32::try_from(steps.len()).unwrap_or(u32::MAX);
        let child_proofs = vec![prev];
        steps.push(CertStep {
            lhs: nl,
            rhs: nr,
            justification: CertJustification::Congruence { child_proofs },
        });
        (cur_lhs, cur_rhs, prev) = (nl, nr, sid);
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

fn ddg_rank(v: ValueId, p: Option<ValueId>, a: u64, b: u64) -> ValueDdgRank {
    ValueDdgRank::new(v, p, DdgEdgeRank::Tier1Static, VersionRank::new(a, b))
}

fn finish_ranked(
    b: ModuleBuilder,
    interner: &Interner,
    p0: ValueId,
) -> Result<ModSide, Box<dyn Error>> {
    let mut m = b.finish();
    m.ddg_ranks = vec![ddg_rank(p0, None, 0, 0)];
    let tc = TraceOrderCert::new(alpha_hash_module(&m, interner)?, vec![], vec![], vec![]);
    Ok((m, tc, p0))
}

fn emit_add_zero_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    exported: bool,
    with_add_zero: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (sp, f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let ps = [ParamSpec::new(f.clone())];
    let (_, r, p) = b.begin_function(interner.intern(name), &ps, exported, sp)?;
    let out = if with_add_zero {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), f.clone(), sp)?
            .1;
        b.emit_prim(r, PrimOp::Add, &[p[0], z], f, sp)?.1
    } else {
        p[0]
    };
    b.set_region_results(r, &[out])?;
    Ok(p[0])
}

fn mk_witness(
    bt: &TraceOrderCert,
    at: &TraceOrderCert,
    preserved_versions: Vec<VersionPreservationEntry>,
) -> TraceOrderPreservationWitness {
    TraceOrderPreservationWitness {
        before_module_alpha_hash: bt.module_alpha_hash,
        before_trace_cert_digest: bt.cert_digest,
        after_module_alpha_hash: at.module_alpha_hash,
        after_trace_cert_digest: at.cert_digest,
        preserved_versions,
    }
}

fn build_ranked_chain(
    interner: &mut Interner,
    n: usize,
    with_add_zero: bool,
) -> Result<(ZirModule, TraceOrderCert, Vec<ValueId>), Box<dyn Error>> {
    let (mut b, sp, f) = (
        ModuleBuilder::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
    );
    let ps = [ParamSpec::new(f.clone())];
    let (_, body, params) = b.begin_function(interner.intern("trace_scale"), &ps, false, sp)?;
    let (mut vals, mut ddg) = (vec![params[0]], Vec::with_capacity(n + 4));
    ddg.push(ddg_rank(params[0], None, 0, 0));
    let mut cur = params[0];
    if with_add_zero {
        let z = b
            .emit_const(body, ConstVal::Int(Int::zero()), f.clone(), sp)?
            .1;
        ddg.push(ddg_rank(z, Some(params[0]), 0, 1));
        cur = b
            .emit_prim(body, PrimOp::Add, &[params[0], z], f.clone(), sp)?
            .1;
        ddg.push(ddg_rank(cur, Some(z), 0, 2));
    }
    for i in 0..n {
        let next = b.emit_prim(body, PrimOp::Neg, &[cur], f.clone(), sp)?.1;
        vals.push(next);
        ddg.push(ddg_rank(next, Some(cur), 1, i as u64));
        cur = next;
    }
    b.set_region_results(body, &[cur])?;
    let mut module = b.finish();
    module.ddg_ranks = ddg;
    let trace = TraceOrderCert::new(
        alpha_hash_module(&module, interner)?,
        vec![],
        vec![],
        vec![],
    );
    Ok((module, trace, vals))
}

fn build_trace_fixture(n: usize) -> Result<TraceFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (before_mod, before_trace, bv) = build_ranked_chain(&mut interner, n, true)?;
    let (after_mod, after_trace, av) = build_ranked_chain(&mut interner, n, false)?;
    let preserved = av
        .iter()
        .enumerate()
        .map(|(i, &after_value)| {
            let r = if i == 0 {
                VersionRank::new(0, 0)
            } else {
                VersionRank::new(1, (i - 1) as u64)
            };
            VersionPreservationEntry {
                after_value,
                before_value: bv[i],
                expected_rank: r,
            }
        })
        .collect();
    let witness = mk_witness(&before_trace, &after_trace, preserved);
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

fn build_side_pair(
    mut emit_prefix: impl FnMut(
        &mut ModuleBuilder,
        &mut Interner,
        bool,
    ) -> Result<Option<ValueId>, Box<dyn Error>>,
) -> Result<TraceFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut mk = |with_add_zero: bool| -> Result<ModSide, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let p0 = match emit_prefix(&mut b, &mut interner, with_add_zero)? {
            Some(p) => p,
            None => emit_add_zero_fn(&mut b, &mut interner, "main", true, with_add_zero)?,
        };
        finish_ranked(b, &interner, p0)
    };
    let ((before_mod, before_trace, bp), (after_mod, after_trace, ap)) = (mk(true)?, mk(false)?);
    let entry = VersionPreservationEntry {
        after_value: ap,
        before_value: bp,
        expected_rank: VersionRank::new(0, 0),
    };
    let witness = mk_witness(&before_trace, &after_trace, vec![entry]);
    let cert = build_congruence_cert(0).with_trace_preservation(Some(witness));
    Ok(TraceFixture {
        cert,
        before_mod,
        before_trace,
        after_mod,
        after_trace,
        interner,
    })
}

fn build_wide_apply_fixture(n: usize) -> Result<TraceFixture, Box<dyn Error>> {
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    build_side_pair(|b, interner, _| {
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
        Ok(None)
    })
}

fn build_add_chain_fixture(n: usize, shared_dag: bool) -> Result<TraceFixture, Box<dyn Error>> {
    let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    build_side_pair(|b, interner, _| {
        let ps = [ParamSpec::new(int_f.clone())];
        let (_, rc, pc) = b.begin_function(interner.intern("ac_body"), &ps, false, sp)?;
        let mut cur = pc[0];
        for _ in 0..n {
            let rhs = if shared_dag { cur } else { pc[0] };
            cur = b
                .emit_prim(rc, PrimOp::Add, &[cur, rhs], int_f.clone(), sp)?
                .1;
        }
        b.set_region_results(rc, &[cur])?;
        Ok(None)
    })
}

fn build_multi_func_match_fixture(n: usize) -> Result<TraceFixture, Box<dyn Error>> {
    build_side_pair(|b, interner, with_add_zero| {
        let mut first_p = ValueId(0);
        for i in 0..n {
            let p = emit_add_zero_fn(b, interner, &format!("f_{i}"), i == 0, with_add_zero)?;
            if i == 0 {
                first_p = p;
            }
        }
        Ok(Some(first_p))
    })
}

fn run_trace_scaling(
    name: &str,
    small_n: usize,
    runs: usize,
    policy: &VerifyPolicy,
    builder: impl Fn(usize) -> Result<TraceFixture, Box<dyn Error>>,
) -> BenchRes {
    let failed = Cell::new(false);
    let rep = check_scaling(
        name,
        small_n,
        runs,
        |n| builder(n).ok(),
        |opt| {
            let Some(tf) = opt.as_ref() else {
                failed.set(true);
                return None;
            };
            let res = verify_egraph_cert_with_trace_order(
                &tf.cert,
                policy,
                &tf.before_mod,
                &tf.before_trace,
                &tf.after_mod,
                &tf.after_trace,
                &tf.interner,
            );
            if res.is_err() {
                failed.set(true);
            }
            Some(black_box(res))
        },
    )?;
    assert!(!failed.get(), "{name} encountered Err or setup failure");
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn run_negative_controls(rep_verify: &ScalingReport, rep_o1: &ScalingReport) -> BenchRes {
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

fn run_trace_workloads(policy: &VerifyPolicy) -> BenchRes {
    run_trace_scaling(
        "verify_egraph_cert_with_trace_order",
        64,
        2,
        policy,
        build_trace_fixture,
    )?;
    run_trace_scaling(
        "verify_egraph_wide_apply_128_to_1024",
        128,
        3,
        policy,
        build_wide_apply_fixture,
    )?;
    run_trace_scaling(
        "verify_egraph_linear_add_chain_128_to_1024",
        128,
        3,
        policy,
        |n| build_add_chain_fixture(n, false),
    )?;
    run_trace_scaling(
        "verify_egraph_shared_ssa_dag_128_to_1024",
        128,
        3,
        policy,
        |n| build_add_chain_fixture(n, true),
    )?;
    run_trace_scaling(
        "verify_egraph_multi_func_match_64_to_512",
        64,
        3,
        policy,
        build_multi_func_match_fixture,
    )
}

#[test]
fn egraph_verify_scaling_suite() -> BenchRes {
    let policy = VerifyPolicy::strict_default();
    let sanity = build_congruence_cert(128);
    let _ = verify_egraph_cert(&sanity, &policy)?;
    let _ = decode_egraph_cert(&encode_egraph_cert(&sanity))?;

    let rep_verify = check_scaling(
        "verify_egraph_cert_linear",
        128,
        3,
        build_congruence_cert,
        |c| black_box(verify_egraph_cert(c, &policy)),
    )?;
    assert_linear(&rep_verify, BytesExpectation::MustAllocate)?;

    let rep_codec = check_scaling(
        "egraph_cert_codec_roundtrip",
        128,
        3,
        build_congruence_cert,
        |c| {
            let enc = encode_egraph_cert(c);
            black_box((decode_egraph_cert(&enc), enc))
        },
    )?;
    assert_linear(&rep_codec, BytesExpectation::MustAllocate)?;

    run_trace_workloads(&policy)?;

    let rep_o1 = check_scaling(
        "egraph_cert_o1_metadata_query",
        128,
        5,
        build_congruence_cert,
        |c| {
            let (len, mut acc) = (c.terms.len(), 0usize);
            for i in 0..256usize {
                let flag = c
                    .active_flags
                    .contains_bits(CertLawFlags::EXACT_INTEGER_BIT);
                acc =
                    acc.wrapping_add(c.terms[(i * 17 + len / 3) % len].arity() + usize::from(flag));
            }
            black_box((acc, SELF_EQUAL_STEP))
        },
    )?;
    assert_o1_zero_alloc(&rep_o1)?;
    run_negative_controls(&rep_verify, &rep_o1)
}

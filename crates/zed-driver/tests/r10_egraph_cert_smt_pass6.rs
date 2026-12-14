//! P0 E-Graph AC-Flattening Witness Reconstruction & Offline Z3 SMT Pass 6
//! Regression, Negative-Control, 4-Way Parity, and `zed-benchkit` Scaling Suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, SyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::cert::{CertEmitConfig, emit_egraph_cert_classes};
use zed_opt::egraph::{
    BackoffScheduler, EAcOp, EClassId, EGraph, EGraphLimits, ENode, SchedulerConfig,
    standard_algebraic_rules,
};
use zed_opt::refine_gamma_predicates;
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertSort, CertStep,
    CertTermId, CertUnaryOp, EGraphCert, EGraphVerifyError, VerifyPolicy,
    compute_egraph_cert_digest, verify_egraph_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    Purity, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const RUNS: usize = 3;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        purity: Purity::Pure,
        domain: None,
        ..EdgeFact::default()
    }
}

fn f_bool() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Bool,
        purity: Purity::Pure,
        domain: None,
        ..EdgeFact::default()
    }
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn pn(interner: &mut Interner, name: &str, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(interner.intern(name)),
        fact,
    }
}

/// P0 regression: `factor_mul_add` (Rule 16) instantiating RHS `Add(?v1, ?v2)` when `?v1` is a
/// singleton `Add(x, y)` must bridge exact-arity `Add(?v1, ?v2)` to flattened `Add(x, y, ?v2)`
/// via `AcCanonicalize` so witness reconstruction and `zed-verify` replay succeed.
#[test]
fn p0_ac_flatten_witness_bridge_and_4way_parity() -> Res {
    let mut eg = EGraph::new();
    let a = eg.add(ENode::Var(0))?;
    let x = eg.add(ENode::Var(1))?;
    let y = eg.add(ENode::Var(2))?;
    let z = eg.add(ENode::Var(3))?;
    let xy = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y]))?;
    let a_xy = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, xy]))?;
    let a_z = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, z]))?;
    let root = eg.add(ENode::AcMulti(EAcOp::Add, vec![a_xy, a_z]))?;
    let xyz = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y, z]))?;
    let factored = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, xyz]))?;
    assert_ne!(eg.find(root)?, eg.find(factored)?);
    eg.rebuild()?;

    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let sat = sched.saturate(&mut eg, &rules)?;
    assert!(sat.total_merges >= 1, "expected factor_mul_add merge");
    assert_eq!(eg.find(root)?, eg.find(factored)?);

    let cert = emit_egraph_cert_classes(&eg, root, factored, &rules, &CertEmitConfig::default())?;
    let pol = VerifyPolicy {
        permitted_flags: cert.active_flags,
        ..VerifyPolicy::default()
    };
    let report = verify_egraph_cert(&cert, &pol)?;
    assert!(
        report.verified_steps >= 1,
        "verified_steps={}",
        report.verified_steps
    );
    assert!(cert.steps.len() >= 2, "steps={:?}", cert.steps);

    let src = r#"
factor_nested(a: int, x: int, y: int, z: int) -> int =
    (a * (x + y)) + (a * z);

main() -> int =
    factor_nested(7, 3, 4, 5) + factor_nested(11, 2, 8, 1);
"#;
    let diff = verify_differential_with_mode(
        "p0_ac_bridge_parity.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, "int:205");
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.jit_post_pe_canonical, diff.aot_canonical);

    let unit = compile_source_with_mode(
        "p0_ac_bridge_parity.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp = std::env::temp_dir().join(format!("zed_p0_ac_bridge_{}", std::process::id()));
    let mut scfg = BuildConfig::new(&tmp);
    scfg.strip = true;
    let built = build_aot(&unit, &scfg)?;
    let bin_bytes = fs::metadata(&built.binary.path)?.len();
    assert!(bin_bytes > 0 && bin_bytes < 1_048_576, "ELF {bin_bytes}");
    let out = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).trim().contains("205"));
    Ok(())
}

fn build_absorb_cert(
    rule_id: u32,
    outer: CertAcOp,
    inner: CertAcOp,
    with_wipe: bool,
    return_other: bool,
) -> EGraphCert {
    let mut terms = vec![CertNode::Var(0), CertNode::Var(1)];
    let (x, y) = if with_wipe {
        terms.push(CertNode::Unary(CertUnaryOp::Wipe, CertTermId(0)));
        terms.push(CertNode::Unary(CertUnaryOp::Wipe, CertTermId(1)));
        (CertTermId(2), CertTermId(3))
    } else {
        (CertTermId(0), CertTermId(1))
    };
    let sub_id = CertTermId(terms.len() as u32);
    terms.push(CertNode::AcMulti(inner, vec![x, y]));
    let src_id = CertTermId(terms.len() as u32);
    terms.push(CertNode::AcMulti(outer, vec![x, sub_id]));
    let dst_id = if return_other { y } else { x };
    let flags = CertLawFlags::from_bits(
        CertLawFlags::EXACT_INTEGER_BIT | CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT,
    )
    .unwrap_or_default();
    let mut cert = EGraphCert {
        terms,
        initial_root: src_id,
        final_root: dst_id,
        secret_vars: Vec::new(),
        secret_roots: Vec::new(),
        active_flags: flags,
        steps: vec![CertStep {
            lhs: src_id,
            rhs: dst_id,
            justification: CertJustification::Rule {
                rule_id,
                forward: true,
                safety: CertRewriteSafety::PublicOnly,
            },
        }],
        trace_preservation: None,
        var_sorts: vec![(0, CertSort::Int), (1, CertSort::Int)],
        cert_digest: zed_hash::Digest([0u8; 32]),
    };
    cert.cert_digest = compute_egraph_cert_digest(&cert);
    cert
}

/// Negative control & positive check for Pass 4 absorbing/cancelling wipe-elision guard
/// (`rules 36, 37, 42, 43, 44`).
#[test]
fn verify_rejects_pass4_wipe_elision_and_accepts_valid_steps() -> Res {
    let cases = [
        (36, CertAcOp::Min, CertAcOp::Max, false),
        (37, CertAcOp::Max, CertAcOp::Min, false),
        (42, CertAcOp::BitAnd, CertAcOp::BitOr, false),
        (43, CertAcOp::BitOr, CertAcOp::BitAnd, false),
        (44, CertAcOp::BitXor, CertAcOp::BitXor, true),
    ];
    let policy = VerifyPolicy {
        permitted_flags: CertLawFlags::from_bits(
            CertLawFlags::EXACT_INTEGER_BIT | CertLawFlags::EXACT_BOOLEAN_BITWISE_BIT,
        )
        .expect("flags"),
        ..VerifyPolicy::default()
    };
    for (rule_id, outer, inner, ret_other) in cases {
        let forged = build_absorb_cert(rule_id, outer, inner, true, ret_other);
        let err = verify_egraph_cert(&forged, &policy)
            .expect_err("forged wipe-eliding Pass 4 rule must be rejected");
        assert!(
            matches!(err, EGraphVerifyError::WipeElisionViolation { .. }),
            "rule {rule_id}: expected WipeElisionViolation, got {err:?}"
        );
        let valid = build_absorb_cert(rule_id, outer, inner, false, ret_other);
        let rep = verify_egraph_cert(&valid, &policy)?;
        assert_eq!(rep.verified_steps, 1);
    }
    Ok(())
}

fn build_gamma_ne_module(dom: DomainSummary, ne_val: i128) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut x_fact = f_int();
    x_fact.domain = Some(dom);
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("gamma_dom_check"),
        &[pn(&mut interner, "x", x_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, k) = b.emit_const(root, ConstVal::Int(Int::from(ne_val)), f_int(), sp())?;
    let (_, pred) = b.emit_prim(root, PrimOp::Ne, &[pv[0], k], f_bool(), sp())?;
    let (rf, fp) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rf, &[fp[0]])?;
    let (rt, tp) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(rt, &[tp[0]])?;
    let (_, go) = b.emit_gamma(root, pred, &[pv[0]], &[rf, rt], &[f_int()], sp())?;
    b.set_region_results(root, &go)?;
    Ok(b.finish())
}

fn arm_param_domain(m: &ZirModule, arm_idx: usize) -> Option<DomainSummary> {
    let fid = m.entry?;
    let root = m.funcs.get(fid)?.body;
    let reg = m.regions.get(root)?;
    for &nid in &reg.nodes {
        if let Some(NodeKind::Gamma { branches }) = m.nodes.get(nid).map(|n| n.kind) {
            let br = m.gamma_branches(branches)?[arm_idx];
            let pvid = m.regions.get(br)?.params[0];
            return m.edge_fact(pvid)?.domain.clone();
        }
    }
    None
}

/// Regression test for `gamma_refine::refine_domain`:
/// - `i128::MAX` / `i128::MIN` singleton + `Ne` -> `DomainSummary::bottom()`
/// - existing `is_bottom` stays `bottom` (never un-bottomed)
/// - `finite_set` contradiction (`Eq` outside set or `Ne` emptying set) -> `DomainSummary::bottom()`
#[test]
fn gamma_refine_domain_lattice_soundness_regressions() -> Res {
    let d_max = DomainSummary::from_interval(IntInterval::closed(
        Int::from(i128::MAX),
        Int::from(i128::MAX),
    ));
    let mut m_max = build_gamma_ne_module(d_max, i128::MAX)?;
    let r_max = refine_gamma_predicates(&mut m_max)?;
    assert!(r_max.facts_refined >= 1);
    let true_dom = arm_param_domain(&m_max, 1).ok_or("missing true arm domain")?;
    assert!(
        true_dom.is_bottom,
        "expected bottom for i128::MAX != i128::MAX, got {true_dom:?}"
    );

    let d_min = DomainSummary::from_interval(IntInterval::closed(
        Int::from(i128::MIN),
        Int::from(i128::MIN),
    ));
    let mut m_min = build_gamma_ne_module(d_min, i128::MIN)?;
    let _ = refine_gamma_predicates(&mut m_min)?;
    let true_dom_min = arm_param_domain(&m_min, 1).ok_or("missing true arm domain")?;
    assert!(
        true_dom_min.is_bottom,
        "expected bottom for i128::MIN != i128::MIN"
    );

    let mut m_bot = build_gamma_ne_module(DomainSummary::bottom(), 0)?;
    let r_bot = refine_gamma_predicates(&mut m_bot)?;
    assert_eq!(
        r_bot.facts_refined, 0,
        "bottom domain must not be un-bottomed"
    );

    let d_fset = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(0)]),
        is_bottom: false,
    };
    let mut m_fs = build_gamma_ne_module(d_fset, 0)?;
    let _ = refine_gamma_predicates(&mut m_fs)?;
    let true_dom_fs = arm_param_domain(&m_fs, 1).ok_or("missing true arm domain")?;
    assert!(
        true_dom_fs.is_bottom,
        "expected bottom when finite_set becomes empty"
    );

    let d_fset2 = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(1), Int::from(2)]),
        is_bottom: false,
    };
    let mut m_fs2 = build_gamma_ne_module(d_fset2, 5)?;
    let _ = refine_gamma_predicates(&mut m_fs2)?;
    let false_dom_fs2 = arm_param_domain(&m_fs2, 0).ok_or("missing false arm domain")?;
    assert!(
        false_dom_fs2.is_bottom,
        "expected bottom for x==5 with finite_set=[1,2]"
    );
    Ok(())
}

fn build_scaled_ac_egraph(n: usize) -> Option<(EGraph, EClassId, EClassId)> {
    let mut eg = EGraph::with_capacity(n * 8 + 16, EGraphLimits::default()).ok()?;
    let a = eg.add(ENode::Var(0)).ok()?;
    let mut last_root = a;
    let mut last_factored = a;
    for i in 0..n {
        let base = (i as u32) * 3 + 1;
        let x = eg.add(ENode::Var(base)).ok()?;
        let y = eg.add(ENode::Var(base + 1)).ok()?;
        let z = eg.add(ENode::Var(base + 2)).ok()?;
        let xy = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y])).ok()?;
        let axy = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, xy])).ok()?;
        let az = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, z])).ok()?;
        last_root = eg.add(ENode::AcMulti(EAcOp::Add, vec![axy, az])).ok()?;
        let xyz = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y, z])).ok()?;
        last_factored = eg.add(ENode::AcMulti(EAcOp::Mul, vec![a, xyz])).ok()?;
    }
    eg.rebuild().ok()?;
    Some((eg, last_root, last_factored))
}

/// Hardware-PMU `1x -> 8x` scaling check for the AC witness bridge + negative control.
#[test]
fn egraph_cert_ac_bridge_benchkit_scaling_and_negative_control() -> Res {
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let lin = check_scaling_fresh(
        "egraph_ac_bridge_linear",
        32,
        RUNS,
        build_scaled_ac_egraph,
        |state| {
            let (mut eg, root, factored) = state?;
            let sat = sched.saturate(&mut eg, &rules).ok()?;
            let cert =
                emit_egraph_cert_classes(&eg, root, factored, &rules, &CertEmitConfig::default())
                    .ok()?;
            Some(black_box(sat.total_merges + cert.steps.len()))
        },
    )?;
    let br = lin.bytes_ratio.ok_or("missing bytes_ratio")?;
    lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    lin.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        lin.work_ratio <= PREFERRED_RATIO && br <= PREFERRED_RATIO,
        "expected <= {PREFERRED_RATIO}x, got work={:.2}x bytes={:.2}x",
        lin.work_ratio,
        br
    );

    let o1 = check_scaling(
        "egraph_verify_lookup_o1_zero_alloc",
        64,
        RUNS,
        |n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(i as u64);
            }
            v
        },
        |v| black_box(v.first().copied().unwrap_or(0) ^ v.last().copied().unwrap_or(0)),
    )?;
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let quad = check_scaling(
        "egraph_neg_quadratic_control",
        32,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "negative control: quadratic loop must fail hard 10.5x scaling cap"
    );
    Ok(())
}

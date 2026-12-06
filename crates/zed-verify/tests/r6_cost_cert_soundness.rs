//! Dedicated soundness regression tests for `zed-verify::cost_cert` (`[P0-1]`
//! exact surplus-accounting `depth_within_work` & `[P1-1]` ZIR `WorkSpan`
//! `depth_ub <= work_ub` enforcement).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::Grade;
use zed_verify::cost_cert::{
    CostBoundsSummary, CostCert, CostCertError, CostExpr, CostMonomial, CostTerm, ExpFactor,
    MemoryContract, SizeVar, verify_cost_cert,
};
use zed_zir::{
    CostHint, EdgeFact, ModuleBuilder, ParamSpec, decode_binary, decode_text, encode_binary,
    encode_text,
};

fn subj(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn cert_with(work_ub: CostExpr, depth_ub: CostExpr) -> CostCert {
    CostCert {
        subject_digest: subj("depth_within_work_regression"),
        summary: CostBoundsSummary {
            work_lb: CostExpr::zero(),
            work_ub,
            depth_ub,
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 16,
            fused: true,
            preallocated_bytes: None,
        },
        work_claim: None,
        depth_claim: None,
        memory_contract: MemoryContract::default(),
        unit_cost_required: false,
        super_linearithmic_reason: None,
    }
}

fn exp_expr(v: SizeVar, base: u64, power: u16) -> CostExpr {
    CostExpr::Sum(vec![CostTerm {
        coeff: Rat::one(),
        monomial: CostMonomial::exp_var(v, Int::from(base), power)
            .unwrap_or_else(CostMonomial::one),
    }])
}

#[test]
fn p0_1_depth_within_work_rejects_coefficient_and_double_count_violations() {
    let n = CostExpr::var(SizeVar::Param(0));
    let m = CostExpr::var(SizeVar::Param(1));
    let n2 = n.mul(&n);
    let lg_n = CostExpr::log_var(SizeVar::Param(0));
    let lg_m = CostExpr::log_var(SizeVar::Param(1));
    let two_n = exp_expr(SizeVar::Param(0), 2, 1);
    let three_n = exp_expr(SizeVar::Param(0), 3, 1);

    let invalid_pairs = [
        // Double-counting work budget & ignoring exact coefficients:
        (n.clone(), n.add(&CostExpr::constant(1))),
        (n.clone(), n.add(&CostExpr::constant(1000))),
        (n.clone(), CostExpr::constant(1_000_000_000)),
        (
            n2.clone(),
            n2.add(&CostExpr::constant(500).mul(&n))
                .add(&CostExpr::constant(999)),
        ),
        // log2(1) = 0 violations at v = 1:
        (lg_n.clone(), CostExpr::constant(1)),
        (n.mul(&lg_n), n.clone()),
        (n.mul(&lg_m), n.clone()),
        // 3^2 = 9 > 8 = 2^3 violation:
        (two_n.clone(), n2.clone()),
        // Surplus exhaustion: 2*n has only 1*n leftover after 1*n, cannot cover log(n) + 2:
        (
            CostExpr::constant(2).mul(&n),
            n.add(&lg_n).add(&CostExpr::constant(2)),
        ),
        // Exponential base strictly larger:
        (two_n.clone(), three_n),
        // Unbounded depth vs finite work:
        (n.clone(), CostExpr::Unbounded),
        // Distinct variable in depth not dominated by work:
        (n.clone(), m.clone()),
    ];

    for (work_ub, depth_ub) in invalid_pairs {
        let err = verify_cost_cert(&cert_with(work_ub.clone(), depth_ub.clone()))
            .expect_err("depth_ub > work_ub must fail with InconsistentSummary");
        assert!(
            matches!(err, CostCertError::InconsistentSummary { .. }),
            "expected InconsistentSummary for ({work_ub:?}, {depth_ub:?}), got {err:?}"
        );
    }
}

#[test]
fn p0_1_depth_within_work_accepts_exact_positive_pointwise_bounds() {
    let n = CostExpr::var(SizeVar::Param(0));
    let m = CostExpr::var(SizeVar::Param(1));
    let n2 = n.mul(&n);
    let lg_n = CostExpr::log_var(SizeVar::Param(0));
    let lg_m = CostExpr::log_var(SizeVar::Param(1));
    let lg2_n = lg_n.mul(&lg_n);
    let two_n = exp_expr(SizeVar::Param(0), 2, 1);

    // Multi-exponential monomial 3^n * 2^(n^2) vs 2^n * 2^(n^2):
    let work_multi_exp = CostExpr::Sum(vec![CostTerm {
        coeff: Rat::one(),
        monomial: CostMonomial {
            poly: Vec::new(),
            logs: Vec::new(),
            exps: vec![
                ExpFactor {
                    var: SizeVar::Param(0),
                    var_power: 1,
                    base: Int::from(3),
                },
                ExpFactor {
                    var: SizeVar::Param(0),
                    var_power: 2,
                    base: Int::from(2),
                },
            ],
        },
    }]);
    let depth_multi_exp = CostExpr::Sum(vec![CostTerm {
        coeff: Rat::one(),
        monomial: CostMonomial {
            poly: Vec::new(),
            logs: Vec::new(),
            exps: vec![
                ExpFactor {
                    var: SizeVar::Param(0),
                    var_power: 1,
                    base: Int::from(2),
                },
                ExpFactor {
                    var: SizeVar::Param(0),
                    var_power: 2,
                    base: Int::from(2),
                },
            ],
        },
    }]);

    let valid_pairs = [
        // Spec example: 3*n*log(n) + 5 >= log(n)^2 + 2 for all n >= 1:
        (
            CostExpr::constant(3)
                .mul(&n)
                .mul(&lg_n)
                .add(&CostExpr::constant(5)),
            lg2_n.add(&CostExpr::constant(2)),
        ),
        // Exponential dominates linear (v <= 2^v for all v >= 1):
        (two_n, n.clone()),
        // Multi-exponential factor matching:
        (work_multi_exp, depth_multi_exp),
        // Smallest-first surplus matching: n discharges log(n), n^2 discharges n*log(n):
        (n2.add(&n), n.mul(&lg_n).add(&lg_n)),
        // Multi-variable parallel loop: 2*n*m + 1 >= log(n) + log(m) + 1:
        (
            CostExpr::constant(2)
                .mul(&n)
                .mul(&m)
                .add(&CostExpr::constant(1)),
            lg_n.add(&lg_m).add(&CostExpr::constant(1)),
        ),
    ];

    for (work_ub, depth_ub) in valid_pairs {
        let rep = verify_cost_cert(&cert_with(work_ub.clone(), depth_ub.clone()))
            .expect("valid positive-size depth_ub <= work_ub must verify");
        assert_eq!(rep.grade, Grade::Proved);
    }
}

#[test]
fn p1_1_zir_work_span_enforces_depth_le_work_across_projection_and_codecs() {
    // 1. CostBoundsSummary::to_zir_cost_hint clamps depth_ub <= work_ub.
    let bad_summary = CostBoundsSummary {
        work_lb: CostExpr::constant(1),
        work_ub: CostExpr::constant(10),
        depth_ub: CostExpr::constant(25),
        alloc_bytes_ub: CostExpr::zero(),
        stack_bytes_ub: 16,
        fused: true,
        preallocated_bytes: None,
    };
    assert_eq!(
        bad_summary.to_zir_cost_hint(),
        CostHint::WorkSpan {
            work_lb: 1,
            work_ub: 10,
            depth_ub: 10,
            alloc_bytes_ub: 0,
            super_constant: false,
        }
    );

    // 2. Binary & text codecs reject WorkSpan with depth_ub > work_ub.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut ef = EdgeFact::unknown();
    ef.cost = CostHint::WorkSpan {
        work_lb: 1,
        work_ub: 10,
        depth_ub: 4,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let f_sym = interner.intern("f");
    let (_, body, params) = b
        .begin_function(f_sym, &[ParamSpec::new(ef)], true, Span::synthetic())
        .expect("begin_function");
    b.set_region_results(body, &params)
        .expect("set_region_results");
    let module = b.finish();

    let mut bin = encode_binary(&module, &interner).expect("encode valid WorkSpan");
    assert!(decode_binary(&bin, &mut interner).is_ok());

    let txt = encode_text(&module, &interner).expect("encode text WorkSpan");
    assert!(decode_text(&txt, &mut interner).is_ok());

    // Tamper text `(work-span 1 10 4 0 0)` -> `(work-span 1 10 11 0 0)`.
    let bad_txt = txt.replace("(work-span 1 10 4 0 0)", "(work-span 1 10 11 0 0)");
    assert_ne!(bad_txt, txt);
    assert!(
        decode_text(&bad_txt, &mut interner).is_err(),
        "text decoder must reject WorkSpan with depth_ub > work_ub"
    );

    // Tamper binary WorkSpan payload: replace [1u64, 10u64, 4u64] with [1u64, 10u64, 11u64].
    let mut needle = Vec::with_capacity(24);
    needle.extend_from_slice(&1u64.to_le_bytes());
    needle.extend_from_slice(&10u64.to_le_bytes());
    needle.extend_from_slice(&4u64.to_le_bytes());
    let pos = bin
        .windows(needle.len())
        .position(|w| w == needle.as_slice())
        .expect("locate WorkSpan tuple in binary ZIR");
    bin[pos + 16..pos + 24].copy_from_slice(&11u64.to_le_bytes());
    assert!(
        decode_binary(&bin, &mut interner).is_err(),
        "binary decoder must reject WorkSpan with depth_ub > work_ub"
    );
}

#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `P01 / P0-1` (`zed-verify` side):
//! verifies `StepJustification::LawMulti` replay, missing/extra/corrupted side
//! rejection, canonical wire/in-memory ordering (`NonCanonicalLawSides`), and
//! single-side `Law` digest stability.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CertError, Combine, FarkasCert, FarkasStep, Grade, LawReplayContext,
    LawReplayError, LinearIneq, LinearProblem, LinearTerm, LinearWitness, RewriteStep,
    StepJustification, VarDomain, VerifyCert, decode_verify_cert, encode_verify_cert,
    linear_witness_digest, replay_law_cert, replay_law_step, validate_verify_cert,
    verify_cert_digest,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn prove_nonzero(val: i64) -> LinearWitness {
    let v = Int::from(val);
    let (coeff, bound) = if v.is_positive() {
        (Int::from(-1), v.neg())
    } else {
        (Int::one(), v)
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: coeff.clone(),
                }],
                bound,
            }],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm { var: 0, coeff }],
                bound: Int::from(-1),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn build_two_div_modules(
    interner: &mut Interner,
) -> Result<(ZirModule, ZirModule, Vec<u32>), Box<dyn Error>> {
    let name = interner.intern("two_div");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(name, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (d2, _) = b.emit_prim(root, PrimOp::Div, &[ps[0], c2], f_int(), sp())?;
    let (_, c3) = b.emit_const(root, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (d3, _) = b.emit_prim(root, PrimOp::Div, &[ps[0], c3], f_int(), sp())?;
    b.set_region_results(root, &[ps[0]])?;
    let before = b.finish();

    let mut ba = ModuleBuilder::new();
    let (fida, roota, psa) = ba.begin_function(name, &[ParamSpec::new(f_int())], true, sp())?;
    ba.set_entry(fida);
    let _ = ba.emit_const(roota, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let _ = ba.emit_const(roota, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    ba.set_region_results(roota, &[psa[0]])?;
    let after = ba.finish();

    let mut matched = vec![d2.0, d3.0];
    matched.sort_unstable();
    Ok((before, after, matched))
}

fn single_step_cert(
    before: zed_hash::Digest,
    after: zed_hash::Digest,
    matched: &[u32],
    justification: StepJustification,
) -> VerifyCert {
    VerifyCert {
        initial: before,
        final_addr: after,
        steps: vec![RewriteStep {
            before,
            after,
            matched: matched.to_vec(),
            justification,
        }],
    }
}

#[test]
fn law_multi_side_accepts_valid_and_rejects_every_malformed_or_tampered_case() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, matched) = build_two_div_modules(&mut interner)?;
    let before_h = alpha_hash_module(&before, &interner)?;
    let after_h = alpha_hash_module(&after, &interner)?;
    let (w2, w3, w5) = (prove_nonzero(2), prove_nonzero(3), prove_nonzero(5));
    let ctx = LawReplayContext::default();
    let mk_cert = |j| single_step_cert(before_h, after_h, &matched, j);

    // 1. Valid LawMulti passes replay, validation, and binary codec round-trip.
    let valid_just =
        StepJustification::law_with_sides(AlgebraLawId::DeadPruning, vec![w3.clone(), w2.clone()]);
    let valid_cert = mk_cert(valid_just);
    validate_verify_cert(&valid_cert)?;
    let encoded = encode_verify_cert(&valid_cert);
    assert_eq!(decode_verify_cert(&encoded)?, valid_cert);
    assert_eq!(
        replay_law_cert(&before, &after, &valid_cert, &interner, &ctx)?,
        Grade::Proved
    );

    // 2. Single side misses the second required divisor obligation.
    let c_one = mk_cert(StepJustification::Law {
        law: AlgebraLawId::DeadPruning,
        side: Some(w2.clone()),
    });
    assert_eq!(
        replay_law_cert(&before, &after, &c_one, &interner, &ctx),
        Err(LawReplayError::LinearWitnessMismatch {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );

    // 3. Missing sides returns MissingLinearWitness.
    let c_none = mk_cert(StepJustification::Law {
        law: AlgebraLawId::DeadPruning,
        side: None,
    });
    assert_eq!(
        replay_law_cert(&before, &after, &c_none, &interner, &ctx),
        Err(LawReplayError::MissingLinearWitness {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );

    // 4. Extra unrequired side returns LinearWitnessMismatch.
    let c_extra = mk_cert(StepJustification::law_with_sides(
        AlgebraLawId::DeadPruning,
        vec![w2, w3, w5],
    ));
    assert_eq!(
        replay_law_cert(&before, &after, &c_extra, &interner, &ctx),
        Err(LawReplayError::LinearWitnessMismatch {
            step: 0,
            law: AlgebraLawId::DeadPruning,
        })
    );
    Ok(())
}

#[test]
fn law_multi_side_rejects_corrupted_combine_weight_in_cert_and_step() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, matched) = build_two_div_modules(&mut interner)?;
    let before_h = alpha_hash_module(&before, &interner)?;
    let after_h = alpha_hash_module(&after, &interner)?;
    let (w2, w3) = (prove_nonzero(2), prove_nonzero(3));
    let ctx = LawReplayContext::default();
    let mk_cert = |j| single_step_cert(before_h, after_h, &matched, j);

    // 5. Corrupted Combine.w1 (0 -> structural CertError::Linear; 2 -> InvalidLinearWitness).
    let mut bad_w3 = w3.clone();
    if let FarkasStep::Combine(ref mut comb) = bad_w3.cert.steps[2] {
        comb.w1 = Int::zero();
    }
    let c_bad_struct = mk_cert(StepJustification::law_with_sides(
        AlgebraLawId::DeadPruning,
        vec![w2.clone(), bad_w3],
    ));
    assert!(matches!(
        replay_law_cert(&before, &after, &c_bad_struct, &interner, &ctx),
        Err(LawReplayError::InvalidCert(CertError::Linear {
            step: 0,
            ..
        }))
    ));
    let mut bad_arith = w3;
    if let FarkasStep::Combine(ref mut comb) = bad_arith.cert.steps[2] {
        comb.w1 = Int::from(2);
    }
    let c_bad_arith = mk_cert(StepJustification::law_with_sides(
        AlgebraLawId::DeadPruning,
        vec![w2, bad_arith],
    ));
    assert!(matches!(
        replay_law_cert(&before, &after, &c_bad_arith, &interner, &ctx),
        Err(LawReplayError::InvalidLinearWitness { step: 0, .. })
    ));
    assert!(matches!(
        replay_law_step(&before, &after, &c_bad_arith.steps[0], &interner, &ctx),
        Err(LawReplayError::InvalidLinearWitness { step: 0, .. })
    ));
    Ok(())
}

#[test]
fn law_multi_side_rejects_noncanonical_order_and_preserves_single_side_digest() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, matched) = build_two_div_modules(&mut interner)?;
    let before_h = alpha_hash_module(&before, &interner)?;
    let after_h = alpha_hash_module(&after, &interner)?;
    let (w2, w3) = (prove_nonzero(2), prove_nonzero(3));
    let mk_cert = |j| single_step_cert(before_h, after_h, &matched, j);

    // 6. Unsorted sides in memory and on wire -> NonCanonicalLawSides.
    let (hi, lo) = if linear_witness_digest(&w2) < linear_witness_digest(&w3) {
        (w3, w2.clone())
    } else {
        (w2.clone(), w3)
    };
    let c_unsorted = mk_cert(StepJustification::LawMulti {
        law: AlgebraLawId::DeadPruning,
        sides: vec![hi, lo],
    });
    assert_eq!(
        validate_verify_cert(&c_unsorted),
        Err(CertError::NonCanonicalLawSides { step: 0 })
    );
    assert_eq!(
        decode_verify_cert(&encode_verify_cert(&c_unsorted)),
        Err(CertError::NonCanonicalLawSides { step: 0 })
    );

    // 7. LawMulti with fewer than 2 sides rejected in memory and on wire.
    let c_len1 = mk_cert(StepJustification::LawMulti {
        law: AlgebraLawId::DeadPruning,
        sides: vec![w2.clone()],
    });
    assert_eq!(
        validate_verify_cert(&c_len1),
        Err(CertError::NonCanonicalLawSides { step: 0 })
    );
    assert_eq!(
        decode_verify_cert(&encode_verify_cert(&c_len1)),
        Err(CertError::NonCanonicalLawSides { step: 0 })
    );

    // 8. Single-side Law canonicalization & tag-0 digest compatibility.
    assert_eq!(
        StepJustification::law_with_sides(AlgebraLawId::DeadPruning, vec![]),
        StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        }
    );
    let dedup =
        StepJustification::law_with_sides(AlgebraLawId::DeadPruning, vec![w2.clone(), w2.clone()]);
    assert_eq!(
        dedup,
        StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(w2),
        }
    );
    let single_cert = mk_cert(dedup);
    let single_bytes = encode_verify_cert(&single_cert);
    assert_eq!(
        verify_cert_digest(&single_cert),
        verify_cert_digest(&decode_verify_cert(&single_bytes)?)
    );
    Ok(())
}

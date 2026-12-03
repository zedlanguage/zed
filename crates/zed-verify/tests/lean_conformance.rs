//! Conformance vectors mirrored verbatim from `verify/lean/ZedVerify.lean`
//! (`V1`..`V12`), confirming bit-for-bit accept/reject agreement between the
//! Lean 4 `--trust=0` mixed `Int`/`Rat` formalization and the Rust
//! `verify_farkas` replayer.

use zed_num::Int;
use zed_verify::{
    Combine, FarkasCert, FarkasError, FarkasStep, LinearIneq, LinearProblem, LinearWitness,
    VarDomain, decode_linear_witness, encode_linear_witness, verify_farkas,
};

fn comb(w1: i64, r1: u32, w2: i64, r2: u32, div: Option<i64>) -> FarkasStep {
    FarkasStep::Combine(Combine {
        w1: Int::from(w1),
        r1,
        w2: Int::from(w2),
        r2,
        divisor: div.map(Int::from),
    })
}

#[test]
fn matches_all_eight_lean_conformance_vectors() {
    let v1 = LinearProblem {
        domains: vec![VarDomain::Int; 3],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1), (1, -1)], 2),
            LinearIneq::from_pairs(&[(1, 1), (2, -1)], -1),
            LinearIneq::from_pairs(&[(0, -1), (2, 1)], -2),
        ],
        goal: None,
    };
    let v1cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
            FarkasStep::Premise(2),
            comb(1, 2, 1, 3, None),
        ],
    };

    let v2 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 1),
            LinearIneq::from_pairs(&[(0, -2)], -1),
        ],
        goal: None,
    };
    let v2cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            comb(1, 0, 1, 0, Some(4)),
            FarkasStep::Premise(1),
            comb(1, 2, 1, 2, Some(4)),
            comb(1, 1, 1, 3, None),
        ],
    };

    let v3 = LinearProblem {
        domains: vec![VarDomain::Int; 2],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 3),
            LinearIneq::from_pairs(&[(1, 1)], 4),
        ],
        goal: Some(LinearIneq::from_pairs(&[(0, 1), (1, 1)], 7)),
    };
    let v3cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
            FarkasStep::NegatedGoal,
            comb(1, 2, 1, 3, None),
        ],
    };

    let v4 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 0),
            LinearIneq::from_pairs(&[(0, -1)], 0),
        ],
        goal: None,
    };
    let v4cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
        ],
    };

    let v5cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(0, 0, 1, 1, None),
        ],
    };

    let v6 = LinearProblem {
        domains: vec![VarDomain::Int; 2],
        premises: vec![LinearIneq::from_pairs(&[(0, 3), (1, 2)], 1)],
        goal: None,
    };
    let v6cert = FarkasCert {
        steps: vec![FarkasStep::Premise(0), comb(1, 0, 1, 0, Some(4))],
    };

    let v7cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            comb(1, 0, 1, 1, None),
            FarkasStep::Premise(1),
        ],
    };

    let v8cert = FarkasCert {
        steps: vec![FarkasStep::Premise(9)],
    };

    let v9 = LinearProblem {
        domains: vec![VarDomain::Rat; 2],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, -2)], 1),
            LinearIneq::from_pairs(&[(0, -2), (1, 2)], -2),
        ],
        goal: None,
    };
    let v9cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
        ],
    };

    let v10 = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2), (1, 1)], 1),
            LinearIneq::from_pairs(&[(1, -1)], 0),
            LinearIneq::from_pairs(&[(0, -2)], -1),
        ],
        goal: None,
    };
    let v10cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
            comb(1, 2, 1, 2, Some(4)),
            FarkasStep::Premise(2),
            comb(1, 4, 1, 4, Some(4)),
            comb(1, 3, 1, 5, None),
        ],
    };

    let v11 = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 1),
            LinearIneq::from_pairs(&[(0, -2)], -1),
        ],
        goal: None,
    };
    let v11cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            comb(1, 0, 1, 0, Some(4)),
            FarkasStep::Premise(1),
            comb(1, 2, 1, 2, Some(4)),
            comb(1, 1, 1, 3, None),
        ],
    };

    let v12 = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Rat],
        premises: vec![LinearIneq::from_pairs(&[(0, 1), (1, 1)], 3)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1), (1, 1)], 3)),
    };
    let v12cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::NegatedGoal,
            comb(1, 0, 1, 1, None),
        ],
    };

    let vectors: &[(&str, &LinearProblem, &FarkasCert, bool)] = &[
        ("V1_diff_cycle", &v1, &v1cert, true),
        ("V2_utvpi_parity", &v2, &v2cert, true),
        ("V3_goal_entailment", &v3, &v3cert, true),
        ("V4_zero_le_zero", &v4, &v4cert, false),
        ("V5_zero_weight", &v1, &v5cert, false),
        ("V6_non_divisible_cut", &v6, &v6cert, false),
        ("V7_forward_ref", &v1, &v7cert, false),
        ("V8_missing_premise", &v1, &v8cert, false),
        ("V9_pure_rat_farkas", &v9, &v9cert, true),
        ("V10_mixed_int_rat_gc_cut", &v10, &v10cert, true),
        ("V11_cut_on_rational_var", &v11, &v11cert, false),
        ("V12_non_integer_goal", &v12, &v12cert, false),
    ];

    for &(name, prob, cert, expected_accept) in vectors {
        let witness = LinearWitness {
            problem: prob.clone(),
            cert: cert.clone(),
        };
        let encoded = encode_linear_witness(&witness);
        let decoded = decode_linear_witness(&encoded).expect("conformance codec round-trip");
        assert_eq!(decoded, witness, "{name} codec round-trip");
        assert_eq!(
            verify_farkas(&decoded.problem, &decoded.cert).is_ok(),
            expected_accept,
            "{name} verdict mismatch vs Lean 4"
        );
    }

    assert_eq!(
        verify_farkas(&v11, &v11cert),
        Err(FarkasError::CutOnRationalVar { step: 1, var: 0 })
    );
    assert_eq!(
        verify_farkas(&v12, &v12cert),
        Err(FarkasError::NonIntegerGoal { step: 1, var: 1 })
    );
}

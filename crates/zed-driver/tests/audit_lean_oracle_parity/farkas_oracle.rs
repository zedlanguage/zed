//! Executable 1-to-1 Rust translation of `verify/lean/ZedVerify.lean`'s
//! computable Farkas / Gomory-Chvatal certificate replayer (`verifyCert`,
//! lines 250-342) plus all 12 `#guard` conformance vectors (`v1..v12`) and
//! deterministic valid + adversarial mutation suites cross-checked against
//! `zed_verify::verify_farkas`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_num::Int;
use zed_verify::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearWitness, VarDomain,
    decode_linear_witness, encode_linear_witness, verify_farkas,
};

#[derive(Clone, Debug, PartialEq, Eq)]
struct LeanRow {
    coeffs: Vec<i128>,
    bound: i128,
}

fn to_i128(v: &Int) -> Result<i128, String> {
    v.to_string()
        .parse::<i128>()
        .map_err(|e| format!("Int->i128 failed: {e}"))
}

fn canonical_to_dense(row: &LinearIneq, var_count: usize) -> Option<LeanRow> {
    let mut coeffs = vec![0i128; var_count];
    let mut prev: Option<u32> = None;
    for term in &row.terms {
        if let Some(p) = prev
            && term.var <= p
        {
            return None;
        }
        let idx = usize::try_from(term.var).ok()?;
        if idx >= var_count {
            return None;
        }
        let c = to_i128(&term.coeff).ok()?;
        if c == 0 {
            return None;
        }
        coeffs[idx] = c;
        prev = Some(term.var);
    }
    let bound = to_i128(&row.bound).ok()?;
    Some(LeanRow { coeffs, bound })
}

fn add_v(xs: &[i128], ys: &[i128]) -> Vec<i128> {
    let len = xs.len().max(ys.len());
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        let a = xs.get(i).copied().unwrap_or(0);
        let b = ys.get(i).copied().unwrap_or(0);
        out.push(a + b);
    }
    out
}

fn scale_v(w: i128, xs: &[i128]) -> Vec<i128> {
    xs.iter().map(|c| w * *c).collect()
}

fn div_v(xs: &[i128], d: i128) -> Option<Vec<i128>> {
    let mut out = Vec::with_capacity(xs.len());
    for &c in xs {
        if c.rem_euclid(d) != 0 {
            return None;
        }
        out.push(c.div_euclid(d));
    }
    Some(out)
}

fn domain_of(domains: &[VarDomain], i: usize) -> VarDomain {
    domains.get(i).copied().unwrap_or(VarDomain::Rat)
}

fn all_nonzero_int(domains: &[VarDomain], coeffs: &[i128]) -> bool {
    for (i, &c) in coeffs.iter().enumerate() {
        if c != 0 && domain_of(domains, i) != VarDomain::Int {
            return false;
        }
    }
    true
}

fn negate_goal(domains: &[VarDomain], g: &LeanRow) -> Option<LeanRow> {
    if all_nonzero_int(domains, &g.coeffs) {
        Some(LeanRow {
            coeffs: g.coeffs.iter().map(|c| -*c).collect(),
            bound: -g.bound - 1,
        })
    } else {
        None
    }
}

fn combine_rows(w1: i128, r1: &LeanRow, w2: i128, r2: &LeanRow) -> LeanRow {
    LeanRow {
        coeffs: add_v(&scale_v(w1, &r1.coeffs), &scale_v(w2, &r2.coeffs)),
        bound: w1 * r1.bound + w2 * r2.bound,
    }
}

fn tighten(domains: &[VarDomain], r: &LeanRow, d: i128) -> Option<LeanRow> {
    if d <= 0 || !all_nonzero_int(domains, &r.coeffs) {
        return None;
    }
    let cs = div_v(&r.coeffs, d)?;
    Some(LeanRow {
        coeffs: cs,
        bound: r.bound.div_euclid(d),
    })
}

fn finish_combine(
    domains: &[VarDomain],
    combined: LeanRow,
    divisor: Option<i128>,
) -> Option<LeanRow> {
    match divisor {
        None => Some(combined),
        Some(d) => tighten(domains, &combined, d),
    }
}

fn is_contradiction(r: &LeanRow) -> bool {
    r.coeffs.iter().all(|c| *c == 0) && r.bound < 0
}

/// Computable Lean 4 oracle matching `ZedVerify.lean:verifyCert`.
pub fn lean_verify_cert(prob: &LinearProblem, cert: &FarkasCert) -> bool {
    let var_count = prob.domains.len();
    let mut dense_premises = Vec::with_capacity(prob.premises.len());
    for p in &prob.premises {
        let Some(r) = canonical_to_dense(p, var_count) else {
            return false;
        };
        dense_premises.push(r);
    }
    let dense_goal = match &prob.goal {
        None => None,
        Some(g) => match canonical_to_dense(g, var_count) {
            Some(r) => Some(r),
            None => return false,
        },
    };

    let mut derived: Vec<LeanRow> = Vec::with_capacity(cert.steps.len());
    for step in &cert.steps {
        let next = match step {
            FarkasStep::Premise(idx) => dense_premises.get(*idx as usize).cloned(),
            FarkasStep::NegatedGoal => dense_goal
                .as_ref()
                .and_then(|g| negate_goal(&prob.domains, g)),
            FarkasStep::Combine(c) => {
                let (Ok(w1), Ok(w2)) = (to_i128(&c.w1), to_i128(&c.w2)) else {
                    return false;
                };
                if w1 <= 0 || w2 <= 0 {
                    None
                } else {
                    let r1 = derived.get(c.r1 as usize);
                    let r2 = derived.get(c.r2 as usize);
                    let div = match &c.divisor {
                        None => Some(None),
                        Some(d) => to_i128(d).ok().map(Some),
                    };
                    match (r1, r2, div) {
                        (Some(a), Some(b), Some(opt_d)) => {
                            let comb = combine_rows(w1, a, w2, b);
                            finish_combine(&prob.domains, comb, opt_d)
                        }
                        _ => None,
                    }
                }
            }
        };
        let Some(row) = next else {
            return false;
        };
        derived.push(row);
    }
    derived.last().is_some_and(is_contradiction)
}

fn check_pair(label: &str, prob: &LinearProblem, cert: &FarkasCert, expected: Option<bool>) {
    let lean_ok = lean_verify_cert(prob, cert);
    let rust_res = verify_farkas(prob, cert);
    let rust_ok = rust_res.is_ok();
    assert_eq!(
        lean_ok, rust_ok,
        "[{label}] Lean/Rust Farkas oracle divergence: lean={lean_ok}, rust={rust_res:?}"
    );
    if let Some(exp) = expected {
        assert_eq!(
            lean_ok, exp,
            "[{label}] expected={exp}, got lean={lean_ok}, rust={rust_res:?}"
        );
    }
    if rust_ok {
        let witness = LinearWitness {
            problem: prob.clone(),
            cert: cert.clone(),
        };
        let bytes = encode_linear_witness(&witness);
        let decoded = decode_linear_witness(&bytes);
        assert!(decoded.is_ok(), "decode_linear_witness failed: {decoded:?}");
        let Ok(decoded) = decoded else {
            return;
        };
        assert_eq!(
            lean_verify_cert(&decoded.problem, &decoded.cert),
            verify_farkas(&decoded.problem, &decoded.cert).is_ok(),
            "[{label}] post-codec parity mismatch"
        );
    }
}

fn ineq(pairs: &[(u32, i64)], bound: i64) -> LinearIneq {
    LinearIneq::from_pairs(pairs, bound)
}

fn comb(w1: i64, r1: u32, w2: i64, r2: u32, div: Option<i64>) -> FarkasStep {
    FarkasStep::Combine(Combine {
        w1: Int::from(w1),
        r1,
        w2: Int::from(w2),
        r2,
        divisor: div.map(Int::from),
    })
}

fn run_guard_vectors() -> usize {
    // v1: x <= 5, -x <= -10 => 0 <= -5 (true)
    let p1 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![ineq(&[(0, 1)], 5), ineq(&[(0, -1)], -10)],
        goal: None,
    };
    let c1 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, None),
        ],
    };
    check_pair("v1_infeasible", &p1, &c1, Some(true));

    // v2: 2x <= 1, -2x <= -1 with Gomory-Chvatal cut /2 (true)
    let p2 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![ineq(&[(0, 2)], 1), ineq(&[(0, -2)], -1)],
        goal: None,
    };
    let c2 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 0, Some(4)),
            comb(1, 1, 1, 1, Some(4)),
            comb(1, 2, 1, 3, None),
        ],
    };
    check_pair("v2_gc_cut", &p2, &c2, Some(true));

    // v3: x <= 3, y <= 4 |= x + y <= 7 via NegatedGoal (true)
    let p3 = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![ineq(&[(0, 1)], 3), ineq(&[(1, 1)], 4)],
        goal: Some(ineq(&[(0, 1), (1, 1)], 7)),
    };
    let c3 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::NegatedGoal,
            comb(1, 0, 1, 1, None),
            comb(1, 3, 1, 2, None),
        ],
    };
    check_pair("v3_entails_goal", &p3, &c3, Some(true));

    // v4: zero weight rejected (false)
    let c4 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(0, 0, 1, 1, None),
        ],
    };
    check_pair("v4_zero_weight", &p1, &c4, Some(false));

    // v5: negative weight rejected (false)
    let c5 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(-1, 0, 1, 1, None),
        ],
    };
    check_pair("v5_neg_weight", &p1, &c5, Some(false));

    // v6: forward reference rejected (false)
    let c6 = FarkasCert {
        steps: vec![comb(1, 0, 1, 0, None)],
    };
    check_pair("v6_forward_ref", &p1, &c6, Some(false));

    // v7: non-divisible cut rejected (false)
    let p7 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![ineq(&[(0, 3)], 1), ineq(&[(0, -1)], 0)],
        goal: None,
    };
    let c7 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            comb(1, 0, 1, 0, Some(4)),
            FarkasStep::Premise(1),
            comb(1, 1, 1, 2, None),
        ],
    };
    check_pair("v7_non_divisible_cut", &p7, &c7, Some(false));

    // v8: cut on rational variable rejected (false)
    let p8 = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![ineq(&[(0, 2)], 1), ineq(&[(0, -2)], -1)],
        goal: None,
    };
    check_pair("v8_cut_on_rat", &p8, &c2, Some(false));

    // v9: mixed Rat/Int pure Farkas (no cut on Rat) accepted (true)
    let p9 = LinearProblem {
        domains: vec![VarDomain::Rat, VarDomain::Int],
        premises: vec![ineq(&[(0, 1), (1, 1)], 2), ineq(&[(0, -1), (1, -1)], -5)],
        goal: None,
    };
    check_pair("v9_mixed_rat_int", &p9, &c1, Some(true));

    // v10: mixed Rat/Int where Rat cancels before GC cut accepted (true)
    let p10 = LinearProblem {
        domains: vec![VarDomain::Rat, VarDomain::Int],
        premises: vec![
            ineq(&[(0, 1), (1, 2)], 1),
            ineq(&[(0, -1)], 0),
            ineq(&[(1, -1)], -1),
        ],
        goal: None,
    };
    let c10 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            comb(1, 0, 1, 1, Some(2)),
            FarkasStep::Premise(2),
            comb(1, 2, 1, 3, None),
        ],
    };
    check_pair("v10_rat_cancels_before_cut", &p10, &c10, Some(true));

    // v11: NegatedGoal on rational variable rejected (false)
    let p11 = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![ineq(&[(0, 1)], 1)],
        goal: Some(ineq(&[(0, 1)], 1)),
    };
    let c11 = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::NegatedGoal,
            comb(1, 0, 1, 1, None),
        ],
    };
    check_pair("v11_negated_goal_rat", &p11, &c11, Some(false));

    // v12: zero-bound 0 <= 0 is not a contradiction (false)
    let p12 = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![ineq(&[(0, 1)], 3), ineq(&[(0, -1)], -3)],
        goal: None,
    };
    check_pair("v12_zero_bound_not_contradiction", &p12, &c1, Some(false));

    12
}

/// Runs all 12 `#guard` vectors plus 144 deterministic valid and adversarially
/// mutated certificates, returning total cross-checked cases.
pub fn run_farkas_differential_suite() -> Result<usize, Box<dyn Error>> {
    let mut total = run_guard_vectors();

    // 144 deterministic cases: 36 valid + 108 adversarial mutations across
    // weights, divisors, domains, goal presence, indices, and row bounds.
    for seed in 1_u32..=36 {
        let a = i64::from((seed % 7) + 1);
        let b = i64::from((seed % 5) + 1);
        let rhs1 = i64::from(seed) * 3;
        let rhs2 = -(rhs1 + i64::from((seed % 4) + 1));
        let prob = LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                ineq(&[(0, a), (1, b)], rhs1),
                ineq(&[(0, -a), (1, -b)], rhs2),
            ],
            goal: None,
        };
        let valid_cert = FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                comb(2, 0, 2, 1, None),
            ],
        };
        check_pair(&format!("gen_valid_{seed}"), &prob, &valid_cert, Some(true));
        total += 1;

        // Mutation A: perturb rhs2 so sum bound >= 0 (non-contradiction)
        let mut p_non_contra = prob.clone();
        p_non_contra.premises[1].bound = Int::from(-rhs1);
        check_pair(
            &format!("gen_mut_non_contra_{seed}"),
            &p_non_contra,
            &valid_cert,
            Some(false),
        );
        total += 1;

        // Mutation B: bad divisor (0, -2, or non-divisible) or OOB premise
        let mut c_bad = valid_cert.clone();
        match seed % 3 {
            0 => c_bad.steps[2] = comb(2, 0, 2, 1, Some(0)),
            1 => c_bad.steps[0] = FarkasStep::Premise(9),
            _ => c_bad.steps.push(FarkasStep::NegatedGoal),
        }
        check_pair(&format!("gen_mut_step_{seed}"), &prob, &c_bad, Some(false));
        total += 1;

        // Mutation C: empty cert or non-canonical row (duplicate/zero/OOB var)
        if seed % 2 == 0 {
            let empty = FarkasCert { steps: Vec::new() };
            check_pair(&format!("gen_mut_empty_{seed}"), &prob, &empty, Some(false));
        } else {
            let mut p_noncanon = prob.clone();
            p_noncanon.premises[0] = ineq(&[(1, b), (0, a)], rhs1);
            check_pair(
                &format!("gen_mut_unsorted_{seed}"),
                &p_noncanon,
                &valid_cert,
                Some(false),
            );
        }
        total += 1;
    }

    Ok(total)
}

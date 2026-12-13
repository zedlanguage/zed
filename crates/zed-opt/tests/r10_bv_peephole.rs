//! Step 9C verified `i64` peephole catalog regressions: refinement soundness of
//! every rule over edge + pseudo-random operands (`i64::MIN` / `-1` traps,
//! wrap-around), selection functions, ill-formed rejection, negative controls
//! proving each range precondition is load-bearing, and the Lean theorem map.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use zed_opt::bv_peephole::{
    BV_PEEPHOLE_LEAN_THEOREMS, BvDivKind, BvOperands, BvPeepholeRule, select_div_const,
    select_mul_const, select_rem_const,
};

fn splitmix(state: &mut u64) -> i64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)).cast_signed()
}

fn samples() -> Vec<i64> {
    let mut out = vec![
        i64::MIN,
        i64::MIN + 1,
        -2,
        -1,
        0,
        1,
        2,
        i64::MAX - 1,
        i64::MAX,
    ];
    for k in 0..63 {
        let p = 1i64 << k;
        out.extend([p, p - 1, p + 1, -p, -p - 1, 1 - p]);
    }
    let mut st = 0x5EED_u64;
    for _ in 0..4096 {
        out.push(splitmix(&mut st));
    }
    out
}

fn all_rules() -> Vec<BvPeepholeRule> {
    let mut rules = vec![
        BvPeepholeRule::SDivNegOne,
        BvPeepholeRule::CtSelectMask,
        BvPeepholeRule::AbsBranchless,
    ];
    for shift in 1..=3 {
        rules.push(BvPeepholeRule::MulLea { shift });
    }
    for k in 0..=63 {
        rules.extend([
            BvPeepholeRule::MulPow2Shl { k },
            BvPeepholeRule::UDivPow2Shr { k },
            BvPeepholeRule::URemPow2Mask { k },
        ]);
        if k <= 62 {
            rules.extend([
                BvPeepholeRule::DivEuclidPow2Sar { k },
                BvPeepholeRule::RemEuclidPow2Mask { k },
                BvPeepholeRule::SDivPow2NonNeg { k },
            ]);
        }
    }
    rules
}

#[test]
fn every_rule_refines_its_source_on_edge_and_random_operands() {
    let xs = samples();
    let mut checked = 0usize;
    for rule in all_rules() {
        assert!(rule.is_well_formed(), "{rule:?}");
        for (i, &x) in xs.iter().enumerate() {
            let y = xs[(i * 7 + 3) % xs.len()];
            for cond in [false, true] {
                let ops = BvOperands { x, y, cond };
                if !rule.admits(ops) {
                    continue;
                }
                let rhs = rule.rhs_eval(ops);
                assert!(rhs.is_some(), "{rule:?} rhs undefined at {x}");
                if let Some(v) = rule.lhs_eval(ops) {
                    assert_eq!(rhs, Some(v), "{rule:?} unsound at x={x} y={y} c={cond}");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 1_500_000, "too few checks: {checked}");
}

#[test]
fn int_min_edge_cases_are_total_refinements() {
    let min = BvOperands::unary(i64::MIN);
    assert_eq!(BvPeepholeRule::SDivNegOne.lhs_eval(min), None, "idiv traps");
    assert_eq!(BvPeepholeRule::SDivNegOne.rhs_eval(min), Some(i64::MIN));
    assert_eq!(BvPeepholeRule::AbsBranchless.rhs_eval(min), Some(i64::MIN));
    let sar = BvPeepholeRule::DivEuclidPow2Sar { k: 1 };
    assert_eq!(sar.rhs_eval(min), Some(i64::MIN / 2));
    let rem = BvPeepholeRule::RemEuclidPow2Mask { k: 62 };
    assert_eq!(rem.rhs_eval(BvOperands::unary(-1)), Some((1i64 << 62) - 1));
}

#[test]
fn negative_controls_show_preconditions_are_load_bearing() {
    // Dropping `x >= 0` from `SDivPow2NonNeg` is unsound (truncating `-1 / 2 == 0`).
    let r = BvPeepholeRule::SDivPow2NonNeg { k: 1 };
    let neg = BvOperands::unary(-1);
    assert!(!r.admits(neg));
    assert_eq!(r.lhs_eval(neg), Some(0));
    assert_ne!(r.rhs_eval(neg), Some(0));
    // Truncating `sdiv` is not `sar` (Lean `peep_sdiv_ne_sar_refuted`); Euclidean is.
    assert_ne!((-1i64) / 2, (-1i64) >> 1);
    assert_eq!((-1i64).div_euclid(2), (-1i64) >> 1);
    // Ill-formed shapes are rejected by both sides.
    for bad in [
        BvPeepholeRule::MulLea { shift: 0 },
        BvPeepholeRule::MulLea { shift: 4 },
        BvPeepholeRule::MulPow2Shl { k: 64 },
        BvPeepholeRule::UDivPow2Shr { k: 64 },
        BvPeepholeRule::URemPow2Mask { k: 200 },
        BvPeepholeRule::DivEuclidPow2Sar { k: 63 },
        BvPeepholeRule::RemEuclidPow2Mask { k: 63 },
        BvPeepholeRule::SDivPow2NonNeg { k: 63 },
    ] {
        assert!(!bad.is_well_formed(), "{bad:?}");
        assert_eq!(bad.lhs_eval(BvOperands::unary(5)), None);
        assert_eq!(bad.rhs_eval(BvOperands::unary(5)), None);
    }
}

#[test]
fn selection_functions_pick_exactly_the_proved_rules() {
    use BvPeepholeRule as R;
    assert_eq!(select_mul_const(3), Some(R::MulLea { shift: 1 }));
    assert_eq!(select_mul_const(5), Some(R::MulLea { shift: 2 }));
    assert_eq!(select_mul_const(9), Some(R::MulLea { shift: 3 }));
    assert_eq!(select_mul_const(8), Some(R::MulPow2Shl { k: 3 }));
    assert_eq!(select_mul_const(i64::MIN), Some(R::MulPow2Shl { k: 63 }));
    for c in [0, 6, 7, -2, -8, 10] {
        assert_eq!(select_mul_const(c), None, "mul {c}");
    }
    let (u, s, e) = (
        BvDivKind::Unsigned,
        BvDivKind::SignedTrunc,
        BvDivKind::Euclid,
    );
    assert_eq!(
        select_div_const(u, 16, false),
        Some(R::UDivPow2Shr { k: 4 })
    );
    assert_eq!(
        select_div_const(u, i64::MIN, false),
        Some(R::UDivPow2Shr { k: 63 })
    );
    assert_eq!(
        select_div_const(e, 4, false),
        Some(R::DivEuclidPow2Sar { k: 2 })
    );
    assert_eq!(select_div_const(e, i64::MIN, false), None);
    assert_eq!(
        select_div_const(s, 4, true),
        Some(R::SDivPow2NonNeg { k: 2 })
    );
    assert_eq!(select_div_const(s, 4, false), None);
    assert_eq!(select_div_const(s, -1, false), Some(R::SDivNegOne));
    assert_eq!(select_div_const(s, 3, true), None);
    assert_eq!(select_div_const(e, -1, false), None);
    assert_eq!(select_rem_const(u, 8), Some(R::URemPow2Mask { k: 3 }));
    assert_eq!(select_rem_const(e, 8), Some(R::RemEuclidPow2Mask { k: 3 }));
    assert_eq!(select_rem_const(e, i64::MIN), None);
    assert_eq!(select_rem_const(s, 8), None);
    assert_eq!(select_rem_const(u, 6), None);
}

#[test]
fn every_rule_names_a_kernel_checked_lean_theorem() -> Result<(), Box<dyn std::error::Error>> {
    let lean = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../verify/lean/ZedVerify.lean");
    let src = fs::read_to_string(lean)?;
    for rule in all_rules() {
        assert!(BV_PEEPHOLE_LEAN_THEOREMS.contains(&rule.lean_theorem()));
    }
    for name in BV_PEEPHOLE_LEAN_THEOREMS {
        assert!(
            src.contains(&format!("theorem {name} ")) || src.contains(&format!("theorem {name}\n")),
            "ZedVerify.lean lacks `theorem {name}`"
        );
        assert!(
            src.contains(&format!("#print axioms {name}")),
            "{name} lacks axiom audit"
        );
    }
    let mut stripped = String::with_capacity(src.len());
    let mut depth = 0usize;
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            stripped.push(bytes[i] as char);
            i += 1;
        } else {
            if bytes[i] == b'\n' {
                stripped.push('\n');
            }
            i += 1;
        }
    }
    let code_only: String = stripped
        .lines()
        .map(|line| line.split("--").next().unwrap_or(line))
        .collect::<Vec<_>>()
        .join("\n");
    for banned in ["bv_decide", "native_decide", "sorry"] {
        assert!(
            !code_only.contains(banned),
            "ZedVerify.lean uses `{banned}`"
        );
    }
    Ok(())
}

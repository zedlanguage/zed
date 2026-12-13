//! Exhaustive regression & edge-case tests for the offline Z3/SMT-mined
//! peephole and refinement-aware superoptimization rules in `zed_opt::bv_peephole`.

use zed_opt::bv_peephole::{
    BvDivKind, BvOperands, BvPeepholeRule, range_check_unsigned_fold, select_abs_refined,
    select_div_const_refined, select_mul_const_shift_sub, select_rem_const_refined,
};

const EDGE_VALS: &[i64] = &[
    i64::MIN,
    i64::MIN + 1,
    i64::MIN + 8,
    -1_000_000_000,
    -1024,
    -256,
    -16,
    -8,
    -7,
    -4,
    -3,
    -2,
    -1,
    0,
    1,
    2,
    3,
    4,
    7,
    8,
    15,
    16,
    255,
    256,
    1024,
    1_000_000_000,
    i64::MAX - 8,
    i64::MAX - 1,
    i64::MAX,
];

#[test]
fn mul_pow2_minus_one_matches_wrapping_mul_for_all_valid_shifts() {
    for shift in 2..=63u8 {
        let rule = BvPeepholeRule::MulPow2MinusOne { shift };
        assert!(rule.is_well_formed());
        for &x in EDGE_VALS {
            let ops = BvOperands::unary(x);
            assert!(rule.admits(ops));
            assert_eq!(
                rule.lhs_eval(ops),
                rule.rhs_eval(ops),
                "shift={shift} x={x}"
            );
        }
    }
    for bad in [0u8, 1, 64, 255] {
        let rule = BvPeepholeRule::MulPow2MinusOne { shift: bad };
        assert!(!rule.is_well_formed());
        assert_eq!(rule.lhs_eval(BvOperands::unary(7)), None);
        assert_eq!(rule.rhs_eval(BvOperands::unary(7)), None);
    }
    assert_eq!(
        select_mul_const_shift_sub(7),
        Some(BvPeepholeRule::MulPow2MinusOne { shift: 3 })
    );
    assert_eq!(
        select_mul_const_shift_sub(15),
        Some(BvPeepholeRule::MulPow2MinusOne { shift: 4 })
    );
    assert_eq!(
        select_mul_const_shift_sub(31),
        Some(BvPeepholeRule::MulPow2MinusOne { shift: 5 })
    );
    assert_eq!(
        select_mul_const_shift_sub(i64::MAX),
        Some(BvPeepholeRule::MulPow2MinusOne { shift: 63 })
    );
    assert_eq!(
        select_mul_const_shift_sub(3),
        Some(BvPeepholeRule::MulLea { shift: 1 })
    );
    assert_eq!(select_mul_const_shift_sub(6), None);
}

#[test]
fn srem_nonneg_and_sdiv_exact_sar_cover_all_shift_widths_and_negative_multiples() {
    for k in 0..=62u8 {
        let srem = BvPeepholeRule::SRemPow2NonNeg { k };
        let sdiv = BvPeepholeRule::SDivPow2ExactSar { k };
        assert!(srem.is_well_formed());
        assert!(sdiv.is_well_formed());
        for &x in EDGE_VALS {
            let ops = BvOperands::unary(x);
            if srem.admits(ops) {
                assert_eq!(srem.lhs_eval(ops), srem.rhs_eval(ops), "srem k={k} x={x}");
            }
            if sdiv.admits(ops) {
                assert_eq!(
                    sdiv.lhs_eval(ops),
                    sdiv.rhs_eval(ops),
                    "sdiv_exact k={k} x={x}"
                );
            }
        }
    }
    // Negative exact multiple of 8 (including i64::MIN!) is admitted and exact:
    let exact8 = BvPeepholeRule::SDivPow2ExactSar { k: 3 };
    for x in [i64::MIN, -1024, -16, -8, 0, 8, 16] {
        let ops = BvOperands::unary(x);
        assert!(exact8.admits(ops));
        assert_eq!(exact8.lhs_eval(ops), Some(x / 8));
        assert_eq!(exact8.rhs_eval(ops), Some(x / 8));
    }
    assert!(!exact8.admits(BvOperands::unary(-1)));
    assert!(!BvPeepholeRule::SRemPow2NonNeg { k: 63 }.is_well_formed());
    assert!(!BvPeepholeRule::SDivPow2ExactSar { k: 63 }.is_well_formed());
    assert_eq!(
        select_div_const_refined(BvDivKind::SignedTrunc, 8, false, true),
        Some(BvPeepholeRule::SDivPow2ExactSar { k: 3 })
    );
    assert_eq!(
        select_rem_const_refined(BvDivKind::SignedTrunc, 8, true, false),
        Some(BvPeepholeRule::SRemPow2NonNeg { k: 3 })
    );
}

#[test]
fn abs_refined_and_rem_bounded_id_eliminate_ops_under_range_proofs() {
    assert_eq!(select_abs_refined(true, false), BvPeepholeRule::AbsNonNegId);
    assert_eq!(
        select_abs_refined(false, true),
        BvPeepholeRule::AbsNonPosNeg
    );
    assert_eq!(
        select_abs_refined(false, false),
        BvPeepholeRule::AbsBranchless
    );

    for &x in EDGE_VALS {
        let ops = BvOperands::unary(x);
        for rule in [BvPeepholeRule::AbsNonNegId, BvPeepholeRule::AbsNonPosNeg] {
            if rule.admits(ops) {
                assert_eq!(rule.lhs_eval(ops), rule.rhs_eval(ops), "{rule:?} x={x}");
            }
        }
    }
    // i64::MIN is admitted by AbsNonPosNeg and wraps identically to wrapping_abs
    let min_ops = BvOperands::unary(i64::MIN);
    assert!(BvPeepholeRule::AbsNonPosNeg.admits(min_ops));
    assert_eq!(
        BvPeepholeRule::AbsNonPosNeg.rhs_eval(min_ops),
        Some(i64::MIN)
    );

    for d in [1, 2, 7, 100, i64::MAX] {
        let rule = BvPeepholeRule::RemBoundedId { d };
        assert!(rule.is_well_formed());
        for &x in EDGE_VALS {
            let ops = BvOperands::unary(x);
            if rule.admits(ops) {
                assert_eq!(rule.lhs_eval(ops), rule.rhs_eval(ops), "d={d} x={x}");
                assert_eq!(rule.rhs_eval(ops), Some(x));
            }
        }
    }
    assert!(!BvPeepholeRule::RemBoundedId { d: 0 }.is_well_formed());
    assert!(!BvPeepholeRule::RemBoundedId { d: -5 }.is_well_formed());
    assert_eq!(
        select_rem_const_refined(BvDivKind::Euclid, 10, true, true),
        Some(BvPeepholeRule::RemBoundedId { d: 10 })
    );
}

#[test]
fn ct_min_max_avg_and_range_check_fold_are_overflow_free_on_all_extremes() {
    for &x in EDGE_VALS {
        for &y in EDGE_VALS {
            let ops = BvOperands::binary(x, y);
            for rule in [
                BvPeepholeRule::CtMinBranchless,
                BvPeepholeRule::CtMaxBranchless,
                BvPeepholeRule::CtAvgFloorBranchless,
            ] {
                assert!(rule.admits(ops));
                assert_eq!(
                    rule.lhs_eval(ops),
                    rule.rhs_eval(ops),
                    "{rule:?} x={x} y={y}"
                );
            }
        }
    }
    // Specifically test extreme signed ranges where naive signed subtraction overflows:
    let ranges = [
        (i64::MIN, i64::MAX),
        (i64::MIN, i64::MIN),
        (i64::MIN, -1),
        (i64::MIN, 0),
        (-10, 10),
        (0, i64::MAX),
        (i64::MAX, i64::MAX),
    ];
    for (lo, hi) in ranges {
        for &x in EDGE_VALS {
            assert_eq!(
                range_check_unsigned_fold(x, lo, hi),
                Some(lo <= x && x <= hi),
                "x={x} lo={lo} hi={hi}"
            );
        }
    }
    assert_eq!(range_check_unsigned_fold(0, 5, 4), None);
}

#[test]
fn z3_pass3_eight_new_bv_peephole_rules_match_exact_semantics() {
    let rules = [
        BvPeepholeRule::CtAvgCeilBranchless,
        BvPeepholeRule::UAvgFloorBranchless,
        BvPeepholeRule::UAvgCeilBranchless,
        BvPeepholeRule::UAddSatBranchless,
        BvPeepholeRule::USubSatBranchless,
        BvPeepholeRule::SignumBranchless,
        BvPeepholeRule::CtNeZeroMask,
        BvPeepholeRule::ClearLowestSetBit,
    ];
    let samples: &[i64] = &[
        i64::MIN,
        i64::MIN + 1,
        -1_000_000_007,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        1_000_000_007,
        i64::MAX - 1,
        i64::MAX,
    ];
    for rule in rules {
        assert!(rule.is_well_formed());
        assert!(zed_opt::bv_peephole::BV_PEEPHOLE_LEAN_THEOREMS.contains(&rule.lean_theorem()));
        for &x in samples {
            for &y in samples {
                let ops = BvOperands::binary(x, y);
                assert!(rule.admits(ops));
                assert_eq!(
                    rule.lhs_eval(ops),
                    rule.rhs_eval(ops),
                    "{rule:?} at ({x}, {y})"
                );
            }
        }
    }
    // Spot-check critical boundary values (including i64::MIN, u64::MAX).
    assert_eq!(
        BvPeepholeRule::SignumBranchless.rhs_eval(BvOperands::unary(i64::MIN)),
        Some(-1)
    );
    assert_eq!(
        BvPeepholeRule::CtNeZeroMask.rhs_eval(BvOperands::unary(i64::MIN)),
        Some(-1)
    );
    assert_eq!(
        BvPeepholeRule::UAddSatBranchless.rhs_eval(BvOperands::binary(-1, 1)),
        Some(-1)
    );
    assert_eq!(
        BvPeepholeRule::USubSatBranchless.rhs_eval(BvOperands::binary(0, 1)),
        Some(0)
    );
    assert_eq!(
        BvPeepholeRule::ClearLowestSetBit.rhs_eval(BvOperands::unary(i64::MIN)),
        Some(0)
    );
}

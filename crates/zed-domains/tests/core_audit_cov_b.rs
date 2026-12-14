//! Wave 2 coverage closure tests for `zed-domains` (`bound.rs`, `constraint.rs`).

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use std::cmp::Ordering;

use zed_domains::{
    Bound, CmpOp, DiffConstraint, LinearConstraint, LinearTerm, UtvpiConstraint, VarId,
};
use zed_ds::Id;
use zed_num::{Int, Rat};

#[test]
fn bound_full_method_and_display_coverage() {
    let neg_inf = Bound::NegInf;
    let pos_inf = Bound::PosInf;
    let zero = Bound::Finite(Int::zero());
    let two = Bound::Finite(Int::from(2i64));
    let neg_three = Bound::Finite(Int::from(-3i64));

    assert!(!neg_inf.is_finite());
    assert!(!pos_inf.is_finite());
    assert!(zero.is_finite());
    assert_eq!(neg_inf.as_finite(), None);
    assert_eq!(pos_inf.as_finite(), None);
    assert_eq!(two.as_finite(), Some(&Int::from(2i64)));

    assert_eq!(neg_inf.neg(), pos_inf);
    assert_eq!(pos_inf.neg(), neg_inf);
    assert_eq!(two.neg(), Bound::Finite(Int::from(-2i64)));

    assert_eq!(two.add_lower(&neg_three), Bound::Finite(Int::from(-1i64)));
    assert_eq!(neg_inf.add_lower(&two), Bound::NegInf);
    assert_eq!(two.add_upper(&neg_three), Bound::Finite(Int::from(-1i64)));
    assert_eq!(two.add_upper(&pos_inf), Bound::PosInf);

    assert_eq!(
        two.mul_endpoint(&neg_three),
        Bound::Finite(Int::from(-6i64))
    );
    assert_eq!(zero.mul_endpoint(&pos_inf), Bound::Finite(Int::zero()));
    assert_eq!(two.mul_endpoint(&pos_inf), Bound::PosInf);
    assert_eq!(neg_three.mul_endpoint(&pos_inf), Bound::NegInf);
    assert_eq!(neg_inf.mul_endpoint(&neg_inf), Bound::PosInf);
    assert_eq!(pos_inf.mul_endpoint(&pos_inf), Bound::PosInf);
    assert_eq!(neg_inf.mul_endpoint(&pos_inf), Bound::NegInf);
    assert_eq!(pos_inf.mul_endpoint(&neg_inf), Bound::NegInf);

    let pos_d = Int::from(2i64);
    let neg_d = Int::from(-2i64);
    assert_eq!(
        neg_three.div_floor_by_nonzero(&pos_d),
        Bound::Finite(Int::from(-2i64))
    );
    assert_eq!(
        two.div_floor_by_nonzero(&Int::zero()),
        Bound::Finite(Int::zero())
    );
    assert_eq!(neg_inf.div_floor_by_nonzero(&pos_d), Bound::NegInf);
    assert_eq!(neg_inf.div_floor_by_nonzero(&neg_d), Bound::PosInf);
    assert_eq!(pos_inf.div_floor_by_nonzero(&pos_d), Bound::PosInf);
    assert_eq!(pos_inf.div_floor_by_nonzero(&neg_d), Bound::NegInf);

    assert_eq!(neg_inf.cmp(&neg_inf), Ordering::Equal);
    assert_eq!(pos_inf.cmp(&pos_inf), Ordering::Equal);
    assert_eq!(neg_inf.cmp(&two), Ordering::Less);
    assert_eq!(two.cmp(&pos_inf), Ordering::Less);
    assert_eq!(pos_inf.cmp(&two), Ordering::Greater);
    assert_eq!(two.cmp(&neg_inf), Ordering::Greater);
    assert_eq!(neg_three.partial_cmp(&two), Some(Ordering::Less));

    assert_eq!(neg_inf.to_string(), "-inf");
    assert_eq!(two.to_string(), "2");
    assert_eq!(pos_inf.to_string(), "+inf");
}

#[test]
fn constraint_full_method_and_display_coverage() {
    let v0 = VarId::from_u32(0);
    let v1 = VarId::from_u32(1);
    assert_eq!(v0.to_u32(), 0);
    assert_eq!(v1.to_string(), "v1");

    for (op, flipped, negated) in [
        (CmpOp::Lt, CmpOp::Gt, CmpOp::Ge),
        (CmpOp::Le, CmpOp::Ge, CmpOp::Gt),
        (CmpOp::Eq, CmpOp::Eq, CmpOp::Ne),
        (CmpOp::Ne, CmpOp::Ne, CmpOp::Eq),
        (CmpOp::Ge, CmpOp::Le, CmpOp::Lt),
        (CmpOp::Gt, CmpOp::Lt, CmpOp::Le),
    ] {
        assert_eq!(op.flip(), flipped);
        assert_eq!(op.negate(), negated);
    }

    assert_eq!(
        DiffConstraint::diff(v0, v1, Int::from(5i64)),
        DiffConstraint::Diff {
            to: v0,
            from: v1,
            bound: Int::from(5i64),
        }
    );
    assert_eq!(
        DiffConstraint::upper(v0, Int::from(3i64)),
        DiffConstraint::Upper {
            var: v0,
            bound: Int::from(3i64),
        }
    );
    assert_eq!(
        DiffConstraint::lower(v1, Int::from(-2i64)),
        DiffConstraint::Lower {
            var: v1,
            bound: Int::from(-2i64),
        }
    );

    let model = [Int::from(2i64), Int::from(5i64)];
    assert!(UtvpiConstraint::diff(v0, v1, Int::from(-3i64)).satisfied_by(&model));
    assert!(UtvpiConstraint::sum(v1, v0, Int::from(7i64)).satisfied_by(&model));
    assert!(UtvpiConstraint::neg_sum(v1, v0, Int::from(-7i64)).satisfied_by(&model));
    assert!(UtvpiConstraint::upper(v0, Int::from(2i64)).satisfied_by(&model));
    assert!(UtvpiConstraint::lower(v1, Int::from(5i64)).satisfied_by(&model));
    assert!(!UtvpiConstraint::lower(v1, Int::from(6i64)).satisfied_by(&model));

    let lc = LinearConstraint::new(
        vec![
            LinearTerm {
                var: v1,
                coeff: Rat::from_int(Int::from(2i64)),
            },
            LinearTerm {
                var: v0,
                coeff: Rat::from_int(Int::from(3i64)),
            },
            LinearTerm {
                var: v0,
                coeff: Rat::from_int(Int::from(-3i64)),
            },
            LinearTerm {
                var: v1,
                coeff: Rat::from_int(Int::from(4i64)),
            },
        ],
        CmpOp::Le,
        Rat::from_int(Int::from(10i64)),
    );
    assert_eq!(lc.terms.len(), 1);
    assert_eq!(lc.terms[0].var, v1);
    assert_eq!(lc.terms[0].coeff, Rat::from_int(Int::from(6i64)));
}

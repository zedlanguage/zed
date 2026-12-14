//! Coverage and adversarial edge-case audit tests for `zed-domains`
//! (`bound.rs`, `constraint.rs`).

use std::collections::HashSet;

use zed_domains::{Bound, VarId};
use zed_ds::Id;
use zed_num::Int;

#[test]
fn bound_helpers_display_hash_ord_and_i64_min_division() {
    let neg_inf = Bound::NegInf;
    let pos_inf = Bound::PosInf;
    let lo = Bound::Finite(Int::from(i64::MIN));
    let hi = Bound::Finite(Int::from(7));

    assert!(!neg_inf.is_finite());
    assert!(!pos_inf.is_finite());
    assert!(lo.is_finite());
    assert_eq!(neg_inf.as_finite(), None);
    assert_eq!(pos_inf.as_finite(), None);
    assert_eq!(lo.as_finite(), Some(&Int::from(i64::MIN)));

    assert_eq!(format!("{neg_inf}"), "-inf");
    assert_eq!(format!("{pos_inf}"), "+inf");
    assert_eq!(format!("{hi}"), "7");

    assert!(neg_inf < lo);
    assert!(lo < hi);
    assert!(hi < pos_inf);

    assert_eq!(neg_inf.neg(), pos_inf);
    assert_eq!(pos_inf.neg(), neg_inf);
    assert_eq!(hi.neg(), Bound::Finite(Int::from(-7)));

    let mut set = HashSet::new();
    set.insert(neg_inf.clone());
    set.insert(lo.clone());
    set.insert(hi.clone());
    set.insert(pos_inf.clone());
    assert_eq!(set.len(), 4);

    assert_eq!(
        lo.div_floor_by_nonzero(&Int::from(-1)),
        Bound::Finite(Int::from(i64::MIN).neg())
    );
    assert_eq!(neg_inf.div_floor_by_nonzero(&Int::from(-2)), Bound::PosInf);
    assert_eq!(pos_inf.div_floor_by_nonzero(&Int::from(-2)), Bound::NegInf);
}

#[test]
fn var_id_roundtrip_and_display() {
    let v = VarId::from_u32(42);
    assert_eq!(v.to_u32(), 42);
    assert_eq!(format!("{v}"), "v42");
}

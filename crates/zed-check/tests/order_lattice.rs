//! Exhaustive complete bounded-lattice axiom tests, `OrderKeyId` digest
//! invariance, and `Monotonicity` composition algebra tests (`R3-02b2`).

use zed_check::{
    Monotonicity, OrderDir, OrderKeyId, OrderRelation, SeqOrderFact, propagate_monotone_order,
};

fn all_lattice_elements() -> Vec<SeqOrderFact> {
    let keys = [OrderKeyId::identity(), OrderKeyId::field_path(&["ts"])];
    let dirs = [OrderDir::Asc, OrderDir::Desc];
    let bools = [false, true];
    let mut elems = vec![SeqOrderFact::bottom(), SeqOrderFact::top()];
    for k in &keys {
        for &d in &dirs {
            for &strict in &bools {
                for &stable in &bools {
                    elems.push(SeqOrderFact::ordered(k.clone(), d, strict, stable));
                }
            }
        }
    }
    elems
}

#[test]
fn seq_order_fact_satisfies_all_complete_bounded_lattice_axioms() {
    let elems = all_lattice_elements();
    assert_eq!(elems.len(), 18);

    for a in &elems {
        assert!(a.le(a), "reflexive failed for {a:?}");
        assert!(a.le(&SeqOrderFact::top()), "topAbove failed for {a:?}");
        assert!(SeqOrderFact::bottom().le(a), "bottomBelow failed for {a:?}");
        assert_eq!(a.join(a), *a);
        assert_eq!(a.meet(a), *a);
    }

    for a in &elems {
        for b in &elems {
            if a.le(b) && b.le(a) {
                assert_eq!(a, b, "antisymmetry failed");
            }
            let j = a.join(b);
            let m = a.meet(b);
            assert_eq!(j, b.join(a));
            assert_eq!(m, b.meet(a));
            assert!(a.le(&j) && b.le(&j));
            assert!(m.le(a) && m.le(b));
            assert_eq!(a.join(&m), *a);
            assert_eq!(a.meet(&j), *a);
        }
    }

    for a in &elems {
        for b in &elems {
            let j = a.join(b);
            let m = a.meet(b);
            for c in &elems {
                if a.le(b) && b.le(c) {
                    assert!(a.le(c));
                }
                if a.le(c) && b.le(c) {
                    assert!(j.le(c));
                }
                if c.le(a) && c.le(b) {
                    assert!(c.le(&m));
                }
                assert_eq!(j.join(c), a.join(&b.join(c)));
                assert_eq!(m.meet(c), a.meet(&b.meet(c)));
            }
        }
    }
}

#[test]
fn order_key_id_constructors_hints_and_digests() {
    let id = OrderKeyId::identity();
    assert!(id.is_identity());
    assert!(id.verify_digest());
    assert_eq!(id.surface_lambda_hint(), "x -> x");
    assert_eq!(OrderKeyId::field_path(&[]), id);
    assert_eq!(OrderKeyId::tuple_index(&[]), id);

    let fp = OrderKeyId::field_path(&["user", "ts"]);
    assert!(!fp.is_identity());
    assert!(fp.verify_digest());
    assert_eq!(fp.as_field_path(), Some(vec!["user", "ts"]));
    assert_eq!(fp.surface_lambda_hint(), "x -> x.user.ts");

    let ti = OrderKeyId::tuple_index(&[0, 2]);
    assert!(ti.verify_digest());
    assert_eq!(ti.surface_lambda_hint(), "x -> x[0][2]");

    let nf = OrderKeyId::named_fn("score");
    assert!(nf.verify_digest());
    assert_eq!(nf.surface_lambda_hint(), "score");

    let comp = OrderKeyId::tuple_composite(&[fp.clone(), ti]);
    assert!(comp.verify_digest());
    assert_eq!(comp.canonical, "tuple:(field:user.ts,tuple_idx:0.2)");
    assert_eq!(comp.surface_lambda_hint(), "x -> x");

    let ck = OrderKeyId::chunk_key(&fp);
    assert!(ck.verify_digest());
    assert_eq!(ck.canonical, "chunk(field:user.ts)");

    let mut tampered = fp;
    tampered.canonical.push('x');
    assert!(!tampered.verify_digest());
}

#[test]
fn order_relation_reverse_preserves_stability_only_when_strict() {
    let k = OrderKeyId::field_path(&["k"]);
    let strict_asc = OrderRelation::strict_asc(k.clone());
    let strict_desc = OrderRelation::strict_desc(k.clone());
    assert_eq!(strict_asc.reversed(), strict_desc);
    assert_eq!(strict_desc.reversed(), strict_asc);

    let non_strict = OrderRelation::stable_asc(k.clone());
    let rev = non_strict.reversed();
    assert_eq!(rev.dir, OrderDir::Desc);
    assert!(!rev.strict);
    assert!(!rev.stable);
    assert_eq!(OrderRelation::stable_desc(k).dir, OrderDir::Desc);

    let f_triv = SeqOrderFact::Trivial;
    assert!(f_triv.is_trivial());
    assert!(!f_triv.is_unknown());
    assert!(f_triv.relation().is_none());
    assert_eq!(f_triv.reverse(), SeqOrderFact::Trivial);
    assert!(f_triv.describe().contains("trivial"));

    let f_ord = SeqOrderFact::Ordered(strict_asc);
    assert_eq!(f_ord.preserve_subsequence(), f_ord);
    assert_eq!(f_ord.clone().refine_trivial(true), SeqOrderFact::Trivial);
    assert_eq!(f_ord.clone().refine_trivial(false), f_ord);
    assert_ne!(f_ord.digest(), SeqOrderFact::Unknown.digest());
    assert_ne!(f_ord.digest(), SeqOrderFact::Trivial.digest());
    assert!(f_ord.describe().contains("strict asc"));
    assert!(SeqOrderFact::Unknown.describe().contains("unknown"));
    assert_eq!(SeqOrderFact::Unknown.reverse(), SeqOrderFact::Unknown);
}

#[test]
fn monotonicity_composition_and_propagation_are_sound() {
    use Monotonicity::{
        Constant, NonMonotone, StrictDecreasing, StrictIncreasing, WeakDecreasing, WeakIncreasing,
    };
    let all = [
        StrictIncreasing,
        StrictDecreasing,
        WeakIncreasing,
        WeakDecreasing,
        Constant,
        NonMonotone,
    ];
    for &a in &all {
        assert!(!a.as_str().is_empty());
        assert_eq!(a.is_monotone(), a != NonMonotone);
        assert_eq!(
            a.is_strict(),
            matches!(a, StrictIncreasing | StrictDecreasing)
        );
        for &b in &all {
            for &c in &all {
                assert_eq!(a.compose(b).compose(c), a.compose(b.compose(c)));
            }
        }
    }
    assert_eq!(StrictDecreasing.compose(StrictDecreasing), StrictIncreasing);
    assert_eq!(WeakIncreasing.compose(StrictDecreasing), WeakDecreasing);
    assert_eq!(WeakDecreasing.compose(WeakDecreasing), WeakIncreasing);
    assert_eq!(WeakIncreasing.compose(WeakDecreasing), WeakDecreasing);
    assert_eq!(Constant.compose(NonMonotone), Constant);

    let strict_asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));
    assert_eq!(
        propagate_monotone_order(&SeqOrderFact::Trivial, NonMonotone),
        SeqOrderFact::Trivial
    );
    assert_eq!(
        propagate_monotone_order(&SeqOrderFact::Unknown, StrictIncreasing),
        SeqOrderFact::Unknown
    );
    assert!(
        propagate_monotone_order(&SeqOrderFact::Unknown, Constant)
            .relation()
            .is_some()
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, StrictIncreasing),
        strict_asc
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, StrictDecreasing),
        SeqOrderFact::Ordered(OrderRelation::strict_desc(OrderKeyId::identity()))
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, WeakIncreasing),
        SeqOrderFact::ordered(OrderKeyId::identity(), OrderDir::Asc, false, true)
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, WeakDecreasing),
        SeqOrderFact::ordered(OrderKeyId::identity(), OrderDir::Desc, false, false)
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, Constant),
        SeqOrderFact::ordered(OrderKeyId::identity(), OrderDir::Asc, false, true)
    );
    assert_eq!(
        propagate_monotone_order(&strict_asc, NonMonotone),
        SeqOrderFact::Unknown
    );
}

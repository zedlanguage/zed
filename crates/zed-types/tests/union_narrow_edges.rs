//! Targeted edge-case tests for `zed-types` pattern evaluation, narrowing,
//! component projection, and refusal propagation (`R2-02` `union-narrow`).

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::{
    MatchTracker, PatArena, PatIdx, PatNode, TypeArena, TypeId, find_witness, narrow_union_type,
    project_atom_payload, project_record_field, project_tuple_elem,
};

#[test]
fn pat_eval_narrowing_and_component_projection_edges() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let tag = interner.intern("tag");
    let val = interner.intern("val");
    let s_hi = interner.intern("hi");

    let mut arena = TypeArena::new();
    let a_ty = arena.atom(a);
    let b_ty = arena.atom(b);
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let str_ty = arena.str_ty;
    let rat_ty = arena.rat_ty;
    let any_ty = arena.any;
    let never = arena.never;

    let mut pats = PatArena::new();
    let p_str = pats.alloc(PatNode::StrLit(s_hi));
    let p_rat = pats.alloc(PatNode::RatLit(Rat::from_int(Int::from(3))));
    let p_tup = pats.alloc(PatNode::Tuple(vec![p_str, p_rat]));
    let (acc_t, cov_t) = pats.pat_types(&mut arena, p_tup);
    assert_eq!(acc_t, arena.tuple([str_ty, rat_ty]));
    assert_eq!(cov_t, never);

    let rec_s = arena.record([(tag, a_ty)]);
    let p_empty_rec = pats.alloc(PatNode::Record {
        struct_ty: None,
        fields: Vec::new(),
    });
    let p_empty_struct = pats.alloc(PatNode::Record {
        struct_ty: Some(rec_s),
        fields: Vec::new(),
    });
    assert_eq!(pats.pat_types(&mut arena, p_empty_rec).0, arena.any_struct);
    assert_eq!(pats.pat_types(&mut arena, p_empty_struct).0, rec_s);
    assert_eq!(pats.pat_types(&mut arena, PatIdx(9999)).0, never);

    assert_eq!(
        narrow_union_type(&mut arena, any_ty, int_ty).unwrap(),
        int_ty
    );
    assert_eq!(narrow_union_type(&mut arena, int_ty, never).unwrap(), never);
    assert_eq!(
        narrow_union_type(&mut arena, int_ty, bool_ty).unwrap(),
        never
    );
    let t2 = arena.tuple([int_ty, bool_ty]);
    let t3 = arena.tuple([int_ty, bool_ty, str_ty]);
    assert_eq!(narrow_union_type(&mut arena, t2, t3).unwrap(), never);
    let u_mix = arena.union([int_ty, bool_ty]);
    let neg_int = arena.neg(int_ty);
    assert_eq!(arena.inter([int_ty, neg_int]), never);
    let diff_empty = arena.diff(a_ty, b_ty);
    let _ = narrow_union_type(&mut arena, u_mix, diff_empty).unwrap();
    let tup_any = arena.tuple([any_ty, bool_ty]);
    assert_eq!(narrow_union_type(&mut arena, tup_any, t2).unwrap(), t2);

    let tu1 = arena.tuple([int_ty, bool_ty]);
    let tu2 = arena.tuple([str_ty, rat_ty]);
    let u_t = arena.union([tu1, tu2]);
    assert_eq!(
        project_tuple_elem(&mut arena, u_t, 2, 0),
        arena.union([int_ty, str_ty])
    );
    let ap1 = arena.atom_payload(a, int_ty);
    let ap2 = arena.atom_payload(a, bool_ty);
    let u_a = arena.union([ap1, ap2]);
    assert_eq!(
        project_atom_payload(&mut arena, u_a, a),
        arena.union([int_ty, bool_ty])
    );
    let ur1 = arena.record([(val, int_ty)]);
    let ur2 = arena.record([(val, bool_ty)]);
    let u_r = arena.union([ur1, ur2]);
    assert_eq!(
        project_record_field(&mut arena, u_r, val),
        arena.union([int_ty, bool_ty])
    );
    let only_neg = arena.neg(bool_ty);
    let neg_str = arena.neg(str_ty);
    let neg_inter = arena.inter([only_neg, neg_str]);
    assert_eq!(project_tuple_elem(&mut arena, neg_inter, 2, 0), any_ty);
    assert_eq!(project_tuple_elem(&mut arena, any_ty, 2, 0), any_ty);
    assert_eq!(project_tuple_elem(&mut arena, TypeId(99999), 2, 0), never);
}

#[test]
fn refusal_propagation_across_match_tracker_and_witness_synth() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let d = interner.intern("d");
    let tag = interner.intern("tag");
    let val = interner.intern("val");

    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;

    let t1 = arena.tuple([int_ty, bool_ty]);
    let t2 = arena.tuple([bool_ty, int_ty]);
    let t3 = arena.tuple([int_ty, arena.bool_true]);
    let t4 = arena.tuple([bool_ty, arena.bool_false]);
    let u_a = arena.union([t1, t2]);
    let u_b = arena.union([t3, t4]);
    let cross = arena.inter([u_a, u_b]);

    let c2_0 = arena.int_domain(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .unwrap(),
    );
    let c4_0_iv = arena.int_domain(
        IntDomain::reduce(
            Interval::closed(Bound::Finite(Int::zero()), Bound::Finite(Int::from(100))),
            Congruence::new(Int::from(4), Int::zero()),
            None,
        )
        .unwrap(),
    );
    let coprime_int = arena.diff(c2_0, c4_0_iv);

    assert!(find_witness(&mut arena, &interner, cross).is_err());
    assert!(find_witness(&mut arena, &interner, coprime_int).is_err());
    let mut deep_cross = cross;
    for _ in 0..66 {
        deep_cross = arena.tuple([deep_cross]);
    }
    assert!(find_witness(&mut arena, &interner, deep_cross).is_err());

    let mut pats = PatArena::new();
    let p_cross = pats.alloc(PatNode::Exact(cross));
    let p_coprime = pats.alloc(PatNode::Exact(coprime_int));

    let mut tr_gen = MatchTracker::new(&mut arena, t1).unwrap();
    let snap_gen = tr_gen.snapshot(&mut arena);
    assert!(
        tr_gen
            .check_arm(&mut arena, &pats, 0, p_cross, false)
            .is_err()
    );
    let p_or_cross = pats.alloc(PatNode::Or(vec![p_cross, p_cross]));
    assert!(
        MatchTracker::check_or_alt_reachable(
            &mut arena, &pats, &snap_gen, p_or_cross, p_or_cross, 0, t1
        )
        .is_err()
    );
    let p_wild_r = pats.alloc(PatNode::Wild);
    let p_tup_cross = pats.alloc(PatNode::Tuple(vec![p_or_cross, p_wild_r]));
    let _ = MatchTracker::check_or_alt_reachable(
        &mut arena,
        &pats,
        &snap_gen,
        p_tup_cross,
        p_or_cross,
        0,
        int_ty,
    );

    let a_ty = arena.atom(a);
    let pa_t1 = arena.atom_payload(a, t1);
    let u_at = arena.union([a_ty, pa_t1]);
    let mut tr_fa = MatchTracker::new(&mut arena, u_at).unwrap();
    let p_a_cross = pats.alloc(PatNode::Atom {
        name: a,
        payload: Some(p_cross),
    });
    assert!(
        tr_fa
            .check_arm(&mut arena, &pats, 0, p_a_cross, false)
            .is_err()
    );

    let b_ty = arena.atom(b);
    let c_ty = arena.atom(c);
    let d_ty = arena.atom(d);
    let ra = arena.record([(tag, a_ty), (val, t1)]);
    let rb = arena.record([(tag, b_ty), (val, bool_ty)]);
    let rc = arena.record([(tag, c_ty), (val, int_ty)]);
    let rd = arena.record([(tag, d_ty), (val, int_ty)]);
    let r4 = arena.union([ra, rb, rc, rd]);
    let mut tr_fr = MatchTracker::new(&mut arena, r4).unwrap();
    let rec_cross = arena.record([(tag, a_ty), (val, cross)]);
    let p_rec_cross = pats.alloc(PatNode::Exact(rec_cross));
    assert!(
        tr_fr
            .check_arm(&mut arena, &pats, 0, p_rec_cross, false)
            .is_err()
    );

    let mut tr_fi = MatchTracker::new(&mut arena, int_ty).unwrap();
    assert!(
        tr_fi
            .check_arm(&mut arena, &pats, 0, p_coprime, false)
            .is_err()
    );
    let tr_cop = MatchTracker::new(&mut arena, coprime_int).unwrap();
    assert!(tr_cop.is_exhaustive(&mut arena).is_err());

    let a_cross = arena.atom_payload(a, cross);
    let tr_ac = MatchTracker::new(&mut arena, a_cross).unwrap();
    let _ = tr_ac.is_exhaustive(&mut arena);
}

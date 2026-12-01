//! Targeted edge-case tests for `zed-types` `MatchTracker` fast modes,
//! fallback transitions, literal coverage, and Maranget or-reachability (`R2-02`).

use zed_domains::{Bound, Congruence, FloatInterval64, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_types::{FloatDomain, FloatKind, MatchTracker, PatArena, PatIdx, PatNode, TypeArena};

fn arm_ok(
    tr: &mut MatchTracker,
    arena: &mut TypeArena,
    pats: &PatArena,
    idx: usize,
    pat: PatIdx,
    guarded: bool,
) -> bool {
    matches!(
        tr.check_arm(arena, pats, idx, pat, guarded),
        Ok(o) if o.reachable
    )
}

#[test]
fn match_tracker_fast_mode_transitions_and_or_reachability_edges() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let d = interner.intern("d");
    let e = interner.intern("e");
    let tag = interner.intern("tag");
    let val = interner.intern("val");
    let s1 = interner.intern("s1");

    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let str_ty = arena.str_ty;
    let rat_ty = arena.rat_ty;
    let bool_ty = arena.bool_ty;

    let empty_tr = MatchTracker::empty(&arena);
    assert!(empty_tr.is_exhaustive(&mut arena).unwrap());
    assert_eq!(empty_tr.remaining_type(&mut arena), arena.never);

    let a_ty = arena.atom(a);
    let b_ty = arena.atom(b);
    let ab = arena.union([a_ty, b_ty]);
    let tr = MatchTracker::new(&mut arena, ab).unwrap();
    let mut pats = PatArena::new();
    let pa = pats.alloc(PatNode::Atom {
        name: a,
        payload: None,
    });
    let pb = pats.alloc(PatNode::Atom {
        name: b,
        payload: None,
    });
    let por = pats.alloc(PatNode::Or(vec![pa, pa, pb]));
    let snap = tr.snapshot(&mut arena);
    assert!(
        MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, por, pa, 0, ab).unwrap()
    );
    assert!(
        !MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, por, por, 9, ab).unwrap()
    );
    assert!(
        MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, por, por, 0, ab).unwrap()
    );
    assert!(
        !MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, por, por, 1, ab).unwrap()
    );
    assert!(
        MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, por, por, 2, ab).unwrap()
    );

    // FastAtoms: non-Pos payload, cofinite scrutinee, non-equal cover_ty, partial payload sub, cofinite pat.
    let p_any_atom = arena.atom_payload(a, arena.any);
    let tr_any_pay = MatchTracker::new(&mut arena, p_any_atom).unwrap();
    assert!(!tr_any_pay.is_exhaustive(&mut arena).unwrap());
    let cof_scrut = arena.diff(arena.any_atom, a_ty);
    let tr_cof_scrut = MatchTracker::new(&mut arena, cof_scrut).unwrap();
    assert!(!tr_cof_scrut.is_exhaustive(&mut arena).unwrap());

    let pa_str = arena.atom_payload(a, str_ty);
    let pa_int = arena.atom_payload(d, int_ty);
    let u_atoms = arena.union([a_ty, b_ty, pa_str, pa_int]);
    let mut tr_a = MatchTracker::new(&mut arena, u_atoms).unwrap();
    let pat_str_inner = pats.alloc(PatNode::StrLit(s1));
    let pat_a_str = pats.alloc(PatNode::Atom {
        name: a,
        payload: Some(pat_str_inner),
    });
    let pat_c_pay = pats.alloc(PatNode::Atom {
        name: c,
        payload: Some(pat_str_inner),
    });
    let pat_b_bare = pats.alloc(PatNode::Atom {
        name: b,
        payload: None,
    });
    let pat_or_mix = pats.alloc(PatNode::Or(vec![pat_a_str, pat_c_pay, pat_b_bare]));
    assert!(arm_ok(&mut tr_a, &mut arena, &pats, 0, pat_or_mix, false));
    let zero_ty = arena.int_singleton(Int::zero());
    let pat_zero = pats.alloc(PatNode::Exact(zero_ty));
    let pat_d_zero = pats.alloc(PatNode::Atom {
        name: d,
        payload: Some(pat_zero),
    });
    assert!(arm_ok(&mut tr_a, &mut arena, &pats, 1, pat_d_zero, false));
    let one_ty_a = arena.int_singleton(Int::one());
    let pat_one_a = pats.alloc(PatNode::Exact(one_ty_a));
    let pat_d_one = pats.alloc(PatNode::Atom {
        name: d,
        payload: Some(pat_one_a),
    });
    let pat_cov_pay = pats.alloc(PatNode::Or(vec![pat_a_str, pat_d_one]));
    assert!(arm_ok(&mut tr_a, &mut arena, &pats, 2, pat_cov_pay, false));
    assert!(!arm_ok(&mut tr_a, &mut arena, &pats, 3, pat_d_zero, true));
    let neg_a = arena.neg(a_ty);
    let pat_cof = pats.alloc(PatNode::Exact(neg_a));
    assert!(arm_ok(&mut tr_a, &mut arena, &pats, 4, pat_cof, false));

    // FastInt: holes flushed before interval & DNF, Opaque cover, congruence fallback.
    let even_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let even_ty = arena.int_domain(even_dom);
    let tr_even_scrut = MatchTracker::new(&mut arena, even_ty).unwrap();
    assert!(!tr_even_scrut.is_exhaustive(&mut arena).unwrap());

    let iv_0_10 = arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(10)),
    ));
    let mut tr_i = MatchTracker::new(&mut arena, iv_0_10).unwrap();
    let p_0 = pats.alloc(PatNode::Exact(zero_ty));
    let p_5_10 = pats.alloc(PatNode::Exact(arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(5)),
        Bound::Finite(Int::from(10)),
    ))));
    let p_20_30 = pats.alloc(PatNode::Exact(arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(20)),
        Bound::Finite(Int::from(30)),
    ))));
    let p_opaque_int = pats.alloc(PatNode::Opaque(int_ty));
    let p_wild = pats.alloc(PatNode::Wild);
    let p_even = pats.alloc(PatNode::Exact(even_ty));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 0, p_0, false));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 1, p_5_10, true));
    assert!(!arm_ok(&mut tr_i, &mut arena, &pats, 2, p_20_30, false));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 3, p_opaque_int, false));
    let p_op_zero = pats.alloc(PatNode::Opaque(zero_ty));
    let p_iv_and_op = pats.alloc(PatNode::Or(vec![p_5_10, p_op_zero]));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 4, p_iv_and_op, false));
    let even_0_10 = arena.inter([even_ty, iv_0_10]);
    let p_op_0_10 = pats.alloc(PatNode::Opaque(iv_0_10));
    let p_even_0_10 = pats.alloc(PatNode::Exact(even_0_10));
    let p_pure_acc_gen_cov = pats.alloc(PatNode::Or(vec![p_op_0_10, p_even_0_10]));
    let mut tr_ig = MatchTracker::new(&mut arena, iv_0_10).unwrap();
    assert!(arm_ok(
        &mut tr_ig,
        &mut arena,
        &pats,
        0,
        p_pure_acc_gen_cov,
        false
    ));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 5, p_even, false));
    assert!(arm_ok(&mut tr_i, &mut arena, &pats, 6, p_wild, false));
    assert!(!arm_ok(&mut tr_i, &mut arena, &pats, 7, p_wild, false));

    let mut tr_i2 = MatchTracker::new(&mut arena, iv_0_10).unwrap();
    assert!(arm_ok(&mut tr_i2, &mut arena, &pats, 0, p_0, false));
    let p_or_iv = pats.alloc(PatNode::Or(vec![p_5_10, p_20_30]));
    assert!(arm_ok(&mut tr_i2, &mut arena, &pats, 1, p_or_iv, false));
    assert!(arm_ok(&mut tr_i2, &mut arena, &pats, 2, p_wild, false));
    assert!(!arm_ok(&mut tr_i2, &mut arena, &pats, 3, p_wild, false));

    // FastFloat across f16/bf16/f32/f64 + NaN-only materialization + guarded + repeat miss.
    for fk_ty in [arena.f16_ty, arena.bf16_ty, arena.f32_ty] {
        let mut tf = MatchTracker::new(&mut arena, fk_ty).unwrap();
        assert!(arm_ok(&mut tf, &mut arena, &pats, 0, p_wild, false));
        assert!(tf.is_exhaustive(&mut arena).unwrap());
    }
    let f64_ty = arena.f64_ty;
    let mut tr_f = MatchTracker::new(&mut arena, f64_ty).unwrap();
    let f1 = arena.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        1.0,
    ))));
    let f_all_finite = arena.float(FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(f64::INFINITY),
        false,
    )));
    let fnan = arena.float(FloatDomain::from_key_range(FloatKind::F64, None, true));
    let p_f1 = pats.alloc(PatNode::Exact(f1));
    let p_fall = pats.alloc(PatNode::Exact(f_all_finite));
    let p_fnan = pats.alloc(PatNode::Exact(fnan));
    let p_op_f64 = pats.alloc(PatNode::Opaque(f64_ty));
    let p_fop = pats.alloc(PatNode::Or(vec![p_f1, p_op_f64]));
    let p_bool = pats.alloc(PatNode::Exact(bool_ty));
    assert!(!arm_ok(&mut tr_f, &mut arena, &pats, 0, p_bool, false));
    assert!(arm_ok(&mut tr_f, &mut arena, &pats, 1, p_f1, false));
    assert!(!arm_ok(&mut tr_f, &mut arena, &pats, 2, p_f1, false));
    assert!(arm_ok(&mut tr_f, &mut arena, &pats, 3, p_fop, false));
    assert!(arm_ok(&mut tr_f, &mut arena, &pats, 4, p_fall, false));
    assert_ne!(tr_f.remaining_type(&mut arena), arena.never);
    assert!(arm_ok(&mut tr_f, &mut arena, &pats, 5, p_fnan, true));
    assert!(arm_ok(&mut tr_f, &mut arena, &pats, 6, p_fnan, false));
    assert!(!arm_ok(&mut tr_f, &mut arena, &pats, 7, p_fnan, false));

    // FastDiscrimRecords (>= 4 members) + Wild + >64-member General union + non-discriminated unions.
    let c_ty = arena.atom(c);
    let d_ty = arena.atom(d);
    let e_ty = arena.atom(e);
    let r_a = arena.record([(tag, a_ty), (val, int_ty)]);
    let r_b = arena.record([(tag, b_ty), (val, bool_ty)]);
    let r_c = arena.record([(tag, c_ty), (val, str_ty)]);
    let r_d = arena.record([(tag, d_ty), (val, rat_ty)]);
    let r_4 = arena.union([r_a, r_b, r_c, r_d]);
    let mut tr_r = MatchTracker::new(&mut arena, r_4).unwrap();
    let ra0_ty = arena.record([(tag, a_ty), (val, zero_ty)]);
    let re_ty = arena.record([(tag, e_ty)]);
    let ab_tag = arena.union([a_ty, b_ty]);
    let rab_ty = arena.record([(tag, ab_tag)]);
    let no_tag_ty = arena.record([(val, int_ty)]);
    let p_ra0 = pats.alloc(PatNode::Exact(ra0_ty));
    let p_re = pats.alloc(PatNode::Exact(re_ty));
    let p_rab = pats.alloc(PatNode::Exact(rab_ty));
    let p_no_tag = pats.alloc(PatNode::Exact(no_tag_ty));
    assert!(!arm_ok(&mut tr_r, &mut arena, &pats, 0, p_bool, false));
    assert!(!arm_ok(&mut tr_r, &mut arena, &pats, 1, p_re, false));
    assert!(arm_ok(&mut tr_r, &mut arena, &pats, 2, p_ra0, false));
    assert!(arm_ok(&mut tr_r, &mut arena, &pats, 3, p_rab, true));
    let p_rc = pats.alloc(PatNode::Exact(r_c));
    let p_rd = pats.alloc(PatNode::Exact(r_d));
    let p_rc_or_rd = pats.alloc(PatNode::Or(vec![p_rc, p_rd]));
    assert!(arm_ok(&mut tr_r, &mut arena, &pats, 4, p_rc_or_rd, false));
    assert!(arm_ok(&mut tr_r, &mut arena, &pats, 5, p_no_tag, false));

    let mut tr_r_wild = MatchTracker::new(&mut arena, r_4).unwrap();
    assert!(arm_ok(&mut tr_r_wild, &mut arena, &pats, 0, p_wild, false));
    assert!(tr_r_wild.is_exhaustive(&mut arena).unwrap());

    let mut big_tups = Vec::new();
    for i in 0..70i64 {
        let ti = arena.int_singleton(Int::from(i));
        big_tups.push(arena.tuple([ti, bool_ty]));
    }
    let big_u = arena.union(big_tups);
    let mut tr_big = MatchTracker::new(&mut arena, big_u).unwrap();
    let t0_true = arena.tuple([zero_ty, arena.bool_true]);
    let p_t0t = pats.alloc(PatNode::Exact(t0_true));
    assert!(arm_ok(&mut tr_big, &mut arena, &pats, 0, p_t0t, false));

    let m1 = arena.record([(tag, a_ty), (val, int_ty)]);
    let m2 = arena.record([(tag, b_ty), (val, int_ty)]);
    let m3 = arena.record([(tag, c_ty), (val, int_ty)]);
    let m_no_tag = arena.record([(val, bool_ty)]);
    let u_no_tag = arena.union([m1, m2, m3, m_no_tag]);
    let _ = MatchTracker::new(&mut arena, u_no_tag).unwrap();
    let m_dup = arena.record([(tag, a_ty), (val, bool_ty)]);
    let u_dup = arena.union([m1, m2, m3, m_dup]);
    let _ = MatchTracker::new(&mut arena, u_dup).unwrap();
    let m_non_atom = arena.record([(tag, int_ty), (val, bool_ty)]);
    let u_non_atom = arena.union([m1, m2, m3, m_non_atom]);
    let _ = MatchTracker::new(&mut arena, u_non_atom).unwrap();

    // StrLit/RatLit guarded & unreachable + General subtract_flat_union + >=4 covering arms break.
    let mut tr_s = MatchTracker::new(&mut arena, str_ty).unwrap();
    let p_s1 = pats.alloc(PatNode::StrLit(s1));
    assert!(arm_ok(&mut tr_s, &mut arena, &pats, 0, p_s1, true));
    assert!(arm_ok(&mut tr_s, &mut arena, &pats, 1, p_wild, false));
    let os = tr_s.check_arm(&mut arena, &pats, 2, p_s1, false).unwrap();
    assert!(!os.reachable && os.covering_arms == vec![1]);

    let mut tr_q = MatchTracker::new(&mut arena, rat_ty).unwrap();
    let p_q1 = pats.alloc(PatNode::RatLit(Rat::from_int(Int::one())));
    assert!(arm_ok(&mut tr_q, &mut arena, &pats, 0, p_q1, true));
    assert!(arm_ok(&mut tr_q, &mut arena, &pats, 1, p_wild, false));
    let oq = tr_q.check_arm(&mut arena, &pats, 2, p_q1, false).unwrap();
    assert!(!oq.reachable && oq.covering_arms == vec![1]);

    let t_ii = arena.tuple([int_ty, int_ty]);
    let t_00 = arena.tuple([zero_ty, zero_ty]);
    let t_bb = arena.tuple([bool_ty, bool_ty]);
    let mut tr_single_t = MatchTracker::new(&mut arena, t_ii).unwrap();
    let p_t00 = pats.alloc(PatNode::Exact(t_00));
    assert!(arm_ok(&mut tr_single_t, &mut arena, &pats, 0, p_t00, false));
    let o_disj = tr_single_t
        .check_arm(&mut arena, &pats, 1, p_bool, false)
        .unwrap();
    assert!(!o_disj.reachable && o_disj.covering_arms.is_empty());

    let u_tt = arena.union([t_ii, t_bb]);
    let mut tr_union_t = MatchTracker::new(&mut arena, u_tt).unwrap();
    assert!(arm_ok(&mut tr_union_t, &mut arena, &pats, 0, p_t00, false));
    let snap_after = tr_union_t.snapshot(&mut arena);
    let p_tbb = pats.alloc(PatNode::Exact(t_bb));
    let p_inner_or = pats.alloc(PatNode::Or(vec![p_t00, p_tbb]));
    assert!(
        MatchTracker::check_or_alt_reachable(
            &mut arena,
            &pats,
            &snap_after,
            p_inner_or,
            p_inner_or,
            1,
            u_tt
        )
        .unwrap()
    );
    let p_int_exact = pats.alloc(PatNode::Exact(int_ty));
    let p_sub_or = pats.alloc(PatNode::Or(vec![p_0, p_int_exact]));
    let p_tup_or = pats.alloc(PatNode::Tuple(vec![p_sub_or, p_0]));
    assert!(
        MatchTracker::check_or_alt_reachable(
            &mut arena,
            &pats,
            &snap_after,
            p_tup_or,
            p_sub_or,
            1,
            int_ty
        )
        .unwrap()
    );

    let five_atoms = arena.union([a_ty, b_ty, c_ty, d_ty, e_ty]);
    let mut tr5 = MatchTracker::new(&mut arena, five_atoms).unwrap();
    for (i, sym) in [a, b, c, d, e].into_iter().enumerate() {
        let p = pats.alloc(PatNode::Atom {
            name: sym,
            payload: None,
        });
        assert!(arm_ok(&mut tr5, &mut arena, &pats, i, p, false));
    }
    let o5 = tr5.check_arm(&mut arena, &pats, 5, p_wild, false).unwrap();
    assert!(!o5.reachable && o5.covering_arms == vec![0, 1, 2, 3, 4]);
}

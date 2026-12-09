//! Comprehensive integration tests for `zed-types` union narrowing,
//! component projection, incremental `MatchTracker`, Maranget single-or-expansion,
//! and concrete witness synthesis across all carriers (`R2-02` `union-narrow`).

#![forbid(unsafe_code)]

use zed_domains::{
    Congruence, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16, IntDomain,
    Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};
use zed_types::{
    FloatDomain, MatchTracker, PatArena, PatNode, TypeArena, TypeWitness, find_witness,
    find_witnesses, format_witness, is_equiv, narrow_union_type, project_atom_payload,
    project_record_field, project_tuple_elem,
};

#[test]
fn discriminated_union_narrowing_and_component_projections() {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("tag");
    let val_sym = interner.intern("val");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");

    let mut arena = TypeArena::new();
    let a_ty = arena.atom(a_sym);
    let b_ty = arena.atom(b_sym);
    let int_ty = arena.int_ty;
    let str_ty = arena.str_ty;
    let bool_ty = arena.bool_ty;
    let any_ty = arena.any;
    let any_atom = arena.any_atom;

    let rec_a = arena.record([(tag_sym, a_ty), (val_sym, int_ty)]);
    let rec_b = arena.record([(tag_sym, b_ty), (val_sym, str_ty)]);
    let union_rec = arena.union([rec_a, rec_b]);
    let pat_a = arena.record([(tag_sym, a_ty), (val_sym, any_ty)]);

    let narrowed = narrow_union_type(&mut arena, union_rec, pat_a).unwrap();
    assert!(is_equiv(&arena, narrowed, rec_a).unwrap());
    assert_eq!(project_record_field(&mut arena, narrowed, val_sym), int_ty);

    // Discriminated tuple union `(#a, int) | (#b, bool)`.
    let tup_a = arena.tuple([a_ty, int_ty]);
    let tup_b = arena.tuple([b_ty, bool_ty]);
    let union_tup = arena.union([tup_a, tup_b]);
    let pat_tup_a = arena.tuple([a_ty, any_ty]);
    let narrowed_tup = narrow_union_type(&mut arena, union_tup, pat_tup_a).unwrap();
    assert!(is_equiv(&arena, narrowed_tup, tup_a).unwrap());
    assert_eq!(project_tuple_elem(&mut arena, narrowed_tup, 2, 1), int_ty);
    assert_eq!(
        project_tuple_elem(&mut arena, narrowed_tup, 3, 0),
        arena.never
    );

    // Payload atom union `#ok(int) | #err(Utf8String)`.
    let ok_int = arena.atom_payload(ok_sym, int_ty);
    let err_str = arena.atom_payload(err_sym, str_ty);
    let res_union = arena.union([ok_int, err_str]);
    let ok_any = arena.atom_payload(ok_sym, any_ty);
    let narrowed_ok = narrow_union_type(&mut arena, res_union, ok_any).unwrap();
    assert!(is_equiv(&arena, narrowed_ok, ok_int).unwrap());
    assert_eq!(
        project_atom_payload(&mut arena, narrowed_ok, ok_sym),
        int_ty
    );
    assert_eq!(
        project_atom_payload(&mut arena, narrowed_ok, err_sym),
        arena.never
    );
    assert_eq!(project_atom_payload(&mut arena, any_atom, ok_sym), any_ty);

    // Closed record missing field projects `never`, open missing projects `any`.
    let closed_r = arena.closed_record([(tag_sym, a_ty)]);
    assert_eq!(
        project_record_field(&mut arena, closed_r, val_sym),
        arena.never
    );
    assert_eq!(
        project_record_field(&mut arena, rec_a, interner.intern("extra")),
        any_ty
    );
}

#[test]
fn match_tracker_fast_atoms_ints_floats_records_and_lits() {
    let mut interner = Interner::new();
    let red = interner.intern("red");
    let green = interner.intern("green");
    let blue = interner.intern("blue");

    // 1. FastAtoms mode: bare + payload + guards + covering arms + witnesses.
    let mut arena = TypeArena::new();
    let red_ty = arena.atom(red);
    let green_ty = arena.atom(green);
    let blue_ty = arena.atom_payload(blue, arena.bool_ty);
    let scrut = arena.union([red_ty, green_ty, blue_ty]);

    let mut pats = PatArena::new();
    let p_red = pats.alloc(PatNode::Atom {
        name: red,
        payload: None,
    });
    let p_green = pats.alloc(PatNode::Atom {
        name: green,
        payload: None,
    });
    let p_bt = pats.alloc(PatNode::Exact(arena.bool_true));
    let p_bf = pats.alloc(PatNode::Exact(arena.bool_false));
    let p_blue_t = pats.alloc(PatNode::Atom {
        name: blue,
        payload: Some(p_bt),
    });
    let p_blue_f = pats.alloc(PatNode::Atom {
        name: blue,
        payload: Some(p_bf),
    });
    let p_int = pats.alloc(PatNode::Exact(arena.int_ty));

    let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
    let g_red = tracker
        .check_arm(&mut arena, &pats, 0, p_red, true)
        .unwrap();
    assert!(g_red.reachable);
    let u_red = tracker
        .check_arm(&mut arena, &pats, 1, p_red, false)
        .unwrap();
    assert!(u_red.reachable);
    let dup_red = tracker
        .check_arm(&mut arena, &pats, 2, p_red, false)
        .unwrap();
    assert!(!dup_red.reachable);
    assert_eq!(dup_red.covering_arms, vec![1]);
    let bad_c = tracker
        .check_arm(&mut arena, &pats, 3, p_int, false)
        .unwrap();
    assert!(!bad_c.reachable);
    assert!(bad_c.covering_arms.is_empty());

    assert!(
        tracker
            .check_arm(&mut arena, &pats, 4, p_blue_t, false)
            .unwrap()
            .reachable
    );
    assert!(!tracker.is_exhaustive(&mut arena).unwrap());
    let wits = tracker.missing_witnesses(&mut arena, &interner, 3).unwrap();
    let wit_strs: Vec<String> = wits
        .iter()
        .map(|w| format_witness(&arena, &interner, w))
        .collect();
    assert_eq!(wit_strs, vec!["#green", "#blue(false)"]);

    assert!(
        tracker
            .check_arm(&mut arena, &pats, 5, p_green, false)
            .unwrap()
            .reachable
    );
    assert!(
        tracker
            .check_arm(&mut arena, &pats, 6, p_blue_f, false)
            .unwrap()
            .reachable
    );
    assert!(tracker.is_exhaustive(&mut arena).unwrap());

    // 2. FastInt mode with ranges, holes, and witnesses.
    let iv_0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let mut itrack = MatchTracker::new(&mut arena, iv_0_10).unwrap();
    let p_0_4 = pats.alloc(PatNode::Exact(arena.int_interval(Interval::from_i64(0, 4))));
    let p_6_10 = pats.alloc(PatNode::Exact(
        arena.int_interval(Interval::from_i64(6, 10)),
    ));
    let p_5 = pats.alloc(PatNode::Exact(arena.int_singleton(Int::from(5))));
    assert!(
        itrack
            .check_arm(&mut arena, &pats, 0, p_0_4, false)
            .unwrap()
            .reachable
    );
    assert!(
        itrack
            .check_arm(&mut arena, &pats, 1, p_6_10, false)
            .unwrap()
            .reachable
    );
    assert!(!itrack.is_exhaustive(&mut arena).unwrap());
    let iw = itrack.missing_witnesses(&mut arena, &interner, 2).unwrap();
    assert_eq!(iw, vec![TypeWitness::Int(Int::from(5))]);
    assert!(
        itrack
            .check_arm(&mut arena, &pats, 2, p_5, false)
            .unwrap()
            .reachable
    );
    assert!(itrack.is_exhaustive(&mut arena).unwrap());

    // 3. FastFloat mode (f64 including NaN).
    let f64_ty = arena.f64_ty;
    let mut ftrack = MatchTracker::new(&mut arena, f64_ty).unwrap();
    let f0 = arena.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        0.0,
    ))));
    let pf0 = pats.alloc(PatNode::Exact(f0));
    let pwild = pats.alloc(PatNode::Wild);
    assert!(
        ftrack
            .check_arm(&mut arena, &pats, 0, pf0, false)
            .unwrap()
            .reachable
    );
    assert!(
        !ftrack
            .check_arm(&mut arena, &pats, 1, pf0, false)
            .unwrap()
            .reachable
    );
    assert!(!ftrack.is_exhaustive(&mut arena).unwrap());
    let fw = ftrack.missing_witnesses(&mut arena, &interner, 1).unwrap();
    assert_eq!(format_witness(&arena, &interner, &fw[0]), "1.0");
    assert!(
        ftrack
            .check_arm(&mut arena, &pats, 2, pwild, false)
            .unwrap()
            .reachable
    );
    assert!(ftrack.is_exhaustive(&mut arena).unwrap());

    // 4. String & rational literal duplicate detection + fresh witness hints.
    let s_empty = interner.intern("");
    let s_a = interner.intern("a");
    let str_ty = arena.str_ty;
    let mut strack = MatchTracker::new(&mut arena, str_ty).unwrap();
    let ps0 = pats.alloc(PatNode::StrLit(s_empty));
    let ps1 = pats.alloc(PatNode::StrLit(s_a));
    assert!(
        strack
            .check_arm(&mut arena, &pats, 0, ps0, false)
            .unwrap()
            .reachable
    );
    assert!(
        strack
            .check_arm(&mut arena, &pats, 1, ps1, false)
            .unwrap()
            .reachable
    );
    let dup_s = strack.check_arm(&mut arena, &pats, 2, ps0, false).unwrap();
    assert!(!dup_s.reachable);
    assert_eq!(dup_s.covering_arms, vec![0]);
    let sw = strack.missing_witnesses(&mut arena, &interner, 1).unwrap();
    assert_eq!(sw, vec![TypeWitness::Str("b".to_owned())]);

    let rat_ty = arena.rat_ty;
    let mut rtrack = MatchTracker::new(&mut arena, rat_ty).unwrap();
    let pr0 = pats.alloc(PatNode::RatLit(Rat::from_int(Int::zero())));
    assert!(
        rtrack
            .check_arm(&mut arena, &pats, 0, pr0, false)
            .unwrap()
            .reachable
    );
    let dup_r = rtrack.check_arm(&mut arena, &pats, 1, pr0, false).unwrap();
    assert!(!dup_r.reachable);
    assert_eq!(dup_r.covering_arms, vec![0]);
    let rw = rtrack.missing_witnesses(&mut arena, &interner, 1).unwrap();
    assert_eq!(rw, vec![TypeWitness::Rat(Rat::from_int(Int::one()))]);
}

#[test]
fn fast_discriminated_records_and_general_fallback() {
    let mut interner = Interner::new();
    let tag = interner.intern("tag");
    let val = interner.intern("val");
    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let tags: Vec<_> = (0..6).map(|i| interner.intern(&format!("k{i}"))).collect();
    let variants: Vec<_> = tags
        .iter()
        .map(|&t| {
            let ta = arena.atom(t);
            arena.record([(tag, ta), (val, int_ty)])
        })
        .collect();
    let scrut = arena.union(variants);
    let mut pats = PatArena::new();
    let mut tracker = MatchTracker::new(&mut arena, scrut).unwrap();
    for (i, &t) in tags.iter().enumerate().take(5) {
        let pt = pats.alloc(PatNode::Atom {
            name: t,
            payload: None,
        });
        let pw = pats.alloc(PatNode::Wild);
        let pr = pats.alloc(PatNode::Record {
            struct_ty: None,
            fields: vec![(tag, pt), (val, pw)],
        });
        let out = tracker.check_arm(&mut arena, &pats, i, pr, false).unwrap();
        assert!(out.reachable);
    }
    assert!(!tracker.is_exhaustive(&mut arena).unwrap());
    let wits = tracker.missing_witnesses(&mut arena, &interner, 2).unwrap();
    assert_eq!(wits.len(), 2);
    assert_eq!(
        format_witness(&arena, &interner, &wits[0]),
        "{ tag: #k5, val: 0 }"
    );
    assert_ne!(wits[0], wits[1]);
    let pwild = pats.alloc(PatNode::Wild);
    assert!(
        tracker
            .check_arm(&mut arena, &pats, 5, pwild, false)
            .unwrap()
            .reachable
    );
    assert!(tracker.is_exhaustive(&mut arena).unwrap());
}

#[test]
fn witness_synthesis_covers_all_carriers_tuples_records_and_congruences() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let x = interner.intern("x");
    let y = interner.intern("y");

    let unit_ty = arena.unit;
    let bool_ty = arena.bool_ty;
    let bool_true = arena.bool_true;
    let bool_false = arena.bool_false;
    let bytes_ty = arena.bytes_ty;
    let any_atom = arena.any_atom;
    let any_struct = arena.any_struct;

    // 1. Unit, Bool, Bytes, AnyAtom, AnyRecord, Array fallback.
    assert_eq!(
        find_witness(&mut arena, &interner, unit_ty).unwrap(),
        Some(TypeWitness::Unit)
    );
    assert_eq!(
        find_witness(&mut arena, &interner, bool_ty).unwrap(),
        Some(TypeWitness::Bool(false))
    );
    assert_eq!(
        find_witness(&mut arena, &interner, bool_true).unwrap(),
        Some(TypeWitness::Bool(true))
    );
    assert_eq!(
        find_witness(&mut arena, &interner, bytes_ty).unwrap(),
        Some(TypeWitness::Bytes)
    );
    assert_eq!(
        format_witness(&arena, &interner, &TypeWitness::Bytes),
        "(_ is Bytes)"
    );
    assert_eq!(
        find_witness(&mut arena, &interner, any_atom).unwrap(),
        Some(TypeWitness::AnyAtom)
    );
    assert_eq!(
        format_witness(&arena, &interner, &TypeWitness::AnyAtom),
        "(_ is #_)"
    );
    assert_eq!(
        find_witness(&mut arena, &interner, any_struct).unwrap(),
        Some(TypeWitness::AnyRecord)
    );
    let arr_ty = arena.array(arena.int_ty);
    let aw = find_witness(&mut arena, &interner, arr_ty)
        .unwrap()
        .unwrap();
    assert!(format_witness(&arena, &interner, &aw).contains("is"));

    // 2. Float precisions (f16, bf16, f32, NaN-only).
    let f16_ty = arena.float(FloatDomain::F16(FloatInterval16::singleton(
        CanonF16::from_f32(1.0),
    )));
    let bf16_ty = arena.float(FloatDomain::Bf16(FloatIntervalBf16::singleton(
        CanonBf16::from_f32(-1.0),
    )));
    let f32_ty = arena.float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
        2.5,
    ))));
    let nan_ty = arena.float(FloatDomain::F64(FloatInterval64::nan_only()));
    let wf16 = find_witness(&mut arena, &interner, f16_ty)
        .unwrap()
        .unwrap();
    let wbf16 = find_witness(&mut arena, &interner, bf16_ty)
        .unwrap()
        .unwrap();
    let wf32 = find_witness(&mut arena, &interner, f32_ty)
        .unwrap()
        .unwrap();
    let wnan = find_witness(&mut arena, &interner, nan_ty)
        .unwrap()
        .unwrap();
    assert_eq!(format_witness(&arena, &interner, &wf16), "1.0f16");
    assert_eq!(format_witness(&arena, &interner, &wbf16), "-1.0bf16");
    assert_eq!(format_witness(&arena, &interner, &wf32), "2.5f32");
    assert_eq!(format_witness(&arena, &interner, &wnan), "(_ is f64)");

    // 3. Integer congruence diff: even ints minus 0 -> 2 or -2.
    let even_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(2), Int::zero()),
        None,
    )
    .unwrap();
    let even = arena.int_domain(even_dom);
    let zero = arena.int_singleton(Int::zero());
    let even_nz = arena.diff(even, zero);
    let ew = find_witness(&mut arena, &interner, even_nz)
        .unwrap()
        .unwrap();
    assert!(matches!(ew, TypeWitness::Int(ref n) if !n.is_zero()));

    // 4. Tuple box subtraction requiring branching: `(bool, bool) \ {(true, true), (false, false)}`.
    let bb = arena.tuple([bool_ty, bool_ty]);
    let tt = arena.tuple([bool_true, bool_true]);
    let ff = arena.tuple([bool_false, bool_false]);
    let diag = arena.union([tt, ff]);
    let rem_bb = arena.diff(bb, diag);
    let w_bb = find_witnesses(&mut arena, &interner, rem_bb, 3).unwrap();
    assert_eq!(w_bb.len(), 2);
    let formatted: Vec<String> = w_bb
        .iter()
        .map(|w| format_witness(&arena, &interner, w))
        .collect();
    assert!(formatted.contains(&"(false, true)".to_owned()));
    assert!(formatted.contains(&"(true, false)".to_owned()));

    // 5. Record subtraction: `{ x: int[0..=9], y: #a | #b } \ { x: int[0..=9], y: #a }`.
    let a_ty = arena.atom(a);
    let b_ty = arena.atom(b);
    let ab = arena.union([a_ty, b_ty]);
    let iv = arena.int_interval(Interval::from_i64(0, 9));
    let rec_full = arena.record([(x, iv), (y, ab)]);
    let rec_a = arena.record([(x, iv), (y, a_ty)]);
    let rem_rec = arena.diff(rec_full, rec_a);
    let rw = find_witness(&mut arena, &interner, rem_rec)
        .unwrap()
        .unwrap();
    assert_eq!(format_witness(&arena, &interner, &rw), "{ x: 0, y: #b }");

    // 6. Maranget per-alternative reachability on `((#a | #b), #a)` after `(#a, #a)`.
    let pair_ty = arena.tuple([ab, ab]);
    let mut pats = PatArena::new();
    let pa1 = pats.alloc(PatNode::Atom {
        name: a,
        payload: None,
    });
    let pa2 = pats.alloc(PatNode::Atom {
        name: a,
        payload: None,
    });
    let p_aa = pats.alloc(PatNode::Tuple(vec![pa1, pa2]));
    let pa3 = pats.alloc(PatNode::Atom {
        name: a,
        payload: None,
    });
    let pb1 = pats.alloc(PatNode::Atom {
        name: b,
        payload: None,
    });
    let p_or_ab = pats.alloc(PatNode::Or(vec![pa3, pb1]));
    let pa4 = pats.alloc(PatNode::Atom {
        name: a,
        payload: None,
    });
    let p_or_pair = pats.alloc(PatNode::Tuple(vec![p_or_ab, pa4]));
    let mut tr = MatchTracker::new(&mut arena, pair_ty).unwrap();
    assert!(
        tr.check_arm(&mut arena, &pats, 0, p_aa, false)
            .unwrap()
            .reachable
    );
    let snap = tr.snapshot(&mut arena);
    assert!(
        !MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, p_or_pair, p_or_ab, 0, ab)
            .unwrap()
    );
    assert!(
        MatchTracker::check_or_alt_reachable(&mut arena, &pats, &snap, p_or_pair, p_or_ab, 1, ab)
            .unwrap()
    );
}

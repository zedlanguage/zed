//! Targeted branch and accessor coverage tests for Slice 03 touched/new
//! modules in `zed-types` (`arena`, `dnf_scalar`, `empty_coll`, `empty_fn`,
//! `int_set*`, `print_sort`, `union_tracker`, `union_witness`).

use zed_domains::{Congruence, FiniteSet, FloatInterval64, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_types::int_set::{IntSpan, int_diff_is_empty, spans_contain};
use zed_types::{
    Carrier, FloatDomain, FloatKind, FloatSet, MatchTracker, RecordField, RecordType, TypeArena,
    TypeId, TypeNode, TypeRefusalKind, TypeWitness, build_ty_doc, find_witness, format_type,
    format_witness, is_disjoint, is_equiv, is_subtype, normalize_dnf,
};

fn dom_iv_cong(lo: i64, hi: i64, m: i64, r: i64) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::from_i64(lo, hi),
        Congruence::new(Int::from(m), Int::from(r)),
        None,
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

fn dom_set(vals: &[i64]) -> IntDomain {
    let dom = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements(
            vals.iter().copied().map(Int::from),
        )),
    );
    assert!(dom.is_some());
    dom.unwrap_or_else(IntDomain::top)
}

#[test]
fn arena_try_intern_and_int_set_index_edge_branches() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let tag = interner.intern("t");
    let f = interner.intern("x");

    // Exercise every collapse arm in TypeArena::try_intern.
    assert_eq!(
        arena
            .try_intern(TypeNode::Float(FloatDomain::F64(FloatInterval64::empty())))
            .unwrap(),
        arena.never
    );
    assert_eq!(
        arena
            .try_intern(TypeNode::AtomPayload {
                tag,
                payload: arena.never,
            })
            .unwrap(),
        arena.never
    );
    assert_eq!(
        arena.try_intern(TypeNode::Tuple(Box::new([]))).unwrap(),
        arena.unit
    );
    assert_eq!(
        arena
            .try_intern(TypeNode::Tuple(Box::new([arena.int_ty, arena.never])))
            .unwrap(),
        arena.never
    );
    assert_eq!(
        arena
            .try_intern(TypeNode::Record(RecordType {
                fields: Box::new([RecordField {
                    name: f,
                    ty: arena.never,
                }]),
                open: false,
            }))
            .unwrap(),
        arena.never
    );

    // Exercise spans_contain + IntSpan Ord/Hash directly.
    let s1 = IntSpan::from_interval(&Interval::from_i64(0, 5)).unwrap();
    let s2 = IntSpan::from_interval(&Interval::from_i64(10, 20)).unwrap();
    assert!(s1 < s2);
    assert!(spans_contain(&[s1.clone(), s2.clone()], &Int::from(15)));
    assert!(!spans_contain(&[s1, s2], &Int::from(7)));

    // Exercise finite_elems_covered pure-span advance & hit, SpanCongTree miss,
    // and coarser-negative singleton residual miss in int_set_cong / int_set_index.
    let pos_fin = dom_set(&[3, 18, 25]);
    let neg_sp1 = IntDomain::reduce(Interval::from_i64(0, 2), Congruence::top(), None).unwrap();
    let neg_sp2 = IntDomain::reduce(Interval::from_i64(15, 20), Congruence::top(), None).unwrap();
    let neg_c = dom_iv_cong(0, 30, 2, 0);
    assert!(!int_diff_is_empty(&[pos_fin], &[neg_sp1, neg_sp2, neg_c]).unwrap());
    // Coarser negative leaves singleton residual `4` uncovered.
    let pos_m4 = dom_iv_cong(0, 6, 4, 0);
    let neg_m2 = dom_iv_cong(0, 3, 2, 0);
    assert!(!int_diff_is_empty(&[pos_m4], &[neg_m2]).unwrap());
}

#[test]
fn empty_coll_empty_fn_and_dnf_scalar_edge_branches() {
    let mut arena = TypeArena::new();

    // empty_coll: Set pos_disj with pure-int miss, empty PureIntCoverIndex, upper == 0,
    // general neg fallback, and Array pos_disj failure.
    let i_neg = arena.int_interval(Interval::from_i64(-10, -5));
    let i0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let i10_15 = arena.int_interval(Interval::from_i64(10, 15));
    let i20_25 = arena.int_interval(Interval::from_i64(20, 25));

    let s_neg = arena.set(i_neg);
    let s0 = arena.set(i0_5);
    let s10 = arena.set(i10_15);
    let s20 = arena.set(i20_25);
    let s_str = arena.set(arena.str_ty);
    let s_any = arena.set(arena.any);

    let u_pos_ints = arena.union([s_neg, s0]);
    let u_neg_ints = arena.union([s10, s20]);
    assert_eq!(is_subtype(&arena, u_pos_ints, u_neg_ints), Ok(false));
    let u_pos_mix = arena.union([s0, s_str]);
    let s_bool = arena.set(arena.bool_ty);
    let u_neg_str = arena.union([s_str, s_bool]);
    assert_eq!(is_subtype(&arena, u_pos_mix, u_neg_str), Ok(false));
    let u_neg_gen = arena.union([s10, s_any]);
    assert_eq!(is_subtype(&arena, u_pos_ints, u_neg_gen), Ok(true));

    let a2 = arena.array_exact_len(arena.int_ty, 2);
    let a3 = arena.array_exact_len(arena.int_ty, 3);
    let a23 = arena.union([a2, a3]);
    assert_eq!(is_subtype(&arena, a23, a2), Ok(false));

    // empty_fn: 0-arity overloaded arrows cover `params_covered_by_union` empty-param arm.
    let f0_a = arena.func([], arena.int_ty);
    let f0_b = arena.func([], i0_5);
    let f0_inter = arena.inter([f0_a, f0_b]);
    assert_eq!(is_subtype(&arena, f0_inter, f0_a), Ok(true));

    // dnf_scalar: FloatSet::union + meet_domain_lists_sweep take_a active_b meet & b-exhausted.
    let fs = FloatSet::empty().union(FloatSet::full(FloatKind::F32));
    assert!(!fs.is_empty());
    let a_hi1 = arena.int_domain(dom_iv_cong(5, 15, 2, 0));
    let a_hi2 = arena.int_domain(dom_iv_cong(30, 40, 2, 0));
    let b_lo1 = arena.int_domain(dom_iv_cong(0, 10, 3, 0));
    let b_lo2 = arena.int_domain(dom_iv_cong(12, 14, 3, 0));
    let ua = arena.union([a_hi1, a_hi2]);
    let ub = arena.union([b_lo1, b_lo2]);
    let inter = arena.inter([ua, ub]);
    let exp = arena.int_set(FiniteSet::from_elements([Int::from(6), Int::from(12)]));
    assert_eq!(is_subtype(&arena, inter, exp), Ok(true));
    assert_eq!(is_subtype(&arena, exp, inter), Ok(true));
}

#[test]
fn print_sort_union_tracker_and_union_witness_complete_coverage() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let tag_a = interner.intern("a");
    let tag_b = interner.intern("b");
    let k_field = interner.intern("kind");
    let v_field = interner.intern("val");

    // print_sort: prefix ordering (`Less`/`Greater`/`Equal`), empty Group, Text vs Text,
    // invalid TypeId, raw Union with Never/Any/Unit.
    let t_short = arena.tuple([arena.int_ty]);
    let t_long = arena.tuple([arena.int_ty, arena.int_ty]);
    let r_empty = arena.closed_record([]);
    let r_one = arena.closed_record([(k_field, arena.int_ty)]);
    let r_two = arena.closed_record([(k_field, arena.int_ty), (v_field, arena.bool_ty)]);
    let p_any = arena.atom_any_payload(tag_a);
    let p_int = arena.atom_payload(tag_a, arena.int_ty);
    let p_bool = arena.atom_payload(tag_a, arena.bool_ty);
    let f0_i = arena.func([], arena.int_ty);
    let f0_b = arena.func([], arena.bool_ty);
    let at_a_d = arena.atom(tag_a);
    let at_b_d = arena.atom(tag_b);
    let d1 = arena.diff(arena.any_atom, at_a_d);
    let d2 = arena.diff(d1, at_b_d);
    let raw_u = arena.intern(TypeNode::Union(Box::new([
        t_long,
        t_short,
        t_short,
        r_two,
        r_empty,
        arena.any_struct,
        r_one,
        f0_i,
        f0_b,
        d2,
        d1,
        p_int,
        p_any,
        p_bool,
        arena.never,
        arena.any,
        arena.unit,
        arena.unit,
        TypeId(999_999),
    ])));
    let rendered = format_type(&arena, &interner, raw_u);
    assert!(rendered.contains("(int,)"));
    assert!(rendered.contains("(int, int)"));
    let _doc = build_ty_doc(&arena, &interner, raw_u);

    // union_tracker: exercise remaining_type, fast_record_variants, fast_scalar_carrier.
    let at_a = arena.atom(tag_a);
    let at_b = arena.atom(tag_b);
    let at_c = arena.atom(interner.intern("c"));
    let at_d = arena.atom(interner.intern("d"));
    let atom_u = arena.union([at_a, at_b]);
    let tr_atom = MatchTracker::new(&mut arena, atom_u).unwrap();
    let snap = tr_atom.snapshot(&mut arena);
    assert_eq!(snap.remaining_type(), atom_u);
    assert_eq!(tr_atom.fast_scalar_carrier(), Some(Carrier::Atom));
    assert!(tr_atom.fast_record_variants().is_none());

    let int_ty = arena.int_ty;
    let tr_int = MatchTracker::new(&mut arena, int_ty).unwrap();
    assert_eq!(tr_int.fast_scalar_carrier(), Some(Carrier::Int));

    let f64_ty = arena.f64_ty;
    let tr_f64 = MatchTracker::new(&mut arena, f64_ty).unwrap();
    assert_eq!(tr_f64.fast_scalar_carrier(), Some(Carrier::F64));

    let ra = arena.record([(k_field, at_a), (v_field, int_ty)]);
    let rb = arena.record([(k_field, at_b), (v_field, arena.bool_ty)]);
    let rc = arena.record([(k_field, at_c), (v_field, arena.str_ty)]);
    let rd = arena.record([(k_field, at_d), (v_field, arena.unit)]);
    let rec_u = arena.union([ra, rb, rc, rd]);
    let tr_rec = MatchTracker::new(&mut arena, rec_u).unwrap();
    assert!(tr_rec.fast_record_variants().is_some());
    assert!(tr_rec.fast_scalar_carrier().is_none());

    // union_witness: Clone + PartialEq + format_witness across ALL 13 TypeWitness variants.
    let all = TypeWitness::Tuple(vec![
        TypeWitness::Unit,
        TypeWitness::Bool(true),
        TypeWitness::Int(Int::from(7)),
        TypeWitness::Rat(Rat::from_int(Int::from(3))),
        TypeWitness::Float {
            kind: FloatKind::F64,
            text: "2.5".to_owned(),
        },
        TypeWitness::Str("hi".to_owned()),
        TypeWitness::Bytes,
        TypeWitness::Atom {
            name: tag_a,
            payload: None,
        },
        TypeWitness::Atom {
            name: tag_a,
            payload: Some(Box::new(TypeWitness::Unit)),
        },
        TypeWitness::AnyAtom,
        TypeWitness::Record(vec![(k_field, TypeWitness::Bool(false))]),
        TypeWitness::AnyRecord,
        TypeWitness::TypedWild(int_ty),
    ]);
    assert_eq!(all.clone(), all);
    assert_ne!(
        TypeWitness::Atom {
            name: tag_a,
            payload: None,
        },
        TypeWitness::Atom {
            name: tag_a,
            payload: Some(Box::new(TypeWitness::Unit)),
        }
    );
    assert_ne!(
        TypeWitness::Record(vec![(k_field, TypeWitness::Unit)]),
        TypeWitness::Record(vec![(v_field, TypeWitness::Unit)])
    );
    assert_eq!(
        format_witness(&arena, &interner, &TypeWitness::Str("ok".to_owned())),
        "\"ok\""
    );
}

#[test]
fn verifier_round1_monotonicity_overflow_and_sweep_regressions() {
    // 1. Subtyping monotonicity in empty_map (`schedule_map_clause`): widening supertype
    //    with a non-never-guarantee morphism must NEVER drop `rep_guar_never`.
    let mut arena = TypeArena::new();
    let k1 = arena.int_interval(Interval::from_i64(200, 300));
    let k2 = arena.int_interval(Interval::from_i64(0, 100));
    let p1 = arena.map(k1, arena.never);
    let p2 = arena.map(k2, arena.int_ty);
    let n1 = p2;
    let n2 = arena.morphism(arena.int_ty, arena.int_ty, false);
    let sub = arena.union([p1, p2]);
    let sup_wide = arena.union([n1, n2]);
    assert_eq!(is_subtype(&arena, sub, n1), Ok(true));
    assert_eq!(is_subtype(&arena, sub, sup_wide), Ok(true));

    // 2. Capacity-overflow refusal across is_equiv, is_disjoint, normalize_dnf,
    //    find_witness, and MatchTracker::new (no unsound Ok(true)/Ok(None) bypasses).
    let mut interner = Interner::new();
    let mut small = TypeArena::with_max_nodes(16);
    let t_a = small.intern(TypeNode::Atom(interner.intern("ov_a")));
    let t_b = small.intern(TypeNode::Atom(interner.intern("ov_b")));
    assert_eq!(t_a, small.never);
    assert_eq!(t_b, small.never);
    assert_eq!(
        is_equiv(&small, t_a, t_b).unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );
    assert_eq!(
        is_disjoint(&small, t_a, small.int_ty).unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );
    assert_eq!(
        normalize_dnf(&small, t_a).unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );
    assert_eq!(
        find_witness(&mut small, &interner, t_a).unwrap_err().kind,
        TypeRefusalKind::CapacityOverflow
    );
    assert_eq!(
        MatchTracker::new(&mut small, t_a).err().unwrap().kind,
        TypeRefusalKind::CapacityOverflow
    );

    // 3. Alternating disjoint partial-congruence blocks (BTreeSet active-set sweep).
    let pos = vec![dom_iv_cong(0, 79, 2, 0)];
    let mut neg = Vec::new();
    for i in 0..4 {
        let base = i * 20;
        neg.push(dom_iv_cong(base, base + 9, 4, 0));
        neg.push(dom_iv_cong(base, base + 9, 4, 2));
        neg.push(dom_iv_cong(base + 10, base + 19, 6, 0));
        neg.push(dom_iv_cong(base + 10, base + 19, 6, 2));
        neg.push(dom_iv_cong(base + 10, base + 19, 6, 4));
    }
    assert!(int_diff_is_empty(&pos, &neg).unwrap());
    // Dropping one odd-block class exposes an uncovered element -> Ok(false).
    neg.pop();
    assert!(!int_diff_is_empty(&pos, &neg).unwrap());
}

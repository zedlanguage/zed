//! Non-vacuous soundness, polarity, compact graph-backed mutual-SCC lowering,
//! coinductive subsumption, and structural polynomial boundary regression tests.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::{
    Carrier, FloatKind, KeyValidity, MuError, SubtypeChecker, TypeArena, TypeId, TypeNode,
    TypeRefusalKind, ValueRepr, format_type, has_negative_recursive_occurrence, is_disjoint,
    is_empty, is_equiv, is_finite_collection, is_fold_eligible, is_subtype, is_valid_key_type,
    unfold_mu, validate_mu, validate_mu_group,
};

fn build_list(arena: &mut TypeArena, interner: &mut Interner, elem: TypeId) -> TypeId {
    let nil = arena.atom(interner.intern("nil"));
    let cons = interner.intern("cons");
    let x0 = arena.mu_var(0);
    let pair = arena.tuple([elem, x0]);
    let c = arena.atom_payload(cons, pair);
    let body = arena.union([nil, c]);
    let res = arena.mu(Some(interner.intern("List")), body);
    assert!(res.is_ok(), "List mu must succeed: {res:?}");
    res.unwrap_or(arena.never)
}

fn build_hit_last_mod_cycle(
    arena: &mut TypeArena,
    interner: &mut Interner,
    period: usize,
) -> TypeId {
    let nil = arena.atom(interner.intern("nil"));
    let cons = interner.intern("cons");
    let int_ty = arena.int_ty;
    let mut defs = Vec::with_capacity(period);
    for i in 0..period {
        let next = arena.mu_var(((i + 1) % period) as u32);
        let pair = arena.tuple([int_ty, next]);
        let step = arena.atom_payload(cons, pair);
        let body = if i + 1 == period {
            arena.union([nil, step])
        } else {
            step
        };
        defs.push((None, body));
    }
    let res = arena.mu_group(&defs);
    assert!(res.is_ok(), "cyclic language must lower: {res:?}");
    res.map_or(arena.never, |v| v[0])
}

#[test]
fn mu_admissibility_rejects_contravariant_meet_and_finite_morphism() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let any_ty = arena.any;
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let wrap = interner.intern("wrap");
    let f_sym = interner.intern("f");
    let atom_a = arena.atom(ta);
    let atom_b = arena.atom(tb);

    // 1. Russell paradox: `type P = (P -> #a) & (P -> #b)`.
    let fn_a = arena.func([x0], atom_a);
    let fn_b = arena.func([x0], atom_b);
    let russell = arena.inter([fn_a, fn_b]);
    assert!(matches!(
        arena.mu(None, russell),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 2. Multi-arg arrow intersection: `((P, int) -> #a) & ((P, int) -> #b)`.
    let fn2_a = arena.func([x0, int_ty], atom_a);
    let fn2_b = arena.func([x0, int_ty], atom_b);
    let russell_2arg = arena.inter([fn2_a, fn2_b]);
    assert!(matches!(
        validate_mu(&arena, russell_2arg),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 3. Asymmetric arrow meet & difference: `(P -> #a) & (any -> #b)` and `(P -> #a) \ (any -> #a)`.
    let any_b = arena.func([any_ty], atom_b);
    let any_a = arena.func([any_ty], atom_a);
    let asym_inter = arena.inter([fn_a, any_b]);
    let fn_diff = arena.diff(fn_a, any_a);
    assert!(matches!(
        validate_mu(&arena, asym_inter),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));
    assert!(matches!(
        validate_mu(&arena, fn_diff),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 4. Nested containers inside meet: `(P -> #a, int) & (P -> #b, int)` and records.
    let tup_a = arena.tuple([fn_a, int_ty]);
    let tup_b = arena.tuple([fn_b, int_ty]);
    let tup_meet = arena.inter([tup_a, tup_b]);
    let rec_a = arena.record([(f_sym, fn_a)]);
    let rec_b = arena.record([(f_sym, fn_b)]);
    let rec_meet = arena.inter([rec_a, rec_b]);
    assert!(matches!(
        validate_mu(&arena, tup_meet),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));
    assert!(matches!(
        validate_mu(&arena, rec_meet),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 5. Morphism guarantee under meet/diff and `finite: true` with recursive guarantee.
    let m_a = arena.bounded_morphism(x0, any_ty, atom_a, false);
    let m_b = arena.bounded_morphism(x0, any_ty, atom_b, false);
    let m_any_a = arena.bounded_morphism(any_ty, any_ty, atom_a, false);
    let m_meet = arena.inter([m_a, m_b]);
    let m_diff = arena.diff(m_a, m_any_a);
    let m_fin = arena.bounded_morphism(x0, x0, int_ty, true);
    assert!(matches!(
        validate_mu(&arena, m_meet),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));
    assert!(matches!(
        validate_mu(&arena, m_diff),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));
    assert!(matches!(
        validate_mu(&arena, m_fin),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 6. Mutual Russell paradox: `A = (B -> #a) & (B -> #b); B = #wrap(A)`.
    let b_fn_a = arena.func([x1], atom_a);
    let b_fn_b = arena.func([x1], atom_b);
    let a_body = arena.inter([b_fn_a, b_fn_b]);
    let b_body = arena.atom_payload(wrap, x0);
    assert!(matches!(
        validate_mu_group(&arena, &[(None, a_body), (None, b_body)]),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 7. Positive controls remain admitted.
    let loop_body = arena.func([x0], int_ty);
    assert!(arena.mu(None, loop_body).is_ok());
    let ax = arena.atom_payload(ta, x0);
    let not_b = arena.neg(atom_b);
    let pos_inter = arena.inter([ax, not_b]);
    let pos_diff = arena.diff(ax, atom_b);
    let cov_fn1 = arena.func([int_ty], x0);
    let cov_fn2 = arena.func([bool_ty], x0);
    let cov_meet = arena.inter([cov_fn1, cov_fn2]);
    let m_open = arena.bounded_morphism(x0, any_ty, int_ty, false);
    assert!(arena.mu(None, pos_inter).is_ok());
    assert!(arena.mu(None, pos_diff).is_ok());
    assert!(arena.mu(None, cov_meet).is_ok());
    assert!(arena.mu(None, m_open).is_ok());
}

#[test]
fn raw_russell_mu_polarity_refusal_and_memo_soundness() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let tc = interner.intern("c");
    let wrap = interner.intern("wrap");
    let cons = interner.intern("cons");
    let atom_a = arena.atom(ta);
    let atom_b = arena.atom(tb);
    let atom_c = arena.atom(tc);

    // 1. Raw unvalidated Russell paradox `P = (P -> #a) & (P -> #b)`.
    let fn_a = arena.func([x0], atom_a);
    let fn_b = arena.func([x0], atom_b);
    let russell_body = arena.inter([fn_a, fn_b]);
    let p_raw = arena.intern(TypeNode::Mu {
        name: None,
        body: russell_body,
    });
    let p_unfolded = unfold_mu(&mut arena, p_raw).unwrap();
    let err_p = is_empty(&arena, p_raw).unwrap_err();
    let err_u = is_empty(&arena, p_unfolded).unwrap_err();
    assert_eq!(err_p.kind, TypeRefusalKind::RecursiveBudgetExceeded);
    assert_eq!(err_u.kind, TypeRefusalKind::RecursiveBudgetExceeded);

    // 2. Three-arrow pairwise-compatible but 3-way-empty codomain intersection
    //    exercises `AllRetEmpty` -> `params_all_overlap_goal` polarity tracking!
    let r1 = arena.int_interval(Interval::from_i64(0, 5));
    let r2 = arena.int_interval(Interval::from_i64(3, 10));
    let r3 = arena.int_interval(Interval::from_i64(6, 15));
    let f1 = arena.func([x0], r1);
    let f2 = arena.func([x0], r2);
    let f3 = arena.func([x0], r3);
    let body_3 = arena.inter([f1, f2, f3]);
    let p3_raw = arena.intern(TypeNode::Mu {
        name: None,
        body: body_3,
    });
    let p3_unfolded = unfold_mu(&mut arena, p3_raw).unwrap();
    assert_eq!(
        is_empty(&arena, p3_raw).unwrap_err().kind,
        TypeRefusalKind::RecursiveBudgetExceeded
    );
    assert_eq!(
        is_empty(&arena, p3_unfolded).unwrap_err().kind,
        TypeRefusalKind::RecursiveBudgetExceeded
    );

    // 3. Negative-arrow domain-cover and active-disjointness paths with raw Russell domain.
    let ab_union = arena.union([atom_a, atom_b]);
    let f_ab = arena.func([x0], ab_union);
    let f_int = arena.func([x0], int_ty);
    let f_c = arena.func([x0], atom_c);
    let inter_ab_int = arena.inter([f_ab, f_int]);
    let neg_cover_body = arena.diff(inter_ab_int, f_c);
    let neg_cover_raw = arena.intern(TypeNode::Mu {
        name: None,
        body: neg_cover_body,
    });
    let neg_cov_u = unfold_mu(&mut arena, neg_cover_raw).unwrap();
    assert!(is_empty(&arena, neg_cover_raw).is_err());
    assert!(is_empty(&arena, neg_cov_u).is_err());

    let f_i1 = arena.func([x0], r1);
    let f_i2 = arena.func([x0], r2);
    let f_int_int = arena.func([int_ty], int_ty);
    let inter_i1_i2 = arena.inter([f_i1, f_i2]);
    let neg_disj_body = arena.diff(inter_i1_i2, f_int_int);
    let neg_disj_raw = arena.intern(TypeNode::Mu {
        name: None,
        body: neg_disj_body,
    });
    assert!(is_empty(&arena, neg_disj_raw).is_err());

    // 4. Nested outer closure-cycle `false` dependency under a `val == true` child:
    //    `T = (#a(W), #cons(int, T))`, `W = (#wrap((int) -> T), #cons(int, W))`.
    let w_fn = arena.func([int_ty], x0);
    let w_wrap = arena.atom_payload(wrap, w_fn);
    let w_pair = arena.tuple([int_ty, x1]);
    let w_cons = arena.atom_payload(cons, w_pair);
    let w_body = arena.tuple([w_wrap, w_cons]);
    let t_a = arena.atom_payload(ta, x1);
    let t_pair = arena.tuple([int_ty, x0]);
    let t_cons = arena.atom_payload(cons, t_pair);
    let t_body = arena.tuple([t_a, t_cons]);
    let tw = arena.mu_group(&[(None, t_body), (None, w_body)]).unwrap();
    let mut tw_checker = SubtypeChecker::new(&arena);
    assert!(tw_checker.is_empty(tw[0]).unwrap());
    assert!(tw_checker.is_empty(tw[1]).unwrap());

    // 5. Positive control: overloaded arrows over provably empty inductive domains
    //    `((EmptyA -> #a) & (EmptyB -> #b))` are inhabited (vacuously total on empty domain).
    let ea_body = arena.atom_payload(ta, x0);
    let eb_body = arena.atom_payload(tb, x0);
    let empty_a = arena.mu(None, ea_body).unwrap();
    let empty_b = arena.mu(None, eb_body).unwrap();
    let fa_empty = arena.func([empty_a], atom_a);
    let fb_empty = arena.func([empty_b], atom_b);
    let ok_over = arena.inter([fa_empty, fb_empty]);
    let list = build_list(&mut arena, &mut interner, int_ty);
    let mut checker = SubtypeChecker::new(&arena);
    assert!(checker.is_empty(p_raw).is_err());
    assert!(checker.is_empty(p_unfolded).is_err());
    assert!(!checker.is_empty(ok_over).unwrap());
    assert!(!checker.is_empty(list).unwrap());
    assert!(checker.is_empty(empty_a).unwrap());
}

#[test]
fn dense_and_sparse_mutual_scc_semantics_printing_and_analysis() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let nil = arena.atom(interner.intern("nil"));

    // 1. Inhabited 14-type dense regular mutual clique.
    let m = 14usize;
    let mut dense_defs = Vec::with_capacity(m);
    for i in 0..m {
        let name = interner.intern(&format!("D{i}"));
        let tag = interner.intern(&format!("d{i}"));
        let v0 = arena.mu_var(i as u32);
        let v1 = arena.mu_var(((i + 1) % m) as u32);
        let v2 = arena.mu_var(((i + 2) % m) as u32);
        let v3 = arena.mu_var(((i + 3) % m) as u32);
        let tup = arena.tuple([v0, v1, v2, v3]);
        let step = arena.atom_payload(tag, tup);
        let body = arena.union([nil, step]);
        dense_defs.push((Some(name), body));
    }
    let before = arena.len();
    let dense = arena.mu_group(&dense_defs).unwrap();
    let added = arena.len().saturating_sub(before);
    assert_eq!(dense.len(), m);
    assert!(added < 100, "expected O(|G|) node growth, got {added}");
    for &id in &dense {
        assert!(!is_empty(&arena, id).unwrap());
        assert!(!has_negative_recursive_occurrence(&arena, id));
        assert!(is_fold_eligible(&arena, id));
        assert_eq!(is_valid_key_type(&arena, id), KeyValidity::Valid);
        assert!(is_finite_collection(&arena, id));
        assert_eq!(arena.classify_repr(id), ValueRepr::Mixed);
    }
    let d0_unfolded = unfold_mu(&mut arena, dense[0]).unwrap();
    assert!(is_equiv(&arena, dense[0], d0_unfolded).unwrap());

    // Canonical deduplication: identical `mu_group` call returns exact same TypeIds & 0 new nodes.
    let after_first = arena.len();
    let dense_again = arena.mu_group(&dense_defs).unwrap();
    assert_eq!(dense, dense_again);
    assert_eq!(arena.len(), after_first);

    // Allocation-order-independent canonical formatting for dense mutual SCC.
    let mut arena2 = TypeArena::new();
    let _noise = arena2.tuple([arena2.str_ty, arena2.bool_ty, arena2.f64_ty]);
    let nil2 = arena2.atom(interner.intern("nil"));
    let mut dense_defs2 = Vec::with_capacity(m);
    for i in 0..m {
        let name = interner.intern(&format!("D{i}"));
        let tag = interner.intern(&format!("d{i}"));
        let v0 = arena2.mu_var(i as u32);
        let v1 = arena2.mu_var(((i + 1) % m) as u32);
        let v2 = arena2.mu_var(((i + 2) % m) as u32);
        let v3 = arena2.mu_var(((i + 3) % m) as u32);
        let tup = arena2.tuple([v0, v1, v2, v3]);
        let step = arena2.atom_payload(tag, tup);
        let body = arena2.union([nil2, step]);
        dense_defs2.push((Some(name), body));
    }
    let dense2 = arena2.mu_group(&dense_defs2).unwrap();
    let s1 = format_type(&arena, &interner, dense[0]);
    let s2 = format_type(&arena2, &interner, dense2[0]);
    assert_eq!(s1, s2);
    assert!(s1.starts_with("mu D0. "));
    assert!(s1.contains(" where { D1 = "));
    let su = format_type(&arena, &interner, d0_unfolded);
    assert!(su.contains("mu D0. "));

    // 2. 100-type sparse mutual cycle <: List(int), pairwise disjoint, unroll-equivalent.
    let int_ty = arena.int_ty;
    let list = build_list(&mut arena, &mut interner, int_ty);
    let cons = interner.intern("cons");
    let mut cyc_defs = Vec::with_capacity(100);
    for i in 0..100usize {
        let next = arena.mu_var(((i + 1) % 100) as u32);
        let pair = arena.tuple([int_ty, next]);
        let step = arena.atom_payload(cons, pair);
        let body = if i == 0 {
            arena.union([nil, step])
        } else {
            step
        };
        cyc_defs.push((None, body));
    }
    let cyc = arena.mu_group(&cyc_defs).unwrap();
    assert!(is_subtype(&arena, cyc[0], list).unwrap());
    assert!(!is_subtype(&arena, list, cyc[0]).unwrap());
    assert!(is_disjoint(&arena, cyc[0], cyc[1]).unwrap());
    let cyc0_u = unfold_mu(&mut arena, cyc[0]).unwrap();
    assert!(is_equiv(&arena, cyc[0], cyc0_u).unwrap());
}

#[test]
fn mutual_scc_unguarded_edges_nesting_analysis_and_remaps() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let str_ty = arena.str_ty;
    let f64_ty = arena.f64_ty;
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let x2 = arena.mu_var(2);
    let x3 = arena.mu_var(3);
    let x4 = arena.mu_var(4);
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let cons = interner.intern("cons");

    // 1. Unguarded intra-SCC edge: `A = B | int; B = bool | #cons(int, A)`.
    let cons_pair = arena.tuple([int_ty, x0]);
    let cons_a = arena.atom_payload(cons, cons_pair);
    let b_body = arena.union([bool_ty, cons_a]);
    let a_body = arena.union([x1, int_ty]);
    let ab = arena.mu_group(&[(None, a_body), (None, b_body)]).unwrap();
    assert_eq!(
        arena.carriers(ab[1]),
        Carrier::Bool.mask().union(Carrier::Atom.mask())
    );
    assert_eq!(arena.full_carriers(ab[1]), Carrier::Bool.mask());
    assert_eq!(
        arena.carriers(ab[0]),
        Carrier::Int
            .mask()
            .union(Carrier::Bool.mask())
            .union(Carrier::Atom.mask())
    );
    assert_eq!(
        arena.full_carriers(ab[0]),
        Carrier::Int.mask().union(Carrier::Bool.mask())
    );
    assert!(is_subtype(&arena, ab[1], ab[0]).unwrap());
    assert!(!is_subtype(&arena, ab[0], ab[1]).unwrap());
    assert!(is_subtype(&arena, int_ty, ab[0]).unwrap());
    assert!(!is_subtype(&arena, int_ty, ab[1]).unwrap());

    // Embed closed SCC member `ab[1]` unguarded in an outer `Mu`: `Outer = ab[1] | #a(Outer)`
    // MUST preserve exact carriers (`Bool | Atom`, NOT `Int`)!
    let a_x0 = arena.atom_payload(ta, x0);
    let outer_body = arena.union([ab[1], a_x0]);
    let outer_mu = arena.mu(None, outer_body).unwrap();
    assert!(!arena.carriers(outer_mu).contains(Carrier::Int));
    assert!(arena.carriers(outer_mu).contains(Carrier::Bool));

    // 2. Negative occurrence & fold eligibility & key validity across mutual SCCs.
    let neg_a = arena.func([x1], int_ty);
    let neg_b = arena.atom_payload(tb, x0);
    let neg_scc = arena.mu_group(&[(None, neg_a), (None, neg_b)]).unwrap();
    assert!(has_negative_recursive_occurrence(&arena, neg_scc[0]));
    assert!(has_negative_recursive_occurrence(&arena, neg_scc[1]));
    assert!(!is_fold_eligible(&arena, neg_scc[0]));
    assert!(!is_fold_eligible(&arena, neg_scc[1]));
    assert_eq!(
        is_valid_key_type(&arena, neg_scc[0]),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&arena, neg_scc[0]));

    // Float inside one member taints key validity for the whole SCC.
    let flt_pair = arena.tuple([f64_ty, x1]);
    let flt_a = arena.atom_payload(ta, flt_pair);
    let flt_b = arena.atom_payload(tb, x0);
    let flt_scc = arena.mu_group(&[(None, flt_a), (None, flt_b)]).unwrap();
    assert_eq!(
        is_valid_key_type(&arena, flt_scc[1]),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    assert!(is_fold_eligible(&arena, flt_scc[0]));

    // Open `Neg` inside raw `Mu` exercises `compute_mu_carriers_with_vars` `Step::Neg`.
    let neg_open = arena.neg(a_x0);
    let raw_neg_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: neg_open,
    });
    assert!(arena.carriers(raw_neg_mu).contains(Carrier::Int));

    // 3. Dense local remap (`defs.len() <= 2 * scc.len()`) AND sparse local remap
    //    (`defs.len() > 2 * scc.len()`) + 3-way duplicate binder disambiguation (`T`, `T_1`, `T_2`).
    let dup_sym = interner.intern("T");
    let d1 = arena.atom_payload(ta, x2);
    let d2_pair = arena.tuple([x3, x0]);
    let d2 = arena.atom_payload(tb, d2_pair);
    let d3 = arena.atom_payload(cons, x1);
    let dense_remap = arena
        .mu_group(&[
            (None, int_ty),
            (Some(dup_sym), d1),
            (Some(dup_sym), d2),
            (Some(dup_sym), d3),
        ])
        .unwrap();
    let fmt_dup = format_type(&arena, &interner, dense_remap[1]);
    assert!(fmt_dup.contains("mu T. "));
    assert!(fmt_dup.contains("T_1 = "));
    assert!(fmt_dup.contains("T_2 = "));

    let s3 = arena.atom_payload(ta, x4);
    let s4_pair = arena.tuple([x3, x0]);
    let s4 = arena.atom_payload(tb, s4_pair);
    let sparse_remap = arena
        .mu_group(&[
            (None, int_ty),
            (None, bool_ty),
            (None, str_ty),
            (None, s3),
            (None, s4),
        ])
        .unwrap();
    assert!(!is_empty(&arena, sparse_remap[3]).is_err());

    let both = arena.union([dense_remap[1], dense_remap[2]]);
    let fmt_both = format_type(&arena, &interner, both);
    assert!(fmt_both.contains(" | "));
}

#[test]
fn coinductive_subsumption_and_structural_multi_mu_refusals() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let end = arena.atom(interner.intern("end"));
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let x2 = arena.mu_var(2);
    let x3 = arena.mu_var(3);

    // 1. Active `Subtype` subsumption on nondeterministic NFA accepting Σ*:
    //    `All = #end | #a(All) | #b(All)`
    //    `N0 = #end | #a(N0) | #a(N1) | #b(N0); N1 = #a(N0)`
    let a_x0 = arena.atom_payload(ta, x0);
    let b_x0 = arena.atom_payload(tb, x0);
    let a_x1 = arena.atom_payload(ta, x1);
    let all_body = arena.union([end, a_x0, b_x0]);
    let all_ty = arena.mu(None, all_body).unwrap();
    let n0_body = arena.union([end, a_x0, a_x1, b_x0]);
    let nfa = arena.mu_group(&[(None, n0_body), (None, a_x0)]).unwrap();
    assert!(is_subtype(&arena, all_ty, nfa[0]).unwrap());

    // Negative control: dropping `#end` from `N0` makes `All <: N0` strictly false.
    let bad_n0 = arena.union([a_x0, a_x1, b_x0]);
    let bad_nfa = arena.mu_group(&[(None, bad_n0), (None, a_x0)]).unwrap();
    assert!(!is_subtype(&arena, all_ty, bad_nfa[0]).unwrap());

    // 2. Active `ConjDiff`-by-`ConjDiff` subsumption (4-state true mutual SCC so
    //    no state hash-conses to `all_ty`):
    //    `Q0 = #end | #a(Q1) | #a(Q2) | #b(Q0)`
    //    `Q1 = #end | #a(Q1) | #a(Q2) | #a(Q3) | #b(Q2)`
    //    `Q2 = #end | #a(Q2) | #b(Q1)`
    //    `Q3 = #end | #b(Q0)`
    //    Depth 1: `[All] \ [Q1, Q2]`; Depth 2 on `#a`: `[All] \ [Q1, Q2, Q3]` -> subsumed!
    let a_x2 = arena.atom_payload(ta, x2);
    let a_x3 = arena.atom_payload(ta, x3);
    let b_x1 = arena.atom_payload(tb, x1);
    let b_x2 = arena.atom_payload(tb, x2);
    let q0 = arena.union([end, a_x1, a_x2, b_x0]);
    let q1 = arena.union([end, a_x1, a_x2, a_x3, b_x2]);
    let q2 = arena.union([end, a_x2, b_x1]);
    let q3 = arena.union([end, b_x0]);
    let q_nfa = arena
        .mu_group(&[(None, q0), (None, q1), (None, q2), (None, q3)])
        .unwrap();
    assert!(is_subtype(&arena, all_ty, q_nfa[0]).unwrap());

    // 3. Active `Empty(p)` subsumption on recursive self-intersection `A = #a(A & All)`.
    let inter_x0_all = arena.inter([x0, all_ty]);
    let empty_sub_body = arena.atom_payload(ta, inter_x0_all);
    let empty_sub_mu = arena.mu(None, empty_sub_body).unwrap();
    assert!(is_empty(&arena, empty_sub_mu).unwrap());

    // 4. Deterministic invariant 3-way cover (`List <: M0 | M1 | M2` & `EvenList <: M0 | M1 | M2`).
    let nil = arena.atom(interner.intern("nil"));
    let cons = interner.intern("cons");
    let list = build_list(&mut arena, &mut interner, int_ty);
    let p_x1 = arena.tuple([int_ty, x1]);
    let p_x2 = arena.tuple([int_ty, x2]);
    let p_x0 = arena.tuple([int_ty, x0]);
    let c_x1 = arena.atom_payload(cons, p_x1);
    let c_x2 = arena.atom_payload(cons, p_x2);
    let c_x0 = arena.atom_payload(cons, p_x0);
    let m0 = arena.union([nil, c_x1]);
    let mod3 = arena
        .mu_group(&[(None, m0), (None, c_x2), (None, c_x0)])
        .unwrap();
    let mod3_all = arena.union(mod3);
    assert!(is_equiv(&arena, list, mod3_all).unwrap());

    let eo = arena.mu_group(&[(None, m0), (None, c_x0)]).unwrap();
    assert!(is_subtype(&arena, eo[0], mod3_all).unwrap());

    // 5. Structural refusal on 3-way moving positive intersection `H2 & H3 & H5 == ∅`
    //    (lengths ≡ p - 1 (mod p), first common witness at length 29, steps cleanly to depth 2).
    let h2 = build_hit_last_mod_cycle(&mut arena, &mut interner, 2);
    let h3 = build_hit_last_mod_cycle(&mut arena, &mut interner, 3);
    let h5 = build_hit_last_mod_cycle(&mut arena, &mut interner, 5);
    let inter3 = arena.inter([h2, h3, h5]);
    assert_eq!(
        is_empty(&arena, inter3).unwrap_err().kind,
        TypeRefusalKind::CompoundDnfCrossProduct
    );

    // 6. Structural refusal on `2 x 2` moving recursive Boolean product `(H2 & H3) <: (H5 | H7)`.
    let h7 = build_hit_last_mod_cycle(&mut arena, &mut interner, 7);
    let lhs_2 = arena.inter([h2, h3]);
    let rhs_2 = arena.union([h5, h7]);
    assert_eq!(
        is_subtype(&arena, lhs_2, rhs_2).unwrap_err().kind,
        TypeRefusalKind::CompoundDnfCrossProduct
    );
}

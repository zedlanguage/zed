//! Unit & integration tests for `R4-02a/mu-types`: constructors, admissibility
//! negative controls (contractivity, regularity, monotone-in-emptiness),
//! de Bruijn shifting/substitution/unfolding, exact carrier masks, Perceus
//! `ValueRepr`, negative-occurrence & `.fold` analyses, canonical `TyDoc`
//! printing, and record/atom/union/witness operations on recursive types.

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_types::{
    Carrier, KeyValidity, LookupOutcome, MissAtomKind, MuError, RecursiveApp, RecursiveParamDef,
    TypeArena, TypeId, TypeNode, TypeRefusalKind, TypeWitness, ValueRepr, atom_tags,
    classify_lookup, extract_atoms, find_witness, format_type, has_negative_recursive_occurrence,
    is_disjoint, is_finite_collection, is_finite_type, is_fold_eligible, is_valid_key_type,
    narrow_union_type, project_atom_payload, project_record_field, record_field_type,
    record_fields, record_with_field, shift_mu_vars, substitute_mu_var, unfold_head, unfold_mu,
    validate_mu, validate_mu_group, validate_regular_def, validate_regular_group, without_atom_tag,
    without_atoms,
};

fn build_int_list(arena: &mut TypeArena, interner: &mut Interner, name: Option<&str>) -> TypeId {
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let x = arena.mu_var(0);
    let nil_ty = arena.atom(nil);
    let pair = arena.tuple([arena.int_ty, x]);
    let cons_ty = arena.atom_payload(cons, pair);
    let body = arena.union([nil_ty, cons_ty]);
    let sym = name.map(|s| interner.intern(s));
    let res = arena.mu(sym, body);
    assert!(res.is_ok(), "valid List mu type: {res:?}");
    res.unwrap_or(arena.never)
}

#[test]
fn contractivity_negative_controls_reject_all_unguarded_forms() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let nil = arena.atom(interner.intern("nil"));
    let zero = arena.atom(interner.intern("zero"));

    // 1. Direct self-loop `mu X. X`.
    assert!(matches!(
        arena.mu(None, x0),
        Err(MuError::NonContractive { .. })
    ));
    // 2. Unguarded union `mu X. X | int`.
    let u = arena.union([x0, arena.int_ty]);
    assert!(matches!(
        arena.mu(None, u),
        Err(MuError::NonContractive { .. })
    ));
    // 3. Unguarded intersection `mu X. X & int`.
    let inter = arena.inter([x0, arena.int_ty]);
    assert!(matches!(
        arena.mu(None, inter),
        Err(MuError::NonContractive { .. })
    ));
    // 4. Unguarded negation `mu X. !X`.
    let neg_x = arena.neg(x0);
    assert!(matches!(
        arena.mu(None, neg_x),
        Err(MuError::NonContractive { .. })
    ));
    // 5. Unguarded diff `mu X. int \ X`.
    let diff_x = arena.diff(arena.int_ty, x0);
    assert!(matches!(
        arena.mu(None, diff_x),
        Err(MuError::NonContractive { .. })
    ));
    // 6. Unguarded through inner `Mu`: `mu X. mu Y. X | #nil`.
    let inner_u = arena.union([x1, nil]);
    let inner_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: inner_u,
    });
    assert!(matches!(
        validate_mu(&arena, inner_mu),
        Err(MuError::NonContractive { .. })
    ));
    // 7. Unguarded mutual recursion cycle: `A = B | #nil`, `B = A | #zero`.
    let a_body = arena.union([x1, nil]);
    let b_body = arena.union([x0, zero]);
    assert!(matches!(
        arena.mu_group(&[(None, a_body), (None, b_body)]),
        Err(MuError::NonContractive { .. })
    ));
    // 8. Guarded mutual chain where only one edge is unguarded IS contractive:
    //    `A = B | #nil`, `B = #cons(int, A)`.
    let cons = interner.intern("cons");
    let pair = arena.tuple([arena.int_ty, x0]);
    let b_guarded = arena.atom_payload(cons, pair);
    let group = arena
        .mu_group(&[(None, a_body), (None, b_guarded)])
        .expect("acyclic unguarded edge with guarded back-edge is contractive");
    assert_eq!(group.len(), 2);
}

#[test]
fn regularity_validation_rejects_growing_cycles_and_admits_finite_orbits() {
    let mut arena = TypeArena::new();
    let t0 = arena.mu_var(0);
    let t1 = arena.mu_var(1);

    // 1. Positive control: `List(T) = #nil | #cons(T, List(T))`.
    let uniform = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![t0],
        }],
    };
    assert!(validate_regular_def(&arena, &uniform).is_ok());

    // 2. Positive control: parameter permutation `Swap(A, B) -> Swap(B, A)` (orbit size 2).
    let perm = RecursiveParamDef {
        name: None,
        param_count: 2,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![t1, t0],
        }],
    };
    assert!(validate_regular_def(&arena, &perm).is_ok());

    // 3. Positive control: closed instantiation `F(A, B) -> F(int, (A, A))` (finite depth 2).
    let pair_aa = arena.tuple([t0, t0]);
    let finite_depth = RecursiveParamDef {
        name: None,
        param_count: 2,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![arena.int_ty, pair_aa],
        }],
    };
    assert!(validate_regular_def(&arena, &finite_depth).is_ok());

    // 4. Negative control: classic `Nest(T) = #nil | #cons(T, Nest((T, T)))`.
    let nest = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![pair_aa],
        }],
    };
    assert!(matches!(
        validate_regular_def(&arena, &nest),
        Err(MuError::NonRegular { .. })
    ));

    // 5. Negative control: mutual non-regular growth `F(T) -> G(T)`, `G(U) -> F([U])`.
    let arr_u = arena.array(t0);
    let mutual_bad = [
        RecursiveParamDef {
            name: None,
            param_count: 1,
            apps: vec![RecursiveApp {
                target: 1,
                args: vec![t0],
            }],
        },
        RecursiveParamDef {
            name: None,
            param_count: 1,
            apps: vec![RecursiveApp {
                target: 0,
                args: vec![arr_u],
            }],
        },
    ];
    assert!(matches!(
        validate_regular_group(&arena, &mutual_bad),
        Err(MuError::NonRegular { .. })
    ));

    // 6. Negative control: unknown target index.
    let bad_target = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 99,
            args: vec![t0],
        }],
    };
    assert!(matches!(
        validate_regular_def(&arena, &bad_target),
        Err(MuError::UnboundMuVar { .. })
    ));
}

#[test]
fn monotone_emptiness_rejects_paradoxes_and_admits_loop() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let wrap = interner.intern("wrap");
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);

    // 1. Guarded complement `mu X. #wrap(!X)`.
    let neg_x = arena.neg(x0);
    let wrap_neg = arena.atom_payload(wrap, neg_x);
    assert!(matches!(
        arena.mu(None, wrap_neg),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 2. Guarded RHS of Diff `mu X. #wrap(int \ X)`.
    let diff_x = arena.diff(arena.int_ty, x0);
    let wrap_diff = arena.atom_payload(wrap, diff_x);
    assert!(matches!(
        arena.mu(None, wrap_diff),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 3. Russell-style arrow paradox `Odd = mu X. (X) -> (#a & #b)` (`#a & #b == never`).
    let a = arena.atom(interner.intern("a"));
    let b = arena.atom(interner.intern("b"));
    let empty_ab = arena.inter([a, b]);
    let odd_body = arena.func([x0], empty_ab);
    assert!(matches!(
        arena.mu(None, odd_body),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 4. Semantically empty closed codomain `mu X. (X) -> (mu Z. #wrap(Z))`.
    let uninhab_body = arena.atom_payload(wrap, x0);
    let uninhab = arena.mu(None, uninhab_body).unwrap();
    let odd_uninhab = arena.func([x0], uninhab);
    assert!(matches!(
        arena.mu(None, odd_uninhab),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 5. Codomain reaches same recursive group `mu X. (X) -> X`.
    let odd_self = arena.func([x0], x0);
    assert!(matches!(
        arena.mu(None, odd_self),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 5b. Open codomain referencing an outer binder `mu Inner. (Inner) -> Outer` MUST be
    //     rejected so `Outer` cannot later instantiate to `never` (Russell paradox).
    let open_cod_arrow = arena.func([x0], x1);
    assert!(matches!(
        arena.mu(None, open_cod_arrow),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 6. Morphism guarantee paradox `mu X. X .. int -> int` (permission != guarantee).
    let bad_morph = arena.bounded_morphism(x0, arena.int_ty, arena.int_ty, false);
    assert!(matches!(
        arena.mu(None, bad_morph),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 7. Mutual paradox `A = (B) -> A`, `B = #wrap(A)`.
    let a_bad = arena.func([x1], x0);
    let b_wrap = arena.atom_payload(wrap, x0);
    assert!(matches!(
        arena.mu_group(&[(None, a_bad), (None, b_wrap)]),
        Err(MuError::NonMonotoneEmptiness { .. })
    ));

    // 8. Positive controls: `Loop = mu X. (X) -> int` and exact `mu X. X .. X -> int`.
    let loop_body = arena.func([x0], arena.int_ty);
    assert!(arena.mu(None, loop_body).is_ok());
    let exact_morph = arena.bounded_morphism(x0, x0, arena.int_ty, false);
    assert!(arena.mu(None, exact_morph).is_ok());

    // 9. Empty group and out-of-range MuVar in group.
    assert!(matches!(
        validate_mu_group(&arena, &[]),
        Err(MuError::UnboundMuVar { .. })
    ));
    let x2 = arena.mu_var(2);
    let bad_ref = arena.atom_payload(wrap, x2);
    assert!(matches!(
        validate_mu_group(&arena, &[(None, bad_ref), (None, arena.int_ty)]),
        Err(MuError::UnboundMuVar { .. })
    ));
}

#[test]
fn dead_binder_unfolding_shifting_and_metadata() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let list = build_int_list(&mut arena, &mut interner, Some("List"));

    // Dead binder collapses to body directly.
    assert_eq!(arena.mu(None, arena.int_ty).unwrap(), arena.int_ty);
    assert_eq!(arena.mu_free_depth(list), 0);
    assert!(arena.contains_mu(list));
    assert!(!arena.contains_mu(arena.int_ty));

    // Exact CarrierMask and O(1) disjointness.
    assert_eq!(arena.carriers(list), Carrier::Atom.mask());
    assert_eq!(arena.inter([list, arena.int_ty]), arena.never);
    assert!(is_disjoint(&arena, list, arena.int_ty).unwrap());
    assert_eq!(arena.classify_repr(list), ValueRepr::Mixed);

    // Pure payload-atom recursive type is HeapRc; bool-bearing Mu has full_carriers == Bool.
    let cons = interner.intern("cons");
    let x0 = arena.mu_var(0);
    let p = arena.tuple([arena.int_ty, x0]);
    let c = arena.atom_payload(cons, p);
    let stream = arena.mu(None, c).unwrap();
    assert_eq!(arena.classify_repr(stream), ValueRepr::HeapRc);
    let b_or_c = arena.union([arena.bool_ty, c]);
    let b_mu = arena.mu(None, b_or_c).unwrap();
    assert_eq!(arena.full_carriers(b_mu), Carrier::Bool.mask());

    // 1-step unfolding & unfold_head.
    let unfolded = unfold_mu(&mut arena, list).unwrap();
    assert_eq!(arena.unfolded_mu(list), Some(unfolded));
    assert_eq!(unfold_head(&mut arena, list).unwrap(), unfolded);
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    assert_eq!(unfold_mu(&mut arena, int_ty).unwrap(), int_ty);

    // Shifting & substitution across all containers.
    let k = interner.intern("k");
    let rec = arena.record([(k, x0)]);
    let arr = arena.array(x0);
    let set = arena.set(x0);
    let rng = arena.range(x0);
    let morph = arena.map(int_ty, x0);
    let all = arena.tuple([rec, arr, set, rng, morph]);
    let shifted = shift_mu_vars(&mut arena, all, 2, 0).unwrap();
    assert_eq!(arena.mu_free_depth(shifted), 3);
    let closed = substitute_mu_var(&mut arena, shifted, 2, bool_ty).unwrap();
    assert_eq!(arena.mu_free_depth(closed), 0);

    // Non-contractive raw Mu head cycle refuses deterministically.
    let bad_raw = arena.intern(TypeNode::Mu {
        name: None,
        body: x0,
    });
    let err = unfold_head(&mut arena, bad_raw).unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::RecursiveBudgetExceeded);
}

#[test]
fn negative_occurrence_and_fold_eligibility_matrix() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let wrap = interner.intern("wrap");
    let f_sym = interner.intern("f");

    let list = build_int_list(&mut arena, &mut interner, Some("List"));
    assert!(!has_negative_recursive_occurrence(&arena, list));
    assert!(is_fold_eligible(&arena, list));
    assert!(!is_fold_eligible(&arena, arena.int_ty));

    // Positive higher-order function taking a positive List is NOT a negative recursive type!
    let list_to_int = arena.func([list], arena.int_ty);
    assert!(!has_negative_recursive_occurrence(&arena, list_to_int));

    // JSON recursive type (`#null | bool | int | Utf8String | [J] | Map(Utf8String, J)`).
    let null_a = arena.atom(interner.intern("null"));
    let arr_j = arena.array(x0);
    let map_j = arena.map(arena.str_ty, x0);
    let json_body = arena.union([
        null_a,
        arena.bool_ty,
        arena.int_ty,
        arena.str_ty,
        arr_j,
        map_j,
    ]);
    let json = arena.mu(Some(interner.intern("Json")), json_body).unwrap();
    assert!(!has_negative_recursive_occurrence(&arena, json));
    assert!(is_fold_eligible(&arena, json));

    // Finite-domain exact morphism `bool -> X` is fold-eligible; infinite `int ->? X` is not.
    let fin_m = arena.morphism(arena.bool_ty, x0, false);
    let fin_mu = arena.mu(None, fin_m).unwrap();
    assert!(is_fold_eligible(&arena, fin_mu));
    let inf_m = arena.morphism(arena.int_ty, x0, true);
    let inf_mu = arena.mu(None, inf_m).unwrap();
    assert!(!is_fold_eligible(&arena, inf_mu));

    // Key-position `Map(X, int)` and `Set(X)` are NOT fold-eligible.
    let bad_map = arena.map(x0, arena.int_ty);
    let bad_map_mu = arena.mu(None, bad_map).unwrap();
    assert!(!is_fold_eligible(&arena, bad_map_mu));
    let bad_set = arena.set(x0);
    let bad_set_mu = arena.mu(None, bad_set).unwrap();
    assert!(!is_fold_eligible(&arena, bad_set_mu));

    // `Loop = mu X. (X) -> int` and every container holding `Loop` trigger negative occurrence.
    let loop_body = arena.func([x0], arena.int_ty);
    let loop_ty = arena.mu(Some(interner.intern("Loop")), loop_body).unwrap();
    assert!(has_negative_recursive_occurrence(&arena, loop_ty));
    assert!(!is_fold_eligible(&arena, loop_ty));
    let wrappers = [
        {
            let it = arena.int_ty;
            arena.func([loop_ty], it)
        },
        {
            let it = arena.int_ty;
            arena.func([it], loop_ty)
        },
        arena.record([(f_sym, loop_ty)]),
        {
            let it = arena.int_ty;
            arena.tuple([it, loop_ty])
        },
        arena.atom_payload(wrap, loop_ty),
        arena.array(loop_ty),
        {
            let it = arena.int_ty;
            arena.union([loop_ty, it])
        },
    ];
    for w in wrappers {
        assert!(has_negative_recursive_occurrence(&arena, w));
    }

    // Doubly contravariant `mu X. ((X) -> int) -> int` is non-strictly-positive.
    let inner_fn = arena.func([x0], arena.int_ty);
    let double_neg = arena.func([inner_fn], arena.int_ty);
    let double_mu = arena.mu(None, double_neg).unwrap();
    assert!(has_negative_recursive_occurrence(&arena, double_mu));
    assert!(!is_fold_eligible(&arena, double_mu));

    // Mutually recursive negative occurrence: `A = #wrap(B)`, `B = (A) -> int`.
    let a_body = arena.atom_payload(wrap, x1);
    let b_body = arena.func([x0], arena.int_ty);
    let grp = arena.mu_group(&[(None, a_body), (None, b_body)]).unwrap();
    assert!(has_negative_recursive_occurrence(&arena, grp[0]));
    assert!(has_negative_recursive_occurrence(&arena, grp[1]));
    assert!(!is_fold_eligible(&arena, grp[0]));

    // Positive mutual `EvenList`/`OddList` is fold-eligible and has no negative occurrence.
    let even_body = {
        let n = arena.atom(nil);
        let p = arena.tuple([arena.int_ty, x1]);
        let c = arena.atom_payload(cons, p);
        arena.union([n, c])
    };
    let odd_body = {
        let p = arena.tuple([arena.int_ty, x0]);
        arena.atom_payload(cons, p)
    };
    let eo = arena
        .mu_group(&[(None, even_body), (None, odd_body)])
        .unwrap();
    assert!(!has_negative_recursive_occurrence(&arena, eo[0]));
    assert!(is_fold_eligible(&arena, eo[0]));
}

#[test]
fn canonical_printing_is_deterministic_and_avoids_shadowing() {
    let mut interner = Interner::new();
    let mut a1 = TypeArena::new();
    let l1 = build_int_list(&mut a1, &mut interner, Some("List"));
    let u1 = a1.union([l1, a1.int_ty]);

    // Allocate in reverse order in a second arena.
    let mut a2 = TypeArena::new();
    let _dummy = a2.tuple([a2.bool_ty, a2.str_ty]);
    let l2 = build_int_list(&mut a2, &mut interner, Some("List"));
    let u2 = a2.union([a2.int_ty, l2]);

    assert_eq!(
        format_type(&a1, &interner, l1),
        "mu List. #nil | #cons((int, List))"
    );
    assert_eq!(
        format_type(&a1, &interner, u1),
        format_type(&a2, &interner, u2)
    );
    assert_eq!(
        format_type(&a1, &interner, u1),
        "int | (mu List. #nil | #cons((int, List)))"
    );

    // Anonymous binder prints `X0`, and nested identical hint avoids shadowing (`X`, `X_1`).
    let anon = build_int_list(&mut a1, &mut interner, None);
    assert_eq!(
        format_type(&a1, &interner, anon),
        "mu X0. #nil | #cons((int, X0))"
    );
    let x_sym = interner.intern("X");
    let tag_a = interner.intern("a");
    let tag_b = interner.intern("b");
    let v0 = a1.mu_var(0);
    let v1 = a1.mu_var(1);
    let pair = a1.tuple([v0, v1]);
    let inner_body = a1.atom_payload(tag_b, pair);
    let inner_mu = a1.intern(TypeNode::Mu {
        name: Some(x_sym),
        body: inner_body,
    });
    let outer_body = a1.atom_payload(tag_a, inner_mu);
    let outer_mu = a1.mu(Some(x_sym), outer_body).unwrap();
    assert_eq!(
        format_type(&a1, &interner, outer_mu),
        "mu X. #a(mu X_1. #b((X_1, X)))"
    );
    assert_eq!(format_type(&a1, &interner, v0), "'mu0");
}

#[test]
fn collection_record_atom_union_and_witness_ops_support_mu() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let list = build_int_list(&mut arena, &mut interner, Some("List"));
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let val = interner.intern("val");
    let next = interner.intern("next");
    let none = interner.intern("none");

    // Key validity & finite_collection & is_finite_type.
    assert_eq!(is_valid_key_type(&arena, list), KeyValidity::Valid);
    assert!(is_finite_collection(&arena, list));
    assert!(!is_finite_type(&arena, list));

    let x0 = arena.mu_var(0);
    let f_pair = arena.tuple([arena.f64_ty, x0]);
    let f_cons = arena.atom_payload(cons, f_pair);
    let f_list = arena.mu(None, f_cons).unwrap();
    assert!(matches!(
        is_valid_key_type(&arena, f_list),
        KeyValidity::MayContainNan(_)
    ));
    let loop_body = arena.func([x0], arena.int_ty);
    let loop_ty = arena.mu(None, loop_body).unwrap();
    assert_eq!(
        is_valid_key_type(&arena, loop_ty),
        KeyValidity::ContainsFunction
    );
    assert!(!is_finite_collection(&arena, loop_ty));

    // Atom helpers on List & Json.
    let tags = atom_tags(&arena, list);
    assert!(tags.contains(&nil) && tags.contains(&cons));
    assert_eq!(without_atoms(&mut arena, list), arena.never);
    assert_eq!(extract_atoms(&mut arena, list), list);
    let no_nil = without_atom_tag(&mut arena, list, nil);
    let expected_cons = {
        let p = arena.tuple([arena.int_ty, list]);
        arena.atom_payload(cons, p)
    };
    assert_eq!(no_nil, expected_cons);

    // Union narrowing & projection.
    let not_nil = {
        let n = arena.atom(nil);
        arena.neg(n)
    };
    let narrowed = narrow_union_type(&mut arena, list, not_nil).unwrap();
    assert!(zed_types::is_equiv(&arena, narrowed, expected_cons).unwrap());
    let expected_pair = arena.tuple([arena.int_ty, list]);
    assert_eq!(project_atom_payload(&mut arena, list, cons), expected_pair);

    // Recursive record projection & `with` update.
    let none_ty = arena.atom(none);
    let next_ty = arena.union([x0, none_ty]);
    let node_body = arena.record([(val, arena.int_ty), (next, next_ty)]);
    let node_ty = arena.mu(Some(interner.intern("Node")), node_body).unwrap();
    assert_eq!(
        record_field_type(&mut arena, node_ty, val),
        Some(arena.int_ty)
    );
    assert_eq!(record_fields(&mut arena, node_ty).map(|v| v.len()), Some(2));
    assert_eq!(project_record_field(&mut arena, node_ty, val), arena.int_ty);
    let small_int = arena.int_interval(Interval::from_i64(0, 5));
    let updated = record_with_field(&mut arena, node_ty, val, small_int).unwrap();
    assert_eq!(record_field_type(&mut arena, updated, val), Some(small_int));

    // Recursive array lookup.
    let arr_body = arena.array(x0);
    let rec_arr = arena.mu(None, arr_body).unwrap();
    let idx0 = arena.int_singleton(Int::zero());
    assert_eq!(
        classify_lookup(&mut arena, rec_arr, idx0),
        LookupOutcome::Fallible {
            val: rec_arr,
            miss: MissAtomKind::OutOfBounds,
        }
    );

    // Witness synthesis on inhabited & uninhabited recursive types.
    let w_list = find_witness(&mut arena, &interner, list).unwrap();
    assert_eq!(
        w_list,
        Some(TypeWitness::Atom {
            name: nil,
            payload: None
        })
    );
    let w_cons = find_witness(&mut arena, &interner, no_nil).unwrap();
    assert!(matches!(
        w_cons,
        Some(TypeWitness::Atom {
            name,
            payload: Some(_)
        }) if name == cons
    ));
    let stream_pair = arena.tuple([arena.int_ty, x0]);
    let stream_body = arena.atom_payload(cons, stream_pair);
    let stream = arena.mu(None, stream_body).unwrap();
    assert_eq!(find_witness(&mut arena, &interner, stream).unwrap(), None);

    // Ensure tag ordering `#a(X) | #b(int)` terminates cleanly without looping on `#a`.
    let tag_a = interner.intern("a");
    let tag_b = interner.intern("b");
    let pa = arena.atom_payload(tag_a, x0);
    let pb = arena.atom_payload(tag_b, arena.int_ty);
    let ab_body = arena.union([pa, pb]);
    let ab_mu = arena.mu(None, ab_body).unwrap();
    assert_eq!(
        find_witness(&mut arena, &interner, ab_mu).unwrap(),
        Some(TypeWitness::Atom {
            name: tag_b,
            payload: Some(Box::new(TypeWitness::Int(Int::zero()))),
        })
    );

    // Verify SymId(0) sanity wasn't broken.
    assert_ne!(nil, SymId(u32::MAX));
}

#[test]
fn mu_edge_coverage_boolean_spines_open_subst_and_group_forms() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let f1 = interner.intern("f1");

    // 1. Boolean spines (`Inter`, `Neg`, `Diff`, nested `Mu`) in `compute_mu_carriers_and_full`
    //    and `arena.unfold_mu(...)`.
    let a_x = arena.atom_payload(ta, x0);
    let b_lit = arena.atom(tb);
    let not_b = arena.neg(b_lit);
    let inter_body = arena.inter([a_x, not_b]);
    let mu_inter = arena.mu(None, inter_body).unwrap();
    assert_eq!(arena.carriers(mu_inter), Carrier::Atom.mask());
    assert!(arena.unfold_mu(mu_inter).is_ok());

    let diff_body = arena.diff(a_x, b_lit);
    let mu_diff = arena.mu(None, diff_body).unwrap();
    assert_eq!(arena.carriers(mu_diff), Carrier::Atom.mask());

    let neg_int = arena.neg(int_ty);
    let u_neg = arena.union([a_x, neg_int]);
    let mu_neg = arena.mu(None, u_neg).unwrap();
    assert!(!arena.carriers(mu_neg).contains(Carrier::Int));

    // Nested Mu directly at top-level head of outer Mu.
    let inner_b = arena.atom_payload(tb, x1);
    let inner_a = arena.atom_payload(ta, x0);
    let inner_u = arena.union([inner_a, inner_b]);
    let nested_head_inner = arena.mu(None, inner_u).unwrap();
    let nested_head_outer = arena.mu(None, nested_head_inner).unwrap();
    assert_eq!(arena.carriers(nested_head_outer), Carrier::Atom.mask());
    assert!(is_fold_eligible(&arena, nested_head_outer));

    // 2. Shifting & substitution across `Inter`, `Neg`, `Diff`, `closed_record`,
    //    inner `Mu` binders, `outer < cutoff`, `outer < target`, `outer > target`,
    //    open-replacement shifting, and dead inner `Mu` binder elimination.
    let f2 = interner.intern("f2");
    let closed_rec = arena.closed_record([(f1, x0), (f2, x1)]);
    let neg_x1 = arena.neg(x1);
    let diff_x01 = arena.diff(x0, x1);
    let inter_raw = arena.intern(TypeNode::Inter(Box::new([closed_rec, neg_x1])));
    let combo = arena.tuple([inter_raw, diff_x01]);
    let sh_cut = shift_mu_vars(&mut arena, combo, 2, 1).unwrap();
    assert_eq!(arena.mu_free_depth(sh_cut), 4);
    // Substitute target=1 with an open replacement `x0` beneath an inner `Mu`
    // (exercises `idx < depth`, `outer < target`, `outer == target`, `outer > target`,
    // `shift_if_open`, and closing an inner `Mu` inside `substitute_mu_var`).
    let x2 = arena.mu_var(2);
    let x3 = arena.mu_var(3);
    let quad_open = arena.tuple([x0, x1, x2, x3]);
    let inner_mu_open = arena.intern(TypeNode::Mu {
        name: None,
        body: quad_open,
    });
    let sub_open = substitute_mu_var(&mut arena, inner_mu_open, 1, x0).unwrap();
    assert_eq!(arena.mu_free_depth(sub_open), 2);
    // Closing an inner contractive `Mu` via `substitute_mu_var` populates its unfolding.
    let close_inner_pair = arena.tuple([x0, x1]);
    let close_inner_body = arena.atom_payload(ta, close_inner_pair);
    let close_inner_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: close_inner_body,
    });
    let closed_inner = substitute_mu_var(&mut arena, close_inner_mu, 0, int_ty).unwrap();
    assert!(arena.unfolded_mu(closed_inner).is_some());
    // Dead inner `Mu` inside rewrite collapses cleanly.
    let a_x1 = arena.atom_payload(ta, x1);
    let dead_inner = arena.intern(TypeNode::Mu {
        name: None,
        body: a_x1,
    });
    let sub_dead = substitute_mu_var(&mut arena, dead_inner, 0, bool_ty).unwrap();
    assert_eq!(sub_dead, arena.atom_payload(ta, bool_ty));

    // 3. `validate_regular_group` with 0 params and `Mu` inside recursive type arg.
    let zero_params = RecursiveParamDef {
        name: None,
        param_count: 0,
        apps: Vec::new(),
    };
    assert!(validate_regular_def(&arena, &zero_params).is_ok());
    let pair_01 = arena.tuple([x0, x1]);
    let arg_mu_body = arena.atom_payload(ta, pair_01);
    let arg_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: arg_mu_body,
    });
    let nonreg_mu_arg = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![arg_mu],
        }],
    };
    assert!(matches!(
        validate_regular_def(&arena, &nonreg_mu_arg),
        Err(MuError::NonRegular { .. })
    ));

    // 4. `has_negative_recursive_occurrence` through `Neg`/`Diff` and `is_fold_eligible` on records/nested Mu.
    let loop_body = arena.func([x0], int_ty);
    let loop_ty = arena.mu(None, loop_body).unwrap();
    let neg_loop = arena.neg(loop_ty);
    let any_fn = arena.func([arena.never], arena.any);
    let diff_loop = arena.diff(any_fn, loop_ty);
    assert!(has_negative_recursive_occurrence(&arena, neg_loop));
    assert!(has_negative_recursive_occurrence(&arena, diff_loop));
    assert!(!has_negative_recursive_occurrence(&arena, int_ty));
    let rec_f1 = arena.record([(f1, x0)]);
    let rec_node = arena.mu(None, rec_f1).unwrap();
    assert!(is_fold_eligible(&arena, rec_node));
    // `reaches_bound_var` through nested `Mu` inside disallowed `Set(...)`.
    let set_nested = arena.set(nested_head_inner);
    let bad_set_outer = arena.mu(None, set_nested).unwrap();
    assert!(!is_fold_eligible(&arena, bad_set_outer));

    // 5. `mu_group` with non-recursive def, nested `Mu` inside group body,
    //    and unguarded `Neg`/`Diff`/`Mu` group contractivity check.
    let grp_b1 = arena.atom_payload(ta, pair_01);
    let grp_b2 = arena.atom_payload(tb, nested_head_inner);
    let grp_mix = arena
        .mu_group(&[(None, int_ty), (None, grp_b1), (None, grp_b2)])
        .unwrap();
    assert_eq!(grp_mix[0], int_ty);
    assert!(arena.contains_mu(grp_mix[1]));
    let neg_x1_g = arena.neg(x1);
    let diff_x0_g = arena.diff(x0, int_ty);
    assert!(matches!(
        validate_mu_group(&arena, &[(None, neg_x1_g), (None, diff_x0_g)]),
        Err(MuError::NonContractive { .. })
    ));
    let mu_x1_u = arena.union([a_x, x2]);
    let mu_x1_g = arena.intern(TypeNode::Mu {
        name: None,
        body: mu_x1_u,
    });
    assert!(matches!(
        validate_mu_group(&arena, &[(None, mu_x1_g), (None, x0)]),
        Err(MuError::NonContractive { .. })
    ));

    // 6. DNF & `empty_fast` payload paths (`Or`, `Not(Pos)`, `MuVar`, raw un-unfolded `Mu`)
    //    + `record_ops` on raw un-unfolded `Mu`.
    let raw_bad_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: x0,
    });
    assert!(zed_types::normalize_dnf(&arena, x0).is_err());
    assert!(zed_types::normalize_dnf(&arena, raw_bad_mu).is_err());
    assert_eq!(record_field_type(&mut arena, raw_bad_mu, f1), None);
    assert_eq!(record_fields(&mut arena, raw_bad_mu), None);
    assert_eq!(record_with_field(&mut arena, raw_bad_mu, f1, int_ty), None);
    // Record update targeting a field `SymId` smaller than all present fields (`Ordering::Greater`).
    let rec_f2_only = arena.record([(f2, int_ty)]);
    assert_eq!(record_with_field(&mut arena, rec_f2_only, f1, int_ty), None);

    // Dense 14-type mutual clique lowers compactly in O(|G|) nodes with zero exponential blowup.
    let mut dense_arena = TypeArena::new();
    let m = 14usize;
    let mut dense_defs = Vec::with_capacity(m);
    for i in 0..m {
        let tag_i = interner.intern(&format!("d{i}"));
        let vs = dense_arena.mu_var(i as u32);
        let v1 = dense_arena.mu_var(((i + 1) % m) as u32);
        let v2 = dense_arena.mu_var(((i + 2) % m) as u32);
        let v3 = dense_arena.mu_var(((i + 3) % m) as u32);
        let tup = dense_arena.tuple([vs, v1, v2, v3]);
        let body = dense_arena.atom_payload(tag_i, tup);
        dense_defs.push((None, body));
    }
    let before_dense = dense_arena.len();
    let dense = dense_arena.mu_group(&dense_defs).unwrap();
    assert_eq!(dense.len(), m);
    assert!(
        dense_arena.len().saturating_sub(before_dense) < 100,
        "graph-backed SCC lowering must stay O(|G|)"
    );
    assert!(zed_types::is_empty(&dense_arena, dense[0]).unwrap());
    assert!(zed_types::is_subtype(&dense_arena, dense[0], dense_arena.any).unwrap());
    let dense_unfolded = dense_arena.unfold_mu(dense[0]).unwrap();
    assert!(zed_types::is_equiv(&dense_arena, dense[0], dense_unfolded).unwrap());
    assert!(format_type(&dense_arena, &interner, dense[0]).contains(" where { "));

    // Payload `Or`, `Not(Pos)`, and `And` with nested negative union in `step_payload_goal`.
    let a_int = arena.atom_payload(ta, int_ty);
    let a_bool = arena.atom_payload(ta, bool_ty);
    let a_any = arena.atom_any_payload(ta);
    let not_a_int = arena.neg(a_int);
    let q_not_pos = arena.inter([a_any, not_a_int]);
    assert!(!zed_types::is_empty(&arena, q_not_pos).unwrap());
    let a_or = arena.union([a_int, a_bool]);
    assert!(!zed_types::is_empty(&arena, a_or).unwrap());
    let a_diff_both = arena.diff(a_any, a_or);
    assert!(!zed_types::is_empty(&arena, a_diff_both).unwrap());

    // 7. Nested `Mu` capture-avoiding shift/subst (`cutoff > 0`, `target > 0`, inner bound `0`),
    //    duplicate dep edge in `mu_group`, and arena node-capacity refusals (`CapacityOverflow`).
    let inner_pair = arena.tuple([x0, x1, x2]);
    let inner_atom = arena.atom_payload(ta, inner_pair);
    let inner_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: inner_atom,
    });
    let shifted_cut = shift_mu_vars(&mut arena, inner_mu, 1, 1).unwrap();
    assert_ne!(shifted_cut, inner_mu);
    let subst_t1 = substitute_mu_var(&mut arena, inner_mu, 1, int_ty).unwrap();
    assert_ne!(subst_t1, inner_mu);

    // Duplicate dependency edge (`tuple([v0, v0])`) in `mu_group`.
    let dup_pair = arena.tuple([x0, x0]);
    let dup_body = arena.atom_payload(ta, dup_pair);
    let dup_group = arena.mu_group(&[(None, dup_body)]).unwrap();
    assert_eq!(dup_group.len(), 1);

    let mut tiny = TypeArena::with_max_nodes(20);
    let tv0 = tiny.mu_var(0);
    let tv1 = tiny.mu_var(1);
    let t_tup = tiny.tuple([tv0, tv1]);
    let t_body = tiny.atom_payload(ta, t_tup);
    assert!(matches!(
        shift_mu_vars(&mut tiny, t_body, 1, 0),
        Err(ref r) if r.kind == TypeRefusalKind::CapacityOverflow
    ));
    let mut tiny_sub = TypeArena::with_max_nodes(20);
    let sv0 = tiny_sub.mu_var(0);
    let sv1 = tiny_sub.mu_var(1);
    let s_tup = tiny_sub.tuple([sv0, sv1]);
    let s_body = tiny_sub.atom_payload(ta, s_tup);
    let s_int = tiny_sub.int_ty;
    assert!(matches!(
        substitute_mu_var(&mut tiny_sub, s_body, 0, s_int),
        Err(ref r) if r.kind == TypeRefusalKind::CapacityOverflow
    ));
    let mut tiny_sgl = TypeArena::with_max_nodes(18);
    let gv0 = tiny_sgl.mu_var(0);
    let g_body = tiny_sgl.atom_payload(ta, gv0);
    assert!(matches!(
        tiny_sgl.mu_group(&[(None, g_body)]),
        Err(MuError::Refusal(ref r)) if r.kind == TypeRefusalKind::CapacityOverflow
    ));
    let mut tiny_mut = TypeArena::with_max_nodes(22);
    let mv0 = tiny_mut.mu_var(0);
    let mv1 = tiny_mut.mu_var(1);
    let m_tup = tiny_mut.tuple([mv0, mv1]);
    let m_body = tiny_mut.atom_payload(ta, m_tup);
    let m_body2 = tiny_mut.atom_payload(tb, mv0);
    assert!(matches!(
        tiny_mut.mu_group(&[(None, m_body), (None, m_body2)]),
        Err(MuError::Refusal(ref r)) if r.kind == TypeRefusalKind::CapacityOverflow
    ));
}

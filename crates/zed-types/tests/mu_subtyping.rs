//! Coinductive semantic emptiness, subtyping, alpha-equivalence, mutual
//! recursion, union narrowing, contravariant arrows, provisional cache-poisoning
//! regression, and polynomial work-budget refusal tests for `R4-02a/mu-types`.

use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::{
    SubtypeChecker, TypeArena, TypeId, TypeRefusalKind, is_disjoint, is_empty, is_equiv,
    is_subtype, unfold_mu,
};

fn make_list(
    arena: &mut TypeArena,
    interner: &mut Interner,
    elem: TypeId,
    name: Option<&str>,
) -> TypeId {
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let x = arena.mu_var(0);
    let nil_ty = arena.atom(nil);
    let pair = arena.tuple([elem, x]);
    let cons_ty = arena.atom_payload(cons, pair);
    let body = arena.union([nil_ty, cons_ty]);
    let sym = name.map(|s| interner.intern(s));
    let res = arena.mu(sym, body);
    assert!(res.is_ok(), "valid List mu type: {res:?}");
    res.unwrap_or(arena.never)
}

fn make_tree(arena: &mut TypeArena, interner: &mut Interner, elem: TypeId) -> TypeId {
    let leaf = interner.intern("leaf");
    let node = interner.intern("node");
    let x = arena.mu_var(0);
    let leaf_ty = arena.atom_payload(leaf, elem);
    let triple = arena.tuple([elem, x, x]);
    let node_ty = arena.atom_payload(node, triple);
    let body = arena.union([leaf_ty, node_ty]);
    let res = arena.mu(None, body);
    assert!(res.is_ok(), "valid Tree mu type: {res:?}");
    res.unwrap_or(arena.never)
}

#[test]
fn finite_inductive_emptiness_and_uninhabited_mutual_recursion() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let cons = interner.intern("cons");
    let head = interner.intern("head");
    let tail = interner.intern("tail");
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);

    // 1. Uninhabited `mu X. #cons(int, X)` has ZERO finite values -> empty!
    let pair = arena.tuple([int_ty, x0]);
    let stream_body = arena.atom_payload(cons, pair);
    let stream = arena.mu(None, stream_body).unwrap();
    assert!(is_empty(&arena, stream).unwrap());
    assert!(is_subtype(&arena, stream, int_ty).unwrap());
    assert!(!is_subtype(&arena, int_ty, stream).unwrap());

    // 2. Uninhabited recursive record `mu X. { head: int, tail: X }`.
    let rec_body = arena.record([(head, int_ty), (tail, x0)]);
    let rec_stream = arena.mu(None, rec_body).unwrap();
    assert!(is_empty(&arena, rec_stream).unwrap());

    // 3. Inhabited `mu X. #nil | #cons(int, X)` is NON-empty!
    let list = make_list(&mut arena, &mut interner, int_ty, Some("List"));
    assert!(!is_empty(&arena, list).unwrap());

    // 4. Uninhabited mutual recursion `A = #a(B)`, `B = #b(A)`.
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let a_body = arena.atom_payload(ta, x1);
    let b_body = arena.atom_payload(tb, x0);
    let ab = arena.mu_group(&[(None, a_body), (None, b_body)]).unwrap();
    assert!(is_empty(&arena, ab[0]).unwrap());
    assert!(is_empty(&arena, ab[1]).unwrap());
}

#[test]
fn alpha_equivalence_covariant_subtyping_and_unrolled_equivalence() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let int_0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let int_0_10 = arena.int_interval(Interval::from_i64(0, 10));

    let list_x = make_list(&mut arena, &mut interner, int_ty, Some("X"));
    let list_y = make_list(&mut arena, &mut interner, int_ty, Some("Y"));
    let list_0_5 = make_list(&mut arena, &mut interner, int_0_5, Some("Small"));
    let list_0_10 = make_list(&mut arena, &mut interner, int_0_10, Some("Med"));

    // Alpha-equivalence ignores binder display hints.
    assert_ne!(list_x, list_y);
    assert!(is_equiv(&arena, list_x, list_y).unwrap());

    // Covariant chain: `List(0..=5) <: List(0..=10) <: List(int)` strictly.
    assert!(is_subtype(&arena, list_0_5, list_0_10).unwrap());
    assert!(is_subtype(&arena, list_0_10, list_x).unwrap());
    assert!(is_subtype(&arena, list_0_5, list_x).unwrap());
    assert!(!is_subtype(&arena, list_x, list_0_10).unwrap());
    assert!(!is_subtype(&arena, list_0_10, list_0_5).unwrap());

    // Binary trees.
    let tree_small = make_tree(&mut arena, &mut interner, int_0_5);
    let tree_int = make_tree(&mut arena, &mut interner, int_ty);
    assert!(is_subtype(&arena, tree_small, tree_int).unwrap());
    assert!(!is_subtype(&arena, tree_int, tree_small).unwrap());

    // Unrolled equivalence: `List ≡ #nil | #cons(int, List)` and 2-step unrolling.
    let unrolled1 = unfold_mu(&mut arena, list_x).unwrap();
    assert!(is_equiv(&arena, list_x, unrolled1).unwrap());
    let nil = arena.atom(interner.intern("nil"));
    let cons = interner.intern("cons");
    let inner = arena.tuple([int_ty, unrolled1]);
    let c2 = arena.atom_payload(cons, inner);
    let unrolled2 = arena.union([nil, c2]);
    assert!(is_equiv(&arena, list_x, unrolled2).unwrap());

    // Recursive record width & depth subtyping.
    let a_f = interner.intern("a");
    let b_f = interner.intern("b");
    let next_f = interner.intern("next");
    let none_a = arena.atom(interner.intern("none"));
    let x0 = arena.mu_var(0);
    let opt_x = arena.union([x0, none_a]);
    let wide_body = arena.record([(a_f, int_0_5), (b_f, bool_ty), (next_f, opt_x)]);
    let wide_node = arena.mu(None, wide_body).unwrap();
    let narrow_body = arena.record([(a_f, int_ty), (next_f, opt_x)]);
    let narrow_node = arena.mu(None, narrow_body).unwrap();
    assert!(is_subtype(&arena, wide_node, narrow_node).unwrap());
    assert!(!is_subtype(&arena, narrow_node, wide_node).unwrap());
}

#[test]
fn mutual_recursion_subtyping_disjointness_and_three_way_scc() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let x2 = arena.mu_var(2);

    let list = make_list(&mut arena, &mut interner, int_ty, Some("List"));
    let nil_ty = arena.atom(nil);
    let even_pair = arena.tuple([int_ty, x1]);
    let even_cons = arena.atom_payload(cons, even_pair);
    let even_body = arena.union([nil_ty, even_cons]);
    let odd_pair = arena.tuple([int_ty, x0]);
    let odd_body = arena.atom_payload(cons, odd_pair);
    let even_sym = interner.intern("EvenList");
    let odd_sym = interner.intern("OddList");
    let eo = arena
        .mu_group(&[(Some(even_sym), even_body), (Some(odd_sym), odd_body)])
        .unwrap();
    let (even_list, odd_list) = (eo[0], eo[1]);

    assert!(!is_empty(&arena, even_list).unwrap());
    assert!(!is_empty(&arena, odd_list).unwrap());
    assert!(is_subtype(&arena, even_list, list).unwrap());
    assert!(is_subtype(&arena, odd_list, list).unwrap());
    assert!(!is_subtype(&arena, list, even_list).unwrap());
    assert!(!is_subtype(&arena, list, odd_list).unwrap());
    assert!(is_disjoint(&arena, even_list, odd_list).unwrap());
    let both = arena.union([even_list, odd_list]);
    assert!(is_equiv(&arena, both, list).unwrap());

    // Mutual group where BOTH members also self-recurse (`A -> A, B`, `B -> B, A`).
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let tab = interner.intern("ab");
    let tba = interner.intern("ba");
    let a0 = arena.atom_payload(ta, x0);
    let ab0 = arena.atom_payload(tab, x1);
    let a_body = arena.union([nil_ty, a0, ab0]);
    let b0 = arena.atom_payload(tb, x1);
    let ba0 = arena.atom_payload(tba, x0);
    let b_body = arena.union([b0, ba0]);
    let a_sym = interner.intern("A");
    let b_sym = interner.intern("B");
    let self_ab = arena
        .mu_group(&[(Some(a_sym), a_body), (Some(b_sym), b_body)])
        .unwrap();
    assert!(!is_empty(&arena, self_ab[0]).unwrap());
    assert!(!is_empty(&arena, self_ab[1]).unwrap());
    let a_unfolded = unfold_mu(&mut arena, self_ab[0]).unwrap();
    assert!(is_equiv(&arena, self_ab[0], a_unfolded).unwrap());

    // 3-way mutual cycle `M0 -> M1 -> M2 -> M0` (`len mod 3 == 0` lists) <: `List`.
    let m0_pair = arena.tuple([int_ty, x1]);
    let m0_cons = arena.atom_payload(cons, m0_pair);
    let m0 = arena.union([nil_ty, m0_cons]);
    let m1_pair = arena.tuple([int_ty, x2]);
    let m1 = arena.atom_payload(cons, m1_pair);
    let m2_pair = arena.tuple([int_ty, x0]);
    let m2 = arena.atom_payload(cons, m2_pair);
    let mod3 = arena
        .mu_group(&[(None, m0), (None, m1), (None, m2)])
        .unwrap();
    assert!(is_subtype(&arena, mod3[0], list).unwrap());
    assert!(!is_subtype(&arena, list, mod3[0]).unwrap());
    assert!(is_disjoint(&arena, mod3[0], mod3[1]).unwrap());
    assert!(is_disjoint(&arena, mod3[1], mod3[2]).unwrap());
}

#[test]
fn union_narrowing_on_recursive_list() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let list = make_list(&mut arena, &mut interner, int_ty, Some("List"));
    let nil_ty = arena.atom(nil);
    let not_nil = arena.neg(nil_ty);
    let list_and_not_nil = arena.inter([list, not_nil]);
    let list_diff_nil = arena.diff(list, nil_ty);
    let pair = arena.tuple([int_ty, list]);
    let cons_list = arena.atom_payload(cons, pair);

    assert!(is_equiv(&arena, list_and_not_nil, cons_list).unwrap());
    assert!(is_equiv(&arena, list_diff_nil, cons_list).unwrap());
    assert!(!is_subtype(&arena, list, cons_list).unwrap());
}

#[test]
fn contravariant_and_higher_order_recursive_function_types() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let x0 = arena.mu_var(0);
    let int_0_5 = arena.int_interval(Interval::from_i64(0, 5));

    // 1. `Loop = mu X. (X) -> int`: inhabited, alpha-equivalent, and equivalent to 1-step unroll.
    let loop_body = arena.func([x0], int_ty);
    let loop_x = arena.mu(Some(interner.intern("Loop")), loop_body).unwrap();
    let loop_y = arena.mu(Some(interner.intern("Loop2")), loop_body).unwrap();
    assert!(!is_empty(&arena, loop_x).unwrap());
    assert!(is_equiv(&arena, loop_x, loop_y).unwrap());
    let loop_unrolled = arena.func([loop_x], int_ty);
    assert!(is_equiv(&arena, loop_x, loop_unrolled).unwrap());

    // 2. Contravariant fixed param, covariant recursive return:
    //    `mu X. (int) -> X <: mu X. (int[0..=5]) -> X` (TRUE; reverse FALSE).
    let f_wide_body = arena.func([int_ty], x0);
    let f_wide_in = arena.mu(None, f_wide_body).unwrap();
    let f_narrow_body = arena.func([int_0_5], x0);
    let f_narrow_in = arena.mu(None, f_narrow_body).unwrap();
    assert!(is_subtype(&arena, f_wide_in, f_narrow_in).unwrap());
    assert!(!is_subtype(&arena, f_narrow_in, f_wide_in).unwrap());

    // 3. Contravariant self invariance (soundness check!):
    //    `A = mu X. (X) -> int[0..=5]` vs `B = mu X. (X) -> int`:
    //    `A <: B` requires `B <: A` (contravariant param), which requires `int <: int[0..=5]` (FALSE!).
    let a_body = arena.func([x0], int_0_5);
    let a = arena.mu(None, a_body).unwrap();
    let b = loop_x;
    assert!(!is_subtype(&arena, a, b).unwrap());
    assert!(!is_subtype(&arena, b, a).unwrap());

    // 4. Doubly contravariant (= covariant in X!):
    //    `C = mu X. ((X) -> int) -> int[0..=5] <: D = mu X. ((X) -> int) -> int` (TRUE; reverse FALSE).
    let k_fn = arena.func([x0], int_ty);
    let c_body = arena.func([k_fn], int_0_5);
    let c = arena.mu(None, c_body).unwrap();
    let d_body = arena.func([k_fn], int_ty);
    let d = arena.mu(None, d_body).unwrap();
    assert!(is_subtype(&arena, c, d).unwrap());
    assert!(!is_subtype(&arena, d, c).unwrap());
}

#[test]
fn provisional_coinductive_assumption_never_poisons_memo_cache() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);
    let int_0_5 = arena.int_interval(Interval::from_i64(0, 5));

    // `X = #a(Y) | #b(int)`, `Y = #a(X)`
    let x_a = arena.atom_payload(ta, x1);
    let x_b = arena.atom_payload(tb, int_ty);
    let x_body = arena.union([x_a, x_b]);
    let y_body = arena.atom_payload(ta, x0);
    let x_sym = interner.intern("X");
    let y_sym = interner.intern("Y");
    let xy = arena
        .mu_group(&[(Some(x_sym), x_body), (Some(y_sym), y_body)])
        .unwrap();

    // `U = #a(V) | #b(int[0..=5])`, `V = #a(U)`
    let u_a = arena.atom_payload(ta, x1);
    let u_b = arena.atom_payload(tb, int_0_5);
    let u_body = arena.union([u_a, u_b]);
    let v_body = arena.atom_payload(ta, x0);
    let u_sym = interner.intern("U");
    let v_sym = interner.intern("V");
    let uv = arena
        .mu_group(&[(Some(u_sym), u_body), (Some(v_sym), v_body)])
        .unwrap();
    let (x, y) = (xy[0], xy[1]);
    let (u, v) = (uv[0], uv[1]);

    // Check `X <: U` first on a REUSED SubtypeChecker: inside `#a`, `Y <: V`
    // provisionally hits active `X <: U`, then `#b` fails `int <: int[0..=5]`.
    // The subsequent `Y <: V` query MUST return `Ok(false)` (witness `#a(#b(99))`),
    // proving provisional coinductive assumptions never poison the memo cache!
    let mut checker = SubtypeChecker::new(&arena);
    assert!(!checker.is_subtype(x, u).unwrap());
    assert!(!checker.is_subtype(y, v).unwrap());
    // Reverse direction (`U <: X` and `V <: Y`) MUST hold and stay sound on the same checker!
    assert!(checker.is_subtype(u, x).unwrap());
    assert!(checker.is_subtype(v, y).unwrap());

    // Round-1 regression: `val == false` MUST propagate `min_dep_idx` up to parent so
    // an ancestor closure-cycle `false` verdict never poisons `empty_memo` for an
    // intermediate wrapper `V = #wrap((int) -> T)` where `T` is actually empty!
    let wrap = interner.intern("wrap");
    let cons = interner.intern("cons");
    let fn_int_x0 = arena.func([int_ty], x0);
    let wrap_fn = arena.atom_payload(wrap, fn_int_x0);
    let cons_pair = arena.tuple([int_ty, x0]);
    let cons_x0 = arena.atom_payload(cons, cons_pair);
    let t_body = arena.tuple([wrap_fn, cons_x0]);
    let t_mu = arena.mu(None, t_body).unwrap();
    let u_fn = arena.func([int_ty], t_mu);
    let v_wrap = arena.atom_payload(wrap, u_fn);
    let a_t = arena.atom_payload(ta, t_mu);
    let b_v = arena.atom_payload(tb, v_wrap);
    let union_ab = arena.union([a_t, b_v]);

    // Single-shot `is_empty(#a(T) | #b(V))` MUST return `Ok(true)` (no mid-query poisoning!).
    assert!(is_empty(&arena, t_mu).unwrap());
    assert!(is_empty(&arena, v_wrap).unwrap());
    assert!(is_empty(&arena, union_ab).unwrap());

    // Reused checker querying `T` first MUST still report `V` and `U` empty.
    let mut empty_checker = SubtypeChecker::new(&arena);
    assert!(empty_checker.is_empty(t_mu).unwrap());
    assert!(empty_checker.is_empty(v_wrap).unwrap());
    assert!(empty_checker.is_empty(u_fn).unwrap());
}

#[test]
fn polynomial_coinductive_core_decides_deterministic_and_refuses_pspace_products() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let int_ty = arena.int_ty;
    let nil = interner.intern("nil");
    let cons = interner.intern("cons");
    let x0 = arena.mu_var(0);
    let x1 = arena.mu_var(1);

    let list = make_list(&mut arena, &mut interner, int_ty, Some("List"));
    let nil_ty = arena.atom(nil);
    let even_pair = arena.tuple([int_ty, x1]);
    let even_cons = arena.atom_payload(cons, even_pair);
    let even_body = arena.union([nil_ty, even_cons]);
    let odd_pair = arena.tuple([int_ty, x0]);
    let odd_body = arena.atom_payload(cons, odd_pair);
    let eo = arena
        .mu_group(&[(None, even_body), (None, odd_body)])
        .unwrap();

    // Deterministic subtyping succeeds without any step-counter cutoff.
    let mut checker = SubtypeChecker::new(&arena);
    assert!(checker.is_subtype(eo[0], list).unwrap());

    // Three independent prime-length cyclic languages (periods 2, 3, 5) missing
    // only multiples of 30 represent the PSPACE-hard multi-DFA union cover
    // boundary and refuse structurally in O(1) depth rather than via a step cliff.
    let make_miss_mod = |arena: &mut TypeArena, period: usize| -> TypeId {
        let mut defs = Vec::with_capacity(period);
        for i in 0..period {
            let next = arena.mu_var(((i + 1) % period) as u32);
            let pair = arena.tuple([int_ty, next]);
            let step = arena.atom_payload(cons, pair);
            let body = if i + 1 == period {
                step
            } else {
                arena.union([nil_ty, step])
            };
            defs.push((None, body));
        }
        let res = arena.mu_group(&defs);
        assert!(res.is_ok(), "cyclic language must lower: {res:?}");
        res.map_or(arena.never, |v| v[0])
    };
    let c2 = make_miss_mod(&mut arena, 2);
    let c3 = make_miss_mod(&mut arena, 3);
    let c5 = make_miss_mod(&mut arena, 5);
    let union3 = arena.union([c2, c3, c5]);
    let err = SubtypeChecker::new(&arena)
        .is_subtype(list, union3)
        .unwrap_err();
    assert_eq!(err.kind, TypeRefusalKind::CompoundDnfCrossProduct);
}

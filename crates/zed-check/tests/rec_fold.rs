#![forbid(unsafe_code)]
//! Integration tests and negative controls for recursive `.fold` and regular
//! parameterized `.map` checking (`design/04-01 §5.3`, `R4-02a/fold-map-rec`).

use zed_check::diag::E_TYPE_MISMATCH;
use zed_check::{
    E_REC_FOLD_ALG_MISMATCH, E_REC_FOLD_INELIGIBLE, E_REC_FOLD_MISSING_MEMBER,
    E_REC_MAP_INELIGIBLE, TypedUnit, check_module_source,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_types::{TypeNode, format_type, is_subtype};

fn check_src(src: &str) -> (Interner, TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn single_recursive_union_fold_positional_and_named() {
    let src = r#"
type Expr = #lit(int) | #add(Expr, Expr);

eval(e: Expr) -> int {
    e.fold((n: #lit(int) | #add(int, int)) -> match n {
        #lit(v) -> v,
        #add(a, b) -> a + b,
    })
}

eval_named(e: Expr) -> int {
    (e).fold(Expr: (n: #lit(int) | #add(int, int)) -> match n {
        #lit(v) -> v,
        #add(a, b) -> a + b,
    })
}
"#;
    let (interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_fold_plans().len(), 2);
    for plan in typed.rec_fold_plans().values() {
        assert!(plan.structurally_terminating);
        assert!(plan.parallel_independent_children);
        assert_eq!(plan.scc_members.len(), 1);
        assert_eq!(plan.member_algs.len(), 1);
        assert!(plan.fused_from_map.is_none());
        assert!(is_subtype(&typed.arena, plan.result_ty, typed.arena.int_ty).unwrap_or(false));
        let layer_s = format_type(&typed.arena, &interner, plan.member_algs[0].layer_ty);
        assert!(
            layer_s.contains("#lit") && layer_s.contains("#add"),
            "unexpected layer: {layer_s}"
        );
    }
}

#[test]
fn recursive_struct_fold_synthesizes_record_layer() {
    let src = r#"
struct Node {
    val: int,
    next: Node | #nil,
}

sum_node(n: Node) -> int {
    n.fold((layer: { val: int, next: int | #nil }) -> match layer.next {
        #nil -> layer.val,
        acc -> layer.val + acc,
    })
}
"#;
    let (_interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_fold_plans().len(), 1);
    assert!(typed.rec_fold_plans().values().all(|plan| {
        plan.structurally_terminating
            && matches!(
                typed.arena.get(plan.member_algs[0].layer_ty),
                Some(TypeNode::Record(_))
            )
    }));
}

#[test]
fn mutual_recursive_fold_checks_all_scc_members() {
    let src = r#"
type Expr = #lit(int) | #block(Stmt);
type Stmt = #eval(Expr) | #seq(Stmt, Stmt);

run_expr(e: Expr) -> int {
    local fe = (x: #lit(int) | #block(bool)) -> match x {
        #lit(n) -> n,
        #block(flag) -> if flag { 1 } else { 0 },
    };
    local fs = (s: #eval(int) | #seq(bool, bool)) -> match s {
        #eval(n) -> n > 0,
        #seq(a, b) -> a && b,
    };
    e.fold(Expr: fe, Stmt: fs)
}

run_stmt_reversed(s: Stmt) -> bool {
    local fe = (x: #lit(int) | #block(bool)) -> match x {
        #lit(n) -> n,
        #block(flag) -> if flag { 1 } else { 0 },
    };
    local fs = (st: #eval(int) | #seq(bool, bool)) -> match st {
        #eval(n) -> n > 0,
        #seq(a, b) -> a && b,
    };
    s.fold(Stmt: fs, Expr: fe)
}
"#;
    let (_interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_fold_plans().len(), 2);
    let mut saw_int = false;
    let mut saw_bool = false;
    for plan in typed.rec_fold_plans().values() {
        assert_eq!(plan.scc_members.len(), 2);
        assert_eq!(plan.member_algs.len(), 2);
        if is_subtype(&typed.arena, plan.result_ty, typed.arena.int_ty).unwrap_or(false) {
            saw_int = true;
        }
        if is_subtype(&typed.arena, plan.result_ty, typed.arena.bool_ty).unwrap_or(false) {
            saw_bool = true;
        }
    }
    assert!(saw_int && saw_bool);
}

#[test]
fn fold_bubbles_receiver_and_algebra_failure_atoms() {
    let src = r#"
type List = #nil | #cons(int, List);

fallible_recv(xs: List | #empty) {
    xs.fold((n: #nil | #cons(int, int)) -> match n {
        #nil -> 0,
        #cons(h, t) -> h + t,
    })
}

fallible_alg(xs: List) {
    xs.fold((n: #nil | #cons(int, int)) -> match n {
        #nil -> 0,
        #cons(h, t) -> if h == 0 { #bad } else { h + t },
    })
}
"#;
    let (interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_fold_plans().len(), 2);
    let mut saw_empty = false;
    let mut saw_bad = false;
    for plan in typed.rec_fold_plans().values() {
        assert!(!plan.parallel_independent_children);
        let s = format_type(&typed.arena, &interner, plan.result_ty);
        if s.contains("#empty") {
            saw_empty = true;
        }
        if s.contains("#bad") {
            saw_bad = true;
        }
    }
    assert!(saw_empty && saw_bad);
}

#[test]
fn regular_map_identity_composition_and_map_fold_fusion() {
    let src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));

pipeline(t: Tree(int)) -> int {
    local id_tree = t.map(A: (x: int) -> x);
    local mapped1 = id_tree.map(A: (x: int) -> x > 0);
    local mapped2 = mapped1.map(A: (b: bool) -> if b { 1 } else { 0 });
    mapped2.fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    })
}
"#;
    let (_interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_map_plans().len(), 3);
    assert_eq!(typed.rec_fold_plans().len(), 1);
    let id_count = typed
        .rec_map_plans()
        .values()
        .filter(|p| p.laws.identity_preserving)
        .count();
    let comp_count = typed
        .rec_map_plans()
        .values()
        .filter(|p| p.laws.composed_from_map.is_some())
        .count();
    assert_eq!(id_count, 1);
    assert!(comp_count >= 1);
    for p in typed.rec_map_plans().values() {
        assert!(p.is_recursive);
        assert!(p.laws.map_fold_fusion_ready);
        assert!(typed.arena.contains_mu(p.result_ty));
    }
    assert!(typed.rec_fold_plans().values().all(|fold_plan| {
        fold_plan
            .fused_from_map
            .is_some_and(|mid| typed.rec_map_plan(mid).is_some())
    }));
}

#[test]
fn map_positional_param_requires_name_and_struct_partial_map_preserves_unmapped() {
    let src = r#"
type Box(positional A) = #box(A);
struct Pair(A, B) { first: A, second: B }

ok_positional(b: Box(int)) {
    b.map(A: (x: int) -> x > 0)
}

ok_pair(p: Pair(int, bool), pf: Pair(int, bool) | #bad) {
    _ = pf.map(A: (x: int) -> x + 1);
    p.map(A: (x: int) -> x + 1)
}
"#;
    let (interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_map_plans().len(), 3);
    let mut saw_positional = false;
    let mut saw_pair_preserved = false;
    for plan in typed.rec_map_plans().values() {
        if plan.transforms.iter().any(|t| t.was_positional) {
            saw_positional = true;
        }
        if plan.output_type_args.len() == 2 {
            let s = format_type(&typed.arena, &interner, plan.result_ty);
            assert!(s.contains("bool"), "unmapped B should remain bool: {s}");
            saw_pair_preserved = true;
        }
    }
    assert!(saw_positional && saw_pair_preserved);
}

#[test]
fn map_allows_finite_morphism_codomain_and_does_not_hijack_collections() {
    let src = r#"
type Bag(V) = Map(int, V);
type Fin(V) = (bool ->? V);

map_bag(b: Bag(int)) {
    b.map(V: (x: int) -> x > 0)
}

map_fin(f: Fin(int)) {
    f.map(V: (x: int) -> x + 1)
}

coll_map(xs: [int]) {
    xs.map((x) -> x + 1)
}
"#;
    let (_interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_map_plans().len(), 2);
}

#[test]
fn map_bubbles_callback_failure_atoms_and_disables_pure_fusion() {
    let src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));

fallible_map(t: Tree(int)) {
    t.map(A: (x: int) -> if x == 0 { #zero } else { x })
}
"#;
    let (interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_map_plans().len(), 1);
    for plan in typed.rec_map_plans().values() {
        assert!(!plan.laws.map_fold_fusion_ready);
        assert!(!plan.laws.identity_preserving);
        let s = format_type(&typed.arena, &interner, plan.result_ty);
        assert!(s.contains("#zero"), "expected bubbled #zero in {s}");
    }
}

#[test]
fn negative_controls_fold_ineligible() {
    let cases = [
        // Negative (contravariant) recursive occurrence
        "type Bad = #fn(Bad -> int);\nf(b: Bad) { b.fold((x: any) -> 1) }\n",
        // Recursive type in Set element position
        "type BadSet = #s(Set(BadSet));\nf(b: BadSet) { b.fold((x: any) -> 1) }\n",
        // Non-recursive struct
        "struct Pt { x: int, y: int }\nf(p: Pt) { p.fold((x: any) -> 1) }\n",
    ];
    for src in cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_REC_FOLD_INELIGIBLE),
            "expected {E_REC_FOLD_INELIGIBLE} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }
}

#[test]
fn negative_controls_fold_missing_member_and_alg_mismatch() {
    let missing_cases = [
        // Single missing algebra
        "type L = #nil | #cons(int, L);\nf(x: L) { x.fold() }\n",
        // Single wrong label
        "type L = #nil | #cons(int, L);\nf(x: L) { x.fold(Other: (a: any) -> 1) }\n",
        // Mutual unlabeled
        "type E = #lit(int) | #b(S);\ntype S = #e(E);\nf(x: E) { x.fold((a: any) -> 1) }\n",
        // Mutual missing one member
        "type E = #lit(int) | #b(S);\ntype S = #e(E);\nf(x: E) { x.fold(E: (a: any) -> 1) }\n",
        // Mutual duplicate member
        "type E = #lit(int) | #b(S);\ntype S = #e(E);\nf(x: E) { x.fold(E: (a: any) -> 1, E: (a: any) -> 1) }\n",
        // Mutual unknown member
        "type E = #lit(int) | #b(S);\ntype S = #e(E);\nf(x: E) { x.fold(E: (a: any) -> 1, Z: (a: any) -> 1) }\n",
    ];
    for src in missing_cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_REC_FOLD_MISSING_MEMBER),
            "expected {E_REC_FOLD_MISSING_MEMBER} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }

    let mismatch_cases = [
        // Non-callable algebra
        "type E = #lit(int) | #add(E, E);\nf(x: E) { x.fold(42) }\n",
        // Missing union arm in algebra parameter
        "type E = #lit(int) | #add(E, E);\nf(x: E) { x.fold((n: #lit(int)) -> 1) }\n",
        // Wrong recursive slot type in algebra parameter
        "type E = #lit(int) | #add(E, E);\nf(x: E) { x.fold((n: #lit(int) | #add(bool, bool)) -> 1) }\n",
    ];
    for src in mismatch_cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_REC_FOLD_ALG_MISMATCH),
            "expected {E_REC_FOLD_ALG_MISMATCH} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }
}

#[test]
fn negative_controls_map_ineligible_and_type_mismatch() {
    let ineligible_cases = [
        // Unparameterized recursive type
        "type L = #nil | #cons(int, L);\nf(x: L) { x.map(A: (a: int) -> a) }\n",
        // Positional type param passed unlabeled
        "type Box(positional A) = #box(A);\nf(b: Box(int)) { b.map((x: int) -> x) }\n",
        // Empty .map()
        "type Box(A) = #box(A);\nf(b: Box(int)) { b.map() }\n",
        // Unknown param name
        "type Box(A) = #box(A);\nf(b: Box(int)) { b.map(Z: (x: int) -> x) }\n",
        // Duplicate param name
        "type Box(A) = #box(A);\nf(b: Box(int)) { b.map(A: (x: int) -> x, A: (x: int) -> x) }\n",
        // Non-callable callback
        "type Box(A) = #box(A);\nf(b: Box(int)) { b.map(A: 99) }\n",
        // Contravariant function param position
        "type Sink(A) = A -> int;\nf(s: Sink(int)) { s.map(A: (x: int) -> x) }\n",
        // Map key position
        "type Keyed(K) = Map(K, int);\nf(k: Keyed(int)) { k.map(K: (x: int) -> x) }\n",
        // Set element position
        "type BagSet(K) = Set(K);\nf(k: BagSet(int)) { k.map(K: (x: int) -> x) }\n",
        // Complement position
        "type NegT(A) = !A;\nf(k: NegT(int)) { k.map(A: (x: int) -> x) }\n",
        // Difference RHS position
        "type DiffT(A) = int \\ A;\nf(k: DiffT(int)) { k.map(A: (x: int) -> x) }\n",
    ];
    for src in ineligible_cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_REC_MAP_INELIGIBLE),
            "expected {E_REC_MAP_INELIGIBLE} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }

    // Concrete input type mismatch on mapped callback
    let bad_input = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));
bad(t: Tree(int)) {
    t.map(A: (s: bool) -> if s { 1 } else { 0 })
}
"#;
    let (_interner, typed) = check_src(bad_input);
    assert!(
        diag_codes(&typed).contains(&"E_TYPE_MISMATCH"),
        "expected E_TYPE_MISMATCH, got {:?}",
        diag_codes(&typed)
    );
}

#[test]
fn coverage_edges_direct_chaining_value_positions_and_anonymous_mu()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Direct chained .map.map.fold, top-level Decl::Bind, local typed Stmt::Bind,
    //    named type arg, unannotated if-expr receiver, fallible alg callable, named fn callback.
    let src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));
type List = #nil | #cons(int, List);
type RecBox(A) = { val: A };
type ArrBox(A) = [A];
type VecBox(A) = Vec(A);
type TupBox(A) = (A, int);
struct SNode(A) { v: A, next: SNode(A) | #nil }

sig_helper: int -> int;
top_tree: Tree(A: int) = #leaf(7);
inc(x: int) -> int = x + 1;

direct_chain(flag: bool, a: Tree(int), b: Tree(int), l1: List, l2: List, s1: SNode(int), s2: SNode(int)) -> int {
    _ = top_tree.map(A: inc) else _ -> 0;
    local loc: Tree(int) = top_tree;
    _ = loc.map(A: inc) else _ -> 0;
    local r1 = a.map(A: (x: int) -> x + 1).map(A: (y: int) -> y + 2).fold(
        (n: #leaf(int) | #branch(int, int)) -> match n {
            #leaf(v) -> v,
            #branch(l, r) -> l + r,
        }
    );
    local r2 = (if flag { l1 } else { l2 }).fold((n: #nil | #cons(int, int)) -> match n {
        #nil -> 0,
        #cons(h, t) -> h + t,
    });
    local r3 = (if flag { a.map(A: inc) } else { b.map(A: inc) }).fold(
        (n: #leaf(int) | #branch(int, int)) -> match n {
            #leaf(v) -> v,
            #branch(l, r) -> l + r,
        }
    );
    local r4 = (if flag { s1.map(A: inc) } else { s2.map(A: inc) }).fold(
        (n: { v: int, next: int | #nil }) -> match n.next {
            #nil -> n.v,
            acc -> n.v + acc,
        }
    );
    _ = b.map(A: (x: int) -> x) else _ -> 0;
    r1 + r2 + r3 + r4
}

raw_unapplied_tree(t: Tree) {
    t.map(A: (x: int) -> x + 1)
}

fallible_callable_alg(xs: List, alg: ((#nil | #cons(int, int)) -> int) | #noAlg) {
    xs.fold(alg)
}

value_pos_containers(r: RecBox(int), a: ArrBox(int), v: VecBox(int), t: TupBox(int)) {
    _ = r.map(A: (x: int) -> x > 0);
    _ = a.map(A: (x: int) -> x > 0);
    _ = v.map(A: (x: int) -> x > 0);
    _ = t.map(A: (x: int) -> x > 0);
    0
}
"#;
    let (_interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    for &eid in typed.rec_fold_plans().keys() {
        assert!(typed.rec_fold_plan(eid).is_some());
    }
    assert!(typed.rec_fold_plans().len() >= 3);
    assert!(typed.rec_map_plans().len() >= 7);

    // 2. Additional non-value-position & primitive / collection non-interference negative controls.
    let more_ineligible = [
        // Primitive non-parameterized receiver & unannotated parameter receiver
        "f() { 42.map(A: (x: int) -> x) }\n",
        "f(u) { u.map(A: (x: int) -> x) }\n",
        // Binary lambda callback rejected as non-unary
        "type Box(A) = #box(A);\nf(b: Box(int)) { b.map(A: (x: int, y: int) -> x + y) }\n",
        // Intersection, Range, total Fn ret, non-finite partial arrow, user wrapper app
        "type AndBad(A) = A & int;\nf(x: AndBad(int)) { x.map(A: (v: int) -> v) }\n",
        "type RngBad(A) = Range(A);\nf(x: RngBad(int)) { x.map(A: (v: int) -> v) }\n",
        "type FnRetBad(A) = int -> A;\nf(x: FnRetBad(int)) { x.map(A: (v: int) -> v) }\n",
        "type InfMapBad(A) = int ->? A;\nf(x: InfMapBad(int)) { x.map(A: (v: int) -> v) }\n",
        "type Wrap(B) = #w(B);\ntype Outer(A) = Wrap(A);\nf(x: Outer(int)) { x.map(A: (v: int) -> v) }\n",
        // Deep nested non-value occurrences exercising subtree_mentions_any over all AstType kinds
        "type BadArrKey(A) = Map([A], int);\nf(x: BadArrKey(int)) { x.map(A: (v: int) -> v) }\n",
        "type BadTupKey(A) = Map((A, int), int);\nf(x: BadTupKey(int)) { x.map(A: (v: int) -> v) }\n",
        "type BadRecKey(A) = Set({ a: A });\nf(x: BadRecKey(int)) { x.map(A: (v: int) -> v) }\n",
        "type BadArrowKey(A) = Set(int -> A);\nf(x: BadArrowKey(int)) { x.map(A: (v: int) -> v) }\n",
        "type BadDiffKey(A) = Set(A \\ #none);\nf(x: BadDiffKey(int)) { x.map(A: (v: int) -> v) }\n",
        "type BadNotKey(A) = Set(!A);\nf(x: BadNotKey(int)) { x.map(A: (v: int) -> v) }\n",
        // Difference LHS position rejected (design/04-01 §5.3)
        "type DiffBase(A) = A \\ 0;\nf(x: DiffBase(int)) { x.map(A: (v: int) -> v - v) }\n",
    ];
    for s in more_ineligible {
        let (_interner, typed) = check_src(s);
        assert!(
            diag_codes(&typed).contains(&E_REC_MAP_INELIGIBLE),
            "expected {E_REC_MAP_INELIGIBLE} for `{s}`, got {:?}",
            diag_codes(&typed)
        );
    }

    // Collection .fold & named .map on plain array do not hijack into rec_fold.
    let coll_src = r#"
c_fold(xs: [int]) { xs.fold(0, (a, b) -> a + b) }
c_named_map(xs: [int]) { xs.map(A: (x: int) -> x) }
"#;
    let (_interner, coll_typed) = check_src(coll_src);
    assert!(coll_typed.rec_fold_plans().is_empty());
    assert!(coll_typed.rec_map_plans().is_empty());

    // 3. Direct anonymous Mu .fold (valid & ineligible) via resolve_call API.
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), "", &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = zed_check::TypeEnv::new(&resolved, &mut interner);
    let fold_sym = interner.intern("fold");
    let leaf_sym = interner.intern("leaf");
    let node_sym = interner.intern("node");
    let mv0 = env.arena.mu_var(0);
    let leaf_ty = env.arena.atom_payload(leaf_sym, env.arena.int_ty);
    let pair_mv = env.arena.tuple([mv0, mv0]);
    let node_ty = env.arena.atom_payload(node_sym, pair_mv);
    let body = env.arena.union([leaf_ty, node_ty]);
    let anon_mu = env.arena.mu(None, body).map_err(|e| format!("{e:?}"))?;
    let pair_int = env.arena.tuple([env.arena.int_ty, env.arena.int_ty]);
    let node_int = env.arena.atom_payload(node_sym, pair_int);
    let layer_ty = env.arena.union([leaf_ty, node_int]);
    let alg_ty = env.arena.func([layer_ty], env.arena.int_ty);
    let res = zed_check::calls::resolve_call(
        &mut env,
        &parsed.arena,
        &resolved,
        &interner,
        zed_check::calls::CallSite {
            call_id: zed_syntax::ast::ExprId(0),
            callee_expr: None,
            callee_ty: None,
            callee_name: fold_sym,
            span: zed_span::Span::synthetic(),
        },
        &[
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: anon_mu,
                span: zed_span::Span::synthetic(),
            },
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: alg_ty,
                span: zed_span::Span::synthetic(),
            },
        ],
    );
    assert_eq!(res, env.arena.int_ty);

    // Ineligible anonymous negative Mu: mu X. X -> int
    let neg_body = env.arena.func([mv0], env.arena.int_ty);
    let neg_mu = env.arena.mu(None, neg_body).map_err(|e| format!("{e:?}"))?;
    let _ = zed_check::calls::resolve_call(
        &mut env,
        &parsed.arena,
        &resolved,
        &interner,
        zed_check::calls::CallSite {
            call_id: zed_syntax::ast::ExprId(1),
            callee_expr: None,
            callee_ty: None,
            callee_name: fold_sym,
            span: zed_span::Span::synthetic(),
        },
        &[
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: neg_mu,
                span: zed_span::Span::synthetic(),
            },
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: alg_ty,
                span: zed_span::Span::synthetic(),
            },
        ],
    );
    assert!(env.diags.iter().any(|d| d.code == E_REC_FOLD_INELIGIBLE));
    Ok(())
}

#[test]
fn mutual_fold_bubbles_sibling_failure_atoms() -> Result<(), String> {
    let src = r#"
type Expr = #lit(int) | #block(Stmt);
type Stmt = #eval(Expr);

run(e: Expr) {
    local fe = (n: #lit(int) | #block(bool)) -> match n {
        #lit(k) -> k,
        #block(ok) -> if ok { 1 } else { 0 },
    };
    local fs = (s: #eval(int)) -> match s {
        #eval(v) -> if v > 0 { true } else { #bad },
    };
    e.fold(Expr: fe, Stmt: fs)
}
"#;
    let (interner, typed) = check_src(src);
    assert!(
        !typed.has_errors(),
        "expected mutual fold with sibling failure atom to check cleanly, got {:?}",
        diag_codes(&typed)
    );
    let plan = typed
        .rec_fold_plans()
        .values()
        .next()
        .ok_or_else(|| "expected RecFoldPlan".to_owned())?;
    assert!(
        !plan.parallel_independent_children,
        "sibling failure atom must disable parallel_independent_children"
    );
    let ret_s = format_type(&typed.arena, &interner, plan.result_ty);
    assert!(
        ret_s.contains("#bad"),
        "sibling failure atom #bad must bubble into mutual fold result, got `{ret_s}`"
    );
    Ok(())
}

#[test]
fn map_rejects_non_uniform_recursive_args_and_poisoned_decls() {
    let bad_cases = [
        // A flows into contravariant slot B via recursive Apply (both replacing A and duplicating A)
        "type BadFlow(A, B) = #leaf(A) | #sink(B -> int) | #step(BadFlow(int, A));\nf(x: BadFlow(int, int)) { x.map(A: (v: int) -> v > 0) }\n",
        "type DupFlow(A, B) = #leaf(A) | #sink(B -> int) | #step(DupFlow(A, A));\nf(x: DupFlow(int, int)) { x.map(A: (v: int) -> v > 0) }\n",
        // A wrapped inside A -> int in recursive Apply
        "type BadConst(A, B) = #a(A) | #b(B -> int) | #next(BadConst(int, A -> int));\nf(x: BadConst(int, int)) { x.map(A: (v: int) -> v > 0) }\n",
        // Swapped recursive args (A, B) -> (B, A)
        "type Swap(A, B) = #a(A) | #b(B) | #flip(Swap(B, A));\nf(s: Swap(int, int)) { s.map(A: (v: int) -> v > 0) }\n",
        // Poisoned non-regular recursive type
        "type Nest(A) = #tip(A) | #wrap(Nest((A, A)));\nf(n: Nest(int)) { n.map(A: (v: int) -> v + 1) }\n",
        // Omitted mapped param in recursive Apply
        "type Omit(A, B) = #leaf(A, B) | #next(Omit(B: B));\nf(o: Omit(int, bool)) { o.map(A: (v: int) -> v > 0) }\n",
    ];
    for src in bad_cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_REC_MAP_INELIGIBLE),
            "expected {E_REC_MAP_INELIGIBLE} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }

    // Positive: uniform recursive Apply with named args & untouched sibling param
    let ok_src = r#"
type PairTree(A, B) = #leaf(A, B) | #node(PairTree(A: A, B: B), PairTree(A, B));
f(t: PairTree(int, bool)) {
    t.map(A: (x: int) -> x > 0)
}
"#;
    let (_interner, typed) = check_src(ok_src);
    assert!(
        !typed.has_errors(),
        "unexpected diags on uniform PairTree.map: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_map_plans().len(), 1);
}

#[test]
fn receiver_preserves_concrete_args_across_aliases_blocks_calls_and_checks_any()
-> Result<(), String> {
    let ok_src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));
type Pair(A, B) = (A, B);

mk_tree() -> Tree(int) = #leaf(1);
Tree.id_self() -> Tree(int) = #leaf(2);

check_all(t: Tree(int), p: Pair(int, bool), any_t: Tree(any)) -> int {
    local t2 = t;
    local t3 = t2;
    local r1 = t3.fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    });
    local r2 = (t).fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    });
    local r3 = { _ = 0; t2 }.fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    });
    local r4 = mk_tree().fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    });
    local r5 = t.id_self().fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    });
    local p2 = p;
    _ = p2.map(A: (x: int) -> x > 0);
    _ = any_t.map(A: (x: any) -> 1) else _ -> 0;
    r1 + r2 + r3 + r4 + r5
}
"#;
    let (interner, typed) = check_src(ok_src);
    assert!(
        !typed.has_errors(),
        "unexpected diags: {:?}",
        diag_codes(&typed)
    );
    assert_eq!(typed.rec_fold_plans().len(), 5);
    assert_eq!(typed.rec_map_plans().len(), 2);
    // Verify p2.map preserved B = bool in output_type_args
    let pair_plan = typed
        .rec_map_plans()
        .values()
        .find(|p| interner.resolve(p.target_name) == Some("Pair"))
        .ok_or_else(|| "expected Pair map plan".to_owned())?;
    assert_eq!(pair_plan.output_type_args.len(), 2);
    assert_eq!(
        format_type(&typed.arena, &interner, pair_plan.output_type_args[1].1),
        "bool"
    );

    // Negative: mismatched callback input must be caught across alias, parens, block, call-return, and Tree(any)
    let mismatch_cases = [
        "type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\nf(t: Tree(int)) { local t2 = t; t2.map(A: (s: bool) -> 1) }\n",
        "type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\nf(t: Tree(int)) { (t).map(A: (s: bool) -> 1) }\n",
        "type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\nf(t: Tree(int)) { { _ = 0; t }.map(A: (s: bool) -> 1) }\n",
        "type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\nmk() -> Tree(int) = #leaf(1);\nf() { mk().map(A: (s: bool) -> 1) }\n",
        "type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\nf(t: Tree(any)) { t.map(A: (x: int) -> x + 1) }\n",
    ];
    for src in mismatch_cases {
        let (_interner, typed) = check_src(src);
        assert!(
            diag_codes(&typed).contains(&E_TYPE_MISMATCH),
            "expected {E_TYPE_MISMATCH} for `{src}`, got {:?}",
            diag_codes(&typed)
        );
    }
    Ok(())
}

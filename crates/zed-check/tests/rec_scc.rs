#![forbid(unsafe_code)]
//! Integration tests & negative controls for `R4-02a/rec-scc`: recursive
//! `type`/`struct` `Mu` lowering, field-wise SCC splitting, `E_REC_*` rejection,
//! negative-recursive call classification, Bourdoncle WTO widening, and `fix_check`.

use std::error::Error;

use zed_check::diag::{E_DUPLICATE_FIELD, E_INVALID_OPERATOR, E_UNKNOWN_TYPE};
use zed_check::{
    E_REC_NON_CONTRACTIVE, E_REC_NON_MONOTONE, E_REC_NON_REGULAR, NonTotalReason, TypedUnit,
    check_module_source,
};
use zed_domains::{Bound, FloatInterval, Interval};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_syntax::ParseOutput;
use zed_types::{FloatDomain, TypeArena, TypeNode, is_equiv, is_subtype, unfold_mu};

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, parsed, resolved, typed)
}

fn check_ok(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let (interner, parsed, resolved, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected type errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    (interner, parsed, resolved, typed)
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("def `{name}` not found"))
}

fn fn_ret_ty(typed: &TypedUnit, def_id: DefId) -> Result<zed_types::TypeId, String> {
    let fn_ty = typed
        .def_type(def_id)
        .ok_or_else(|| format!("missing def_type for {def_id:?}"))?;
    match typed.arena.get(fn_ty) {
        Some(TypeNode::Fn { ret, .. }) => Ok(*ret),
        other => Err(format!("expected Fn type, got {other:?}")),
    }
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
fn recursive_type_and_struct_mu_lowering_and_field_wise_splitting() -> TestRes {
    let src = r#"
type Tree = #leaf(int) | #node(Tree, Tree);
type EvenList = #nil | #even(int, OddList);
type OddList = #odd(int, EvenList);
type BoxList(positional A) = #nil | #cons(A, BoxList(A));
type Opt(positional T) = T | #none;

struct Meta { label: Utf8String, weight: int }
struct Node {
    tag: int,
    meta: Meta,
    children: [Node],
}

struct Loc { line: int }
struct ExprRec {
    import Loc,
    code: int,
    stmt: StmtRec | #none,
}
struct StmtRec {
    id: int,
    expr: ExprRec,
}

struct BoxNode(positional T) {
    val: T,
    kids: [BoxNode(T)],
}

struct TreeRec { label: int, children: TreeChildren }
type TreeChildren = #empty | #cons(TreeRec, TreeChildren);
type MapRec = #m(MapWrap);
type MapWrap = Map(int, MapRec);
type NegWrap = #wrap(NegLoop);
type NegLoop = (NegWrap) -> int;

@invariant(true);
mk_leaf(v: int) -> Tree = #leaf(v);
mk_tree(a: Tree, b: Tree) -> Tree = #node(a, b);
mk_even() -> EvenList = #even(1, #odd(2, #nil));
mk_node(m: Meta) -> Node = Node(tag: 7, meta: m, children: []);
node_tag(n: Node) -> int = n.tag;
node_weight(n: Node) -> int = n.meta.weight;
node_kids(n: Node) -> [Node] = n.children;
expr_line(e: ExprRec) -> int = e.line;
use_opt(x: Opt) -> Opt = x;
use_box(b: BoxList) -> BoxList = b;
"#;
    let (interner, _parsed, resolved, mut typed) = check_ok(src);

    let tree_def = find_def(&resolved, &interner, "Tree")?;
    let even_def = find_def(&resolved, &interner, "EvenList")?;
    let odd_def = find_def(&resolved, &interner, "OddList")?;
    let node_def = find_def(&resolved, &interner, "Node")?;
    let expr_def = find_def(&resolved, &interner, "ExprRec")?;
    let stmt_def = find_def(&resolved, &interner, "StmtRec")?;

    // Fold eligibility & strict positivity metadata.
    assert!(typed.rec_summary().is_fold_eligible_type(tree_def));
    assert!(!typed.rec_summary().is_negative_rec_type(tree_def));
    assert!(typed.rec_summary().is_fold_eligible_type(even_def));
    assert!(typed.rec_summary().is_fold_eligible_type(odd_def));
    assert!(typed.rec_summary().is_fold_eligible_type(node_def));
    assert!(!typed.rec_summary().is_negative_rec_type(node_def));
    assert!(typed.rec_summary().is_fold_eligible_type(expr_def));
    assert!(typed.rec_summary().is_fold_eligible_type(stmt_def));

    // Exact Mu unfolding equivalence on Tree.
    let mk_leaf_def = find_def(&resolved, &interner, "mk_leaf")?;
    let tree_ty = fn_ret_ty(&typed, mk_leaf_def)?;
    assert!(matches!(
        typed.arena.get(tree_ty),
        Some(TypeNode::Mu { .. })
    ));
    let unfolded = unfold_mu(&mut typed.arena, tree_ty)?;
    assert!(is_equiv(&typed.arena, tree_ty, unfolded)?);

    // Field-wise SCC splitting on Node: `tag` and `meta` are acyclic; ONLY `children` is cyclic.
    let node_split = typed
        .rec_summary()
        .struct_field_split(node_def)
        .ok_or("missing Node field split")?;
    let tag_sym = interner.get("tag").ok_or("missing tag")?;
    let meta_sym = interner.get("meta").ok_or("missing meta")?;
    let children_sym = interner.get("children").ok_or("missing children")?;
    assert!(node_split.acyclic_fields.contains(&tag_sym));
    assert!(node_split.acyclic_fields.contains(&meta_sym));
    assert!(!node_split.acyclic_fields.contains(&children_sym));
    assert_eq!(node_split.cyclic_fields, vec![children_sym]);
    assert!(node_split.field_scc_count >= 3);

    // Independent unsplit Bekic mu_group equivalence for Node.
    let node_info = typed
        .struct_info(node_def)
        .ok_or("missing Node struct info")?
        .clone();
    assert!(matches!(
        typed.arena.get(node_info.record_ty),
        Some(TypeNode::Mu { .. })
    ));
    let meta_info = typed
        .struct_info(find_def(&resolved, &interner, "Meta")?)
        .ok_or("missing Meta")?
        .clone();
    let mut ref_arena = TypeArena::new();
    let label_sym = interner.get("label").ok_or("missing label")?;
    let weight_sym = interner.get("weight").ok_or("missing weight")?;
    let ref_meta = ref_arena.record([
        (label_sym, ref_arena.str_ty),
        (weight_sym, ref_arena.int_ty),
    ]);
    let v0 = ref_arena.mu_var(0);
    let kids_ty = ref_arena.array(v0);
    let node_body = ref_arena.record([
        (tag_sym, ref_arena.int_ty),
        (meta_sym, ref_meta),
        (children_sym, kids_ty),
    ]);
    let manual_node = ref_arena.mu_group(&[(interner.get("Node"), node_body)])?[0];
    // Re-build inside `typed.arena` to test direct `is_equiv`.
    let v0_t = typed.arena.mu_var(0);
    let kids_t = typed.arena.array(v0_t);
    let body_t = typed.arena.record([
        (tag_sym, typed.arena.int_ty),
        (meta_sym, meta_info.record_ty),
        (children_sym, kids_t),
    ]);
    let unsplit_node = typed.arena.mu_group(&[(interner.get("Node"), body_t)])?[0];
    assert!(is_equiv(&typed.arena, node_info.record_ty, unsplit_node)?);
    assert!(matches!(
        ref_arena.get(manual_node),
        Some(TypeNode::Mu { .. })
    ));

    // Mutually recursive structs ExprRec / StmtRec field-wise split.
    let expr_split = typed
        .rec_summary()
        .struct_field_split(expr_def)
        .ok_or("missing ExprRec split")?;
    let stmt_split = typed
        .rec_summary()
        .struct_field_split(stmt_def)
        .ok_or("missing StmtRec split")?;
    let line_sym = interner.get("line").ok_or("missing line")?;
    let code_sym = interner.get("code").ok_or("missing code")?;
    let stmt_sym = interner.get("stmt").ok_or("missing stmt")?;
    let id_sym = interner.get("id").ok_or("missing id")?;
    let expr_sym = interner.get("expr").ok_or("missing expr")?;
    assert!(expr_split.acyclic_fields.contains(&line_sym));
    assert!(expr_split.acyclic_fields.contains(&code_sym));
    assert_eq!(expr_split.cyclic_fields, vec![stmt_sym]);
    assert_eq!(stmt_split.acyclic_fields, vec![id_sym]);
    assert_eq!(stmt_split.cyclic_fields, vec![expr_sym]);

    // Mixed struct + type SCC (`TreeRec` <-> `TreeChildren`) splits `label` acyclic vs `children` cyclic.
    let tree_rec_def = find_def(&resolved, &interner, "TreeRec")?;
    let tr_split = typed
        .rec_summary()
        .struct_field_split(tree_rec_def)
        .ok_or("missing TreeRec split")?;
    assert_eq!(tr_split.acyclic_fields, vec![label_sym]);
    assert_eq!(
        tr_split.cyclic_fields,
        vec![interner.get("children").ok_or("missing children")?]
    );
    // Mutual Map & negative-wrapped Bekic non-head fold eligibility.
    assert!(
        typed
            .rec_summary()
            .is_fold_eligible_type(find_def(&resolved, &interner, "MapWrap")?)
    );
    assert!(
        !typed
            .rec_summary()
            .is_fold_eligible_type(find_def(&resolved, &interner, "NegWrap")?)
    );
    assert!(
        typed
            .rec_summary()
            .is_negative_rec_type(find_def(&resolved, &interner, "NegLoop")?)
    );

    Ok(())
}

#[test]
fn invalid_recursive_types_rejected_with_structured_diagnostics() -> TestRes {
    let cases = [
        ("type Bad = Bad;", E_REC_NON_CONTRACTIVE),
        ("type BadU = BadU | int;", E_REC_NON_CONTRACTIVE),
        ("type A = B;\ntype B = A;", E_REC_NON_CONTRACTIVE),
        (
            "type Nest(positional A) = #leaf(A) | #node(Nest((A, A)));",
            E_REC_NON_REGULAR,
        ),
        (
            "type Deep(positional A) = #z(A) | #s(Deep(Deep(A)));",
            E_REC_NON_REGULAR,
        ),
        (
            "struct BadBox(positional A) { next: [BadBox((A, A))] }",
            E_REC_NON_REGULAR,
        ),
        ("type BadNot = !BadNot;", E_REC_NON_CONTRACTIVE),
        ("type BadNotBox = #box(!BadNotBox);", E_REC_NON_MONOTONE),
        (
            "type BadDiffBox = #box(int \\ BadDiffBox);",
            E_REC_NON_MONOTONE,
        ),
        ("type Odd = (Odd) -> (#a & #b);", E_REC_NON_MONOTONE),
    ];

    for (src, expected_code) in cases {
        let (_interner, _parsed, _resolved, typed) = check(src);
        let codes = diag_codes(&typed);
        assert!(
            codes.contains(&expected_code),
            "expected `{expected_code}` for:\n{src}\ngot: {codes:?}"
        );
    }

    // Named type-argument non-regular recursion & local cyclic type/struct rejection.
    let named_src = "type PairNest(X) = #z(X) | #s(PairNest(X: (X, X)));";
    let (_, _, _, named_typed) = check(named_src);
    assert!(diag_codes(&named_typed).contains(&E_REC_NON_REGULAR));

    // Round-2 Finding 2: nested recursive apps inside Array/Tuple MUST emit
    // `E_REC_NON_REGULAR` with ZERO spurious `E_UNKNOWN_TYPE`.
    let nested_non_reg_cases = [
        "type NestArr(positional A) = #nil | #cons(A, NestArr([NestArr(A)]));",
        "struct NestStruct(positional A) { next: #nil | NestStruct([NestStruct(A)]) }",
        "type NestTup(positional A) = #nil | #cons(A, NestTup((int, NestTup(A))));",
    ];
    for src in nested_non_reg_cases {
        let (_, _, _, typed) = check(src);
        let codes = diag_codes(&typed);
        assert!(
            codes.contains(&E_REC_NON_REGULAR),
            "expected E_REC_NON_REGULAR for:\n{src}\ngot: {codes:?}"
        );
        assert!(
            !codes.contains(&E_UNKNOWN_TYPE),
            "unexpected spurious E_UNKNOWN_TYPE for:\n{src}\ngot: {codes:?}"
        );
    }

    // Round-2 Finding 1: conflicting imported + own recursive struct field MUST emit `E_DUPLICATE_FIELD`.
    let dup_rec_cases = [
        "struct BaseA { x: int }\nstruct ChildB { import BaseA, x: [ChildB] }",
        "struct BaseA { x: int }\nstruct ChildB { x: [ChildB], import BaseA }",
    ];
    for src in dup_rec_cases {
        let (_, _, _, typed) = check(src);
        let codes = diag_codes(&typed);
        assert!(
            codes.contains(&E_DUPLICATE_FIELD),
            "expected E_DUPLICATE_FIELD for:\n{src}\ngot: {codes:?}"
        );
    }

    let local_cyc_src = r#"
f() {
  type LocalCyc = LocalCyc;
  struct LocalS { self_f: LocalS }
  0
}
"#;
    let (_, _, _, local_typed) = check(local_cyc_src);
    assert!(diag_codes(&local_typed).contains(&E_UNKNOWN_TYPE));

    Ok(())
}

#[test]
fn negative_recursive_types_typecheck_and_flag_non_total_call_sites() -> TestRes {
    let src = r#"
type Loop = (Loop) -> int;
struct Node { tag: int, kids: [Node] }
type Visitor = (Node, Visitor) -> int;
type Callback = ((int) -> int, Callback) -> int;

@checked
run_loop(f: Loop) -> int = f(f);
make_loop() -> Loop = (x) -> x(x);
run_visitor(n: Node, v: Visitor) -> int = v(n, v);
run_cb(c: Callback) -> int = c((n) -> n + 1, c);
apply_plain(g: (int) -> int, s: Utf8String) -> int {
  local tbl[i in 0..<2] = i with tbl[-1] = 0;
  _ = "v=${s}";
  g(1)
}
read_node(n: Node) -> int = n.tag;
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);

    let loop_def = find_def(&resolved, &interner, "Loop")?;
    let visitor_def = find_def(&resolved, &interner, "Visitor")?;
    let cb_def = find_def(&resolved, &interner, "Callback")?;
    let node_def = find_def(&resolved, &interner, "Node")?;

    assert!(typed.rec_summary().is_negative_rec_type(loop_def));
    assert!(!typed.rec_summary().is_fold_eligible_type(loop_def));
    assert!(typed.rec_summary().is_negative_rec_type(visitor_def));
    assert!(!typed.rec_summary().is_fold_eligible_type(visitor_def));
    assert!(typed.rec_summary().is_negative_rec_type(cb_def));
    assert!(!typed.rec_summary().is_negative_rec_type(node_def));
    assert!(typed.rec_summary().is_fold_eligible_type(node_def));

    let run_loop_def = find_def(&resolved, &interner, "run_loop")?;
    let make_loop_def = find_def(&resolved, &interner, "make_loop")?;
    let run_vis_def = find_def(&resolved, &interner, "run_visitor")?;
    let run_cb_def = find_def(&resolved, &interner, "run_cb")?;
    let read_node_def = find_def(&resolved, &interner, "read_node")?;

    let sites = &typed.rec_summary().non_total_calls;
    assert_eq!(
        sites.len(),
        4,
        "expected exactly 4 non-total call sites (f(f), x(x), v(n, v), c(..., c)), got: {sites:?}"
    );
    assert!(
        sites
            .iter()
            .all(|s| s.reason == NonTotalReason::NegativeRecursiveType)
    );
    let owners: Vec<Option<DefId>> = sites.iter().map(|s| s.enclosing_def).collect();
    assert!(owners.contains(&Some(run_loop_def)));
    assert!(owners.contains(&Some(make_loop_def)));
    assert!(owners.contains(&Some(run_vis_def)));
    assert!(owners.contains(&Some(run_cb_def)));
    assert!(!owners.contains(&Some(read_node_def)));

    Ok(())
}

#[test]
fn mutual_recursion_bourdoncle_wto_widening_and_clean_narrowing() -> TestRes {
    let src = r#"
is_even(n: int) = if n == 0 { true } else { is_odd(n - 1) };
is_odd(n: int) = if n == 0 { false } else { is_even(n - 1) };

count_up(n: int) = if n <= 0 { 0 } else { count_up(n - 1) + 1 };
count_down(n: int) = if n <= 0 { 0 } else { count_down(n - 1) - 1 };
grow_f64(n: int) = if n <= 0 { 0.0 } else { grow_f64(n - 1) + 1.0 };
grow_f32(n: int) = if n <= 0 { 0.0f32 } else { grow_f32(n - 1) + 1.0f32 };
mk_list(n: int) = if n <= 0 { #nil } else { #cons(n, mk_list(n - 1)) };
div_loop(n: int) = div_loop(n);

ring_a(n: int) = if n <= 0 { 0 } else { ring_b(n - 1) };
ring_b(n: int) = if n <= 0 { 1 } else { ring_c(n - 1) };
ring_c(n: int) = if n <= 0 { 2 } else { ring_a(n - 1) + 1 };

even_ann(n: int) -> bool = if n == 0 { true } else { odd_ann(n - 1) };
odd_ann(n: int) -> bool = if n == 0 { false } else { even_ann(n - 1) };

mix_ann(n: int) -> int = if n <= 0 { 0 } else { mix_unann(n - 1) };
mix_unann(n: int) = if n <= 0 { 0 } else { mix_ann(n - 1) + 1 };

ov_rec(x: int) = if x <= 0 { 0 } else { ov_rec(x - 1) + 1 };
ov_rec(x: Utf8String) = x;
use_ov(n: int) -> int = ov_rec(n);

@checked
ann_rec(n: int) = if n <= 0 { 0 } else { ann_rec(n - 1) + 1 };

fig_a(n: int) = if n <= 0 { 0 } else { fig_b(n - 1) };
fig_b(n: int) = if n <= 0 { 1 } else if n == 1 { fig_a(n - 1) } else { fig_c(n - 1) + 1 };
fig_c(n: int) = if n <= 0 { 2 } else { fig_b(n - 1) };
"#;
    let (interner, _parsed, resolved, mut typed) = check_ok(src);

    // 1. Finite mutual recursion `is_even` / `is_odd` converges exactly to `bool` without widening.
    let even_def = find_def(&resolved, &interner, "is_even")?;
    let odd_def = find_def(&resolved, &interner, "is_odd")?;
    let even_ret = fn_ret_ty(&typed, even_def)?;
    let odd_ret = fn_ret_ty(&typed, odd_def)?;
    assert!(is_equiv(&typed.arena, even_ret, typed.arena.bool_ty)?);
    assert!(is_equiv(&typed.arena, odd_ret, typed.arena.bool_ty)?);
    let eo_scc = typed
        .rec_summary()
        .fn_scc_of(even_def)
        .ok_or("missing even/odd SCC")?;
    assert_eq!(eo_scc.members.len(), 2);
    assert!(eo_scc.members.contains(&odd_def));
    assert!(!eo_scc.widened);

    // 2. Ascending integer recursion widens to `int[0..]`.
    let up_def = find_def(&resolved, &interner, "count_up")?;
    let up_ret = fn_ret_ty(&typed, up_def)?;
    let ge_zero = typed.arena.int_interval(Interval::at_least(Int::zero()));
    let small_range = typed.arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(10i64)),
    ));
    assert!(is_equiv(&typed.arena, up_ret, ge_zero)?);
    assert!(!is_subtype(&typed.arena, up_ret, small_range)?);
    let up_scc = typed
        .rec_summary()
        .fn_scc_of(up_def)
        .ok_or("missing count_up SCC")?;
    assert!(up_scc.widened);
    assert!(up_scc.wto_iterations >= 3);

    // 3. Descending integer recursion widens to `int[..=0]`.
    let dn_def = find_def(&resolved, &interner, "count_down")?;
    let dn_ret = fn_ret_ty(&typed, dn_def)?;
    let le_zero = typed.arena.int_interval(Interval::at_most(Int::zero()));
    assert!(is_equiv(&typed.arena, dn_ret, le_zero)?);

    // 4. Float chains (`f64` and `f32`) widen monotonically via `FloatInterval::widen` (`>= 0.0`).
    let f64_ret = fn_ret_ty(&typed, find_def(&resolved, &interner, "grow_f64")?)?;
    let f32_ret = fn_ret_ty(&typed, find_def(&resolved, &interner, "grow_f32")?)?;
    let f64_ge0 = typed.arena.float(FloatDomain::F64(FloatInterval::closed(
        CanonF64::new(0.0),
        CanonF64::new(f64::INFINITY),
        false,
    )));
    let f32_ge0 = typed.arena.float(FloatDomain::F32(FloatInterval::closed(
        CanonF32::new(0.0),
        CanonF32::new(f32::INFINITY),
        false,
    )));
    assert!(is_subtype(&typed.arena, f64_ret, f64_ge0)?);
    assert!(is_subtype(&typed.arena, f32_ret, f32_ge0)?);
    let fig_ret = fn_ret_ty(&typed, find_def(&resolved, &interner, "fig_a")?)?;
    assert!(is_subtype(&typed.arena, fig_ret, ge_zero)?);

    // 5. Compound atom chain widens cleanly without oscillating.
    let list_def = find_def(&resolved, &interner, "mk_list")?;
    let list_ret = fn_ret_ty(&typed, list_def)?;
    let nil_sym = interner.get("nil").ok_or("missing nil")?;
    let cons_sym = interner.get("cons").ok_or("missing cons")?;
    let nil_ty = typed.arena.atom(nil_sym);
    let cons_any = typed.arena.atom_any_payload(cons_sym);
    let list_sup = typed.arena.union([nil_ty, cons_any]);
    assert!(is_subtype(&typed.arena, list_ret, list_sup)?);
    assert!(
        typed
            .rec_summary()
            .fn_scc_of(list_def)
            .is_some_and(|s| s.widened)
    );

    // 6. Divergent recursion converges in 1 step to `never`.
    let div_ret = fn_ret_ty(&typed, find_def(&resolved, &interner, "div_loop")?)?;
    assert_eq!(div_ret, typed.arena.never);

    // 7. 3-way mutual ring converges with widening to `int[0..]`.
    let ra_def = find_def(&resolved, &interner, "ring_a")?;
    let ra_ret = fn_ret_ty(&typed, ra_def)?;
    assert!(is_subtype(&typed.arena, ra_ret, ge_zero)?);
    assert_eq!(
        typed
            .rec_summary()
            .fn_scc_of(ra_def)
            .map(|s| s.members.len()),
        Some(3)
    );

    // 8. Annotated recursive SCC uses 1-pass fast path (`wto_iterations == 1`, `widened == false`).
    let ann_def = find_def(&resolved, &interner, "even_ann")?;
    let ann_scc = typed
        .rec_summary()
        .fn_scc_of(ann_def)
        .ok_or("missing even_ann SCC")?;
    assert_eq!(ann_scc.wto_iterations, 1);
    assert!(!ann_scc.widened);

    // 9. Negative control: genuine type error inside unannotated recursive body is emitted ONCE
    //    (not duplicated across speculative WTO iterations).
    let bad_src = r#"bad_rec(n: int) = if n <= 0 { 0 } else { bad_rec(n - 1) + "boom" };"#;
    let (_, _, _, bad_typed) = check(bad_src);
    let inv_ops = bad_typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_INVALID_OPERATOR)
        .count();
    assert_eq!(
        inv_ops, 1,
        "expected exactly 1 E_INVALID_OPERATOR on final pass, got {inv_ops}"
    );

    // 10. Static value cycle (`rec_bind -> rec_bind_fn -> rec_bind`) is rejected fail-closed with
    //     `E_VALUE_CYCLE` instead of widening in WTO.
    let cyc_bind_src = r#"
rec_bind_fn(n: int) = if n <= 0 { rec_bind } else { rec_bind_fn(n - 1) + 1 };
rec_bind = rec_bind_fn(0);
"#;
    let (_, _, _, cyc_typed) = check(cyc_bind_src);
    assert!(
        cyc_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == "E_VALUE_CYCLE"),
        "expected E_VALUE_CYCLE on cyclic Decl::Bind, got: {:?}",
        cyc_typed.diags.as_slice()
    );

    Ok(())
}

#[test]
fn non_recursive_unit_has_empty_rec_summary_and_fast_path() -> TestRes {
    let src = r#"
struct Pt { x: int, y: int }
type AliasInt = int;
add_pt(p: Pt) -> AliasInt = p.x + p.y;
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);
    assert!(typed.rec_summary().type_sccs.is_empty());
    assert!(typed.rec_summary().fn_sccs.is_empty());
    assert!(typed.rec_summary().non_total_calls.is_empty());
    assert!(typed.fix_classifications().is_empty());
    let pt_def = find_def(&resolved, &interner, "Pt")?;
    assert!(typed.rec_summary().struct_field_split(pt_def).is_none());
    let add_def = find_def(&resolved, &interner, "add_pt")?;
    assert!(typed.rec_summary().fn_scc_of(add_def).is_none());
    let _ = SymId(0);
    Ok(())
}

#[test]
fn wto_nested_inner_component_ever_changed_and_deep_chain_convergence() -> TestRes {
    // (a) 2-function nested WTO `(a, (b))` where `b` has a self-loop and base case `42`:
    //     `a()` MUST infer `int[42..=42]` (`<: int`), NEVER `never`!
    let nested_src = r#"
a() = b(1);
b(n: int) = if n == 0 { 42 } else if n == 1 { b(0) } else { a() };
use_a() -> int = a();
"#;
    let (interner, _parsed, resolved, mut typed) = check_ok(nested_src);
    let a_def = find_def(&resolved, &interner, "a")?;
    let b_def = find_def(&resolved, &interner, "b")?;
    let a_ret = fn_ret_ty(&typed, a_def)?;
    let b_ret = fn_ret_ty(&typed, b_def)?;
    let i42 = typed.arena.int_singleton(Int::from(42i64));
    assert_ne!(a_ret, typed.arena.never, "a() unsoundly typed as never");
    assert_ne!(b_ret, typed.arena.never, "b() unsoundly typed as never");
    assert!(is_subtype(&typed.arena, i42, a_ret)?);
    assert!(is_subtype(&typed.arena, a_ret, typed.arena.int_ty)?);
    assert!(is_subtype(&typed.arena, b_ret, typed.arena.int_ty)?);

    // (b) 10-function bidirectional chain `c0 <-> c1 <-> ... <-> c9` with base case
    //     only at `c9`, forming 9 nested Bourdoncle WTO components `(c0, (c1, ... (c8, c9)))`
    //     requiring `> 8` WTO iterations and multi-level `ever_changed` propagation.
    let deep_src = r#"
c0(n: int) = c1(n);
c1(n: int) = if n < 0 { c0(0) } else { c2(n) };
c2(n: int) = if n < 0 { c1(0) } else { c3(n) };
c3(n: int) = if n < 0 { c2(0) } else { c4(n) };
c4(n: int) = if n < 0 { c3(0) } else { c5(n) };
c5(n: int) = if n < 0 { c4(0) } else { c6(n) };
c6(n: int) = if n < 0 { c5(0) } else { c7(n) };
c7(n: int) = if n < 0 { c6(0) } else { c8(n) };
c8(n: int) = if n < 0 { c7(0) } else { c9(n) };
c9(n: int) = if n <= 0 { 42 } else { c8(n - 1) + 1 };
use_c0(n: int) -> int = c0(n);
"#;
    let (di, _dp, dr, mut dt) = check_ok(deep_src);
    let i42_dt = dt.arena.int_singleton(Int::from(42i64));
    let ge42 = dt.arena.int_interval(Interval::at_least(Int::from(42i64)));
    for idx in 0..=9 {
        let name = format!("c{idx}");
        let d = find_def(&dr, &di, &name)?;
        let ret = fn_ret_ty(&dt, d)?;
        assert_ne!(ret, dt.arena.never, "{name} truncated to never");
        assert!(
            is_subtype(&dt.arena, i42_dt, ret)?,
            "{name} must contain base case 42"
        );
        assert!(is_subtype(&dt.arena, ret, ge42)?);
    }
    let c0_scc = dt
        .rec_summary()
        .fn_scc_of(find_def(&dr, &di, "c0")?)
        .ok_or("missing c0 SCC")?;
    assert!(
        c0_scc.wto_iterations > 8,
        "expected > 8 WTO iterations, got {}",
        c0_scc.wto_iterations
    );
    Ok(())
}

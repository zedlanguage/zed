//! Wave 7d Track C (`tc-calls`) regression tests for `C4-02` (collection/remap
//! closure arity, parameter types, and bidirectional expectations) and `A4-11`
//! (higher-order single-arrow and intersection-arrow atom bubbling).

use std::error::Error;

use zed_check::check_module_source;
use zed_check::diag::{E_ARITY_MISMATCH, E_INVALID_OPERATOR, E_TYPE_MISMATCH};
use zed_intern::Interner;
use zed_span::FileId;
use zed_types::format_type;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn fn_ret_type_str(src: &str, fn_name: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    if typed.has_errors() {
        let msgs: Vec<String> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| format!("{}: {}", d.code.as_str(), d.headline))
            .collect();
        return Err(format!("unexpected errors: {msgs:?}").into());
    }
    let target = interner.intern(fn_name);
    for &decl_id in &parsed.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { name, body, .. }) = parsed.arena.decl(decl_id)
            && *name == target
        {
            let ty = typed
                .expr_type(*body)
                .ok_or("missing synthesized body type")?;
            return Ok(format_type(&typed.arena, &interner, ty));
        }
    }
    let _ = resolved;
    Err(format!("function `{fn_name}` not found").into())
}

#[test]
fn c4_02_collection_closures_reject_wrong_param_types_and_arities() -> TestRes {
    // 1. Explicit wrong parameter type on `.map` (`Map(int, int)` vs `Utf8String`).
    let (_, t1) = check_src(
        "@checked\nbad_map(m: Map(int, int)) -> Map(int, Utf8String) = m.map((s: Utf8String) -> s ++ \"!\");\n",
    );
    assert!(
        diag_codes(&t1).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad .map param type, got {:?}",
        diag_codes(&t1)
    );

    // 2. Wrong closure arity (3 params) on `.where`.
    let (_, t2) = check_src(
        "@checked\nbad_where_arity(m: Map(int, int)) -> Map(int, int) = m.where((a, b, c) -> true);\n",
    );
    assert!(
        diag_codes(&t2).contains(&E_ARITY_MISMATCH),
        "expected E_ARITY_MISMATCH for 3-arg .where, got {:?}",
        diag_codes(&t2)
    );

    // 3. Zero-arg closure on `.map` and `.group`.
    let (_, t3) = check_src("bad_zero(m: Map(int, int)) -> Map(int, int) = m.map(() -> 1);\n");
    assert!(
        diag_codes(&t3).contains(&E_ARITY_MISMATCH),
        "expected E_ARITY_MISMATCH for 0-arg .map, got {:?}",
        diag_codes(&t3)
    );
    let (_, t4) = check_src(
        "bad_grp_arity(m: Map(int, int)) -> Map(int, Map(int, int)) = m.group(() -> 1);\n",
    );
    assert!(
        diag_codes(&t4).contains(&E_ARITY_MISMATCH),
        "expected E_ARITY_MISMATCH for 0-arg .group, got {:?}",
        diag_codes(&t4)
    );

    // 4. Wrong param types on `.rekey`, `reindex` value fn, `.where`, `discardTopDown`, and `.group`.
    let (_, t5) = check_src(
        "bad_rekey(m: Map(int, int)) -> Map(Utf8String, int) = m.rekey((k: Utf8String) -> k);\n",
    );
    assert!(
        diag_codes(&t5).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad .rekey key param, got {:?}",
        diag_codes(&t5)
    );

    let (_, t6) = check_src(
        "bad_rekey_2(m: Map(int, Utf8String)) -> Map(int, Utf8String) = m.rekey((k: int, v: int) -> k + 1);\n",
    );
    assert!(
        diag_codes(&t6).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad 2-arg .rekey val param, got {:?}",
        diag_codes(&t6)
    );

    let (_, t7) = check_src(
        "bad_reindex_v(m: Map(int, int)) -> Map(int, Utf8String) = reindex(m, k -> k, (v: Utf8String) -> v);\n",
    );
    assert!(
        diag_codes(&t7).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad reindex val fn param, got {:?}",
        diag_codes(&t7)
    );

    let (_, t8) = check_src(
        "bad_where_ty(m: Map(int, int)) -> Map(int, int) = m.where((s: Utf8String) -> len(s) > 0);\n",
    );
    assert!(
        diag_codes(&t8).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad .where param type, got {:?}",
        diag_codes(&t8)
    );

    let (_, t9) = check_src(
        "bad_td(m: Map(int, Map(int, int))) -> Map(int, Map(int, int)) = discardTopDown(m, (k: Utf8String, v: int) -> v > 0);\n",
    );
    assert!(
        diag_codes(&t9).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad discardTopDown param types, got {:?}",
        diag_codes(&t9)
    );

    let (_, t10) = check_src(
        "bad_group(m: Map(int, int)) -> Map(Utf8String, Map(int, int)) = m.group((s: Utf8String) -> s);\n",
    );
    assert!(
        diag_codes(&t10).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bad .group param type, got {:?}",
        diag_codes(&t10)
    );

    // 5. Bidirectional expectation catches unannotated lambda misuse on `Map(int, int)`.
    let (_, t11) = check_src(
        "bad_bidir(m: Map(int, int)) -> Map(int, Utf8String) = m.map(s -> s ++ \"!\");\n",
    );
    assert!(
        diag_codes(&t11).contains(&E_INVALID_OPERATOR),
        "expected E_INVALID_OPERATOR from bidirectional int param into unannotated .map lambda, got {:?}",
        diag_codes(&t11)
    );

    // 6. Named function with wrong parameter type passed to `.map`.
    let (_, t12) = check_src(
        "bang(s: Utf8String) -> Utf8String = s ++ \"!\";\nbad_named(m: Map(int, int)) -> Map(int, Utf8String) = m.map(bang);\n",
    );
    assert!(
        diag_codes(&t12).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for named fn mismatch on .map, got {:?}",
        diag_codes(&t12)
    );

    // 7. Positive controls: valid 1-arg, 2-arg, unannotated, and named-fn callbacks still pass.
    let ok_src = r#"
inc(x: int) -> int = x + 1;
ok_all(m: Map(int, int), nested: Map(int, Map(int, int | #err))) -> int = {
    local a = m.map(v -> v + 1);
    local b = m.map((k, v) -> k + v);
    local c = m.map(inc);
    local d = m.where(v -> v > 0);
    local e = m.where((k, v) -> k + v > 0);
    local f = m.rekey(k -> k + 1);
    local g = reindex(m, (k, v) -> k + 1, (k, v) -> k + v);
    local h = m.group(v -> v mod 2);
    local i = m.group((k, v) -> k + v);
    local j = discardTopDown(nested, (k, v) -> v is not #err);
    local k = m.map(if true { (k, v) -> k + v } else { (k, v) -> k - v });
    a.count + b.count + c.count + d.count + e.count + f.count + g.count + h.count + i.count + j.count + k.count
};
"#;
    let (_, tok) = check_src(ok_src);
    assert!(
        !tok.has_errors(),
        "valid remap callbacks must pass cleanly, got {:?}",
        tok.diags.as_slice()
    );
    Ok(())
}

#[test]
fn a4_11_higher_order_calls_match_param_domain_before_bubbling() -> TestRes {
    // 1. Direct, single-arrow HO, and intersection-arrow HO must all infer `int` for `#ok -> int`.
    let ok_src = r#"
direct_ok(x: #ok) -> int = 1;
use_direct() -> int = direct_ok(#ok);
use_ho(f: #ok -> int) -> int = f(#ok);
use_ho_payload(f: #ok(int) -> int) -> int = f(#ok(7));
use_inter(f: (#ok -> int) & (Utf8String -> bool)) -> int = f(#ok);
use_inter_str(f: (#ok -> int) & (Utf8String -> bool)) -> bool = f("hi");
use_inter_union(f: (#ok -> int) & (int -> bool), x: int | #ok) -> int | bool = f(x);
use_ho_partial_bubble(f: (int | #ok) -> int, x: int | #ok | #err(Utf8String)) -> int | #err(Utf8String) = f(x);
use_ho_bare_vs_payload(f: #ok -> int, x: #ok | #ok(int)) -> int | #ok | #ok(int) = f(x);
use_ho_any_atom_full(f: (int | #ok | #ok(_)) -> int, x: int | #_) -> int | (#_ \ (#ok | #ok(_))) = f(x);
use_ho_any_atom_bare(f: (int | #ok) -> int, x: int | #_) -> int | #_ = f(x);
use_inter_partial(f: (#ok -> int) & (int -> bool), x: #ok | int | #err(int)) -> int | bool | #err(int) = f(x);
use_inter_only_bubble(f: (int -> int) & (Utf8String -> bool)) -> #bad = f(#bad);
"#;
    let (_, t_ok) = check_src(ok_src);
    assert!(
        !t_ok.has_errors(),
        "higher-order accepted-atom calls must typecheck cleanly, got {:?}",
        t_ok.diags.as_slice()
    );

    // Verify exact inferred return type of `f(#ok)` is `int` (not `int | #ok`).
    assert_eq!(
        fn_ret_type_str("use_ho(f: #ok -> int) = f(#ok);\n", "use_ho")?,
        "int"
    );
    assert_eq!(
        fn_ret_type_str(
            "use_inter(f: (#ok -> int) & (Utf8String -> bool)) = f(#ok);\n",
            "use_inter"
        )?,
        "int"
    );

    // 2. Unaccepted atom MUST still bubble with its payload preserved.
    let (_, t_bub) = check_src("bad(f: int -> int, x: int | #oops(Utf8String)) -> int = f(x);\n");
    assert!(
        t_bub.has_errors(),
        "unaccepted #oops(Utf8String) must bubble and be rejected by `-> int`"
    );

    // 3. Single-arrow mismatch inside narrowed branch attaches active_constraints.
    let (_, t_con) =
        check_src("bad_con(f: Utf8String -> int, x: int) -> int = if x > 0 { f(x) } else { 0 };\n");
    let mm = t_con
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .ok_or("expected E_TYPE_MISMATCH on HO arg mismatch")?;
    assert!(
        mm.active_constraints.iter().any(|c| c == "x: int[1..]"),
        "expected narrowed constraint on HO call mismatch, got {:?}",
        mm.active_constraints
    );
    Ok(())
}

#[test]
fn c4_02_overloaded_and_branching_collection_callbacks() -> Result<(), Box<dyn Error>> {
    // 1. Overloaded 1-arg and 2-arg functions accepted as collection callbacks.
    let ok_inter = r#"
f(x: int) -> int = x + 1;
f(x: Utf8String) -> Utf8String = x;
g(k: int, v: Utf8String) -> bool = k > 0;
g(k: bool, v: bool) -> bool = k;
use_overloaded(xs: [int], m: Map(int, Utf8String)) -> (Map(int[0..], int), Map(int, Utf8String)) =
    (xs.map(f), m.where(g));
"#;
    let (_, t_ok) = check_src(ok_inter);
    assert!(
        !t_ok.has_errors(),
        "overloaded matching callbacks should succeed, got {:?}",
        t_ok.diags.as_slice()
    );

    // 2. Overloaded callback with no matching arm must emit E_TYPE_MISMATCH.
    let bad_inter = r#"
h(x: bool) -> int = 1;
h(x: Utf8String) -> int = 2;
bad(xs: [int]) -> [int] = xs.map(h);
"#;
    let (_, t_bad) = check_src(bad_inter);
    assert!(
        diag_codes(&t_bad).contains(&E_TYPE_MISMATCH),
        "mismatching overloaded callback must fail, got {:?}",
        diag_codes(&t_bad)
    );

    // 3. Non-callable intersection type passed as callback must be rejected.
    let bad_nonfn = "bad(xs: [int], f: !int & !bool) -> [any] = xs.map(f);\n";
    let (_, t_nf) = check_src(bad_nonfn);
    assert!(
        t_nf.has_errors(),
        "non-callable intersection must be rejected, got {:?}",
        diag_codes(&t_nf)
    );

    // 4. `if`/`else` wrapped lambdas and `where` non-value `is` predicates.
    let branch_cb = r#"
use_branch(flag: bool, xs: [int], m: Map(int, int | Utf8String)) -> (Map(int[0..], int), Map(int, int | Utf8String), Map(int, int | Utf8String)) = {
    local a = xs.map(if flag { x -> x + 1 } else { y -> y + 2 });
    local b = m.where((k, v) -> k is int);
    local c = m.where(v -> (v is int) == true);
    (a, b, c)
};
use_else_cb(xs: [int], f: (int -> int) | #miss) -> Map(int[0..], int) = xs.map(f else #miss -> (x -> x + 1));
use_else_branch(flag: bool, xs: [int], g: int -> int) -> Map(int[0..], int) = xs.map(if flag { g } else { x -> x + 1 });
"#;
    let (_, t_br) = check_src(branch_cb);
    assert!(
        !t_br.has_errors(),
        "branching/else callbacks should typecheck cleanly, got {:?}",
        t_br.diags.as_slice()
    );
    Ok(())
}

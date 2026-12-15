//! Pure static type-checker tests (zero PE) for auto-total map literals,
//! static `guarantee` preservation across `.set` / `.remove` / `.get` / `in` /
//! `not in` / `.contains`, constant-map value narrowing, and negative controls.

use std::error::Error;

use zed_check::diag::E_UNHANDLED_FAILURE;
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_ok(src: &str) -> TestRes {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    let errs: Vec<_> = out
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == zed_diag::Severity::Error)
        .collect();
    assert!(errs.is_empty(), "expected 0 check errors, got: {errs:#?}");
    Ok(())
}

fn check_has_error(src: &str, code: &str) -> TestRes {
    let mut interner = Interner::new();
    let (_, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        out.diags.as_slice().iter().any(|d| d.code == code),
        "expected error {code}, got: {:#?}",
        out.diags
    );
    Ok(())
}

fn eval_int(src: &str) -> Result<Int, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main")?;
    match val {
        Value::Int(ref n) => Ok(n.clone()),
        other => Err(format!("expected Int, got {other:?}").into()),
    }
}

#[test]
fn auto_total_map_literals_and_exact_const_value_narrowing() -> TestRes {
    let src = r#"
A64_LOGIC = { #bic -> 0, #orr -> 1, #orn -> 2 };

exact_bic() -> 0 = A64_LOGIC[#bic];
exact_orr_get() -> 1 = A64_LOGIC.get(#orr);
total_union(op: #bic | #orr | #orn) -> 0 | 1 | 2 = A64_LOGIC[op];
total_union_get(op: #bic | #orr | #orn) -> 0 | 1 | 2 = A64_LOGIC.get(op);

main() -> int = exact_bic() + exact_orr_get() + total_union(#orn) + total_union_get(#bic);
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(3));
    Ok(())
}

#[test]
fn all_singleton_key_kinds_and_mixed_keys() -> TestRes {
    let src = r#"
check_singletons(dyn_k: int) -> int = {
    m_unit = { () -> 10 };
    m_bool = { true -> 20, false -> 21 };
    m_int = { 1 -> 30, 2 -> 31 };
    m_float = { 1.5 -> 40 };
    m_payload = { #ok(1) -> 50 };
    m_tuple = { (1, #a) -> 60 };
    m_rec = { { x: 1, y: #b } -> 70 };
    m_str = { "k" -> 80 };
    m_mixed = { #bic -> 5, dyn_k -> 6 };
    m_ctor = Map((#x, 90), (#y, 91));
    a: 10 = m_unit[()];
    b: 20 = m_bool[true];
    c: 31 = m_int[2];
    d: 40 = m_float[1.5];
    e: 50 = m_payload[#ok(1)];
    f: 60 = m_tuple[(1, #a)];
    g: 70 = m_rec[{ x: 1, y: #b }];
    h: 80 = m_str["k"];
    i: 5 | 6 = m_mixed[#bic];
    j: 90 = m_ctor[#x];
    a + b + c + d + e + f + g + h + i + j
};

main() -> int = check_singletons(99);
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(456));
    Ok(())
}

#[test]
fn set_and_remove_preserve_and_update_guarantee() -> TestRes {
    let src = r#"
test_set_remove(dyn_k: int) -> int = {
    m0 = { #a -> 10, #b -> 20 };
    m1 = m0.set(#c, 30);
    // All three keys are statically guaranteed, and exact values are tracked:
    a: 10 = m1[#a];
    b: 20 = m1[#b];
    c: 30 = m1[#c];
    // Overwriting #a updates exact value to 11:
    m2 = m1.set(#a, 11);
    a2: 11 = m2[#a];
    // Non-singleton key preserves existing guarantee without widening:
    m3 = m2.set(dyn_k, 99);
    b3: int = m3[#b];
    // Removing #b preserves #a and #c as total, while #b misses:
    m4 = m2.remove(#b);
    a4: 11 = m4[#a];
    c4: 30 = m4[#c];
    b_miss = m4[#b] else #notFound -> 7;
    // Removing non-singleton key from m2 drops int keys, preserves #a:
    m5 = m2.remove(dyn_k);
    a5: int = m5[#a];
    a + b + c + a2 + b3 + a4 + c4 + b_miss + a5
};

main() -> int = test_set_remove(42);
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(150));
    Ok(())
}

#[test]
fn flow_sensitive_in_not_in_and_contains_narrowing() -> TestRes {
    let src = r#"
from_in(m: Map(#a | #b, int)) -> int =
    if #a in m { m[#a] } else { 0 };

from_not_in(m: Map(#a | #b, int)) -> int =
    if #a not in m { 0 } else { m[#a] };

from_contains(m: Map(#a | #b, int)) -> int =
    if m.contains(#b) { m.get(#b) } else { 0 };

from_annotated(m: Map(#a | #b, int)) -> int =
    { k: #a = #a; if k in m { m[k] } else { 0 } };

// Disjoint key check makes true branch unreachable (typechecks cleanly):
disjoint_in(m: Map(#a, int)) -> int =
    if #b in m { m[#b] } else { 1 };

// Guaranteed key `not in` makes false-positive branch unreachable:
guaranteed_not_in() -> int = {
    m = { #a -> 42 };
    if #a not in m { 999 } else { m[#a] }
};

main() -> int = {
    m: Map(#a | #b, int) = { #a -> 10, #b -> 20 };
    from_in(m) + from_not_in(m) + from_contains(m) + from_annotated(m)
        + disjoint_in({ #a -> 1 }) + guaranteed_not_in()
};
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(93));
    Ok(())
}

#[test]
fn empty_map_and_annotated_params_remain_fallible_negative_controls() -> TestRes {
    // 1. Out-of-domain key on literal map still produces #notFound (cannot assign to int).
    check_has_error(
        r#"
A64_LOGIC = { #bic -> 0, #orr -> 1, #orn -> 2 };
main() -> int = A64_LOGIC[#and];
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 2. Removed key cannot be indexed without `else #notFound`.
    check_has_error(
        r#"
main() -> int = {
    m = { #bic -> 0, #orr -> 1 }.remove(#bic);
    m[#bic]
};
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 3. Empty map `{}` has `guarantee = never`.
    check_has_error(
        r#"
main() -> int = {
    m = {};
    m[#bic]
};
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 4. `Map(K, V)` parameter has `guarantee = never` without `in` narrowing.
    check_has_error(
        r#"
f(m: Map(#bic | #orr, int)) -> int = m[#bic];
main() -> int = f({ #bic -> 0 });
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 5. Dynamic string key on string-literal map is NOT guaranteed (Utf8String is not singleton).
    check_has_error(
        r#"
f(k: Utf8String) -> int = {
    m = { "a" -> 1 };
    m[k]
};
main() -> int = f("b");
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 6. Explicit widening annotation prevents over-narrowing to exact constant map value.
    check_ok(
        r#"
main() -> int = {
    m: Map(#a | #b, 0 | 1) = { #a -> 0, #b -> 1 };
    v = m[#a] else #notFound -> 0;
    match v { 0 -> 10, 1 -> 20 }
};
"#,
    )?;

    // 7. Non-singleton key in `if k in m` does not unsoundly make m[k] total.
    check_has_error(
        r#"
f(m: Map(int, int), k: int) -> int = if k in m { m[k] } else { 0 };
main() -> int = f({ 1 -> 2 }, 1);
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 8. Pure `Map` constructor with fallible key atom does not grant guarantee.
    check_has_error(
        r#"
f(b: bool) -> int = {
    k = if b { #a } else { #err };
    m = Map((k, 1));
    m[#a]
};
main() -> int = f(true);
"#,
        E_UNHANDLED_FAILURE,
    )?;

    Ok(())
}

#[test]
fn const_map_exact_miss_and_annotated_key_and_non_foldable_cases() -> TestRes {
    let src = r#"
test_cases(x: int) -> int = {
    m_empty = Map();
    e1 = m_empty[#a] else #notFound -> 1;
    m1 = { #a -> 10, #b -> 20 };
    // Exact miss on known constant map yields #notFound handled by else:
    e2 = m1[#c] else #notFound -> 2;
    e3 = m1.get(#c) else #notFound -> 3;
    // Annotated map expression preserves const_maps:
    m_ann: Map(#x, 40) = { #x -> 40 };
    e4 = m_ann[#x] else #notFound -> 0;
    // Open record / wide float / dynamic keys do not break check:
    m_dyn = { x -> 5 };
    e5 = m_dyn[x] else #notFound -> 0;
    // `m.get` with exact key on Map() returns #notFound:
    e6 = m_empty.get(#z) else #notFound -> 6;
    e1 + e2 + e3 + e4 + e5 + e6
};

main() -> int = test_cases(7);
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(57));
    Ok(())
}

#[test]
fn negative_branch_of_in_removes_guarantee() -> TestRes {
    // Inside the `else` branch of `if #a in m`, `#a` is removed from permission/guarantee.
    check_has_error(
        r#"
f(m: Map(#a | #b, int)) -> int =
    if #a in m { 0 } else { m[#a] };
main() -> int = f({ #b -> 1 });
"#,
        E_UNHANDLED_FAILURE,
    )?;
    // `m.contains` with wrong arity or non-contains method is safely ignored by narrowing.
    let src = r#"
main() -> int = {
    m = { #a -> 1 };
    if m.len == 1 { m[#a] } else { 0 }
};
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(1));
    let _ = Int::from(0);
    Ok(())
}

#[test]
fn map_guarantee_edge_branches_atoms_non_var_and_dynamic_keys() -> TestRes {
    let src = r#"
edge_cases(
    m_param: Map(#a | #b, int),
    m_err: Map(#a, int) | #err,
    s_dyn: Utf8String,
    f_dyn: f64[0.0..=10.0],
    k_int: int,
) -> int = {
    // Dynamic string/float/int keys return None in extract_const_map_key.
    m_sd = { s_dyn -> 2 };
    m_fd = { f_dyn -> 3 };
    m_kd = { k_int -> 4 };
    // Non-var map in `in` / `.contains` safely skips narrowing.
    a = if #a in { #a -> 10 } { 1 } else { 0 };
    b = if ({ #a -> 10 }).contains(#a) { 1 } else { 0 };
    // Atom-bearing map type in `in` / `not in` keeps atoms and avoids unsound unreachable marking.
    c = if (#b in m_err else #err -> false) { 1 } else { 2 };
    d = if (#a not in m_err else #err -> true) { 3 } else { 4 };
    m_lit = { #x -> 50 };
    e: 50 = m_lit.get(#x);
    f = m_param.get(#a) else #notFound -> 6;
    h = m_sd[s_dyn] else #notFound -> 0;
    i = m_fd[f_dyn] else #notFound -> 0;
    j = m_kd[k_int] else #notFound -> 0;
    a + b + c + d + e + f + h + i + j
};

main() -> int = edge_cases({ #a -> 5 }, { #a -> 1 }, "s", 1.0, 2);
"#;
    check_ok(src)?;
    assert_eq!(eval_int(src)?, Int::from(72));
    Ok(())
}

#[test]
fn infer_facet_string_views_empty_set_is_test_and_builtin_call_fallback() -> TestRes {
    let src = r#"
check_views(s_err: Utf8String | #err) -> int = {
    b = "hi"::u8;
    cp = "hi"::codepoints;
    b_err = s_err::u8;
    empty_set: Set(int) = {};
    t_is = if 1 is int { 1 } else { 0 };
    f_is = if 1 is Utf8String { 10 } else { 2 };
    b.len + cp.len + empty_set.len + t_is + f_is + (b_err else #err -> b).len
};

main() -> int = check_views("ok");
"#;
    check_ok(src)?;
    // Exercise 1-arg Expr::Call fallback in calls_builtin.rs (line 78).
    let mut interner = Interner::new();
    let _ = check_module_source(
        FileId(0),
        "main() -> int = unknown_one_arg_fn(1);",
        &mut interner,
    );
    Ok(())
}

//! Soundness, totality (`guarantee = K`), `W_UNREACHABLE_HANDLER`, exact
//! per-key & finite-union narrowing, duplicate-key (`E_DUP_MAP_KEY`), and
//! fail-closed negative-control tests for total singleton-key constant maps.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::diag::{E_UNHANDLED_FAILURE, W_UNREACHABLE_HANDLER};
use zed_check::{check_module_source, elaborate_module_source};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_clean(src: &str) -> TestRes {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    let errs: Vec<_> = out
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "expected 0 check errors, got: {errs:#?}");
    Ok(())
}

fn check_has_diag(src: &str, code: &str) -> TestRes {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    assert!(
        out.diags.as_slice().iter().any(|d| d.code == code),
        "expected diagnostic {code}, got: {:#?}",
        out.diags
    );
    Ok(())
}

fn check_no_diag(src: &str, code: &str) -> TestRes {
    let mut interner = Interner::new();
    let (p, _, out) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:#?}", p.errors);
    assert!(
        !out.diags.as_slice().iter().any(|d| d.code == code),
        "unexpected diagnostic {code} in: {:#?}",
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
fn total_atom_int_and_string_singleton_maps_require_zero_else_not_found() -> TestRes {
    let src = r#"
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };
INT_LABELS = { 0 -> "a", 1 -> "b", -1 -> "neg" };
HTTP_METHODS = { "GET" -> 1, "POST" -> 2, "PUT" -> 3 };

pick_logic(k: #bic | #orn | #eon) -> 0 | 1 | 2 = A64_LOGIC[k];
pick_subset(k: #bic | #orn) -> 0 | 1 = A64_LOGIC[k];
pick_int(k: 0 | 1) -> Utf8String = INT_LABELS[k];
pick_neg() -> Utf8String = INT_LABELS[-1];
pick_http() -> 1 = HTTP_METHODS["GET"];
pick_http_post() -> 2 = HTTP_METHODS.get("POST");

main() -> int {
    a = A64_LOGIC[#bic];
    b = pick_logic(#eon);
    c = pick_subset(#orn);
    s0 = pick_int(0);
    s1 = pick_neg();
    h = pick_http() + pick_http_post();
    a + b + c + h + s0.len + s1.len
}
"#;
    check_clean(src)?;
    check_no_diag(src, W_UNREACHABLE_HANDLER)?;
    assert_eq!(eval_int(src)?, Int::from(10));
    Ok(())
}

#[test]
fn exact_per_key_narrowing_for_float_payload_tuple_and_record_keys() -> TestRes {
    let src = r#"
main() -> int {
    mf = { 1.5 -> 10, 2.5 -> 20, 0.0 -> 30 };
    mp = { #ok(1) -> 40, #ok(2) -> 50 };
    mt = { (1, #a) -> 60, (2, #b) -> 70 };
    mr = { { x: 1, y: #a } -> 80, { x: 2, y: #b } -> 90 };
    f1: 10 = mf[1.5];
    f0: 30 = mf[0.0];
    p1: 40 = mp[#ok(1)];
    t1: 60 = mt[(1, #a)];
    r1: 80 = mr[{ y: #a, x: 1 }];
    f1 + f0 + p1 + t1 + r1
}
"#;
    check_clean(src)?;
    assert_eq!(eval_int(src)?, Int::from(220));
    Ok(())
}

#[test]
fn unreachable_else_not_found_emits_w_unreachable_handler() -> TestRes {
    // 1. Atom singleton key on total map
    check_has_diag(
        r#"
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };
main() -> int = A64_LOGIC[#bic] else #notFound -> 99;
"#,
        W_UNREACHABLE_HANDLER,
    )?;

    // 2. Union key subtype of guarantee on total map
    check_has_diag(
        r#"
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };
f(k: #bic | #orn | #eon) -> int = A64_LOGIC[k] else #notFound -> 99;
main() -> int = f(#orn);
"#,
        W_UNREACHABLE_HANDLER,
    )?;

    // 3. Integer singleton key on total map
    check_has_diag(
        r#"
INT_MAP = { 0 -> 10, 1 -> 20 };
main() -> int = INT_MAP[0] else #notFound -> 99;
"#,
        W_UNREACHABLE_HANDLER,
    )?;

    // 4. String singleton key on constant map
    check_has_diag(
        r#"
HTTP = { "GET" -> 1, "POST" -> 2 };
main() -> int = HTTP["GET"] else #notFound -> 99;
"#,
        W_UNREACHABLE_HANDLER,
    )?;
    Ok(())
}

#[test]
fn wider_keys_still_require_else_not_found_fail_closed() -> TestRes {
    // 1. Wider atom union (`#other` not in guarantee)
    check_has_diag(
        r#"
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };
f(k: #bic | #orn | #other) -> int = A64_LOGIC[k];
main() -> int = f(#bic);
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 2. Wider integer key (`int` not subtype of `0 | 1`)
    check_has_diag(
        r#"
INT_MAP = { 0 -> "a", 1 -> "b" };
f(k: int) -> Utf8String = INT_MAP[k];
main() -> Utf8String = f(0);
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 3. Dynamic string key (`Utf8String` not statically proved in `HTTP`)
    check_has_diag(
        r#"
HTTP = { "GET" -> 1, "POST" -> 2 };
f(k: Utf8String) -> int = HTTP[k];
main() -> int = f("GET");
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 4. Missing constant string literal key (`"DELETE"` always misses)
    check_has_diag(
        r#"
HTTP = { "GET" -> 1, "POST" -> 2 };
main() -> int = HTTP["DELETE"];
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 5. Missing disjoint atom union key (`#x | #y` against `#bic | #orn`)
    check_has_diag(
        r#"
A64_LOGIC = { #bic -> 0, #orn -> 1 };
f(k: #x | #y) -> int = A64_LOGIC[k];
main() -> int = f(#x);
"#,
        E_UNHANDLED_FAILURE,
    )?;

    // 6. Handling wider keys with `else #notFound` compiles cleanly without warning
    let handled_src = r#"
A64_LOGIC = { #bic -> 0, #orn -> 1, #eon -> 2 };
HTTP = { "GET" -> 1, "POST" -> 2 };
f(k: #bic | #orn | #other) -> int = A64_LOGIC[k] else #notFound -> -1;
g(s: Utf8String) -> int = HTTP[s] else #notFound -> 0;
main() -> int = f(#other) + f(#bic) + g("POST") + g("PATCH");
"#;
    check_clean(handled_src)?;
    check_no_diag(handled_src, W_UNREACHABLE_HANDLER)?;
    assert_eq!(eval_int(handled_src)?, Int::from(1));
    Ok(())
}

#[test]
fn duplicate_static_keys_rejected_including_unit_and_tuple() -> TestRes {
    check_has_diag(
        "main() -> int = { #bic -> 0, #bic -> 1 }[#bic];",
        "E_DUP_MAP_KEY",
    )?;
    check_has_diag("main() -> int = { () -> 1, () -> 2 }[()];", "E_DUP_MAP_KEY")?;
    check_has_diag(
        "main() -> int = { (1, #a) -> 1, (1, #a) -> 2 }[(1, #a)];",
        "E_DUP_MAP_KEY",
    )?;
    check_has_diag(
        r#"main() -> int = { "GET" -> 1, "GET" -> 2 }["GET"];"#,
        "E_DUP_MAP_KEY",
    )?;
    Ok(())
}

#[test]
fn const_map_edge_branches_cover_nan_open_record_and_partial_union() -> TestRes {
    let src = r#"
f(x: f64[0.0..=10.0], k: #bic | #other, dyn_k: int) -> int {
    m_dyn = { dyn_k -> 1, 2 -> 2 };
    m_set = { #bic -> 10, #orn -> 20 }.set(#eon, 30);
    m_rem = m_set.remove(#orn);
    a: 10 | 30 = m_rem[#bic];
    b = m_rem[k] else #notFound -> 0;
    c = m_dyn[2] else #notFound -> 0;
    d = { x -> 5 }[x] else #notFound -> 0;
    a + b + c + d
}
main() -> int = f(1.5, #bic, 9);
"#;
    check_clean(src)?;
    assert_eq!(eval_int(src)?, Int::from(27));
    Ok(())
}

#[test]
fn const_map_closure_and_facet_edge_coverage() -> TestRes {
    // 1. Finite-set non-singleton key (`1 | 3`) in `in` check exercises
    // `is_exact_singleton_type`'s finite-set closure; UFCS `get(m, k)` exercises
    // `method_call_recv_and_arg0`'s `Expr::Call` arm.
    let map_src = r#"
f(m: Map(int, int), k: 1 | 3) -> int {
    a = if k in m { m[k] else #notFound -> 0 } else { 0 };
    b = m.get(1) else #notFound -> 0;
    a + b
}
main() -> int = f({ 1 -> 10, 2 -> 20 }, 1);
"#;
    check_clean(map_src)?;

    // 2. Bytes membership (`in` / `not in`) and interval-set membership in `coll_ops.rs`,
    // plus Unicode normalization views (`nfc`/`nfd`/`nfkc`/`nfkd`) and `with check` in `infer_facet.rs`.
    let facet_src = r#"
g(bs: Bytes, b: u8, s: Utf8String, x: int) -> int {
    p = b in bs;
    q = b not in bs;
    r = x in (0..10);
    s1 = s::nfc;
    s2 = s::nfd;
    s3 = s::nfkc;
    s4 = s::nfkd;
    s5 = x::nfc;
    ti = target::intrinsics;
    y = x with check(true);
    _ = (p, q, r, s1, s2, s3, s4, s5, ti);
    y
}
main() -> int = 0;
"#;
    let mut interner = Interner::new();
    let _ = check_module_source(FileId(0), facet_src, &mut interner);
    Ok(())
}

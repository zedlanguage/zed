//! End-to-end type-checking, dependency ordering, ZIR elaboration, and
//! `zed-kernel` evaluation tests for `Expr::Display` (`{}`, `{ 1, 2 }`,
//! `{ k -> v }`).

use std::error::Error;

use zed_check::{check_module_source, elaborate_unit_checked};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn check_and_eval(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        !typed.has_errors(),
        "type errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(!elab.module.funcs.is_empty());
    let main_sym = interner.intern("main");
    Ok(elab.kernel.eval_call(main_sym, &[], &mut interner)?)
}

#[test]
fn empty_set_and_map_displays_typecheck_elaborate_and_eval_in_kernel() -> TestRes {
    let src = r#"
empty_map() -> Map(Utf8String, int) = {};
empty_set() -> Set(int) = {};
atom_map() -> Map(#red | #blue, int) = { #red -> 10, #blue -> 20 };
capture_map(base: int) -> Map(int, int) = { base -> base + 5, base + 1 -> base + 6 };

main() -> int {
    local em = empty_map();
    local es = empty_set();
    local s = { 1, 2, 3 };
    local s1 = { 7 };
    local m = { "a" -> 10, "b" -> 20 };
    local am = atom_map();
    local cm = capture_map(4);
    local in_head = if 2 in { 1, 2, 3 } { 100 } else { 0 };
    local rec_head = if { x: 1 } == { x: 1 } { 50 } else { 0 };
    local hit_m = m["b"] else #notFound -> 0;
    local hit_am = am[#red] else #notFound -> 0;
    local hit_cm = cm[5] else #notFound -> 0;
    local miss_em = em["x"] else #notFound -> 3;
    em.len + es.len + s.len + s1.len + in_head + rec_head + hit_m + hit_am + hit_cm + miss_em
}
"#;
    let val = check_and_eval(src)?;
    // 0 + 0 + 3 + 1 + 100 + 50 + 20 + 10 + 10 + 3 = 197
    assert_eq!(val, Value::Int(Int::from(197)));
    Ok(())
}

#[test]
fn display_rejects_unhashable_keys_and_respects_declaration_order() -> TestRes {
    let mut interner = Interner::new();
    let bad_key = r#"
f() -> int {
    local s = { ((x: int) -> x) };
    s.len
}
"#;
    let (parsed, resolved, typed) = check_module_source(FileId(0), bad_key, &mut interner);
    assert!(parsed.errors.is_empty());
    assert!(resolved.errors.is_empty());
    assert!(
        typed.has_errors(),
        "expected invalid key type error for function in set display"
    );

    // Top-level order independence through display literals (`m` references `v` declared below).
    let reordered = r#"
m = { "k" -> v };
s = { v, v + 1 };
v = 12;
main() -> int = (m["k"] else #notFound -> 0) + s.len;
"#;
    let val = check_and_eval(reordered)?;
    assert_eq!(val, Value::Int(Int::from(14)));
    Ok(())
}

#[test]
fn closure_capturing_display_and_witness_extraction_work_cleanly() -> TestRes {
    let src = r#"
make_lookup(k: int, v: int) -> (int -> int) = (q: int) -> {
    local tbl = { k -> v, k + 1 -> v + 10 };
    local allowed = { k, k + 1 };
    if q in allowed { tbl[q] else #notFound -> 0 } else { -1 }
};

main() -> int {
    local f = make_lookup(3, 40);
    f(3) + f(4) + f(9)
}
"#;
    let val = check_and_eval(src)?;
    // 40 + 50 + (-1) = 89
    assert_eq!(val, Value::Int(Int::from(89)));

    // Exercise witness key-extractor traversal across Empty, Set, Map displays, and opaque forms.
    let witness_src = r#"
add2(a: int, b: int) -> int = a + b;

main() -> int {
    local m = { 1 -> 10, 2 -> 20 };
    local g0 = m.group((k: int, v: int) -> {
        local e = {};
        local s = { k, v };
        local mp = { k -> v };
        local r_open = k..;
        local r_closed = k..=v;
        local inf = k ~add2~ v;
        local neg = !false;
        _ = (r_open, r_closed, inf, neg);
        e.len + s.len + mp.len
    });
    local r0 = m.rekey((k: int) -> {
        local e = {};
        local s = { k };
        local mp = { k -> k + 1 };
        _ = (e, s, mp);
        k + 1
    }) else #collision -> Map();
    g0.len + r0.len
}
"#;
    let wval = check_and_eval(witness_src)?;
    assert_eq!(wval, Value::Int(Int::from(3)));
    Ok(())
}

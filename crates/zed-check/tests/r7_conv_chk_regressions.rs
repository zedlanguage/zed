//! Regression tests for callable `#errs` payload bubbling, block-wide local
//! function ordering and forward captures, omitted default-argument captures
//! (including `InfixCall`), punned overload/alias calls and shadowing,
//! empty-type UFCS bucket bypass, and statement-function cycle diagnostics.

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::diag::{E_RETURN_TYPE_MISMATCH, E_UNHANDLED_FAILURE};
use zed_check::elab::{
    ElabError, elaborate_module_source, lower_unit_to_kernel, lower_unit_to_zir,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{validate_module, verify_rc_balance};

fn check_src(
    src: &str,
) -> (
    Interner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, parsed, resolved, typed)
}

fn eval_elaborated(src: &str) -> Value {
    let mut interner = Interner::new();
    let elab_res = elaborate_module_source(FileId(0), src, &mut interner);
    assert!(
        elab_res.is_ok(),
        "elaboration must succeed: {:?}",
        elab_res.as_ref().err()
    );
    let Ok((_, _, typed, elab)) = elab_res else {
        return Value::Unit;
    };
    assert!(
        !typed.has_errors(),
        "unexpected type errors: {:?}",
        typed.diags.as_slice()
    );
    let val_res = validate_module(&elab.module);
    assert!(
        val_res.is_ok(),
        "ZIR structural & port validation must pass: {:?}",
        val_res.err()
    );
    let rc_res = verify_rc_balance(&elab.module, &elab.rc_plan);
    assert!(
        rc_res.is_ok(),
        "Perceus RC balance must pass: {:?}",
        rc_res.err()
    );
    let eval_res = elab.kernel.eval_entry(&mut interner);
    assert!(
        eval_res.is_ok(),
        "kernel eval must succeed: {:?}",
        eval_res.as_ref().err()
    );
    let Ok(opt) = eval_res else {
        return Value::Unit;
    };
    assert!(opt.is_some(), "main entry value must exist");
    opt.unwrap_or(Value::Unit)
}

#[test]
fn r7_a06_stmt_forward_calls_later_capturing_local_fn_with_and_without_earlier_fn() {
    let with_earlier = "\
main() -> int = {
    local k = 2;
    local a(n: int) -> int = n + k;
    local y = g(2);
    local g(n: int) -> int = n + k;
    y + a(1)
};
";
    assert_eq!(eval_elaborated(with_earlier), Value::Int(Int::from(7)));

    let without_earlier = "\
main() -> int = {
    local k = 2;
    local y = g(2);
    local g(n: int) -> int = n + k;
    y + 10
};
";
    assert_eq!(eval_elaborated(without_earlier), Value::Int(Int::from(14)));

    let forward_lifted_stmt = "\
main() -> int = {
    local y = g(5);
    local g(n: int) -> int = n * 3;
    y
};
";
    assert_eq!(
        eval_elaborated(forward_lifted_stmt),
        Value::Int(Int::from(15))
    );
}

#[test]
fn r7_c02_omitted_default_forward_bind_and_infix_call_defaults() {
    let forward_bind_defaults = "\
struct Tag { id: int }
main() -> (int, Utf8String) = (
    {
        local f(x: int) -> int = g(x);
        local k = 10;
        local g(x: int, d: int = k) -> int = x + d;
        f(5)
    },
    {
        local render(t: Tag) -> Utf8String = \"v=${t}\";
        local suf_v = \"tag7\";
        local Utf8String(t: Tag, suf: Utf8String = suf_v) -> Utf8String = suf ++ \"!\";
        render(Tag(id: 7))
    }
);
";
    assert_eq!(
        eval_elaborated(forward_bind_defaults),
        Value::Tuple(vec![
            Value::Int(Int::from(15)),
            Value::Str("v=tag7!".to_owned()),
        ])
    );

    let infix_defaults = "\
main() -> int = {
    local k = 100;
    local my_add(a: int, b: int, c: int = k) -> int = a + b + c;
    local caller_fn(x: int) -> int = x ~my_add~ 2;
    local caller_lam = (x: int) -> x ~my_add~ 3;
    caller_fn(5) + caller_lam(6)
};
";
    assert_eq!(eval_elaborated(infix_defaults), Value::Int(Int::from(216)));
}

#[test]
fn r7_a07_and_n2_unused_kernel_default_passes_and_omitted_cycle_diagnoses_cleanly() {
    // Explicit argument overrides `v: int = y`, so `g` has no declaration-time dependency on `y`.
    let unused_default = "\
main() -> int = {
    local k = 2;
    local f(n: int) -> int = g(n, 9);
    local y = f(1);
    local g(n: int, v: int = y) -> int = n + v + k;
    y
};
";
    assert_eq!(eval_elaborated(unused_default), Value::Int(Int::from(12)));

    // Omitting `v` makes `f` genuinely depend on `y` via `v`'s default -> stmt-fn cycle!
    let omitted_cycle = "\
main() -> int = {
    local f(n: int) -> int = g(n);
    local y = f(1);
    local g(n: int, v: int = y) -> int = n + v;
    y
};
";
    let (i, p, r, t) = check_src(omitted_cycle);
    assert!(!t.has_errors());
    assert!(matches!(
        lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &i),
        Err(ElabError::UnsupportedExpr {
            kind: "local function used before its captured binding is defined",
            ..
        })
    ));
    assert!(matches!(
        lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &i),
        Err(ElabError::UnsupportedExpr {
            kind: "local function used before its captured binding is defined",
            ..
        })
    ));

    // Independent pure `z = 5` has zero causal dependency on `mid = f(3)` and orders cleanly;
    // a genuine data cycle `z = mid + 5` still diagnoses `R7-N2` in both tiers.
    let pure_reordered = "\
main() -> int = {
    local f(n: int) -> int = g(n);
    local mid = f(3);
    local z = 5;
    local g(n: int) -> int = z + n;
    mid
};
";
    assert_eq!(eval_elaborated(pure_reordered), Value::Int(Int::from(8)));

    let stmt_fn_cycle = "\
main() -> int = {
    local f(n: int) -> int = g(n);
    local mid = f(3);
    local z = mid + 5;
    local g(n: int) -> int = z + n;
    mid
};
";
    let (i2, p2, r2, t2) = check_src(stmt_fn_cycle);
    assert!(!t2.has_errors());
    for res in [
        lower_unit_to_zir(&p2.arena, &p2.top_decls, &r2, &t2, &i2).map(|_| ()),
        lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &i2).map(|_| ()),
    ] {
        assert!(matches!(
            res,
            Err(ElabError::UnsupportedExpr {
                kind: "local function used before its captured binding is defined",
                span,
            }) if span.start.0 < span.end.0
        ));
    }
}

#[test]
fn r7_c03_outer_shadowed_pun_lifted_puns_and_self_recursive_pun() {
    // `R7-03(1)`: outer `x = 10` captured by `take(x:)` must NOT be shadowed by later `x = 99`.
    let shadowed_outer = "\
take(x: int) -> int = x;
main() -> int = {
    local x = 10;
    {
        local g() -> int = f();
        local f() -> int = take(x:);
        local x = 99;
        g() + x
    }
};
";
    assert_eq!(eval_elaborated(shadowed_outer), Value::Int(Int::from(109)));

    // `R7-03(2)`: punning non-overloaded lifted `local b` inside lifted `local a`.
    let lifted_puns = "\
struct BoxFn { b: (int) -> int }
apply1(b: (int) -> int, x: int) -> int = b(x);
main() -> int = {
    local b(x: int) -> int = x * 3;
    local a(x: int) -> int = {
        local rec = { b: };
        local bx = BoxFn(b:);
        apply1(b:, x: x) + (rec.b)(x) + (bx.b)(x)
    };
    a(7)
};
";
    assert_eq!(eval_elaborated(lifted_puns), Value::Int(Int::from(63)));

    // Forward lifted `local b` punned inside capturing `local a`.
    let forward_lifted_pun = "\
apply1(b: (int) -> int, x: int) -> int = b(x);
main() -> int = {
    local bias = 1;
    local a(x: int) -> int = apply1(b:, x: x) + bias;
    local b(x: int) -> int = x * 4;
    a(5)
};
";
    assert_eq!(
        eval_elaborated(forward_lifted_pun),
        Value::Int(Int::from(21))
    );

    // Self-recursive capturing local fn passing itself by pun lowers cleanly with ZIR == Kernel parity.
    let self_rec_pun = "\
apply1(f: (int) -> int, x: int) -> int = f(x);
main() -> int = {
    local k = 1;
    local f(n: int) -> int = if n <= 0 { k } else { apply1(f:, x: n - 1) };
    f(2)
};
";
    assert_eq!(eval_elaborated(self_rec_pun), Value::Int(Int::from(1)));
}

#[test]
fn r7_a11_mixed_labeled_and_punned_before_positional_overload_and_lambda() {
    let mixed_calls = "\
ov_fn(x: int) -> int = x + 1;
ov_fn(s: Utf8String) -> Utf8String = s;
take_mixed(cb: (int) -> int, tag: int) -> int = cb(tag);
main() -> (int, int, int) = {
    local g = ov_fn;
    local tag = 30;
    (
        take_mixed(g, tag: 10),
        take_mixed(x -> x + 2, tag: 20),
        take_mixed(ov_fn, tag:)
    )
};
";
    assert_eq!(
        eval_elaborated(mixed_calls),
        Value::Tuple(vec![
            Value::Int(Int::from(11)),
            Value::Int(Int::from(22)),
            Value::Int(Int::from(31)),
        ])
    );
}

#[test]
fn r7_a12_empty_compound_arg0_has_identical_selection_at_4_and_5_overloads() {
    for empty_ty in [
        "(int) -> Never",
        "(int, Never)",
        "{ a: Never }",
        "#e(Never)",
    ] {
        let four = format!(
            "\
m(x: int) -> 1 = 1;
m(x: Any) -> int = 2;
m(a: int, b: int) -> int = 3;
m(a: int, b: int, c: int) -> int = 4;
probe(x: {empty_ty}) -> 1 = m(x);
"
        );
        let five = format!(
            "\
m(x: int) -> 1 = 1;
m(x: Any) -> int = 2;
m(a: int, b: int) -> int = 3;
m(a: int, b: int, c: int) -> int = 4;
m(a: int, b: int, c: int, d: int) -> int = 5;
probe(x: {empty_ty}) -> 1 = m(x);
"
        );
        let (_, _, _, t4) = check_src(&four);
        let (_, _, _, t5) = check_src(&five);
        assert!(
            !t4.has_errors(),
            "4-candidate case failed for {empty_ty}: {:?}",
            t4.diags.as_slice()
        );
        assert!(
            !t5.has_errors(),
            "5-candidate crossover broke for {empty_ty}: {:?}",
            t5.diags.as_slice()
        );
    }

    // Negative control: genuinely non-empty `(int) -> int` selects `m(x: Any) -> int` at both 4 and 5.
    for extra in ["", "m(a: int, b: int, c: int, d: int) -> int = 5;\n"] {
        let non_empty = format!(
            "\
m(x: int) -> 1 = 1;
m(x: Any) -> int = 2;
m(a: int, b: int) -> int = 3;
m(a: int, b: int, c: int) -> int = 4;
{extra}probe(x: (int) -> int) -> 1 = m(x);
"
        );
        let (_, _, _, t) = check_src(&non_empty);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
            "expected E_RETURN_TYPE_MISMATCH for non-empty (int) -> int"
        );
    }
}

#[test]
fn r7_a08_and_a01_unified_tag_level_call_bubbling_and_open_callable_errs() {
    // Harmonized `design/04-03 §2.3` Clause 1 & 3: ordinary calls and overload aliases share tag-level bubbling.
    let tag_level = "\
f(x: int | #err(int)) -> int = 1;
f(x: Utf8String) -> int = 2;
h(x: int | #err(1)) -> int = 1;
run(c: bool) -> (int, int) = {
    local g: (int | #err(1)) -> int = f;
    local a = g(if c { #err(1) } else { #err(2) }) else #err(_) -> 77;
    local b = h(if c { #err(1) } else { #err(2) }) else #err(_) -> 77;
    (a, b)
};
main() -> (int, int) = run(true);
";
    assert_eq!(
        eval_elaborated(tag_level),
        Value::Tuple(vec![Value::Int(Int::from(77)), Value::Int(Int::from(77))])
    );

    // Negative control: open-permission callable `#errs((Never) -> #x)` must reject unhandled `#x`.
    let unhandled_fn = "\
f(a: int | #errs((Never) -> #x), b: int | #errs((Never) -> #x)) -> int =
    (a + b) else #errs(_) -> 0;
";
    let (_, _, _, t) = check_src(unhandled_fn);
    assert!(
        t.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "open callable #errs must emit E_UNHANDLED_FAILURE"
    );
}

#[test]
fn block_order_interp_repeated_defaults_and_non_rhs_stmts_work() {
    // Exercises repeated interpolation hole defaults (`seen_defaults` dedup),
    // top-level interpolation holes, and non-RHS local declarations alongside
    // forward-called capturing local functions.
    let src = "\
struct Box { v: int }
struct Top { v: int }
Utf8String(t: Top) -> Utf8String = \"top\";
main() -> (Utf8String, (Utf8String, int)) = (
    {
        local k = 7;
        local tag = \"t\";
        local type LocalInt = int;
        local s = \"${Box(v: 1)}:${Box(v: 2)}:${f(3)}\";
        local Utf8String(b: Box, p: Utf8String = tag) -> Utf8String = p ++ \"!\";
        local Utf8String(n: LocalInt) -> Utf8String = if n == 10 { \"10\" } else { \"?\" };
        local f(n: LocalInt) -> int = n + k;
        s
    },
    {
        local k = 1;
        local s = \"${Top(v: 1)}\";
        local y = g(2);
        local g(n: int) -> int = n + k;
        (s, y)
    }
);
";
    assert_eq!(
        eval_elaborated(src),
        Value::Tuple(vec![
            Value::Str("t!:t!:10".to_owned()),
            Value::Tuple(vec![Value::Str("top".to_owned()), Value::Int(Int::from(3))]),
        ])
    );
}

//! Regression suite for recursive `#errs` payloads, partial self-map `#errs`
//! families, forward capturing local functions across statement bindings,
//! local `Utf8String` default-parameter interpolation, annotated overload alias
//! atom bubbling, and punned overload / alias arguments and record fields.

use std::fmt::Write as _;

use zed_check::diag::{E_AMBIGUOUS_CALL, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE};
use zed_check::elab::{ElabError, lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;

fn check_src(
    src: &str,
) -> (
    Interner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
) {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    (interner, p, r, t)
}

fn eval_checked(src: &str) -> Result<Value, String> {
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)
        .map_err(|e| format!("elaboration failed: {e:?}\nsrc:\n{src}"))?;
    assert!(
        zed_zir::validate_module(&elab.module).is_ok(),
        "ZIR validation failed"
    );
    assert!(
        zed_zir::verify_rc_balance(&elab.module, &elab.rc_plan).is_ok(),
        "ZIR RC balance failed"
    );
    let val = elab
        .kernel
        .eval_entry(&mut interner)
        .map_err(|e| format!("kernel eval failed: {e:?}"))?
        .ok_or_else(|| "missing main value".to_owned())?;
    Ok(val)
}

#[test]
fn recursive_mu_and_self_map_errs_payloads_bubble_soundly() {
    // Recursive Mu `#errs` payload (`type P = Set(#e) | #more(P)`) must report
    // `E_UNHANDLED_FAILURE` with pinned primary span when `#e` is unhandled.
    let mu_reject = "\
type P = Set(#e) | #more(P);
f(a: int | #errs(P), b: int | #errs(P)) -> int = (a + b) else #errs(_) -> 0;
";
    let (_, _, _, t_mu) = check_src(mu_reject);
    let mu_err = t_mu
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .expect("expected E_UNHANDLED_FAILURE for recursive Mu #errs payload");
    let span = mu_err.labels[0].span;
    assert_eq!(
        &mu_reject[span.start.0 as usize..span.end.0 as usize],
        "(a + b) else #errs(_) -> 0",
        "diagnostic span must pin the unhandled expression: {:?}",
        mu_err.labels
    );

    // Handling `#e` (or declaring `-> int | #e`) clears the diagnostic.
    let mu_ok = "\
type P = Set(#e) | #more(P);
f(a: int | #errs(P), b: int | #errs(P)) -> int = ((a + b) else #errs(_) -> 0) else #e -> 77;
main() -> int = f(#errs({ #e }), #errs({ #e }));
";
    assert!(!check_src(mu_ok).3.has_errors());
    assert_eq!(eval_checked(mu_ok), Ok(Value::Int(zed_num::Int::from(77))));

    // Multi-arm recursive Mu `type Q = Set(#a) | Set(#b) | #wrap(Q)` exposes both atoms.
    let mu_two_bad = "\
type Q = Set(#a) | Set(#b) | #wrap(Q);
f(a: int | #errs(Q), b: int | #errs(Q)) -> int | #a = (a + b) else #errs(_) -> 0;
";
    assert!(
        check_src(mu_two_bad)
            .3
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE)
    );
    let mu_two_ok = "\
type Q = Set(#a) | Set(#b) | #wrap(Q);
f(a: int | #errs(Q), b: int | #errs(Q)) -> int | #a | #b = (a + b) else #errs(_) -> 0;
";
    assert!(!check_src(mu_two_ok).3.has_errors());

    // Partial self-map `K ->? K` (`Map(#e, #e)`, `(#e) -> #e`, and `{ #e -> #e }`)
    // unwraps `#e` on merge and MUST require handling `#e`.
    for bad in [
        "f(a: int | #errs(Map(#e, #e)), b: int | #errs(Map(#e, #e))) -> int = (a + b) else #errs(_) -> 0;\n",
        "f(a: int | #errs((#e) -> #e), b: int | #errs((#e) -> #e)) -> int = (a + b) else #errs(_) -> 0;\n",
        "f() -> int = (#errs({ #e -> #e }) + #errs({ #e -> #e })) else #errs(_) -> 0;\n",
    ] {
        let (_, _, _, t) = check_src(bad);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_UNHANDLED_FAILURE),
            "expected E_UNHANDLED_FAILURE for:\n{bad}\ndiags={:?}",
            t.diags.as_slice()
        );
    }

    // Handling `#e` accepts `{ #e -> #e }` and unwraps to `#e` -> `77`, while
    // non-identity `{ #e -> 99 }` never unwraps `#e` -> stays `#errs(...)` -> `5`.
    let map_eval = "\
main() -> (int, int) = (
    ((#errs({ #e -> #e }) + #errs({ #e -> #e })) else #e -> 77) else #errs(_) -> 5,
    ((#errs({ #e -> 99 }) + #errs({ #e -> 99 })) else #e -> 77) else #errs(_) -> 5,
);
";
    assert_eq!(
        eval_checked(map_eval),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(77)),
            Value::Int(zed_num::Int::from(5)),
        ]))
    );
}

#[test]
fn forward_capturing_local_fns_across_binds_and_interleaved_pairs() {
    let across_bind = "\
main() -> (int, int, int, int) = {
    local r1 = {
        local k = 4;
        local f(n: int) -> int = g(n);
        local z = 3;
        local g(n: int) -> int = k + n;
        f(z)
    };
    local r2 = {
        local f(n: int) -> int = g(n);
        local z = 10;
        local g(n: int) -> int = z + n;
        f(5)
    };
    local r3 = {
        local k = 2;
        local f(n: int) -> int = g(n);
        local mid = f(3);
        local g(n: int) -> int = k + n;
        mid + 1
    };
    local r4 = {
        local k = 1;
        local a0(x: int) -> int = b0(x) + k;
        local a1(x: int) -> int = b1(x) + k;
        local a2(x: int) -> int = b2(x) + k;
        local b0(x: int) -> int = x + k;
        local b1(x: int) -> int = x + 2 * k;
        local b2(x: int) -> int = x + 3 * k;
        a0(1) + a1(2) + a2(3)
    };
    (r1, r2, r3, r4)
};
";
    assert_eq!(
        eval_checked(across_bind),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(7)),
            Value::Int(zed_num::Int::from(15)),
            Value::Int(zed_num::Int::from(6)),
            Value::Int(zed_num::Int::from(15)),
        ]))
    );
}

#[test]
fn local_utf8string_default_params_inside_interpolation_and_lambda() {
    let src = "\
struct Boxed { n: int }
main() -> (Utf8String, Utf8String) = {
    local want = 7;
    local tag = \"seven!\";
    local Utf8String(b: Boxed, suffix: Utf8String = tag) -> Utf8String =
        if b.n == want { suffix } else { \"other\" };
    local Utf8String(x: int, suffix: Utf8String = \"three?\") -> Utf8String =
        if x == 3 { suffix } else { \"num\" };
    local mk = (b: Boxed, x: int) -> \"${b}:${x}\";
    (\"${Boxed(n: 7)}\", mk(Boxed(n: 7), 3))
};
";
    assert_eq!(
        eval_checked(src),
        Ok(Value::Tuple(vec![
            Value::Str("seven!".to_owned()),
            Value::Str("seven!:three?".to_owned()),
        ]))
    );
}

#[test]
fn annotated_overload_alias_strips_and_bubbles_disallowed_atoms() {
    // Disallowed `#err` on an annotated overload alias MUST bubble (never enter
    // `f(x: int | #err)`), rejecting `-> int` with `E_UNHANDLED_FAILURE` across
    // positional, labeled, and mixed-value call sites.
    for bad in [
        "f(x: int | #err) -> int = 1;\nf(s: Utf8String) -> int = s.len;\nbad() -> int = { local g: (int | Utf8String) -> int = f; g(#err) };\n",
        "f(x: int | #err) -> int = 1;\nf(s: Utf8String) -> int = s.len;\nbad() -> int = { local g: (int | Utf8String) -> int = f; g(x: #err) };\n",
        "f(x: int | #err) -> int = 1;\nf(s: Utf8String) -> int = s.len;\nbad(c: bool) -> int = { local g: (int | Utf8String) -> int = f; g(if c { 1 } else { #err }) };\n",
    ] {
        let (_, _, _, t) = check_src(bad);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_UNHANDLED_FAILURE),
            "expected E_UNHANDLED_FAILURE for:\n{bad}\ndiags={:?}",
            t.diags.as_slice()
        );
    }

    // Disjoint-arm `#err` on annotated multi-arm alias still reports `E_TYPE_MISMATCH`.
    let disjoint_bad = "\
f(a: int) -> int = a;
f(s: Utf8String) -> int = s.len;
f(b: #err) -> int = 99;
bad() -> int = { local h: (int | Utf8String) -> int = f; h(#err) };
";
    let (_, _, _, t_disj) = check_src(disjoint_bad);
    assert!(
        t_disj
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "disjoint labeled `#err` must still fail with E_TYPE_MISMATCH: {:?}",
        t_disj.diags.as_slice()
    );

    // Runtime bubbling + specialized arm preservation + allowed `#err` positive control.
    let ok = "\
f(x: 0) -> int = 100;
f(x: int | #err) -> int = 1;
f(s: Utf8String) -> int = s.len;
run(c: bool) -> (int, int, int, int, int) = {
    local g: (int | Utf8String) -> int = f;
    local g_allow: (int | #err | Utf8String) -> int = f;
    local r_pos = g(#err) else #err -> 77;
    local r_lbl = g(x: #err) else #err -> 88;
    local r_mix_val = g(if c { 0 } else { #err }) else #err -> 77;
    local r_mix_err = g(if !c { 0 } else { #err }) else #err -> 77;
    local r_allow = g_allow(#err);
    (r_pos, r_lbl, r_mix_val, r_mix_err, r_allow)
};
main() -> (int, int, int, int, int) = run(true);
";
    assert_eq!(
        eval_checked(ok),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(77)),
            Value::Int(zed_num::Int::from(88)),
            Value::Int(zed_num::Int::from(100)),
            Value::Int(zed_num::Int::from(77)),
            Value::Int(zed_num::Int::from(1)),
        ]))
    );
}

#[test]
fn punned_overload_and_alias_args_and_records_select_or_fail_closed() {
    // Positive: `take(g:)`, `Wrap(g:)`, checked `{ g: }`, and direct punned
    // local/top-level overloads (including capturing local overloads inside lambdas).
    let ok = "\
struct Wrap { g: (int) -> int }
f(x: int) -> int = x + 1;
f(s: Utf8String) -> int = s.len;
g = f;
take(g: (int) -> int) -> int = g(10);
take_cb(cb: (int) -> int) -> int = cb(5);
main() -> (int, int, int, int, int) = {
    local w = Wrap(g:);
    local r: { g: (int) -> int } = { g: };
    local k = 20;
    local cb(x: int) -> int = x + k;
    local cb(s: Utf8String) -> int = s.len;
    local lam = () -> take_cb(cb:);
    local loc_g = cb;
    local r_loc: { g: (int) -> int } = { g: loc_g };
    (take(g:), (w.g)(2), (r.g)(3), lam(), (r_loc.g)(4))
};
";
    assert_eq!(
        eval_checked(ok),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(11)),
            Value::Int(zed_num::Int::from(3)),
            Value::Int(zed_num::Int::from(4)),
            Value::Int(zed_num::Int::from(25)),
            Value::Int(zed_num::Int::from(24)),
        ]))
    );

    // Negative controls: ambiguous punned overload/alias args and record fields
    // MUST emit `E_AMBIGUOUS_CALL` AND fail closed in both ZIR and Kernel lowering.
    for (label, bad) in [
        (
            "pun_call_alias_any",
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\ntake_any(g: Any) -> int = 0;\nmain() -> int = { local g = f; take_any(g:) };\n",
        ),
        (
            "pun_call_direct_overload_any",
            "cb(x: int) -> int = x + 1;\ncb(s: Utf8String) -> int = s.len;\ntake_any(cb: Any) -> int = 0;\nmain() -> int = take_any(cb:);\n",
        ),
        (
            "pun_ctor_alias_any",
            "struct WrapAny { g: Any }\nf(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nmain() -> Any = { local g = f; WrapAny(g:) };\n",
        ),
        (
            "pun_record_unannotated_alias",
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nmain() -> Any = { local g = f; { a: 1, g: } };\n",
        ),
    ] {
        let (i, p, r, t) = check_src(bad);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_AMBIGUOUS_CALL),
            "{label}: expected E_AMBIGUOUS_CALL, got {:?}",
            t.diags.as_slice()
        );
        assert!(
            matches!(
                lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &i),
                Err(ElabError::UnsupportedExpr {
                    kind: "multi-arm overload value",
                    ..
                })
            ),
            "{label}: ZIR lowering must fail closed with multi-arm overload value"
        );
        assert!(
            matches!(
                lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &i),
                Err(ElabError::UnsupportedExpr {
                    kind: "multi-arm overload value",
                    ..
                })
            ),
            "{label}: Kernel lowering must fail closed with multi-arm overload value"
        );
    }
}

#[test]
fn buckets_labeled_mixed_alias_order_and_pun_edges() {
    // 20-overload two-chain UFCS call exercises `OverloadBuckets::build` + `narrow_chain_for_arg0`.
    let mut wide_ov = String::new();
    for i in 0..20 {
        let _ = writeln!(wide_ov, "type T{i} = #t{i};\nT{i}.ov() -> int = {i};");
    }
    wide_ov.push_str(
        "main() -> int = { local ov(b: bool) -> int = if b { 100 } else { 0 }; (#t0).ov() + (#t19).ov() + ov(true) };\n",
    );
    assert_eq!(
        eval_checked(&wide_ov),
        Ok(Value::Int(zed_num::Int::from(119)))
    );

    // Labeled mixed-atom annotated alias call + combined alias & arm bubbling policy.
    let lbl_mix = "\
f(x: 0) -> int = 100;
f(x: int | #err) -> int = 1;
f(s: Utf8String) -> int = s.len;
g_arm(x: int) -> int = x + 10;
g_arm(s: Utf8String) -> int = s.len;
run(c: bool) -> (int, int, int) = {
    local h: (int | Utf8String) -> int = f;
    local h2: (int | Utf8String) -> int = g_arm;
    local r1 = h(x: if c { 0 } else { #err }) else #err -> 77;
    local r2 = h(x: if !c { 0 } else { #err }) else #err -> 77;
    local r3 = h2(x: #b) else #b -> 30;
    (r1, r2, r3)
};
main() -> (int, int, int) = run(true);
";
    assert_eq!(
        eval_checked(lbl_mix),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(100)),
            Value::Int(zed_num::Int::from(77)),
            Value::Int(zed_num::Int::from(30)),
        ]))
    );

    // Punned overload/alias type mismatch and ambiguous multi-arm `Fn` expected type.
    for (label, bad, code) in [
        (
            "pun_non_fn_mismatch",
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\ntake_i(g: int) -> int = g;\nmain() -> int = { local g = f; take_i(g:) };\n",
            E_TYPE_MISMATCH,
        ),
        (
            "pun_fn_mismatch",
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\ntake_b(g: (bool) -> int) -> int = g(true);\nmain() -> int = { local g = f; take_b(g:) };\n",
            E_TYPE_MISMATCH,
        ),
        (
            "pun_fn_no_unique_arm",
            "f(x: 0) -> int = 100;\nf(x: int) -> int = x;\ntake_f(g: (int) -> int) -> int = g(1);\nmain() -> int = { local g = f; take_f(g:) };\n",
            E_AMBIGUOUS_CALL,
        ),
    ] {
        let (_, _, _, t) = check_src(bad);
        assert!(
            t.diags.as_slice().iter().any(|d| d.code == code),
            "{label}: expected {code:?}, got {:?}",
            t.diags.as_slice()
        );
    }

    // Forward-reordered block with shadowing bind, zero-capture sibling, multiple
    // intervening statements (`@pure`, discard), and punned call/record references,
    // plus zero-capture local pun (`func_ids`) and indirect punned call (`raw_arg_sources`).
    let order_pun = "\
take_f(b: (int) -> int) -> int = b(4);
take_ov(ov_b: (int) -> int) -> int = ov_b(1);
take_z(z: int) -> int = z + 1;
main() -> (int, int, int) = {
    local z = 5;
    local r1 = {
        local k = 2;
        local zero_sib(n: int) -> int = n + 1;
        local a() -> int = {
            local rec: { b: (int) -> int } = { b: };
            local rec_ov: { ov_b: (int) -> int } = { ov_b: };
            local rec_z = { z: };
            take_f(b:) + (rec.b)(3) + take_ov(ov_b:) + (rec_ov.ov_b)(2) + take_z(z:) + rec_z.z
        };
        @pure local z = 5;
        _ = zero_sib(z);
        local b(x: int) -> int = zero_sib(x) + k;
        local ov_b(x: int) -> int = x + k;
        local ov_b(s: Utf8String) -> int = s.len;
        local b_alt = (x: int) -> x + 10;
        a() + b_alt(1)
    };
    local r2 = {
        local b(x: int) -> int = x * 3;
        take_f(b:)
    };
    local r3 = {
        local cb = (x: int) -> x + 7;
        local x = 10;
        cb(x)
    };
    (r1 + z - 5, r2, r3)
};
";
    assert_eq!(
        eval_checked(order_pun),
        Ok(Value::Tuple(vec![
            Value::Int(zed_num::Int::from(42)),
            Value::Int(zed_num::Int::from(12)),
            Value::Int(zed_num::Int::from(17)),
        ]))
    );

    // Cyclic dependency across a capturing local fn and intervening bind rejects in both ZIR and Kernel.
    let cyc_bind = "\
main() -> int = {
    local k = 1;
    local f(n: int) -> int = g(n) + k;
    local y = f(1);
    local g(n: int) -> int = y + n;
    g(1)
};
";
    let (i_c, p_c, r_c, t_c) = check_src(cyc_bind);
    assert!(matches!(
        lower_unit_to_zir(&p_c.arena, &p_c.top_decls, &r_c, &t_c, &i_c),
        Err(ElabError::UnsupportedExpr {
            kind: "local function used before its captured binding is defined",
            ..
        })
    ));
    assert!(matches!(
        lower_unit_to_kernel(&p_c.arena, &p_c.top_decls, &r_c, &t_c, &i_c),
        Err(ElabError::UnsupportedExpr {
            kind: "local function used before its captured binding is defined",
            ..
        })
    ));
}

#[test]
fn callable_errs_payload_can_contain_keys_outside_its_required_domain() {
    let body = "f(a: int | #errs((Never) -> #x), b: int | #errs((Never) -> #x)) -> int = (a+b) else #errs(_) -> 0;";
    let (_, _, _, typed) = check_src(body);
    let diagnostic = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .expect("an open-permission callable may contain #x");
    let span = diagnostic.labels[0].span;
    assert_eq!(
        &body[span.start.0 as usize..span.end.0 as usize],
        "(a+b) else #errs(_) -> 0"
    );

    let handled = "f(a: int | #errs((Never) -> #x), b: int | #errs((Never) -> #x)) -> int = ((a+b) else #errs(_) -> 0) else #x -> 7;\nmain() -> int = f(#errs({ #x -> #x }), #errs({ #x -> #x }));";
    assert_eq!(eval_checked(handled), Ok(Value::Int(zed_num::Int::from(7))));

    for excluded in ["int", "true", "#y"] {
        let impossible = body.replace("(Never)", &format!("({excluded})"));
        assert!(!check_src(&impossible).3.has_errors(), "{impossible}");
    }
}

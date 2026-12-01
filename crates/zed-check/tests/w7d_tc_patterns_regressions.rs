//! Regression, soundness, failure-repair, and ZIR-vs-Kernel parity tests for
//! `zed-check` tuple/atom/or patterns, `is` narrowing, and multi-tag `else`.

use std::error::Error;

use zed_check::diag::{
    E_INVALID_ELSE_PAT, E_OR_PAT_BINDING_MISMATCH, E_RETURN_TYPE_MISMATCH, E_UNDISCRIMINATED_PAT,
    E_UNHANDLED_FAILURE,
};
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

fn atom_val(name: zed_intern::SymId, payload: Vec<Value>) -> Value {
    Value::Atom { name, payload }
}

fn diag_codes(src: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    if !p.errors.is_empty() {
        return Err(format!("parse errors: {:?}", p.errors).into());
    }
    if !r.errors.is_empty() {
        return Err(format!("resolve errors: {:?}", r.errors).into());
    }
    Ok(t.diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect())
}

#[test]
fn c4_05_tuple_union_undiscriminated_subpattern_emits_error() -> TestRes {
    // `(int, { a: int }) | (int, int)` matched against `(0, { a: })` MUST emit
    // `E_UNDISCRIMINATED_PAT` because element 1 is `{ a: int } | int`.
    let bad = r#"
bad_match(x: (int, { a: int }) | (int, int)) -> int = match x {
    (0, { a: }) -> a,
    _ -> 0,
};
"#;
    let codes = diag_codes(bad)?;
    assert!(
        codes.iter().any(|c| c == E_UNDISCRIMINATED_PAT),
        "expected E_UNDISCRIMINATED_PAT on tuple union, got: {codes:?}"
    );

    // Positive control: element 0 discriminates `(0, { a: int })` from `(1, int)`.
    let good = r#"
good_match(x: (0, { a: int }) | (1, int)) -> int = match x {
    (0, { a: }) -> a,
    (1, n) -> n,
};
"#;
    let good_codes = diag_codes(good)?;
    assert!(
        good_codes.is_empty(),
        "expected zero errors on discriminated tuple union, got: {good_codes:?}"
    );
    Ok(())
}

#[test]
fn c4_06_is_returns_bool_and_narrowing_agrees_with_runtime_atom_is() -> TestRes {
    // (1) `x is #err` must synthesize `bool`, NOT `false | #err`.
    let is_bool_src = r#"
is_err(x: int | #err) -> bool = x is #err;
is_not_err(x: int | #err) -> bool = x is not #err;
is_zero(tag: #zero | #pos) -> bool = tag is #zero;
is_int_on_atoms(tag: #zero | #pos) -> false = tag is int;
div_is_int(x: int, y: int) -> bool = (x / y) is int;
"#;
    let codes = diag_codes(is_bool_src)?;
    assert!(
        codes.is_empty(),
        "expected `is` to return `bool` without bubbling atoms, got: {codes:?}"
    );

    // (2) On `x: #a(int) | int`, `if x is #a { "not an int!" } else { 0 }` MUST
    // NOT mark the then-branch `never` while runtime `AtomIs(#a)` returns `true`!
    let unsound_is = r#"
bad_is(x: #a(int) | int) -> int | #a(int) =
    if x is #a { "not an int!" } else { 0 };
"#;
    let bad_codes = diag_codes(unsound_is)?;
    assert!(
        bad_codes.iter().any(|c| c == E_RETURN_TYPE_MISMATCH),
        "expected E_RETURN_TYPE_MISMATCH on live `if x is #a` then-branch, got: {bad_codes:?}"
    );

    // Sound usage on `x: #a(int) | int`: `then` narrows to `#a(int)`, `else` narrows to `int`.
    let good_is = r#"
check_is(x: #a(int) | int) -> int =
    if x is #a { 100 } else { x + 1 };
"#;
    let mut interner = Interner::new();
    let (p, r, t, elab) = elaborate_module_source(FileId(0), good_is, &mut interner)?;
    assert!(p.errors.is_empty() && r.errors.is_empty() && !t.has_errors());
    let f_sym = interner.intern("check_is");
    let a_sym = interner.intern("a");
    assert_eq!(
        elab.kernel.eval_call(
            f_sym,
            &[atom_val(a_sym, vec![Value::Int(Int::from(42))])],
            &mut interner
        )?,
        Value::Int(Int::from(100))
    );
    assert_eq!(
        elab.kernel
            .eval_call(f_sym, &[Value::Int(Int::from(5))], &mut interner)?,
        Value::Int(Int::from(6))
    );
    Ok(())
}

#[test]
fn c4_06_else_multi_tag_unions_binder_types_and_validates_binder_sets() -> TestRes {
    // Multi-tag `else (#a(x) | #b(x))` must union `#a`'s `int` with `#b`'s `Utf8String`,
    // rejecting `len(x)` rather than overwriting `x`'s type with `Utf8String`.
    let bad_overwrite = r#"
g(b: bool) -> int | #a(int) | #b(Utf8String) =
    if b { #a(42) } else { #b("hello") };
bad_else(b: bool) -> int = g(b) else (#a(x) | #b(x)) -> len(x);
"#;
    let codes = diag_codes(bad_overwrite)?;
    assert!(
        !codes.is_empty(),
        "expected type error when `len(x)` receives `int | Utf8String` from multi-tag `else`"
    );

    // Binder set mismatch in `else (#a(x) | #b) -> x` MUST emit `E_OR_PAT_BINDING_MISMATCH`.
    let bad_binders = r#"
g(b: bool) -> int | #a(int) | #b = if b { #a(1) } else { #b };
bad_set(b: bool) -> int = g(b) else (#a(x) | #b) -> x;
"#;
    let set_codes = diag_codes(bad_binders)?;
    assert!(
        set_codes.iter().any(|c| c == E_OR_PAT_BINDING_MISMATCH),
        "expected E_OR_PAT_BINDING_MISMATCH for `else (#a(x) | #b)`, got: {set_codes:?}"
    );

    // Mixing `Pat::Atom` with `Pat::Name`/`Pat::Wild` inside `Pat::Or` MUST emit `E_INVALID_ELSE_PAT`.
    let bad_mix = r#"
g(b: bool) -> int | #a(int) | #b = if b { #a(1) } else { #b };
bad_mix(b: bool) -> int = g(b) else (#a(y) | x) -> 0;
"#;
    let mix_codes = diag_codes(bad_mix)?;
    assert!(
        mix_codes.iter().any(|c| c == E_INVALID_ELSE_PAT),
        "expected E_INVALID_ELSE_PAT for `else (#a(y) | x)`, got: {mix_codes:?}"
    );

    // Positive control: `else (#a(x) | #b(x))` with unioned `int | Utf8String` handled soundly.
    let good_multi = r#"
g(b: bool) -> int | #a(int) | #b(int) =
    if b { #a(10) } else { #b(20) };
ok_else(b: bool) -> int = g(b) else (#a(x) | #b(x)) -> x + 1;
"#;
    let mut interner = Interner::new();
    let (p, r, t, elab) = elaborate_module_source(FileId(0), good_multi, &mut interner)?;
    assert!(p.errors.is_empty() && r.errors.is_empty() && !t.has_errors());
    let f_sym = interner.intern("ok_else");
    assert_eq!(
        elab.kernel
            .eval_call(f_sym, &[Value::Bool(true)], &mut interner)?,
        Value::Int(Int::from(11))
    );
    assert_eq!(
        elab.kernel
            .eval_call(f_sym, &[Value::Bool(false)], &mut interner)?,
        Value::Int(Int::from(21))
    );
    Ok(())
}

#[test]
fn a4_19_c4_20_failure_repair_carries_payload_and_rechecks_clean() -> TestRes {
    let src = "f() -> int = #oops(7);\n";
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
    let diag = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .ok_or("expected E_UNHANDLED_FAILURE for `#oops(7)`")?;

    let widen = diag
        .repairs
        .iter()
        .find(|r| r.description.contains("widen"))
        .ok_or("expected return-widening repair option")?;
    assert!(
        widen
            .edits
            .iter()
            .any(|e| e.replacement.contains(" | #oops(int)")),
        "expected ` | #oops(int)` replacement, got edits: {:?}",
        widen.edits
    );

    // Every offered repair MUST apply cleanly and re-check with zero errors.
    for repair in &diag.repairs {
        let patched = repair.apply(src, FileId(0))?;
        let mut i2 = Interner::new();
        let (p2, r2, t2) = check_module_source(FileId(0), &patched, &mut i2);
        assert!(
            p2.errors.is_empty() && r2.errors.is_empty() && !t2.has_errors(),
            "repaired source `{patched}` (from `{}`) failed recheck: parse={:?} resolve={:?} diags={:?}",
            repair.description,
            p2.errors,
            r2.errors,
            t2.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        );
    }
    Ok(())
}

#[test]
fn c4_10_nested_or_binders_and_subpat_is_elaborate_and_match_kernel() -> TestRes {
    let src = r#"
nested_or(p: (#a(int) | #b(int), int)) -> int = match p {
    ((#a(x) | #b(x)), 1) -> x,
    _ -> 0,
};

nested_or_multi(p: (#a(int, int) | #b(int, int), int)) -> int = match p {
    ((#a(x, y) | #b(y, x)), 1) -> x * 10 + y,
    _ -> 0,
};

nested_is(p: (int | #err, int)) -> int = match p {
    ((n is int), y) -> n + y,
    ((is #err), _) -> 0,
};

nested_is_rec(r: { tag: #a, v: int | #err } | { tag: #b, v: bool | #err }) -> int = match r {
    { tag: #a, v: (n is int) } -> n,
    { tag: #a, v: (is #err) } -> -1,
    { tag: #b, v: (b is bool) } -> if b { 1 } else { 0 },
    { tag: #b, v: (is #err) } -> -2,
};

nested_is_atom(a: #wrap(int | #err)) -> int = match a {
    #wrap((n is int)) -> n,
    #wrap((is #err)) -> -1,
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());

    let _zir = lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let _kern = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;

    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let err_sym = interner.intern("err");
    let wrap_sym = interner.intern("wrap");

    let f_or = interner.intern("nested_or");
    assert_eq!(
        elab.kernel.eval_call(
            f_or,
            &[Value::Tuple(vec![
                atom_val(a_sym, vec![Value::Int(Int::from(7))]),
                Value::Int(Int::from(1)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(7))
    );
    assert_eq!(
        elab.kernel.eval_call(
            f_or,
            &[Value::Tuple(vec![
                atom_val(b_sym, vec![Value::Int(Int::from(9))]),
                Value::Int(Int::from(1)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(9))
    );
    assert_eq!(
        elab.kernel.eval_call(
            f_or,
            &[Value::Tuple(vec![
                atom_val(a_sym, vec![Value::Int(Int::from(7))]),
                Value::Int(Int::from(2)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(0))
    );

    let f_multi = interner.intern("nested_or_multi");
    assert_eq!(
        elab.kernel.eval_call(
            f_multi,
            &[Value::Tuple(vec![
                atom_val(
                    b_sym,
                    vec![Value::Tuple(vec![
                        Value::Int(Int::from(3)),
                        Value::Int(Int::from(4)),
                    ])]
                ),
                Value::Int(Int::from(1)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(43))
    );

    let f_is = interner.intern("nested_is");
    assert_eq!(
        elab.kernel.eval_call(
            f_is,
            &[Value::Tuple(vec![
                Value::Int(Int::from(5)),
                Value::Int(Int::from(6)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(11))
    );
    assert_eq!(
        elab.kernel.eval_call(
            f_is,
            &[Value::Tuple(vec![
                Value::atom(err_sym),
                Value::Int(Int::from(6)),
            ])],
            &mut interner
        )?,
        Value::Int(Int::from(0))
    );

    let f_atom = interner.intern("nested_is_atom");
    assert_eq!(
        elab.kernel.eval_call(
            f_atom,
            &[atom_val(wrap_sym, vec![Value::Int(Int::from(12))])],
            &mut interner
        )?,
        Value::Int(Int::from(12))
    );
    assert_eq!(
        elab.kernel.eval_call(
            f_atom,
            &[atom_val(wrap_sym, vec![Value::atom(err_sym)])],
            &mut interner
        )?,
        Value::Int(Int::from(-1))
    );
    Ok(())
}

#[test]
fn c4_06_c4_10_mixed_bare_and_payload_atom_match_zir_and_kernel_parity() -> TestRes {
    let src = r#"
m1(v: #a | #a(int)) -> int = match v {
    #a -> 0,
    #a(n) -> n + 1,
};

m2(v: #a | #a(int)) -> int = match v {
    #a(n) -> n + 1,
    #a -> 0,
};
"#;
    let mut interner = Interner::new();
    let (p, r, t, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(p.errors.is_empty() && r.errors.is_empty() && !t.has_errors());

    let a_sym = interner.intern("a");
    let m1_sym = interner.intern("m1");
    let m2_sym = interner.intern("m2");

    // KernelOracle execution on both bare `#a` and payload `#a(41)`.
    for f_sym in [m1_sym, m2_sym] {
        assert_eq!(
            elab.kernel
                .eval_call(f_sym, &[Value::atom(a_sym)], &mut interner)?,
            Value::Int(Int::from(0))
        );
        assert_eq!(
            elab.kernel.eval_call(
                f_sym,
                &[atom_val(a_sym, vec![Value::Int(Int::from(41))])],
                &mut interner
            )?,
            Value::Int(Int::from(42))
        );
    }

    // ZIR parity check: both `m1` and `m2` MUST distinguish bare `#a` from payload `#a(int)`
    // (emitting bare equality `PrimOp::Eq` rather than conflating both arms onto `AtomIs(#a)`).
    let has_eq_in_func = |fsym: zed_intern::SymId| -> bool {
        let Some((_, func)) = elab
            .module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == fsym)
        else {
            return false;
        };
        let mut stack = vec![func.body];
        while let Some(rid) = stack.pop() {
            let Some(reg) = elab.module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = elab.module.nodes.get(nid) else {
                    continue;
                };
                if node.kind == NodeKind::Prim(PrimOp::Eq) {
                    return true;
                }
                match node.kind {
                    NodeKind::Gamma { branches } => {
                        stack.extend(elab.module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        for arm in elab.module.else_arms(arms).unwrap_or(&[]) {
                            stack.push(arm.handler);
                        }
                        if let Some(d) = default_arm {
                            stack.push(d);
                        }
                    }
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                    _ => {}
                }
            }
        }
        false
    };
    assert!(
        has_eq_in_func(m1_sym),
        "m1 ZIR must disambiguate bare `#a` from `#a(int)`"
    );
    assert!(
        has_eq_in_func(m2_sym),
        "m2 ZIR must disambiguate `#a(int)` from bare `#a`"
    );
    Ok(())
}

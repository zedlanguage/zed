//! Regression tests for `R3-CONV-1` Items 3, 4, and 6:
//! - Item 3: Singleton `#errs(Set(#e))` atom-merge soundness (must include bare `#e`).
//! - Item 4: Atom-only `Utf8String(...)` interpolation conversion types strictly as the atom.
//! - Item 6: Local non-method overload `FnSig` registration and Tier-1 block shadowing.

use zed_check::diag::{E_NO_MATCHING_OVERLOAD, E_UNHANDLED_FAILURE};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};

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
    (interner, parsed, resolved, typed)
}

#[test]
fn singleton_errs_set_merge_requires_handling_collapsed_bare_atom() {
    // Negative control: `#errs(Set(#e)) + #errs(Set(#e))` collapses `{#e} U {#e}` -> `#e`
    // at runtime, so handling only `#errs(_)` MUST be rejected.
    let bad_src = "f(a: int | #errs(Set(#e)), b: int | #errs(Set(#e))) -> int = (a + b) else #errs(_) -> 0;\n";
    let (_, _, _, bad_typed) = check_src(bad_src);
    assert!(
        bad_typed.has_errors(),
        "handling only `#errs(_)` on `#errs(Set(#e)) + #errs(Set(#e))` must fail"
    );
    assert!(
        bad_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "expected E_UNHANDLED_FAILURE, got {:?}",
        bad_typed.diags.as_slice()
    );

    // Positive control: handling both `#errs(_)` and collapsed `#e` checks, elaborates,
    // and executes in `zed-kernel` returning `1` (the collapsed `#e` arm).
    let ok_src = "\
f(a: int | #errs(Set(#e)), b: int | #errs(Set(#e))) -> int =
    ((a + b) else #errs(_) -> 0) else #e -> 1;
main() -> int = f(#errs({ #e }), #errs({ #e }));
";
    let (_, _, _, ok_typed) = check_src(ok_src);
    assert!(!ok_typed.has_errors(), "{:?}", ok_typed.diags.as_slice());
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut interner)
        .expect("elaborate singleton #errs(Set(#e))");
    let val = elab
        .kernel
        .eval_entry(&mut interner)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(val, Value::Int(zed_num::Int::from(1)));

    // Multi-atom `#errs(Set(#a | #b))` remains intact and still requires `#errs(_)`.
    let multi_bad = "g(a: int | #a, b: int | #b) -> int = ((a + b) else #a -> 1) else #b -> 2;\n";
    assert!(check_src(multi_bad).3.has_errors());
    let multi_ok = "g(a: int | #a, b: int | #b) -> int = (((a + b) else #a -> 1) else #b -> 2) else #errs(_) -> 3;\n";
    assert!(!check_src(multi_ok).3.has_errors());
}

#[test]
fn atom_only_string_interp_conversion_types_strictly_as_atom() {
    // Positive control: `"prefix${1}"` with `Utf8String(x: int) -> #bad` types strictly as `#bad`,
    // matching `"prefix" ++ Utf8String(1)` (`design/02-01 §6.4`).
    let ok_src = "\
Utf8String(x: int) -> #bad = #bad;
f() -> #bad = \"prefix${1}\";
g() -> #bad = \"prefix\" ++ Utf8String(1);
h() -> #divByZero = \"q=${10 div 0}\";
local_closure(n: int) -> Utf8String = {
    local Utf8String = (v: int) -> if v < 0 { #neg } else { \"pos\" };
    (\"v=${n}\") else #neg -> \"neg\"
};
main() -> #bad = f();
";
    let (_, _, _, ok_typed) = check_src(ok_src);
    assert!(!ok_typed.has_errors(), "{:?}", ok_typed.diags.as_slice());
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        elaborate_module_source(FileId(0), ok_src, &mut interner).expect("elaborate atom interp");
    let val = elab
        .kernel
        .eval_entry(&mut interner)
        .expect("kernel eval")
        .expect("main result");
    let bad_sym = interner.intern("bad");
    assert_eq!(
        val,
        Value::Atom {
            name: bad_sym,
            payload: Vec::new(),
        }
    );

    // Negative control: returning `Utf8String` when hole conversion returns only `#bad` must fail.
    let bad_src = "\
Utf8String(x: int) -> #bad = #bad;
f() -> Utf8String = \"prefix${1}\";
";
    let (_, _, _, bad_typed) = check_src(bad_src);
    assert!(bad_typed.has_errors());
    assert!(
        bad_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "expected E_UNHANDLED_FAILURE, got {:?}",
        bad_typed.diags.as_slice()
    );

    // Additional interpolation edge coverage: non-Utf8String return type mismatch,
    // `never`-typed hole, and pure-atom hole with local closure `Utf8String`.
    let bad_ret_src = "\
Utf8String(x: int) -> int = x;
f() -> Utf8String = \"v=${42}\";
";
    assert!(check_src(bad_ret_src).3.has_errors());

    let never_and_local_src = "\
Utf8String(x: int) -> Utf8String = \"n\";
early(n: Never) -> Never = \"a=${n}\";
bubbled(v: int | #fail) -> Utf8String | #fail = \"x=${v}\";
local_atom() -> #boom = {
    local Utf8String = (v: int) -> \"n\";
    \"q=${#boom}\"
};
";
    let (_, parsed_nl, _, typed_nl) = check_src(never_and_local_src);
    assert!(!typed_nl.has_errors(), "{:?}", typed_nl.diags.as_slice());
    let has_plan = (0..parsed_nl.arena.expr_count() as u32)
        .any(|raw| typed_nl.interp_holes(ExprId(raw)).is_some());
    assert!(has_plan);
}

#[test]
fn local_non_method_overloads_register_fn_sigs_and_shadow_outer_tiers() {
    // Positive control: same-block local overloads (both explicit and inferred return types,
    // plus defaulted parameter) register `FnSig`s and type-check cleanly.
    let ok_src = "\
main() -> int = {
    local f(a: int, bonus: int = 1) -> int = a + bonus;
    local f(a: bool) -> int = if a { 10 } else { 20 };
    local g(a: int) = a + 2;
    local g(a: bool) = if a { 3 } else { 4 };
    f(5) + f(true) + g(1) + g(false)
};
";
    let (_, parsed, _, ok_typed) = check_src(ok_src);
    assert!(!ok_typed.has_errors(), "{:?}", ok_typed.diags.as_slice());
    let selected_calls: Vec<_> = (0..parsed.arena.expr_count() as u32)
        .filter_map(|raw| {
            let eid = ExprId(raw);
            matches!(parsed.arena.expr(eid), Some(Expr::Call { .. }))
                .then(|| ok_typed.selected_call(eid))
                .flatten()
        })
        .collect();
    assert_eq!(
        selected_calls.len(),
        4,
        "all 4 local overload calls must resolve to distinct selected DefIds"
    );
    assert_ne!(selected_calls[0], selected_calls[1]);
    assert_ne!(selected_calls[2], selected_calls[3]);

    // Negative control: calling same-block local overloads with an unsupported type fails cleanly.
    let bad_src = "\
main() -> int = {
    local f(a: int) -> int = a;
    local f(a: bool) -> int = if a { 1 } else { 0 };
    f(\"nope\")
};
";
    let (_, _, _, bad_typed) = check_src(bad_src);
    assert!(bad_typed.has_errors());
    assert!(
        bad_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_NO_MATCHING_OVERLOAD),
        "expected E_NO_MATCHING_OVERLOAD, got {:?}",
        bad_typed.diags.as_slice()
    );

    // Tier-1 shadowing: block-local `f(int)` shadows top-level `f(Utf8String)`.
    // Also covers annotated typed local `Decl::Bind` and clean `@checked` unannotated local fn.
    let shadow_src = "\
f(s: Utf8String) -> int = 1;
main() -> int = {
    @custom
    typed_v: int = 7;
    @checked
    clean_local(k: int) = k + 1;
    local f(a: int) -> int = a + typed_v + clean_local(0);
    f(1) + f(\"outer\")
};
";
    let (_, _, _, sh_typed) = check_src(shadow_src);
    assert!(
        sh_typed.has_errors(),
        "Tier-1 local `f(int)` must shadow top-level `f(Utf8String)`"
    );
}

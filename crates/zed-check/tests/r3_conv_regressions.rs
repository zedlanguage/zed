//! Regression tests for `R3-CONV-1` Items 3, 4, and 6:
//! - Item 3: Singleton `#errs(Set(#e))` atom-merge soundness (must include bare `#e`).
//! - Item 4: Atom-only `Utf8String(...)` interpolation conversion types strictly as the atom.
//! - Item 6: Local non-method overload `FnSig` registration and Tier-1 block shadowing.

use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_NO_MATCHING_OVERLOAD, E_OVERLOAD_OVERLAP,
    E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE,
};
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
fn errs_set_merge_includes_bare_member_for_every_flattening_shape() {
    // Per `design/03-02 §2.6:332-333`:
    // - When >= 2 operands can fail, `merge_failure_atoms` flattens `#errs` sets
    //   and unwraps runtime singletons to their bare member, so `#errs(_)` alone
    //   leaves bare members unhandled (`E_UNHANDLED_FAILURE`).
    // - When only 1 operand can fail, `#errs({ #e })` is propagated unchanged
    //   without unwrapping to `#e`.
    let unsound_multi = [
        (
            "f(a: int | #errs(Set(#e | #f)), b: int | #errs(Set(#e | #f))) -> int = (a + b) else #errs(_) -> 0;\n",
            "(a + b) else #errs(_) -> 0",
            E_UNHANDLED_FAILURE,
        ),
        (
            "f(a: int | #errs(Set(#e)), b: int | #f) -> int = ((a + b) else #errs(_) -> 0) else #f -> 2;\n",
            "((a + b) else #errs(_) -> 0) else #f -> 2",
            E_UNHANDLED_FAILURE,
        ),
        (
            "f(a: int | #errs(Set(#errs(Set(#e)))), b: int | #errs(Set(#errs(Set(#e))))) -> int = (a + b) else #errs(_) -> 0;\n",
            "(a + b) else #errs(_) -> 0",
            E_UNHANDLED_FAILURE,
        ),
        (
            "f(a: int | #errs(Set(#tag(int))), b: int | #errs(Set(#tag(int)))) -> int = (a + b) else #errs(_) -> 0;\n",
            "(a + b) else #errs(_) -> 0",
            E_UNHANDLED_FAILURE,
        ),
        (
            "f(a: int | #errs(Set(#e1) | Set(#e2)), b: int | #errs(Set(#e1) | Set(#e2))) -> int = (a + b) else #errs(_) -> 0;\n",
            "(a + b) else #errs(_) -> 0",
            E_UNHANDLED_FAILURE,
        ),
        (
            "f(a: int | #errs(Any), b: int | #errs(Any)) -> int = (a + b) else #errs(_) -> 0;\n",
            "(a + b) else #errs(_) -> 0",
            E_RETURN_TYPE_MISMATCH,
        ),
    ];
    for (src, anchor, want_code) in unsound_multi {
        let (_, _, _, typed) = check_src(src);
        let diag = typed
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == want_code)
            .expect("expected unsound #errs rejection diagnostic");
        let prim = diag
            .labels
            .iter()
            .find(|l| l.primary)
            .expect("primary label")
            .span;
        let expected_start = src.find(anchor).expect("anchor start");
        let expected_end = expected_start + anchor.len();
        assert_eq!(
            (prim.start.0 as usize, prim.end.0 as usize),
            (expected_start, expected_end),
            "primary label span mismatch for {src:?}"
        );
    }
    // Single-operand `#errs(Any)` does NOT flatten, so `else #errs(_) -> 0` suffices.
    let single_any_ok = "f(a: int | #errs(Any), b: int) -> int = (a + b) else #errs(_) -> 0;\n";
    assert!(!check_src(single_any_ok).3.has_errors());

    let handled_cases = [
        (
            "f(a: int | #errs(Set(#e | #f)), b: int | #errs(Set(#e | #f))) -> int =\n    (((a + b) else #errs(_) -> 0) else #e -> 1) else #f -> 2;\nmain() -> int = f(#errs({ #e }), #errs({ #e }));\n",
            1,
        ),
        (
            "f(a: int | #errs(Set(#e)), b: int) -> int = (a + b) else #errs(_) -> 11;\nmain() -> int = f(#errs({ #e }), 1);\n",
            11,
        ),
        (
            "f(a: int | #errs(Set(#errs(Set(#e)))), b: int) -> int = (a + b) else #errs(_) -> 12;\nmain() -> int = f(#errs({ #errs({ #e }) }), 1);\n",
            12,
        ),
        (
            "f(a: int | #errs(Set(#tag(int))), b: int) -> int = (a + b) else #errs(_) -> 13;\nmain() -> int = f(#errs({ #tag(9) }), 1);\n",
            13,
        ),
        (
            "f(a: int | #errs(Set(#e)), b: int | #f) -> int =\n    (((a + b) else #errs(_) -> 14) else #f -> 2) else #e -> 1;\nmain() -> int = f(#errs({ #e }), 1);\n",
            14,
        ),
    ];
    for (src, want) in handled_cases {
        let (_, _, _, typed) = check_src(src);
        assert!(!typed.has_errors(), "{src:?}: {:?}", typed.diags.as_slice());
        let mut interner = Interner::new();
        let (_, _, _, elab) =
            elaborate_module_source(FileId(0), src, &mut interner).expect("elaborate");
        let val = elab
            .kernel
            .eval_entry(&mut interner)
            .expect("kernel eval")
            .expect("main result");
        assert_eq!(val, Value::Int(zed_num::Int::from(want)), "{src:?}");
    }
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

    // End-to-end elaboration + validated ZIR + Perceus RC balance + kernel execution (`= 23`).
    let mut elab_int = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut elab_int)
        .expect("local overload fixture must elaborate cleanly to ZIR and kernel");
    assert!(zed_zir::validate_module(&elab.module).is_ok());
    assert!(zed_zir::verify_rc_balance(&elab.module, &elab.rc_plan).is_ok());
    let rc_plan = zed_zir::plan_module_rc(&elab.module).expect("rc plan");
    assert!(zed_zir::verify_rc_balance(&elab.module, &rc_plan).is_ok());
    let res = elab
        .kernel
        .eval_entry(&mut elab_int)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(res, Value::Int(zed_num::Int::from(23)));

    // Capturing overloaded local functions with default args + named args (`= 26`).
    let cap_src = "\
main() -> int = {
    local offset = 10;
    local f(a: int, bonus: int = 1) -> int = a + bonus + offset;
    local f(a: bool) -> int = if a { offset } else { 0 };
    f(5) + f(true)
};
";
    let mut cap_int = Interner::new();
    let (_, _, _, cap_elab) = elaborate_module_source(FileId(0), cap_src, &mut cap_int)
        .expect("capturing local overloads must elaborate cleanly");
    assert!(zed_zir::validate_module(&cap_elab.module).is_ok());
    assert!(zed_zir::verify_rc_balance(&cap_elab.module, &cap_elab.rc_plan).is_ok());
    let cap_rc = zed_zir::plan_module_rc(&cap_elab.module).expect("cap rc plan");
    assert!(zed_zir::verify_rc_balance(&cap_elab.module, &cap_rc).is_ok());
    let cap_val = cap_elab
        .kernel
        .eval_entry(&mut cap_int)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(cap_val, Value::Int(zed_num::Int::from(26)));

    // Block-local type alias and struct declared between overloaded local functions
    // must be pre-registered before local `FnSig` pre-pass lowering (`R4-N1`).
    let fwd_src = "\
main() -> int = {
    local g(a: int) -> int = a + 1;
    type MyFlag = bool;
    struct Boxed { v: int }
    local g(a: MyFlag) -> Boxed = Boxed(v: if a { 7 } else { 0 });
    g(10) + g(true).v
};
";
    let (_, _, _, fwd_typed) = check_src(fwd_src);
    assert!(!fwd_typed.has_errors(), "{:?}", fwd_typed.diags.as_slice());
    let mut fwd_int = Interner::new();
    let (_, _, _, fwd_elab) = elaborate_module_source(FileId(0), fwd_src, &mut fwd_int)
        .expect("block-local type/struct overload fixture must elaborate cleanly");
    assert!(zed_zir::validate_module(&fwd_elab.module).is_ok());
    assert!(zed_zir::verify_rc_balance(&fwd_elab.module, &fwd_elab.rc_plan).is_ok());
    let fwd_val = fwd_elab
        .kernel
        .eval_entry(&mut fwd_int)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(fwd_val, Value::Int(zed_num::Int::from(18)));

    // Local annotated bind, annotated expr, and zero-capture self-recursive local fn (`fact(5) = 120`),
    // plus negative control for capturing self-recursive local fn.
    let rec_src = "\
main() -> int = {
    @custom
    local n: int = 5;
    @log
    1 + 2;
    local fact(k: int) -> int = if k <= 1 { 1 } else { k * fact(k - 1) };
    fact(n)
};
";
    let mut rec_int = Interner::new();
    let (_, _, _, rec_elab) = elaborate_module_source(FileId(0), rec_src, &mut rec_int)
        .expect("recursive local fn with annotated local bind/expr must elaborate cleanly");
    assert!(zed_zir::validate_module(&rec_elab.module).is_ok());
    assert!(zed_zir::verify_rc_balance(&rec_elab.module, &rec_elab.rc_plan).is_ok());
    let rec_val = rec_elab
        .kernel
        .eval_entry(&mut rec_int)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(rec_val, Value::Int(zed_num::Int::from(120)));

    let cap_rec_src = "\
main() -> int = {
    local base = 7;
    local go(k: int) -> int = if k <= 0 { base } else { go(k - 1) };
    go(3)
};
";
    let mut cap_rec_int = Interner::new();
    let (_, _, _, cap_rec_elab) =
        elaborate_module_source(FileId(0), cap_rec_src, &mut cap_rec_int).expect("cap rec elab");
    let cap_rec_val = cap_rec_elab
        .kernel
        .eval_entry(&mut cap_rec_int)
        .expect("kernel eval")
        .expect("main result");
    assert_eq!(cap_rec_val, Value::Int(zed_num::Int::from(7)));

    // Block-local method declarations report `UnsupportedExpr` in both ZIR and kernel lowering.
    let meth_src = "\
struct P { v: int }
main() -> int = {
    P.get() -> int = this.v;
    1
};
";
    let (m_int, m_parsed, m_res, m_typed) = check_src(meth_src);
    assert!(!m_typed.has_errors(), "{:?}", m_typed.diags.as_slice());
    let mut m_int2 = m_int.clone();
    assert!(matches!(
        elaborate_module_source(FileId(0), meth_src, &mut m_int2),
        Err(zed_check::elab::ElabError::UnsupportedExpr {
            kind: "block-local method declaration",
            ..
        })
    ));
    assert!(matches!(
        zed_check::elab::lower_unit_to_kernel(
            &m_parsed.arena,
            &m_parsed.top_decls,
            &m_res,
            &m_typed,
            &m_int,
        ),
        Err(zed_check::elab::ElabError::UnsupportedExpr {
            kind: "block-local method declaration",
            ..
        })
    ));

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

    // Sibling local overload calling an earlier overload, closures capturing outer local
    // overloads (including local `Utf8String` interp converters), and self-recursive
    // overloaded local functions must all elaborate, validate, RC-balance, and evaluate identically.
    for (label, src, expected) in [
        (
            "sibling_local_overload_call",
            "\
main() -> int = {
    local f(a: int) -> int = a + 1;
    local f(a: int, b: int) -> int = f(a) + b;
    f(3, 4)
};
",
            Value::Int(zed_num::Int::from(8)),
        ),
        (
            "closure_capturing_outer_local_overloads",
            "\
main() -> int = {
    local f(a: int) -> int = a * 2;
    local f(b: bool) -> int = if b { 10 } else { 20 };
    local g = (n: int) -> f(n) + f(true);
    g(5)
};
",
            Value::Int(zed_num::Int::from(20)),
        ),
        (
            "self_recursive_overloaded_local_fn",
            "\
main() -> int = {
    local f(n: int) -> int = if n <= 0 { 0 } else { f(n - 1) + 1 };
    local f(b: bool) -> int = if b { 10 } else { 20 };
    f(3) + f(true)
};
",
            Value::Int(zed_num::Int::from(13)),
        ),
        (
            "closure_capturing_local_interp_converter",
            "\
main() -> Utf8String = {
    local Utf8String(x: int) -> Utf8String = \"num\";
    local Utf8String(b: bool) -> Utf8String = if b { \"T\" } else { \"F\" };
    local fmt_wrap(v: int) -> Utf8String = \"w=${v}\";
    local g = (n: int) -> \"v=${n}:${true}\";
    g(42) ++ \":\" ++ fmt_wrap(7)
};
",
            Value::Str("v=num:T:w=num".to_owned()),
        ),
    ] {
        let mut i = Interner::new();
        let elab_res = elaborate_module_source(FileId(0), src, &mut i);
        assert!(
            elab_res.is_ok(),
            "{label} failed to elaborate: {elab_res:?}"
        );
        let (_, _, _, elab) = elab_res.expect("elaborate local overload fixture");
        assert!(
            zed_zir::validate_module(&elab.module).is_ok(),
            "{label}: ZIR validation failed"
        );
        assert!(
            zed_zir::verify_rc_balance(&elab.module, &elab.rc_plan).is_ok(),
            "{label}: RC balance failed"
        );
        let got = elab
            .kernel
            .eval_entry(&mut i)
            .expect("kernel eval")
            .expect("main result");
        assert_eq!(got, expected, "{label}: kernel value mismatch");
    }

    // Exercise untyped `compute_lambda_captures` fallback on single and overloaded local `Utf8String`.
    for interp_cap_src in [
        "main() -> Utf8String = { local Utf8String(x: int) -> Utf8String = \"n\"; local g = (n: int) -> \"${n}\"; g(1) };\n",
        "main() -> Utf8String = { local Utf8String(x: int) -> Utf8String = \"n\"; local Utf8String(b: bool) -> Utf8String = \"b\"; local g = (n: int) -> \"${n}\"; g(1) };\n",
    ] {
        let (_, p, r, _) = check_src(interp_cap_src);
        let mut outer_locals = zed_hash::FastHashMap::default();
        for raw in 0..r.defs.len() as u32 {
            let d = zed_resolve::DefId(raw);
            if r.def(d).is_some_and(|info| !info.is_top) {
                outer_locals.insert(d, zed_zir::ValueId(raw));
            }
        }
        let empty_bd = zed_hash::FastHashMap::default();
        let empty_syms = zed_hash::FastHashMap::default();
        let cap_in = zed_check::elab::lower_closure::CaptureInputs {
            ast: &p.arena,
            resolved: &r,
            binder_defs: &empty_bd,
            outer_locals: &outer_locals,
            outer_scope_syms: &empty_syms,
            has_this: false,
        };
        let mut scratch = zed_check::elab::lower_closure::CaptureScratch::with_defs(r.defs.len());
        let mut captured_any = false;
        for raw in 0..p.arena.expr_count() as u32 {
            if let Some(Expr::Lambda { params, body }) = p.arena.expr(ExprId(raw)) {
                let cs = zed_check::elab::lower_closure::compute_lambda_captures(
                    &cap_in,
                    params,
                    *body,
                    &mut scratch,
                );
                if !cs.free_defs.is_empty() {
                    captured_any = true;
                }
            }
        }
        assert!(captured_any);
    }

    // Tier-1 shadowing: block-local `f(int)` shadows top-level `f(Utf8String)`.
    // Also covers annotated typed local `Decl::Bind` and clean `@checked` unannotated local fn.
    let shadow_src = "\
f(s: Utf8String) -> int = 1;
main() -> int = {
    @custom
    local typed_v: int = 7;
    @checked
    clean_local(k: int) = k + 1;
    local f(a: int) -> int = a + typed_v + clean_local(0);
    f(1) + f(\"outer\")
};
";
    let (_, _, _, sh_typed) = check_src(shadow_src);
    let outer_start = shadow_src.find("\"outer\"").expect("outer literal offset");
    let outer_end = outer_start + "\"outer\"".len();
    let sh_diags = sh_typed.diags.as_slice();
    assert_eq!(
        sh_diags.len(),
        1,
        "expected exactly one Tier-1 shadow diagnostic, got {sh_diags:?}"
    );
    assert_eq!(sh_diags[0].code, E_TYPE_MISMATCH);
    let prim_span = sh_diags[0]
        .labels
        .iter()
        .find(|l| l.primary)
        .expect("primary label")
        .span;
    assert_eq!(
        (prim_span.start.0 as usize, prim_span.end.0 as usize),
        (outer_start, outer_end),
        "Tier-1 shadow error must point at `\"outer\"`"
    );
}

#[test]
fn range_summary_element_failures_merge_as_multiple_operands() {
    let unsound = [
        "f(xs: [int | #errs(Set(#e))]) -> int = xs.rangeSummary(0, 2) else #errs(_) -> 0;\n",
        "f(xs: [int | #a | #b]) -> int = (xs.rangeSummary(0, 2) else #a -> 1) else #b -> 2;\n",
    ];
    for src in unsound {
        let (_, _, _, typed) = check_src(src);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_UNHANDLED_FAILURE),
            "expected E_UNHANDLED_FAILURE for {src:?}, got {:?}",
            typed.diags.as_slice()
        );
    }
    let ok_same_atom = "\
f(xs: [int | #a]) -> int = xs.rangeSummary(0, 2) else #a -> 1;
g(xs: [int | #errs(Set(#e))]) -> int = (xs.rangeSummary(0, 2) else #errs(_) -> 0) else #e -> 2;
main() -> int = f([#a, #a]) + g([#errs({ #e }), #errs({ #e })]);
";
    let (_, _, _, ok_typed) = check_src(ok_same_atom);
    assert!(!ok_typed.has_errors(), "{:?}", ok_typed.diags.as_slice());
}

#[test]
fn r5_local_overload_forward_ufcs_recursive_default_and_value_positions() {
    for (label, src, expected) in [
        (
            "forward_sibling_local_overload",
            "\
main() -> int = {
    local f(a: int) -> int = f(true) + a;
    local f(a: bool) -> int = if a { 7 } else { 0 };
    f(5) + f(false)
};
",
            Value::Int(zed_num::Int::from(12)),
        ),
        (
            "capturing_forward_sibling_local_overload",
            "\
main() -> int = {
    local offset = 10;
    local f(a: int) -> int = f(true) + a;
    local f(a: bool) -> int = if a { offset } else { 0 };
    f(5)
};
",
            Value::Int(zed_num::Int::from(15)),
        ),
        (
            "single_local_fn_ufcs_explicit_and_inferred",
            "\
main() -> int = {
    local f(a: int) -> int = a + 1;
    local g(a: int) = a * 2;
    5.f() + 3.g()
};
",
            Value::Int(zed_num::Int::from(12)),
        ),
        (
            "recursive_local_overload_calling_earlier_and_later_zero_capture_siblings",
            "\
main() -> int = {
    local f(b: bool) -> int = if b { 10 } else { 20 };
    local f(n: int) -> int = if n <= 0 { f(true) + f(\"k\") } else { f(n - 1) + 1 };
    local f(s: Utf8String) -> int = s.len;
    f(3)
};
",
            Value::Int(zed_num::Int::from(14)),
        ),
        (
            "closure_capturing_omitted_default_arg_of_local_overload",
            "\
main() -> int = {
    local def_val = 40;
    local f(a: int, bonus: int = def_val) -> int = a + bonus;
    local f(a: bool) -> int = if a { 1 } else { 0 };
    local k = (x: int) -> f(x);
    k(2)
};
",
            Value::Int(zed_num::Int::from(42)),
        ),
        (
            "overload_as_value_top_and_local_all_three_shapes",
            "\
top_f(a: int) -> int = a + 1;
top_f(a: bool) -> int = if a { 10 } else { 20 };
ap(cb: (int) -> int, x: int) -> int = cb(x);
main() -> int = {
    local g_top = top_f;
    local h_top: (int) -> int = top_f;
    local loc_f(a: int) -> int = a * 3;
    local loc_f(a: bool) -> int = if a { 100 } else { 200 };
    local g_loc = loc_f;
    local h_loc: (int) -> int = loc_f;
    g_top(1) + g_top(true) + h_top(2) + ap(top_f, 4) + g_loc(2) + g_loc(false) + h_loc(3) + ap(loc_f, 5)
};
",
            Value::Int(zed_num::Int::from(250)),
        ),
    ] {
        let mut i = Interner::new();
        let elab_res = elaborate_module_source(FileId(0), src, &mut i);
        assert!(elab_res.is_ok(), "{label} failed to elaborate: {elab_res:?}");
        let (_, _, _, elab) = elab_res.expect("elaborate");
        assert!(
            zed_zir::validate_module(&elab.module).is_ok(),
            "{label}: ZIR validation failed"
        );
        assert!(
            zed_zir::verify_rc_balance(&elab.module, &elab.rc_plan).is_ok(),
            "{label}: RC balance failed"
        );
        let got = elab
            .kernel
            .eval_entry(&mut i)
            .expect("kernel eval")
            .expect("main result");
        assert_eq!(got, expected, "{label}: value mismatch");
    }

    // Negative controls: escaping ambiguous bare overload values (including top-level
    // `escape() = f`, bare `f;`, destructuring `a, b = f;`, and escaping top-level aliases)
    // emit `E_AMBIGUOUS_CALL`, annotated alias domain/arity/slot/atom bypasses emit
    // `E_TYPE_MISMATCH`/`E_ARITY_MISMATCH` with cleared `selected_call`, and direct ZIR/Kernel
    // lowering fails closed with `UnsupportedExpr`.
    for (code, src) in [
        (
            E_AMBIGUOUS_CALL,
            "f(a: int) -> int = a;\nf(a: bool) -> int = 0;\nmain() -> Any = f;\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(a: int) -> int = a;\nf(a: bool) -> int = 0;\nmain() -> Any = { local g = f; g };\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(a: int) -> int = a;\nf(a: bool) -> int = 0;\nmain() -> int = { _ = (f, 1); 0 };\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nap(h: (int | Utf8String) -> int) -> int = h(1);\nmain() -> int = ap(f);\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nap(h: (int | Utf8String) -> int) -> int = h(1);\nmain() -> int = { local g: (int | Utf8String) -> int = f; ap(g) };\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: 0) -> 1 = 1;\nf(x: int) -> int = x + 1;\nap(h: (int) -> int) -> int = h(5);\nmain() -> int = ap(f);\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nescape() = f;\nmain() -> int = 0;\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\nf;\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\na, b = f;\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\ng = f;\nescape() = g;\nmain() -> int = 0;\n",
        ),
        (
            E_AMBIGUOUS_CALL,
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\ng: (int | Utf8String) -> int = f;\nap(h: (int | Utf8String) -> int) -> int = h(1);\nmain() -> int = ap(g);\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nf(s: Utf8String) -> int = s.len;\nmain() -> int | Utf8String = { local h: int -> int | Utf8String = f; h(\"not an int!\") };\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nf(s: Utf8String) -> int = s.len;\nmain() -> int | Utf8String = { local h: int -> int | Utf8String = f; h(s: \"not an int!\") };\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nmain() -> int | Utf8String = { local h: int[5..=15] -> int | Utf8String = f; h(100) };\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nmain() -> int | Utf8String = { local h: int[5..=15] -> int | Utf8String = f; h(x: 100) };\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\nf(b: bool) -> int = if b { 1 } else { 0 };\nmain() -> int = { local g: (int | Utf8String) -> int = f; g(true) };\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\nf(b: bool) -> int = if b { 1 } else { 0 };\ng: (int | Utf8String) -> int = f;\nmain() -> int = g(true);\n",
        ),
        (
            E_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nf(a: #err) -> int = 99;\nmain() -> int | Utf8String = { local h: int -> int | Utf8String = f; h(#err) };\n",
        ),
        (
            E_ARITY_MISMATCH,
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\nmain() -> int = { local g: (int | Utf8String) -> int = f; g(1, 2) };\n",
        ),
        (
            E_ARITY_MISMATCH,
            "f(a: int = 0, b: Utf8String = \"\") -> int = a;\nf(a: int[1..=5]) -> Utf8String = \"hi\";\nmain() -> int | Utf8String = { local h: int -> int | Utf8String = f; h(b: \"hi\") };\n",
        ),
        (
            E_NO_MATCHING_OVERLOAD,
            "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\nmain(v: int | Utf8String) -> int = { local g = f; g(v) };\n",
        ),
        (
            E_RETURN_TYPE_MISMATCH,
            "f(x: int) -> int = x;\nf(x: bool) -> int = 0;\nmain() -> int = f;\n",
        ),
    ] {
        let (_, parsed, _, typed) = check_src(src);
        assert!(
            typed.diags.as_slice().iter().any(|d| d.code == code),
            "expected {code:?} for {src:?}, got {:?}",
            typed.diags.as_slice()
        );
        if code == E_TYPE_MISMATCH || code == E_ARITY_MISMATCH {
            let any_selected = (0..parsed.arena.expr_count())
                .map(|i| ExprId(i as u32))
                .any(|eid| {
                    matches!(parsed.arena.expr(eid), Some(Expr::Call { .. }))
                        && typed.selected_call(eid).is_some()
                });
            assert!(
                !any_selected,
                "rejected alias call must clear selected_call for {src:?}"
            );
        }
    }

    // Direct ZIR & Kernel lowering also reject escaping multi-arm values fail-closed.
    let multi_arm_val = "f(x: int) -> int = x;\nf(x: int[1..=10]) -> Utf8String = \"hi\";\nap(h: (int) -> int | Utf8String) -> int | Utf8String = h(5);\nmain() -> int | Utf8String = ap(f);\n";
    let (i_ma, p_ma, r_ma, t_ma) = check_src(multi_arm_val);
    assert!(
        t_ma.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_AMBIGUOUS_CALL)
    );
    assert!(matches!(
        zed_check::elab::lower_unit_to_zir(&p_ma.arena, &p_ma.top_decls, &r_ma, &t_ma, &i_ma),
        Err(zed_check::elab::ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            ..
        })
    ));
    assert!(matches!(
        zed_check::elab::lower_unit_to_kernel(&p_ma.arena, &p_ma.top_decls, &r_ma, &t_ma, &i_ma),
        Err(zed_check::elab::ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            ..
        })
    ));

    let mutual_local = "main() -> int = { local a(n: int) -> int = if n <= 0 { 0 } else { b(n - 1) }; local b(n: int) -> int = if n <= 0 { 1 } else { a(n - 1) }; a(2) };\n";
    let mut i_mut = Interner::new();
    let (_, _, _, mut_elab) =
        elaborate_module_source(FileId(0), mutual_local, &mut i_mut).expect("mutual local elab");
    assert_eq!(
        mut_elab
            .kernel
            .eval_entry(&mut i_mut)
            .expect("kernel eval")
            .expect("main result"),
        Value::Int(zed_num::Int::from(0))
    );

    // Coherence scoping: disjoint sibling blocks never falsely overlap, same-block duplicates do.
    let disjoint_ok = "h(x: int) -> int = x + 100;\nmain() -> int = { local a = { local h(x: int) -> int = x + 1; h(2) }; local b = { local h(x: int) -> int = x + 2; h(3) }; a + b + h(1) };\n";
    assert!(!check_src(disjoint_ok).3.has_errors());
    let same_block_dup = "main() -> int = { local h(x: int) -> int = x + 1; local h(x: int) -> int = x + 2; h(1) };\n";
    assert!(
        check_src(same_block_dup)
            .3
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_OVERLOAD_OVERLAP)
    );

    // Direct kernel lowering and capturing recursive clusters now lower cleanly with parity.
    let (mut i_kmut, p_kmut, r_kmut, t_kmut) = check_src(mutual_local);
    let kmut = zed_check::elab::lower_unit_to_kernel(
        &p_kmut.arena,
        &p_kmut.top_decls,
        &r_kmut,
        &t_kmut,
        &i_kmut,
    )
    .expect("kernel mutual local");
    assert_eq!(
        kmut.eval_entry(&mut i_kmut)
            .expect("kernel eval")
            .expect("main result"),
        Value::Int(zed_num::Int::from(0))
    );
    let cap_rec_fwd = "main() -> int = { local k = 1; local a(n: int) -> int = if n <= 0 { b(0) } else { a(n - 1) }; local b(n: int) -> int = n + k; a(1) };\n";
    let (_, _, _, cap_fwd_elab) =
        elaborate_module_source(FileId(0), cap_rec_fwd, &mut i_kmut).expect("cap rec fwd elab");
    assert_eq!(
        cap_fwd_elab
            .kernel
            .eval_entry(&mut i_kmut)
            .expect("kernel eval")
            .expect("main result"),
        Value::Int(zed_num::Int::from(1))
    );

    // Extra coverage: method `this` capture, statement-separated local fns, default/interp forward
    // siblings, two-chain UFCS bubbling, and top-level + annotated valid alias calls.
    for (label, src, expected) in [
        (
            "method_local_fn_capturing_this_and_stmt_separated_locals",
            "struct Boxed { v: int }\nBoxed.compute() -> int = { local a() -> int = this.v + 1; type Alias = int; @pure local c = 2; _ = c; local b(x: Alias) -> int = x + c; a() + b(3) };\nmain() -> int = Boxed(v: 10).compute();\n",
            Value::Int(zed_num::Int::from(16)),
        ),
        (
            "default_arg_and_interp_hole_forward_siblings",
            "main() -> Utf8String = { local a(x: int = b()) -> int = x + 1; local b() -> int = 41; local show(n: int) -> Utf8String = \"v=${n}\"; local Utf8String(n: int) -> Utf8String = if n == 42 { \"42\" } else { \"other\" }; show(a()) };\n",
            Value::Str("v=42".to_owned()),
        ),
        (
            "two_chain_ufcs_phase2_atom_bubbling_and_union_fallback",
            "struct A { v: int }\nA.m(y: int) -> int = this.v + y;\nrun(a: A, y: int | #err, u: A | #err) -> int = { local m(flag: bool) -> int = if flag { 1 } else { 0 }; local r1 = a.m(y) else #err -> 5; local r2 = u.m(2) else #err -> 6; local r3 = (#err).m(2) else #err -> 7; r1 + r2 + r3 + m(true) };\nmain() -> int = run(A(v: 10), #err, #err);\n",
            Value::Int(zed_num::Int::from(19)),
        ),
        (
            "top_level_and_annotated_valid_aliases",
            "f(x: int) -> int = x + 1;\nf(s: Utf8String) -> int = s.len;\ng = f;\nh = g;\ng_ann: (int | Utf8String) -> int = f;\ng_one: int -> int = f;\nap(cb: int -> int) -> int = cb(10);\nmain() -> int = g(1) + h(\"abc\") + g_ann(x: 2) + g_ann(s: \"hi\") + ap(g_one);\n",
            Value::Int(zed_num::Int::from(21)),
        ),
    ] {
        let mut i = Interner::new();
        let (_, _, _, elab) =
            elaborate_module_source(FileId(0), src, &mut i).expect("elaborate extra r5 case");
        assert!(zed_zir::validate_module(&elab.module).is_ok(), "{label}");
        assert!(
            zed_zir::verify_rc_balance(&elab.module, &elab.rc_plan).is_ok(),
            "{label}"
        );
        let got = elab
            .kernel
            .eval_entry(&mut i)
            .expect("kernel eval")
            .expect("main result");
        assert_eq!(got, expected, "{label}");
    }

    // Mutual recursion separated by a pure `Stmt::Bind` (`y = 5`) now lowers cleanly in both ZIR and Kernel.
    let mutual_sep = "main() -> int = { local a(n: int) -> int = if n <= 0 { 0 } else { b(n - 1) }; local y = 5; local b(n: int) -> int = if n <= 0 { y } else { a(n - 1) }; a(2) + b(2) };\n";
    let mut i_ms = Interner::new();
    let (_, _, t_ms, elab_ms) =
        elaborate_module_source(FileId(0), mutual_sep, &mut i_ms).expect("mutual sep elab");
    assert!(!t_ms.has_errors(), "{:?}", t_ms.diags.as_slice());
    assert!(zed_zir::validate_module(&elab_ms.module).is_ok());
    assert!(zed_zir::verify_rc_balance(&elab_ms.module, &elab_ms.rc_plan).is_ok());
    assert_eq!(
        elab_ms
            .kernel
            .eval_entry(&mut i_ms)
            .expect("kernel eval")
            .expect("main result"),
        Value::Int(zed_num::Int::from(5))
    );

    // Two-chain UFCS labeled arg and no-matching-overload fallback paths.
    let two_chain_bad = "struct A { v: int }\nA.m(y: int) -> int = this.v + y;\nmain(a: A) -> int = { local m(flag: bool) -> int = if flag { 1 } else { 0 }; a.m(\"bad\") + m(true) };\n";
    assert!(
        check_src(two_chain_bad)
            .3
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_NO_MATCHING_OVERLOAD)
    );
}

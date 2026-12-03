//! Regression tests for `R3-CONV-1` Items 3, 4, and 6:
//! - Item 3: Singleton `#errs(Set(#e))` atom-merge soundness (must include bare `#e`).
//! - Item 4: Atom-only `Utf8String(...)` interpolation conversion types strictly as the atom.
//! - Item 6: Local non-method overload `FnSig` registration and Tier-1 block shadowing.

use zed_check::diag::{E_NO_MATCHING_OVERLOAD, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE};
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
        "f(a: int | #errs(Set(#e | #f)), b: int | #errs(Set(#e | #f))) -> int = (a + b) else #errs(_) -> 0;\n",
        "f(a: int | #errs(Set(#e)), b: int | #f) -> int = ((a + b) else #errs(_) -> 0) else #f -> 2;\n",
        "f(a: int | #errs(Set(#errs(Set(#e)))), b: int | #errs(Set(#errs(Set(#e))))) -> int = (a + b) else #errs(_) -> 0;\n",
        "f(a: int | #errs(Set(#tag(int))), b: int | #errs(Set(#tag(int)))) -> int = (a + b) else #errs(_) -> 0;\n",
    ];
    for src in unsound_multi {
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
    offset = 10;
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
    n: int = 5;
    @custom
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
    base = 7;
    local go(k: int) -> int = if k <= 0 { base } else { go(k - 1) };
    go(3)
};
";
    let mut cap_rec_int = Interner::new();
    let cap_rec_err = elaborate_module_source(FileId(0), cap_rec_src, &mut cap_rec_int);
    assert!(
        matches!(
            cap_rec_err,
            Err(zed_check::elab::ElabError::UnsupportedExpr {
                kind: "capturing recursive local function",
                ..
            })
        ),
        "capturing recursive local fn must report UnsupportedExpr, got {cap_rec_err:?}"
    );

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
    g = (n: int) -> f(n) + f(true);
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
    g = (n: int) -> \"v=${n}:${true}\";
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
        "main() -> Utf8String = { local Utf8String(x: int) -> Utf8String = \"n\"; g = (n: int) -> \"${n}\"; g(1) };\n",
        "main() -> Utf8String = { local Utf8String(x: int) -> Utf8String = \"n\"; local Utf8String(b: bool) -> Utf8String = \"b\"; g = (n: int) -> \"${n}\"; g(1) };\n",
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
    typed_v: int = 7;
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

//! Regression tests for wildcard/discard (`_ = e;`, `a, _ = e;`, bare `e;`, and
//! `prefix_discard` failure-atom preservation across checking and elaboration).
#![forbid(unsafe_code)]

use zed_check::elab::elaborate_module_source;
use zed_check::{check_module_source, diag::E_UNHANDLED_FAILURE};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_types::has_atoms;

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn check_diags(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (_, _, unit) = check_module_source(FileId(0), src, &mut interner);
    unit.diags
        .as_slice()
        .iter()
        .map(|d| d.code.0.to_owned())
        .collect()
}

fn eval_kernel(src: &str) -> Result<Option<Value>, Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner)
        .map_err(|e| format!("{e} in {src} with diagnostics {:?}", check_diags(src)))?;
    Ok(unit.kernel.eval_entry(&mut interner)?)
}

#[test]
fn discarded_loose_failure_atoms_are_rejected_against_non_atom_return_and_at_top_level() {
    let cases = [
        ("wild_bind", "f(x: int) -> int = { _ = 1 div x; 7 };"),
        (
            "tuple_wild",
            "f(x: int) -> int = { local a, _ = (1, 1 div x); a };",
        ),
        ("bare_expr", "f(x: int) -> int = { 1 div x; 7 };"),
        (
            "before_return",
            "f(x: int) -> int = { _ = 1 div x; return 7; };",
        ),
        (
            "guard_if_else_discard",
            "f(c: bool, x: int) -> int = { if c { return 1; } else { 1 div x }; 7 };",
        ),
        ("top_wild", "_ = 1 div 0;\nmain() -> int = 1;"),
        ("top_tuple_wild", "a, _ = (1, 1 div 0);\nmain() -> int = a;"),
    ];
    for (name, src) in cases {
        let codes = check_diags(src);
        assert!(
            codes.iter().any(|c| c == E_UNHANDLED_FAILURE),
            "case `{name}` must emit {E_UNHANDLED_FAILURE}, got {codes:?}"
        );
    }
}

#[test]
fn discarded_failure_atoms_propagate_into_else_handlers_and_inferred_types() -> TestRes {
    // 1. Handled inside block -> accepted as pure `int`, evaluates normally.
    assert_eq!(
        eval_kernel("main() -> int = { _ = (1 div 0) else #divByZero -> 0; 7 };")?,
        Some(Value::Int(Int::from(7)))
    );
    assert_eq!(
        eval_kernel("main() -> int = { local a, _ = (10, (1 div 0) else #divByZero -> 0); a };")?,
        Some(Value::Int(Int::from(10)))
    );

    // 2. Stored atoms inside collections are NOT loose failure atoms -> pure `int`.
    assert_eq!(
        eval_kernel(
            "f(xs: [int | #missing]) -> int = { _ = xs; 7 };\nmain() -> int = f([1, #missing]);"
        )?,
        Some(Value::Int(Int::from(7)))
    );

    // 3. Discarded `_ = 1 div 0;`, `a, _ = (1, 1 div 0);`, bare `1 div 0;`, and
    //    `if`-surviving-branch discard propagate to enclosing `else #divByZero -> ...`!
    assert_eq!(
        eval_kernel("main() -> int = ({ _ = 1 div 0; 7 }) else #divByZero -> 42;")?,
        Some(Value::Int(Int::from(42)))
    );
    assert_eq!(
        eval_kernel("main() -> int = ({ local a, _ = (1, 1 div 0); a }) else #divByZero -> 99;")?,
        Some(Value::Int(Int::from(99)))
    );
    assert_eq!(
        eval_kernel("main() -> int = ({ _ = 1 div 0; 7 }) else #divByZero -> 55;")?,
        Some(Value::Int(Int::from(55)))
    );
    assert_eq!(
        eval_kernel(
            "f(c: bool, x: int) = { if c { return 1; } else { _ = 1 div x; stderr <- Utf8String(x); }; 7 };\n\
             main() -> int = f(false, 0) else #divByZero -> 77;"
        )?,
        Some(Value::Int(Int::from(77)))
    );

    // 4. Non-failing inputs continue past the guard and return the block tail.
    assert_eq!(
        eval_kernel(
            "f(x: int) = { _ = 1 div x; local a, _ = (10, 2 div x); _ = 3 div x; a + 5 };\n\
             main() -> int = f(1) else #divByZero -> 0;"
        )?,
        Some(Value::Int(Int::from(15)))
    );

    // 5. Left-to-right precedence across two fallible tuple wildcard slots.
    assert_eq!(
        eval_kernel(
            "main() -> int = \
             ({ local a, _, _ = (1, 1 div 0, [1][9]); a }) \
             else #divByZero -> 11 else #outOfBounds -> 22;"
        )?,
        Some(Value::Int(Int::from(11)))
    );

    // 6. Unannotated block infers `int | #divByZero` and evaluates to `#divByZero` (not `7`).
    let unann = "main() = { _ = 1 div 0; 7 };";
    let mut interner = Interner::new();
    let (_, _, unit) = check_module_source(FileId(0), unann, &mut interner);
    assert!(unit.diags.is_empty(), "unexpected diags: {:?}", unit.diags);
    let has_ret_atom = unit.def_types.iter().any(|(_, &ty)| {
        matches!(
            unit.arena.get(ty),
            Some(zed_types::TypeNode::Fn { ret, .. }) if has_atoms(&unit.arena, *ret)
        )
    });
    assert!(
        has_ret_atom,
        "expected unannotated main() to retain #divByZero in its inferred return type"
    );
    let out = eval_kernel(unann)?;
    assert!(
        matches!(out, Some(Value::Atom { .. })),
        "expected #divByZero atom from unannotated main(), got {out:?}"
    );

    // 7. `AnyAtom` (`#_`) and atom-admitting `!int` propagate on wildcard discard,
    //    while pure non-atom negation `!#_` carries no loose failure atoms.
    let any_atom_src = concat!(
        "f(x: int | #_) -> int | #_ = { _ = x; 0 };\n",
        "g(x: !#_) -> int = { _ = x; 0 };\n",
        "h(x: !int) -> int = { _ = x else _ -> 0; 0 };\n",
        "main() -> int = g(\"ok\") + h(\"ok\") + (f(#err) else _ -> 5);\n",
    );
    let mut a_int = Interner::new();
    let (_, _, a_unit) = check_module_source(FileId(0), any_atom_src, &mut a_int);
    assert!(
        a_unit.diags.is_empty(),
        "unexpected diags: {:?}",
        a_unit.diags
    );
    assert_eq!(eval_kernel(any_atom_src)?, Some(Value::Int(Int::from(5))));

    // 8. Partially-handled `#_` (`Diff(AnyAtom, #divByZero)` / `Inter`), recursive `Mu`,
    //    `Any`, `!int`, and block-local annotated `Stmt::Decl(Decl::Bind | Decl::Expr)`
    //    must reject dropped loose atoms against `-> int` and propagate them when allowed.
    for bad in [
        "f(x: int | #_) -> int = { _ = x else #divByZero -> 0; 7 };\n",
        "f(x: int | #_) -> int = { local a, _ = (1, x else #divByZero -> 0); a };\n",
        "f(x: #_ & !#divByZero) -> int = { _ = x; 7 };\n",
        "type RecAtom = int | #_ | (RecAtom,);\nf(x: RecAtom) -> int = { _ = x; 7 };\n",
        "f(x: Any) -> int = { _ = x; 7 };\n",
        "f(x: Any) -> int = { local a, _ = (1, x); a };\n",
        "f(x: !int) -> int = { _ = x; 7 };\n",
        "f(x: !int) -> int = { x; 7 };\n",
        "f(x: int) -> int = { @custom _ = 1 div x; 7 };\n",
        "f(x: int) -> int = { @custom 1 div x; 7 };\n",
        "f(x: int) -> int = { @custom a, _ = (1, 1 div x); a };\n",
    ] {
        let mut bi = Interner::new();
        let (_, _, bu) = check_module_source(FileId(0), bad, &mut bi);
        assert!(
            bu.has_errors(),
            "expected diagnostic rejecting dropped loose atom for `{bad}`"
        );
    }

    let diff_and_annot_ok = concat!(
        "p_diff(x: int | #_) -> int | #_ = { _ = x else #divByZero -> 0; 7 };\n",
        "p_tup(x: int | #_) -> int | #_ = { local a, _ = (3, x else #divByZero -> 0); a };\n",
        "p_annot_w(x: int) -> int | #divByZero = { @custom _ = 1 div x; 7 };\n",
        "p_annot_e(x: int) -> int | #divByZero = { @log 1 div x; 8 };\n",
        "p_annot_t(x: int) -> int | #divByZero = { @custom local a, _ = (9, 1 div x); a };\n",
        "main() -> int = (\n",
        "    (p_diff(#boom) else _ -> 10) + (p_diff(#divByZero) else _ -> 100)\n",
        "    + (p_tup(#boom) else _ -> 20) + (p_tup(#divByZero) else _ -> 200)\n",
        "    + (p_annot_w(0) else #divByZero -> 30) + (p_annot_w(1) else #divByZero -> 0)\n",
        "    + (p_annot_e(0) else #divByZero -> 40) + (p_annot_e(1) else #divByZero -> 0)\n",
        "    + (p_annot_t(0) else #divByZero -> 50) + (p_annot_t(1) else #divByZero -> 0)\n",
        ");\n",
    );
    // 10 + 7 + 20 + 3 + 30 + 7 + 40 + 8 + 50 + 9 = 184
    assert_eq!(
        eval_kernel(diff_and_annot_ok)?,
        Some(Value::Int(Int::from(184)))
    );

    // 9. Unannotated / atom-carrying discards of `Any` and `!int` propagate failure atoms.
    let top_and_neg_ok = concat!(
        "discard_any(x: Any) = { _ = x; 7 };\n",
        "discard_any_tuple(x: Any) = { local a, _ = (1, x); a };\n",
        "discard_neg(x: !int) = { _ = x; 8 };\n",
        "main() -> int = (\n",
        "    (discard_any(#boom) else _ -> 100)\n",
        "    + (discard_any_tuple(#boom) else _ -> 200)\n",
        "    + (discard_neg(#boom) else _ -> 300)\n",
        "    + (discard_any(1) else _ -> 0)\n",
        "    + (discard_neg(\"ok\") else _ -> 0)\n",
        ");\n",
    );
    assert_eq!(
        eval_kernel(top_and_neg_ok)?,
        Some(Value::Int(Int::from(615)))
    );

    // 10. Direct `has_explicit_loose_atoms` coverage on `Diff`, `Mu`, `Inter`, and
    //     early-return block statements (`expr_always_returns` inside `collect_discarded_block_atoms`).
    let mut ta = zed_types::TypeArena::new();
    let diff_atoms = ta.diff(ta.any, ta.int_ty);
    assert!(zed_check::has_explicit_loose_atoms(&ta, diff_atoms));
    let pure_not_atom = ta.neg(ta.any_atom);
    assert!(!zed_check::has_explicit_loose_atoms(&ta, pure_not_atom));
    let not_bool = ta.neg(ta.bool_ty);
    let inter_atoms = ta.inter([ta.any, not_bool]);
    assert!(zed_check::has_explicit_loose_atoms(&ta, inter_atoms));
    let mu_var = zed_intern::SymId(900);
    let mu_v_ty = ta.mu_var(0);
    let mu_arr = ta.array(mu_v_ty);
    let mu_body = ta.union([ta.any_atom, mu_arr]);
    let mu_ty = ta.mu(Some(mu_var), mu_body)?;
    assert!(zed_check::has_explicit_loose_atoms(&ta, mu_ty));

    let early_ret_src = concat!(
        "f1() -> int = { { return 11; }; _ = 99; };\n",
        "f2() -> int = { @doc(\"guard\") { return 22; }; _ = 99; };\n",
        "f3() -> int = { _ = 1 + 2; @log (3 + 4); @custom _ = 5 + 6; 10 };\n",
        "main() -> int = f1() + f2() + f3();\n",
    );
    assert_eq!(eval_kernel(early_ret_src)?, Some(Value::Int(Int::from(43))));
    Ok(())
}

//! Checker and block-planning regressions for `discardTopDown` on `Set` and
//! heterogeneous unions (`int | Map(int, int)`, `Range(int) | #err`, `Mu`, `Any`)
//! and sound wildcard tuple-slot atom propagation across `Inter`, `Diff`, `Mu`,
//! `Any`, and `Neg`.

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::diag::{E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH};
use zed_check::elab::elaborate_module_source;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{validate_module, verify_rc_balance};

fn check_src(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (interner, typed)
}

fn eval_src(src: &str) -> Value {
    let mut interner = Interner::new();
    let elab_res = elaborate_module_source(FileId(0), src, &mut interner);
    assert!(
        elab_res.is_ok(),
        "elaboration failed: {:?}",
        elab_res.as_ref().err()
    );
    let Ok((_, _, typed, elab)) = elab_res else {
        return Value::Unit;
    };
    assert!(!typed.has_errors(), "diags: {:?}", typed.diags.as_slice());
    assert!(validate_module(&elab.module).is_ok());
    assert!(verify_rc_balance(&elab.module, &elab.rc_plan).is_ok());
    let eval_res = elab.kernel.eval_entry(&mut interner);
    assert!(
        eval_res.is_ok(),
        "eval failed: {:?}",
        eval_res.as_ref().err()
    );
    let Ok(Some(val)) = eval_res else {
        return Value::Unit;
    };
    val
}

#[test]
fn discard_top_down_heterogeneous_union_and_set_typing() {
    // 1. Heterogeneous child `int | Map(int, int)`: callback keypath MUST include `(int, int)`,
    //    so annotating `k: int` must fail with `E_TYPE_MISMATCH`.
    let bad_mixed_key = "\
f(m: Map(int, int | Map(int, int))) -> Map(int, int | Map(int, int)) =
    discardTopDown(m, (k: int, _v: Any) -> k > 0);
";
    let (_, t_bad) = check_src(bad_mixed_key);
    assert!(
        t_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for narrow `k: int` on mixed child map: {:?}",
        t_bad.diags.as_slice()
    );

    // 2. `Map(int, Range(int) | #err)`: runtime materializes filtered `Range(int)` as a `Map`,
    //    so claiming the output child is still `Range(int) | #err` must be rejected.
    let bad_range_out = "\
f(m: Map(int, Range(int) | #err)) -> Map(int, Range(int) | #err) =
    discardTopDown(m, (_k, _v) -> true);
";
    let (_, t_rng) = check_src(bad_range_out);
    assert!(
        t_rng
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "expected E_RETURN_TYPE_MISMATCH for Range(int) | #err under discardTopDown: {:?}",
        t_rng.diags.as_slice()
    );

    // 3. `Set(Map(int, int)).discardTopDown(...)` descends into nested maps and returns a `Map`,
    //    NOT a `Set(Map(int, int))` (entries become `k -> filtered_k != k`).
    let bad_set_out = "\
f(s: Set(Map(int, int))) -> Set(Map(int, int)) =
    s.discardTopDown((_k, _v) -> true);
";
    let (_, t_set) = check_src(bad_set_out);
    assert!(
        t_set
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_RETURN_TYPE_MISMATCH),
        "expected E_RETURN_TYPE_MISMATCH when claiming Set.discardTopDown stays Set: {:?}",
        t_set.diags.as_slice()
    );

    // 4. Mixed-child soundness guard: on `Map(int, int | Map(int, int))`,
    //    `k is int` MUST NOT fold statically to `true` (static type must stay
    //    dynamic `bool`, and dynamic execution must filter out tuple key `(1, 2)`
    //    while retaining top-level integer keys `1` and `2`).
    let mixed_is_src = "\
by_type(m: Map(int, int | Map(int, int))) -> Map(int, int | Map(int, int)) =
    discardTopDown(m, (k, _v) -> k is int);
main() -> Map(int, int | Map(int, int)) = {
    local m: Map(int, int | Map(int, int)) = Map((1, Map((2, 3))), (2, 9));
    by_type(m)
};
";
    let mut mixed_interner = Interner::new();
    let (mixed_parsed, _, mixed_typed, mixed_elab) =
        elaborate_module_source(FileId(0), mixed_is_src, &mut mixed_interner)
            .expect("dynamic non-atom `k is int` elaborates cleanly");
    let is_eid = (0..mixed_parsed.arena.expr_count())
        .map(|i| zed_syntax::ast::ExprId(i as u32))
        .find(|&e| {
            matches!(
                mixed_parsed.arena.expr(e),
                Some(zed_syntax::ast::Expr::Is { .. })
            )
        })
        .expect("k is int expr");
    assert_eq!(
        mixed_typed.expr_type(is_eid),
        Some(mixed_typed.arena.bool_ty),
        "k is int on mixed child map must NOT statically fold to BoolLit(true)"
    );
    assert!(validate_module(&mixed_elab.module).is_ok());
    assert!(verify_rc_balance(&mixed_elab.module, &mixed_elab.rc_plan).is_ok());
    let got_mixed = mixed_elab
        .kernel
        .eval_entry(&mut mixed_interner)
        .expect("kernel eval")
        .expect("main result");
    let want_mixed = Value::Family(std::collections::BTreeMap::from([
        (
            Value::Int(Int::from(1)),
            Value::Family(std::collections::BTreeMap::new()),
        ),
        (Value::Int(Int::from(2)), Value::Int(Int::from(9))),
    ]));
    assert_eq!(
        got_mixed, want_mixed,
        "dynamic `k is int` must drop inner keypath `(1, 2)` and keep top-level int keys"
    );

    // 5. Opaque family child (`Map(int, Any)`), recursive `Mu` child (`type Tree = int | Map(int, Tree)`),
    //    `Set(int) | int`, and `Range(int) | #err` all typecheck soundly and evaluate cleanly.
    let sound_cases = "\
type Tree = int | Map(int, Tree);
f_any(m: Map(int, Any)) -> Any = discardTopDown(m, (k, _v) -> k is not #err);
f_tree(m: Map(int, Tree)) -> Any = discardTopDown(m, (k, _v) -> k is not #err);
f_set_union(m: Map(int, int | Set(int))) -> Map(int, int | Map(int, int)) =
    discardTopDown(m, (_k, _v) -> true);
f_range_union(m: Map(int, Range(int) | #err)) -> Map(int, (int ->? int) | #err) =
    discardTopDown(m, (_k, _v) -> true);
main() -> int = 1;
";
    assert_eq!(eval_src(sound_cases), Value::Int(Int::from(1)));

    // 5. Opaque `Any` child must reject narrow `k: int` callback annotation.
    let bad_any_key = "\
f(m: Map(int, Any)) -> Any = discardTopDown(m, (k: int, _v: Any) -> k > 0);
";
    let (_, t_any) = check_src(bad_any_key);
    assert!(
        t_any
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for `k: int` on `Map(int, Any)`"
    );

    // 6. Recursive `Mu` child must reject narrow `k: int | (int, int)` because depth >= 3 exists.
    let bad_mu_key = "\
type Tree = int | Map(int, Tree);
f(m: Map(int, Tree)) -> Any = discardTopDown(m, (k: int | (int, int), _v: Any) -> true);
";
    let (_, t_mu) = check_src(bad_mu_key);
    assert!(
        t_mu.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for bounded keypath on recursive Mu map"
    );
}

#[test]
fn wildcard_tuple_atom_slots_cover_inter_diff_mu_any_neg() {
    // 1. `Inter` with loose atom propagates `#boom` in kernel & ZIR.
    let inter_boom = "\
f(x: ((int, int | #boom) & (int, Any))) -> int | #boom = { local a, _ = x; a };
main() -> int | #boom = f((42, #boom));
";
    let mut interner = Interner::new();
    let elab_res = elaborate_module_source(FileId(0), inter_boom, &mut interner);
    assert!(
        elab_res.is_ok(),
        "elaboration failed: {:?}",
        elab_res.as_ref().err()
    );
    if let Ok((_, _, _, elab)) = elab_res {
        let boom_sym = interner.intern("boom");
        assert_eq!(
            elab.kernel.eval_entry(&mut interner).ok().flatten(),
            Some(Value::atom(boom_sym))
        );
    }

    // 2. `Inter` narrowing away loose atom (`(int, int | #boom) & (int, int)`) stays pure int.
    let inter_pure = "\
f(x: ((int, int | #boom) & (int, int))) -> int = { local a, _ = x; a };
main() -> int = f((42, 7));
";
    assert_eq!(eval_src(inter_pure), Value::Int(Int::from(42)));

    // 3. `Diff`, `Mu`, `Neg`-filtered `Inter`, and `!bool` / `Any` slot checks.
    let compound_src = "\
type RecPair = (int, int | #boom) | (int, RecPair);
f_diff(x: ((int, int | #boom) \\ (bool, bool))) -> int | #boom = { local a, _ = x; a };
f_mu(x: RecPair) -> int | #boom = { local a, _ = x; a };
f_neg_inter(x: ((int, int | #boom) & !(bool, bool))) -> int | #boom = { local a, _ = x; a };
f_any_slot(x: (int, Any)) -> int | #_ = { local a, _ = x; a };
f_any_inter(x: ((int, int | #boom) & Any)) -> int | #boom = { local a, _ = x; a };
f_neg_slot(x: (int, !int)) -> int | #_ = { local a, _ = x; a };
f_shared(x: ((int, int) | (int, int))) -> int = { local a, _ = x; a };
main() -> (int | #boom, int | #boom, int | #boom, int | #_, int | #boom, int | #_, int) = (
    f_diff((1, #boom)),
    f_mu((2, #boom)),
    f_neg_inter((3, #boom)),
    f_any_slot((4, #boom)),
    f_any_inter((5, #boom)),
    f_neg_slot((6, #boom)),
    f_shared((7, 8))
);
";
    let val = eval_src(compound_src);
    let b = Value::atom(Interner::new().intern("boom"));
    if let Value::Tuple(items) = &val {
        assert_eq!(items.len(), 7);
        for item in &items[0..6] {
            assert!(
                matches!(item, Value::Atom { .. }),
                "expected atom, got {item:?}"
            );
        }
        assert_eq!(items[6], Value::Int(Int::from(7)));
    } else {
        assert_eq!(val, b);
    }
}

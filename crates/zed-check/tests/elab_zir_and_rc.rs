//! Integration tests for `R1-07b` checked elaboration, `TypeId -> EdgeFact`
//! translation, full R1 expression/control-flow ZIR lowering, minimal
//! per-object closure capture (`#209`), and Perceus RC verification.

use std::error::Error;

use zed_check::{
    ElabError, check_module_source, elaborate_checked, elaborate_module_source,
    lower_type_to_edge_fact,
};
use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::FileId;
use zed_types::{TypeArena, TypeNode};
use zed_zir::{
    NodeKind, PrimOp, ValueRepr, ZirType, decode_binary, decode_text, encode_binary, encode_text,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn refuses_to_elaborate_untypechecked_or_malformed_units() -> TestRes {
    // Type error: returning int where bool expected.
    let mut i1 = Interner::new();
    let (p1, r1, t1) = check_module_source(FileId(0), "bad(x: int) -> bool = x + 1;", &mut i1);
    assert!(t1.has_errors());
    assert!(matches!(
        elaborate_checked(&p1.arena, &r1, &t1, &i1),
        Err(ElabError::UntypecheckedInput { error_count }) if error_count >= 1
    ));

    // Resolution error: unbound identifier.
    let mut i2 = Interner::new();
    let (p2, r2, t2) = check_module_source(FileId(0), "bad() -> int = no_such_var;", &mut i2);
    assert!(r2.has_errors());
    assert!(matches!(
        elaborate_checked(&p2.arena, &r2, &t2, &i2),
        Err(ElabError::UntypecheckedInput { error_count }) if error_count >= 1
    ));

    // Syntax error via `elaborate_module_source`.
    let mut i3 = Interner::new();
    assert!(matches!(
        elaborate_module_source(FileId(0), "broken( -> = ;", &mut i3),
        Err(ElabError::UntypecheckedInput { error_count }) if error_count >= 1
    ));
    Ok(())
}

#[test]
fn type_to_edge_fact_preserves_scalars_heap_rc_domains_and_deep_types() -> TestRes {
    let mut interner = Interner::new();
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");
    let mut arena = TypeArena::new();

    // Unboxed scalars: bounded i64/u8, f64, f32, f16, bf16, bool, unit, bare atom, never.
    let u8_ty = arena.int_interval(Interval::closed(
        zed_domains::Bound::Finite(Int::from(0)),
        zed_domains::Bound::Finite(Int::from(255)),
    ));
    let u8_fact = lower_type_to_edge_fact(&arena, u8_ty);
    assert_eq!(u8_fact.ty, ZirType::Int);
    assert_eq!(u8_fact.value_repr(), ValueRepr::UnboxedScalar);
    assert!(u8_fact.domain.is_some());

    let even_dom = IntDomain::reduce(
        Interval::at_least(Int::from(0)),
        Congruence::new(Int::from(0), Int::from(2)),
        Some(FiniteSet::from_vec(vec![
            Int::from(0),
            Int::from(2),
            Int::from(4),
        ])),
    )
    .ok_or("valid even domain")?;
    let even_ty = arena.int_domain(even_dom);
    let even_fact = lower_type_to_edge_fact(&arena, even_ty);
    assert_eq!(even_fact.value_repr(), ValueRepr::UnboxedScalar);
    let dom = even_fact.domain.as_ref().ok_or("expected domain summary")?;
    assert!(dom.congruence.is_some());
    assert!(dom.finite_set.is_some());

    for scalar_ty in [
        arena.unit,
        arena.bool_ty,
        arena.bool_true,
        arena.f64_ty,
        arena.f32_ty,
        arena.f16_ty,
        arena.bf16_ty,
        arena.atom(ok_sym),
    ] {
        let f = lower_type_to_edge_fact(&arena, scalar_ty);
        assert_eq!(f.value_repr(), ValueRepr::UnboxedScalar);
    }

    let never_fact = lower_type_to_edge_fact(&arena, arena.never);
    assert!(never_fact.domain.as_ref().is_some_and(|d| d.is_bottom));

    // Unbounded int & payload atoms & any are RC-tracked (`Mixed`).
    assert_eq!(
        lower_type_to_edge_fact(&arena, arena.int_ty).value_repr(),
        ValueRepr::Mixed
    );
    let pay_atom = arena.atom_payload(err_sym, arena.str_ty);
    assert_eq!(
        lower_type_to_edge_fact(&arena, pay_atom).value_repr(),
        ValueRepr::Mixed
    );
    assert_eq!(
        lower_type_to_edge_fact(&arena, arena.any_atom).value_repr(),
        ValueRepr::Mixed
    );

    // Heap RC carriers: rat, str, bytes, tuple, array, set, morphism, fn.
    let tup_ty = arena.tuple([u8_ty, arena.bool_ty]);
    let arr_ty = arena.array(u8_ty);
    let set_ty = arena.set(u8_ty);
    let morph_ty = arena.morphism(u8_ty, arena.str_ty, false);
    let fn_ty = arena.func([u8_ty], arena.str_ty);
    for heap_ty in [
        arena.rat_ty,
        arena.str_ty,
        arena.bytes_ty,
        tup_ty,
        arr_ty,
        set_ty,
        morph_ty,
        fn_ty,
    ] {
        assert_eq!(
            lower_type_to_edge_fact(&arena, heap_ty).value_repr(),
            ValueRepr::HeapRc
        );
    }

    // Union, intersection, diff, and deep iterative nesting (depth 400).
    let err_atom = arena.atom(err_sym);
    let uni = arena.union([u8_ty, err_atom]);
    let uni_fact = lower_type_to_edge_fact(&arena, uni);
    assert!(matches!(uni_fact.ty, ZirType::Union(_)));
    let inter = arena.inter([arena.int_ty, u8_ty]);
    assert_eq!(
        lower_type_to_edge_fact(&arena, inter).value_repr(),
        ValueRepr::UnboxedScalar
    );
    let zero_ty = arena.int_singleton(Int::from(0));
    let diff = arena.diff(u8_ty, zero_ty);
    assert_eq!(lower_type_to_edge_fact(&arena, diff).ty, ZirType::Int);

    let empty_tup = arena.intern(TypeNode::Tuple(Box::new([])));
    assert_eq!(lower_type_to_edge_fact(&arena, empty_tup).ty, ZirType::Unit);

    let mut deep = u8_ty;
    for _ in 0..400 {
        deep = arena.array(deep);
    }
    assert_eq!(
        lower_type_to_edge_fact(&arena, deep).value_repr(),
        ValueRepr::HeapRc
    );
    Ok(())
}

#[test]
fn elaborates_all_r1_exprs_overloads_ufcs_short_circuit_and_else_handle() -> TestRes {
    let src = r#"
top_k = 5;
top_a, top_b = (10, true);

pick(x: int[0..=10]) -> bool = true;
pick(x: int) -> int = x;

sub_labeled(a: int, b: int = 1) -> int = a - b;
int.double() -> int = this + this;
triple(x: int) -> int = x * 3;
apply(f: int -> int, v: int) -> int = f(v);

short_and(flag: bool, d: int) -> bool = flag && ((10 div d) else #divByZero -> 0) > 0;
short_or(flag: bool, d: int) -> bool = flag || ((10 div d) else #divByZero -> 0) > 0;

handle_all(x: int, d: int) -> int = {
    local q = (x div d) else #divByZero -> -1;
    local p = (if x < 0 { #bad(x) } else { x }) else #bad(v) -> -v else _ -> 0;
    q + p + top_k + top_a
};

match_and_is(x: int) -> int = {
    local tag = if x == 0 { #zero } else { #pos };
    local is_z = (tag is #zero) else _ -> false;
    local not_z = (tag is not #zero) else _ -> false;
    local m = match x {
        0 -> 100,
        1 -> 200,
        n -> n + 1,
    };
    if is_z && !not_z { m } else { m + 1 }
};

early_ret(x: int) -> int = {
    local a, b = (abs(-x), min(x, max(1, 2)));
    if top_b {
        return a + b;
    } else {
        0
    }
};

main_suite(n: int, s: Utf8String) -> (bool, int, int, int, int, f64, f32, rat, Utf8String) = {
    local a: bool = pick(5);
    local b: int = pick(100);
    local c: int = sub_labeled(b: 2, a: 10);
    local d: int = sub_labeled(10);
    local u: int = n.double() + n.triple();
    local g: int = apply(triple, n);
    local r: int = early_ret(n) + len(s);
    local arr = [1, 2, 3];
    _ = arr[0];
    _ = len(s);
    _ = 1..=5;
    _ = ();
    (a, b + c + d, u, g, r, 1.5, 2.5f32, 0.5r, "hi\n\"z\"")
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty() && !resolved.has_errors() && !typed.has_errors(),
        "parse={:?} resolve={:?} type={:?}",
        parsed.errors,
        resolved.errors,
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(!typed.has_errors());
    assert!(!resolved.has_errors());
    // Also verify the 4-argument `elaborate_checked` API matches.
    let elab2 = elaborate_checked(&parsed.arena, &resolved, &typed, &interner)?;
    verify_rc_balance(&elab2.module, &elab2.rc_plan)?;

    // Short-circuit `&&` and `||` MUST lower via `Gamma` (not eager `PrimOp::And`/`Or`).
    let mut gamma_count = 0usize;
    let mut else_count = 0usize;
    let mut eager_logic_count = 0usize;
    for (_, node) in elab.module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Gamma { .. } => gamma_count += 1,
            NodeKind::ElseHandle { .. } => else_count += 1,
            NodeKind::Prim(PrimOp::And | PrimOp::Or) => eager_logic_count += 1,
            _ => {}
        }
    }
    assert!(
        gamma_count >= 5,
        "expected Gamma nodes for if/short-circuit/match"
    );
    assert!(
        else_count >= 2,
        "expected ElseHandle nodes for else #atom chains"
    );
    assert_eq!(
        eager_logic_count, 0,
        "short-circuit &&/|| must not emit eager PrimOp::And/Or"
    );

    // Verify full text and binary ZIR codec round-trip on the elaborated module.
    let txt = encode_text(&elab.module, &interner)?;
    let mut dec_int = Interner::new();
    let dec_t = decode_text(&txt, &mut dec_int)?;
    assert_eq!(dec_t.funcs.len(), elab.module.funcs.len());

    let bin = encode_binary(&elab.module, &interner)?;
    let dec_b = decode_binary(&bin, &mut dec_int)?;
    assert_eq!(dec_b.funcs.len(), elab.module.funcs.len());
    Ok(())
}

#[test]
fn minimal_closure_capture_excludes_unused_siblings_and_threads_nested_closures() -> TestRes {
    let src = r#"
capture_only_a(a: Utf8String, b: Utf8String, c: Utf8String) -> (Utf8String -> Utf8String) = {
    _ = len(b) + len(c);
    (x: Utf8String) -> a ++ x
};

nested_minimal(a: Utf8String, b: Utf8String, c: Utf8String) -> (int -> (int -> (Utf8String -> Utf8String))) = {
    _ = len(b) + len(c);
    (x: int) -> (y: int) -> (z: Utf8String) -> if x + y > 0 { a ++ z } else { z }
};

int.capture_this(unused: Utf8String) -> (int -> int) = {
    _ = len(unused);
    (y: int) -> this + y
};

zero_capture(a: Utf8String, b: Utf8String) -> (int -> int) = {
    _ = len(a) + len(b);
    (k: int) -> k + 1
};
"#;
    let mut interner = Interner::new();
    let (_p, _r, _t, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    verify_rc_balance(&elab.module, &elab.rc_plan)?;

    let find_func_lambdas = |name: &str| -> Result<Vec<usize>, Box<dyn Error>> {
        let sym = interner.get(name).ok_or("missing func sym")?;
        let func = elab
            .module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == sym)
            .map(|(_, f)| f)
            .ok_or("missing func")?;
        let mut work = vec![func.body];
        let mut cap_counts = Vec::new();
        while let Some(rid) = work.pop() {
            let reg = elab.module.regions.get(rid).ok_or("missing region")?;
            for &nid in &reg.nodes {
                let node = elab.module.nodes.get(nid).ok_or("missing node")?;
                if let NodeKind::Lambda {
                    body, param_count, ..
                } = node.kind
                {
                    let inputs = elab.module.node_inputs(nid).ok_or("missing inputs")?;
                    let body_reg = elab.module.regions.get(body).ok_or("missing lam body")?;
                    assert_eq!(body_reg.params.len(), param_count as usize + inputs.len());
                    cap_counts.push(inputs.len());
                    work.push(body);
                }
            }
        }
        Ok(cap_counts)
    };

    // Captures ONLY `{a}` from `{a, b, c}` -> 1 capture!
    assert_eq!(find_func_lambdas("capture_only_a")?, vec![1]);
    // Nested 3-level closure: outer captures `[a]` (1), middle captures `[a, x]` (2),
    // inner captures `[a, x, y]` (3) — NEVER `b` or `c`!
    assert_eq!(find_func_lambdas("nested_minimal")?, vec![1, 2, 3]);
    // Method closure captures ONLY `this` (1), NEVER `unused`!
    assert_eq!(find_func_lambdas("capture_this")?, vec![1]);
    // Pure closure captures NOTHING (0), NEVER `a` or `b`!
    assert_eq!(find_func_lambdas("zero_capture")?, vec![0]);
    Ok(())
}

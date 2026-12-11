//! Adversarial soundness and semantic regression tests for `R1-07b` (`#227`).

use std::error::Error;

use zed_check::{ElabError, check_module_source, elaborate_module_source, lower_type_to_edge_fact};
use zed_domains::{Bound, IntDomain, Interval};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_types::{TypeArena, TypeNode};
use zed_zir::{NodeKind, ValueRepr, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn check_and_elab(src: &str) -> Result<(zed_check::ElaboratedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        )
        .into());
    }
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner)?;
    Ok((unit, interner))
}

#[test]
fn defect_1_top_bind_child_region_isolation_and_punned_top_args() -> TestRes {
    let src = r#"
flag = true;
k = 7;

use_flag(x: bool) -> bool = (x && flag) || flag;
use_if_flag(x: bool) -> bool = if x { flag } else { !flag };
use_else_flag(x: int) -> bool = ((x div 0) > 0) else #divByZero -> flag;
add_k(k: int, n: int) -> int = k + n;
pun_top(n: int) -> int = add_k(k:, n:);
pass_fn(add_k: (int, int) -> int) -> int = add_k(2, 3);
pun_top_fn() -> int = pass_fn(add_k:);

main() -> int = {
    local a = if use_flag(false) && use_flag(true) { 10 } else { 0 };
    local b = if use_if_flag(true) && !use_if_flag(false) { 20 } else { 0 };
    local c = if use_else_flag(1) { 30 } else { 0 };
    a + b + c + pun_top(4) + pun_top_fn()
};
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // a=10, b=20, c=30, pun_top(4)=11, pun_top_fn()=5 => 76
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(76)))
    );
    Ok(())
}

#[test]
fn defect_2_lazy_else_match_and_sequential_block_pun_scoping() -> TestRes {
    let src = r#"
inc(x: int) -> int = x + 1;
may_err(x: int) -> int | #err(int) = if x == 0 { #err(99) } else { x };

else_pun(x: int) -> int = may_err(x:) else #err(x) -> x + 1;
match_pun(x: int, k: int) -> int = match k {
    0 -> inc(x:),
    x -> x * 10,
};
shadow_single(x: int) -> int = {
    local x = inc(x:);
    x
};
shadow_twice() -> int = {
    local x = 1;
    local a = inc(x:);
    local b = {
        local x = 10;
        inc(x:)
    };
    a + b
};

main() -> int =
    else_pun(5)
        + else_pun(0)
        + match_pun(7, 0)
        + match_pun(7, 3)
        + shadow_single(5)
        + shadow_twice();
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // 5 + 100 + 8 + 30 + 6 + 13 = 162
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(162)))
    );
    Ok(())
}

#[test]
fn defect_3_flat_multi_arm_else_and_exact_match_guards_and_patterns() -> TestRes {
    let src = r#"
may_a(flag: bool) -> int | #a = if flag { #a } else { 1 };
handle_chain(flag: bool) -> int | #b =
    may_a(flag)
        else #a -> #b
        else #b -> 99;

classify_guard(n: int) -> int = match n {
    x where x > 10 -> x * 2,
    x where x > 0 -> x + 1,
    _ -> 0,
};

classify_str(s: Utf8String) -> int = match s {
    "hi" -> 1,
    "bye" -> 2,
    _ -> 3,
};

classify_tuple(p: (int, int)) -> int = match p {
    (0, 1) -> 10,
    (1, 0) -> 20,
    (a, b) -> a + b,
};

classify_or(n: int) -> int = match n {
    (1 | 2 | 3) -> 100,
    k -> k,
};

main() -> int = {
    local g = classify_guard(12) + classify_guard(4) + classify_guard(-2);
    local s = classify_str("hi") + classify_str("bye") + classify_str("other");
    local t = classify_tuple((0, 1)) + classify_tuple((1, 0)) + classify_tuple((3, 4));
    local o = classify_or(2) + classify_or(9);
    g + s + t + o
};
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // g = 24 + 5 + 0 = 29; s = 1 + 2 + 3 = 6; t = 10 + 20 + 7 = 37; o = 100 + 9 = 109 => 181
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(181)))
    );
    let hc = interner.intern("handle_chain");
    let b_tag = interner.intern("b");
    assert_eq!(
        unit.kernel
            .eval_call(hc, &[Value::Bool(true)], &mut interner)?,
        Value::atom(b_tag)
    );
    assert_eq!(
        unit.kernel
            .eval_call(hc, &[Value::Bool(false)], &mut interner)?,
        Value::Int(Int::from(1))
    );
    Ok(())
}

#[test]
fn defect_4_guard_clause_returns_dead_stmts_tuple_return_and_non_tail_refusal() -> TestRes {
    let src = r#"
guard_chain(x: int) -> int = {
    if x < 0 {
        return -1;
    };
    if x == 0 {
        return 0;
    };
    x + 1
};

guard_else_ret(x: int) -> int = {
    if x > 0 {
        log <- Utf8String(x + 10);
    } else {
        return -9;
    };
    x * 2
};

both_ret_with_dead(x: int) -> int = {
    if x < 0 {
        return -1;
    } else {
        return 1;
    };
    _ = x + 999;
};

direct_ret_with_dead(x: int) -> (int, int) = {
    return x, x + 1;
    _ = (0, 0);
};

main() -> int = {
    local a = guard_chain(-5) + guard_chain(0) + guard_chain(5);
    local b = guard_else_ret(-1) + guard_else_ret(3);
    local c = both_ret_with_dead(-3) + both_ret_with_dead(3);
    local p0, p1 = direct_ret_with_dead(10);
    a + b + c + p0 + p1
};
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // a = -1 + 0 + 6 = 5; b = -9 + 6 = -3; c = -1 + 1 = 0; p = 10 + 11 = 21 => 23
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(23)))
    );

    // Verify multi-value `return x, x + 1;` emitted exact `ZirType::Tuple([Int, Int])` (not Unknown).
    let has_exact_tuple_make = unit.module.nodes.iter_enumerated().any(|(nid, n)| {
        matches!(n.kind, NodeKind::Prim(zed_zir::PrimOp::TupleMake))
            && unit
                .module
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .and_then(|&v| unit.module.edge_fact(v))
                .is_some_and(|f| f.ty == ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
    });
    assert!(
        has_exact_tuple_make,
        "expected exact Tuple([Int, Int]) on multi-return"
    );

    // Non-tail return trapped inside a value expression MUST be refused, never discarded!
    let mut bad_int = Interner::new();
    let bad_src = "bad(x: int) -> int = 1 + (if x < 0 { return -1; } else { x });\n";
    let bad_res = elaborate_module_source(FileId(0), bad_src, &mut bad_int);
    assert!(matches!(bad_res, Err(ElabError::UnsupportedExpr { .. })));
    Ok(())
}

#[test]
fn defect_5_refuses_dynamic_non_atom_is_and_unsupported_prelude_stubs() -> TestRes {
    let ok_wave2_cases = [
        "dyn_is(x: int | Utf8String) -> bool = x is int;\n",
        "dyn_is_not(x: int | Utf8String) -> bool = x is not int;\n",
        "use_show(x: int) -> Utf8String = show(x);\n",
    ];
    for src in ok_wave2_cases {
        let mut interner = Interner::new();
        let res = elaborate_module_source(FileId(0), src, &mut interner);
        assert!(
            res.is_ok(),
            "Wave-2 `{src}` must elaborate cleanly, got {res:?}"
        );
    }
    let unsupported_cases = ["use_round(x: f64) -> int = round(x);\n"];
    for src in unsupported_cases {
        let mut interner = Interner::new();
        let res = elaborate_module_source(FileId(0), src, &mut interner);
        assert!(
            matches!(res, Err(ElabError::UnsupportedExpr { .. })),
            "expected UnsupportedExpr for `{src}`"
        );
    }
    let mut print_int = Interner::new();
    let print_res = elaborate_module_source(
        FileId(0),
        "use_print(s: Utf8String) -> () = print(s);\n",
        &mut print_int,
    );
    assert!(matches!(
        print_res,
        Err(ElabError::AmbientStdioCapability { ref name, .. }) if name == "print"
    ));
    let mut cast_int = Interner::new();
    let cast_res = elaborate_module_source(
        FileId(0),
        "use_coerce(x: f64) -> int | #notFinite = int(x);\n",
        &mut cast_int,
    );
    assert!(cast_res.is_ok(), "int(f64) -> int | #notFinite must lower");
    Ok(())
}

#[test]
fn defect_6_sound_rc_domain_lowering_and_closure_scope_popping() -> TestRes {
    // (6a) Union([Int(0..10), Diff(Int(unbounded), Int(0))]) MUST stay Mixed (never UnboxedScalar)!
    let mut arena = TypeArena::new();
    let small = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(10)),
    ));
    let zero = arena.int_domain(IntDomain::singleton(Int::from(0)));
    let nonzero_unbounded = arena.intern(TypeNode::Diff(arena.int_ty, zero));
    let u_unbounded = arena.intern(TypeNode::Union(vec![small, nonzero_unbounded].into()));
    let fact = lower_type_to_edge_fact(&arena, u_unbounded);
    assert_eq!(fact.ty, ZirType::Int);
    assert_eq!(fact.domain, None);
    assert_eq!(fact.value_repr(), ValueRepr::Mixed);

    // Disjoint Inter([Int(0..5), Int(10..20)]) -> bottom domain (not left operand!).
    let lo_rng = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(5)),
    ));
    let hi_rng = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(10)),
        Bound::Finite(Int::from(20)),
    ));
    let disjoint = arena.intern(TypeNode::Inter(vec![lo_rng, hi_rng].into()));
    let d_fact = lower_type_to_edge_fact(&arena, disjoint);
    assert_eq!(d_fact.domain, Some(zed_zir::DomainSummary::bottom()));

    // Union([Int(0..10), Any]) -> Unknown domain (None).
    let u_any = arena.intern(TypeNode::Union(vec![small, arena.any].into()));
    assert_eq!(lower_type_to_edge_fact(&arena, u_any).domain, None);

    // (6b) Nested lambda/block/stmt binding must NOT suppress capturing outer punned `x:`!
    let src = r#"
add2(x: int, y: int) -> int = x + y;

host_nested_lambda(x: int) -> int = {
    local f = (y: int) -> {
        local inner = (x: int) -> x + 1;
        add2(x:, y: inner(y))
    };
    f(2)
};

host_rhs_shadow(x: int) -> int = {
    local f = (y: int) -> {
        local x = add2(x:, y:);
        x
    };
    f(5)
};

main() -> int = host_nested_lambda(10) + host_rhs_shadow(10);
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // 13 + 15 = 28
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(28)))
    );
    Ok(())
}

#[test]
fn defect_7_per_file_coverage_edges_patterns_puns_and_nested_returns() -> TestRes {
    let src = r#"
top_k = 7;
add_pair_k(top_k: int, n: int) -> int = top_k + n;
may_pair(flag: bool) -> int | #a | #pair(int, int) =
    if flag { #pair(3, 4) } else { #a };

nested_ret_block(x: int) -> int = {
    if x < 0 {
        {
            return -1;
        };
        _ = 99;
    } else {
        log <- Utf8String(x);
    };
    {
        if x == 0 { return 0; } else { return x + 1; };
        _ = 88;
    };
    _ = 77;
};

edge_host(cap: int) -> int = {
    local x = "hello";
    local p_len = len(x);
    local t1 = add_pair_k(top_k:, n: 1);
    local t2 = add_pair_k(top_k:, n: 2);
    local dup = may_pair(false) else #a -> 10 else #pair(p) -> 0;
    local f = (n: int) -> match n {
        (0 | 1) -> cap,
        v where v > cap -> v + cap,
        _ -> 0,
    };
    p_len + t1 + t2 + dup + f(1) + f(5) + nested_ret_block(-2) + nested_ret_block(0) + nested_ret_block(3)
};

main() -> int = edge_host(2);
"#;
    let (unit, mut interner) = check_and_elab(src)?;
    // p_len=5, t1=8, t2=9, dup=10, f(1)=2, f(5)=7, nested(-2)=-1, nested(0)=0, nested(3)=4 => 44
    assert_eq!(
        unit.kernel.eval_entry(&mut interner)?,
        Some(Value::Int(Int::from(44)))
    );

    // Direct ZIR lowering coverage for atom/multi-payload/unit/unsupported match patterns & multi-binder else.
    let mut i = Interner::new();
    let (p1, r1, t1) = check_module_source(
        FileId(0),
        "f(x: any) -> int = match x { #a -> 1, #b(0) -> 2, #c(0, 1) -> 3, () -> 4, _ -> 5, };\n",
        &mut i,
    );
    assert!(
        zed_check::elab::lower_expr::lower_unit_to_zir(&p1.arena, &p1.top_decls, &r1, &t1, &i)
            .is_ok()
    );

    let mut i2 = Interner::new();
    let (p2, r2, t2) = check_module_source(
        FileId(0),
        "f(x: [int]) -> int = match x { [a] -> a, _ -> 0, };\n",
        &mut i2,
    );
    assert!(matches!(
        zed_check::elab::lower_expr::lower_unit_to_zir(&p2.arena, &p2.top_decls, &r2, &t2, &i2),
        Err(ElabError::UnsupportedExpr { .. })
    ));

    let mut i3 = Interner::new();
    let (p3, r3, t3) = check_module_source(
        FileId(0),
        "g() -> int | #pair(int, int) = #pair(1, 2);\nf() -> int = g() else #pair(a, b) -> a + b;\n",
        &mut i3,
    );
    assert!(
        zed_check::elab::lower_expr::lower_unit_to_zir(&p3.arena, &p3.top_decls, &r3, &t3, &i3)
            .is_ok()
    );
    assert!(zed_check::elaborate_unit_checked(&p3.arena, &p3.top_decls, &r3, &t3, &i3).is_ok());
    Ok(())
}

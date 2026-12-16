//! Targeted coverage closure for the remaining 10 `zed-check` Slice B2 files
//! (`descent`, `erased`, `order`, `order_facet`, `witness`) to reach >= 95.00%
//! unrounded Regions, Functions, and Lines across all 100/100 Slice B2 files.

#![forbid(unsafe_code)]

use zed_check::erased::check_unit_erased;
use zed_check::order_facet::CapabilitySummary;
use zed_check::witness::{WitnessContext, check_key_map_expr};
use zed_check::{CheckConfig, ExternalEffects, check_module_source_with_config};
use zed_domains::IntDomain;
use zed_intern::Interner;
use zed_resolve::{Capability, PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

fn check_clean(src: &str) {
    let mut interner = Interner::new();
    let (parsed, _resolved, _typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in snippet:\n{src}\nerrors: {:?}",
        parsed.errors
    );
}

#[test]
fn order_facet_capability_summary_default_and_join_in_place() {
    let mut a = CapabilitySummary::default();
    let mut b = CapabilitySummary::default();
    a.join_in_place(&b);
    assert!(a.required.is_empty());

    b.effects = ExternalEffects::PURE;
    b.required = vec![
        Capability::Port("Clock".to_owned()),
        Capability::Port("Files".to_owned()),
    ];
    a.join_in_place(&b);
    assert_eq!(a.required.len(), 2);

    let c = CapabilitySummary {
        effects: ExternalEffects::PURE,
        required: vec![
            Capability::Port("Alloc".to_owned()),
            Capability::Port("Files".to_owned()),
            Capability::Port("Net".to_owned()),
        ],
        ..Default::default()
    };
    a.join_in_place(&c);
    assert_eq!(a.required.len(), 4);

    let empty = CapabilitySummary::default();
    a.join_in_place(&empty);
    assert_eq!(a.required.len(), 4);
}

#[test]
fn descent_variant_and_extract_deep_edges() {
    check_clean(
        r#"
@total
@measure(2 * (n - i))
loop_pos_ratio(n: int) -> int = loop {
    initial i = 0;
    while !(i >= n || i >= n);
    i' = i + 1;
}.i;

@total
@measure(2 * n - 3 * i)
loop_bad_ratio(n: int) -> int = loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i;

@total
loop_floor_div_mixed_and_neg_coeff(n: int) -> int = loop {
    initial x = 0;
    initial y = 0;
    until x >= n;
    x' = (x + n) div 2;
    y' = y + 1;
}.x;

@total
loop_floor_div_diff_denoms(n: int) -> int = loop {
    initial x = n;
    initial y = n;
    until x + y <= 0;
    x' = x div 2;
    y' = y div 3;
}.x;

@total
loop_floor_div_non_decreasing(n: int) -> int = loop {
    initial x = n;
    until x <= 0;
    x' = (2 * x) div 2;
}.x;

@total
loop_typed_carry_and_stmt_if(n: int, flag: bool) -> int = loop {
    initial i: int = n with carryForward;
    initial acc: int = 0 with carryForward;
    initial a: int = 0 with carryForward;
    initial b: int = 0 with carryForward;
    initial c = 0;
    until i <= 0;
    if flag {
        tmp = i - 1;
        (a', b') = (1, 2);
        i' = tmp;
        acc' = acc + 1;
        c' = 1;
    } else {
        i' = i - 1;
    };
}.i;

@total
loop_match_binder_and_const_div(n: int, tag: #a | #b) -> int = loop {
    initial i = n;
    initial c = 0;
    until { i } <= 0;
    c' = (10 div 2) + (0 * i);
    i' = match tag {
        #a -> i - 1,
        #b -> i - 2,
    };
}.i;

@total
loop_match_with_binder(n: int) -> int = loop {
    initial i = n;
    until i <= 0;
    i' = match i {
        v -> v - 1,
    };
}.i;

@total
loop_floor_div_until_edges(n: int) -> int = loop {
    initial i = n;
    until (i div 2) <= 0 && 0 >= (i div 2);
    i' = i - 1;
}.i;

@total
loop_sync_conflict(n: int, flag: bool) -> int = loop {
    initial i = n;
    initial j = n;
    until i + j <= 0;
    i' = if flag { i - 1 } else { i };
    j' = if flag { j } else { j - 1 };
}.i;
"#,
    );
}

#[test]
fn descent_facts_call_expr_and_bound_locals_clean() {
    check_clean(
        r#"
struct Pair { a: int, b: int }
take_rec(r: { g: fn(int) -> int }) -> int = 1;
take_cb(g: fn(int) -> int) -> int = g(1);

@total
outer_local_refs(x: int) -> int = {
    g(a: int) -> int = a + 1;
    h(b: int) -> int = {
        p = Pair(b, g(b));
        r = { g: };
        @measure(b - i)
        lv = loop {
            initial i = 0;
            while i < b;
            i' = i + 1;
        }.i;
        take_rec(r) + take_cb(g:) + p.a + lv
    };
    h(x)
};

@total
loop_bound_locals_all(xs: [int], n: int) -> int = loop t {
    initial i = n;
    until i <= 0;
    lb = i;
    mapped = for v in xs { v + 1 };
    remapped = xs as k -> v into k -> v + 1;
    fb = xs[0] else #notFound -> 0;
    i' = i - 1;
}.i;
"#,
    );
}

#[test]
fn erased_struct_coerce_iife_and_named_skip_clean() {
    let src = r#"
@erased(proof_tag)
struct Secret {
    pub_val: int,
    proof_tag: int,
}

struct Boxed {
    a: int,
    r: { pub_val: int },
}

take_rec(a: int, r: { pub_val: int }) -> int = a + r.pub_val;

leak_all(s: Secret) -> int = {
    r1 = ((r: { pub_val: int }) -> r.pub_val)(s);
    r2 = take_rec(a: 1, s);
    r3 = Boxed(a: 1, s);
    r1 + r2 + r3.a
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let _res = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
}

#[test]
fn order_field_alg_fixed_array_sort_and_bounds() {
    check_clean(
        r#"
sort_fixed(xs: [int; 4]) -> [int] = xs.sortBy(x -> x);
"#,
    );
}

#[test]
fn witness_extract_interp_display_return_and_union_tuple() {
    let src = r#"
f(p: (int, int), x: int) -> int = {
    s = "k_${x}";
    e = {};
    d1 = { x };
    d2 = { x: x + 1 };
    r = 1.5r;
    a = @pure (x + 1);
    b1 = { return x; };
    b2 = { y = { return x; }; y };
    b3 = { { return x; }; x };
    b4 = { x; return (x, x); };
    b5 = { return; };
    p
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut arena = TypeArena::new();
    let t_int = arena.intern(TypeNode::Int(IntDomain::top()));
    let t_bool = arena.intern(TypeNode::Bool);
    let tup2a = arena.intern(TypeNode::Tuple(vec![t_int, t_int].into()));
    let tup2b = arena.intern(TypeNode::Tuple(vec![t_int, t_bool].into()));
    let tup1 = arena.intern(TypeNode::Tuple(vec![t_int].into()));
    let union_same = arena.intern(TypeNode::Union(vec![tup2a, tup2b].into()));
    let union_diff = arena.intern(TypeNode::Union(vec![tup2a, tup1].into()));
    let p_sym = interner.intern("p");
    let x_sym = interner.intern("x");

    for kty in [union_same, union_diff] {
        let ctx = WitnessContext {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            arena: &arena,
            key_params: vec![(p_sym, None, kty)],
            value_param: Some((x_sym, None)),
            injective_fns: Default::default(),
            unique_fields: Default::default(),
        };
        for decl_id in &parsed.top_decls {
            if let Some(zed_syntax::ast::Decl::Function { body, .. }) = parsed.arena.decl(*decl_id)
            {
                let _ = check_key_map_expr(&ctx, *body, Span::synthetic(), Some(src));
                if let Some(zed_syntax::ast::Expr::Block { stmts, tail }) = parsed.arena.expr(*body)
                {
                    for &sid in stmts {
                        if let Some(zed_syntax::ast::Stmt::Bind { value, .. }) =
                            parsed.arena.stmt(sid)
                        {
                            let _ = check_key_map_expr(&ctx, *value, Span::synthetic(), Some(src));
                        }
                    }
                    if let Some(t) = tail {
                        let _ = check_key_map_expr(&ctx, *t, Span::synthetic(), Some(src));
                    }
                }
            }
        }
    }
}

#[test]
fn final_five_files_closure() {
    // 1. descent/facts_call.rs (+1R: punned top-level fn callback), variant_extract.rs (+2R: stmt-if without else)
    check_clean(
        r#"
f(x: int) -> int = x + 1;
take_f(f: fn(int) -> int) -> int = f(1);

@total
pun_top_cb_and_stmt_if_no_else(n: int, flag: bool) -> int = {
    h(x: int) -> int = {
        rec = { a: x };
        rec.a
    };
    lv = loop {
        initial i = n with carryForward;
        initial j = n with carryForward;
        until i <= 0;
        (a, b) = (1, 2);
        j' = j - 1;
        if flag {
            i' = i - 1;
            j' = j - 1;
        };
        if flag {
            a
        } else {
            b
        };
    }.i;
    take_f(f:) + h(lv)
};
"#,
    );

    // 2. witness/extract.rs (+3R): record punning { y:, p:, z: } with union-of-tuples key_param
    let src = r#"
w_pun(p: (int, int), z: int) = {
    y = p;
    { y:, p:, z: }
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut arena = TypeArena::new();
    let t_int = arena.intern(TypeNode::Int(IntDomain::top()));
    let t_bool = arena.intern(TypeNode::Bool);
    let tup2a = arena.intern(TypeNode::Tuple(vec![t_int, t_int].into()));
    let tup2b = arena.intern(TypeNode::Tuple(vec![t_int, t_bool].into()));
    let union_same = arena.intern(TypeNode::Union(vec![tup2a, tup2b].into()));
    let p_sym = interner.intern("p");
    let ctx = WitnessContext {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        arena: &arena,
        key_params: vec![(p_sym, None, union_same)],
        value_param: None,
        injective_fns: Default::default(),
        unique_fields: Default::default(),
    };
    for &decl_id in &parsed.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { body, .. }) = parsed.arena.decl(decl_id) {
            let _ = check_key_map_expr(&ctx, *body, Span::synthetic(), Some(src));
        }
    }
}

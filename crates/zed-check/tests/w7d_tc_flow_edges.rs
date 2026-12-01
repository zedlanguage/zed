//! Edge-case, elaboration parity, and coverage tests for Track C flow,
//! narrowing, destructuring, and block-local declarations.

use std::error::Error;

use zed_check::cone::{KnownFacts, PendingPeBarrier, check_guard_frontier, find_pending_barriers};
use zed_check::diag::{
    E_ARITY_MISMATCH, E_CONTRACT_NOT_BOOL, E_NO_MATCHING_OVERLOAD, E_RETURN_TYPE_MISMATCH,
    E_TYPE_MISMATCH, E_UNHANDLED_FAILURE,
};
use zed_check::elab::ElabError;
use zed_check::{CheckInputs, TypeEnv, check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};
use zed_syntax::parse_module;
use zed_types::{TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_main(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)
        .map_err(|e| format!("elab failed: {e:?}"))?;
    elab.kernel
        .eval_entry(&mut interner)
        .map_err(|e| format!("kernel eval failed: {e:?}"))?
        .ok_or_else(|| "missing main entry".into())
}

fn find_decl_expr(ast: &AstArena, decls: &[DeclId], idx: usize) -> Option<ExprId> {
    let mut id = *decls.get(idx)?;
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    match ast.decl(id)? {
        Decl::Function { body, .. } | Decl::Bind { value: body, .. } => Some(*body),
        _ => None,
    }
}

#[test]
fn c4_01_float_narrowing_all_precisions_self_and_two_var() -> TestRes {
    let src_reject = "\
bad_f64(x: f64) -> int = if x < 0.0 { 1 } else { if x != x { \"s\" } else { 2 } };
bad_f64_f(x: f64) -> int = if 0.0 > x { 1 } else { if x != x { \"s\" } else { 2 } };
bad_f32(x: f32) -> int = if x < -0.0f32 { 1 } else { if x != x { \"s\" } else { 2 } };
bad_f32_f(x: f32) -> int = if 1.0f32 > x { 1 } else { if x != x { \"s\" } else { 2 } };
bad_f16(x: f16) -> int = if x < 0.0f16 { 1 } else { if x != x { \"s\" } else { 2 } };
bad_f16_f(x: f16) -> int = if 1.0f16 > x { 1 } else { if x != x { \"s\" } else { 2 } };
bad_bf16(x: bf16) -> int = if x < 0.0bf16 { 1 } else { if x != x { \"s\" } else { 2 } };
bad_bf16_f(x: bf16) -> int = if 1.0bf16 > x { 1 } else { if x != x { \"s\" } else { 2 } };
";
    let mut i1 = Interner::new();
    let (_, _, t1) = check_module_source(FileId(0), src_reject, &mut i1);
    let n_err = t1
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_TYPE_MISMATCH || d.code == E_RETURN_TYPE_MISMATCH)
        .count();
    assert_eq!(n_err, 8, "expected 8 mismatches: {:?}", t1.diags.as_slice());

    let src_valid = "\
clean_non_nan(x: f64) -> int =
    if x == x { if x < 0.0 { 1 } else { if x != x { \"dead\" } else { 2 } } } else { 0 };
self_cmps(a: f64, b: f32, c: f16, d: bf16) -> int = {
    _ = if a < a { \"dead\" } else { 1 };
    _ = if a <= a { if a != a { \"dead\" } else { 1 } } else { 2 };
    _ = if b < b { \"dead\" } else { 1 };
    _ = if b <= b { 1 } else { 2 };
    _ = if c < c { \"dead\" } else { 1 };
    _ = if c <= c { 1 } else { 2 };
    _ = if d < d { \"dead\" } else { 1 };
    _ = if d <= d { 1 } else { 2 };
    0
};
two_var_f64(x: f64, y: f64) -> int = {
    _ = if x < y { 1 } else { 2 };
    _ = if x == y { 1 } else { 2 };
    _ = if x == x { if x < y { 1 } else { 2 } } else { 0 };
    _ = if x < 1.0 { if y > 2.0 { if x < y { 1 } else { \"dead\" } } else { 0 } } else { 0 };
    _ = if x < 1.0 || x != x { if y > 2.0 { if x < y { 1 } else { 2 } } else { 0 } } else { 0 };
    0
};
two_var_prec(a1: f32, a2: f32, b1: f16, b2: f16, c1: bf16, c2: bf16) -> int = {
    _ = if a1 < a2 { 1 } else { 2 };
    _ = if a1 == a1 { if a1 < a2 { 1 } else { 2 } } else { 0 };
    _ = if a1 < 1.0f32 || a1 != a1 { if a2 > 2.0f32 { if a1 < a2 { 1 } else { 2 } } else { 0 } } else { 0 };
    _ = if b1 < b2 { 1 } else { 2 };
    _ = if b1 == b1 { if b1 < b2 { 1 } else { 2 } } else { 0 };
    _ = if b1 < 1.0f16 || b1 != b1 { if b2 > 2.0f16 { if b1 < b2 { 1 } else { 2 } } else { 0 } } else { 0 };
    _ = if c1 < c2 { 1 } else { 2 };
    _ = if c1 == c1 { if c1 < c2 { 1 } else { 2 } } else { 0 };
    _ = if c1 < 1.0bf16 || c1 != c1 { if c2 > 2.0bf16 { if c1 < c2 { 1 } else { 2 } } else { 0 } } else { 0 };
    0
};
";
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), src_valid, &mut i2);
    assert!(
        !t2.has_errors(),
        "unexpected errors: {:?}",
        t2.diags.as_slice()
    );

    let src_mixed = "\
mixed_any(x: f64, y: any) -> int = if x < y { 1 } else { 2 };
mixed_prec(x: f64, y: f32) -> int = if x < y { 1 } else { 2 };
int_vs_f(n: int) -> int = if n < 1.0 { 1 } else { 2 };
";
    let mut i3 = Interner::new();
    let (_, _, t3) = check_module_source(FileId(0), src_mixed, &mut i3);
    assert!(
        t3.has_errors(),
        "mismatched operand carriers must produce errors"
    );
    Ok(())
}

#[test]
fn c4_03_callable_return_stack_and_diverging_block_edges() -> TestRes {
    let src_ok = "\
struct Box { v: int };
Box.make_getter() -> (bool -> int) = (c: bool) -> {
    if c { return this.v; };
    0
};
nested_lambdas() -> Utf8String = {
    f = (c: bool) -> {
        g = (d: bool) -> { if d { return 10; }; 20 };
        if c { return g(true); };
        g(false)
    };
    _ = f(true);
    \"ok\"
};
bare_and_multi(c: bool) -> int = {
    u: bool -> () = (b: bool) -> { if b { return; }; () };
    p: bool -> (int, int) = (b: bool) -> { if b { return 1, 2; }; (3, 4) };
    _ = u(c);
    a, b = p(c);
    a + b
};
unannotated_outer(c: bool) = { if c { return \"hi\"; }; 42 };
dead_ret(x: f64) = { if x < x { return \"dead\"; }; 1 };
diverging_if_tail(c: bool) -> int = { if c { return 1; } else { return 2; }; \"dead_tail\" };
";
    let mut i1 = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src_ok, &mut i1);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed.diags.as_slice()
    );

    let dead_sym = i1.intern("dead_ret");
    let dead_def = parsed
        .top_decls
        .iter()
        .find_map(|&did| match parsed.arena.decl(did) {
            Some(Decl::Function { name, .. }) if *name == dead_sym => resolved.decl_def(did),
            _ => None,
        })
        .ok_or("missing dead_ret def")?;
    let dead_ty = typed.def_type(dead_def).ok_or("missing def_type")?;
    let ret_ty = match typed.arena.get(dead_ty) {
        Some(TypeNode::Fn { ret, .. }) => *ret,
        other => return Err(format!("expected Fn type, got {other:?}").into()),
    };
    assert_eq!(
        is_subtype(&typed.arena, ret_ty, typed.arena.int_ty),
        Ok(true)
    );

    let run_src = "\
f(c: bool) -> int = { g: bool -> int = (b: bool) -> { if b { return 7; }; 9 }; g(c) };
main() -> int = f(true) + f(false);
";
    assert_eq!(eval_main(run_src)?, Value::Int(Int::from(16)));
    Ok(())
}

#[test]
fn c4_04_destructuring_top_level_wildcards_and_unions() -> TestRes {
    let bad_top = "\
m = Map((1, (10, 20)));
a, b = m[0];
c, d = 42;
e, f, g = (1, 2);
_, _ = 99;
";
    let mut i1 = Interner::new();
    let (_, _, t1) = check_module_source(FileId(0), bad_top, &mut i1);
    let diags = t1.diags.as_slice();
    assert!(
        diags.iter().any(|d| d.code == E_UNHANDLED_FAILURE),
        "{diags:?}"
    );
    assert!(
        diags.iter().filter(|d| d.code == E_TYPE_MISMATCH).count() >= 3,
        "{diags:?}"
    );

    let fallible = "f(m: Map(int, (int, int))) -> int = { a, b = m[0]; a + b };";
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), fallible, &mut i2);
    assert_eq!(t2.diags.as_slice().len(), 1, "{:?}", t2.diags.as_slice());
    assert_eq!(t2.diags.as_slice()[0].code, E_UNHANDLED_FAILURE);

    let valid = "\
pick(c: bool) -> int = {
    a, _ = (10, 20);
    x, y = if c { (1, 2) } else { (3, 4) };
    a + x + y
};
nested_atom(c: bool) -> int | #err = {
    t: (int | #err, Utf8String) | (int, Utf8String) = if c { (#err, \"a\") } else { (5, \"b\") };
    v, _ = t;
    v
};
main() -> int = pick(true) + pick(false);
";
    let mut i3 = Interner::new();
    let (_, _, t3) = check_module_source(FileId(0), valid, &mut i3);
    assert!(
        !t3.has_errors(),
        "unexpected errors: {:?}",
        t3.diags.as_slice()
    );
    assert_eq!(eval_main(valid)?, Value::Int(Int::from(30)));
    Ok(())
}

#[test]
fn c4_12_block_local_decls_checking_closures_and_elaboration() -> TestRes {
    let src_valid = "\
struct S { v: int }
run_all(n: int) -> int = {
    local a = 1;
    local b: int = 2;
    local c, d = (3, 4);
    type Pair = (int, int);
    struct LocalBox { x: int = 1 }
    sig: int -> int;
    @note 1 + 2;
    @ensure(true);
    @ensure(x >= 0)
    @invariant(true)
    @custom
    add_cap(x: int = 5) -> int = x + a + b + c + d test { 1 -> 11 }
    unann_ret(flag: bool) = { if flag { return 10; }; 20 };
    fact(k: int) -> int = if k <= 1 { 1 } else { k * fact(k - 1) };
    p: Pair = (add_cap(n), unann_ret(true));
    p0, p1 = p;
    lb = LocalBox(x: 2);
    p0 + p1 + lb.x + fact(5)
};
closure_captures_local_decls(outer: int) -> int = {
    f: int -> int = (y: int) -> {
        local k = outer + y;
        @note k + 1;
        helper(z: int = outer) -> int = k + z;
        type T = int;
        helper(1)
    };
    f(2)
};
";
    let mut i1 = Interner::new();
    let (p1, _, t1) = check_module_source(FileId(0), src_valid, &mut i1);
    assert!(p1.errors.is_empty(), "parse errors: {:?}", p1.errors);
    assert!(
        !t1.has_errors(),
        "unexpected errors: {:?}",
        t1.diags.as_slice()
    );

    let elab_src = "\
fact_local(n: int) -> int = {
    local base = 1;
    local p, q = (2, 3);
    @note base + p;
    @ensure(true);
    type MyInt = int;
    add_outer(x: MyInt) -> int = x + base + p + q;
    fact(k: int) -> int = if k <= 1 { 1 } else { k * fact(k - 1) };
    add_outer(n) + fact(n)
};
nested_closure(outer: int) -> int = {
    f: int -> int = (y: int) -> {
        local k = outer + y;
        @note k + 1;
        type T = int;
        helper(z: int = outer) -> int = k + z;
        helper(10)
    };
    f(3)
};
main() -> int = fact_local(5) + nested_closure(4);
";
    assert_eq!(eval_main(elab_src)?, Value::Int(Int::from(148)));

    let src_bad = "\
struct S { v: int };
bad_locals(m: Map(int, int)) -> int = {
    bad_def(x: int = \"no\") -> int = x;
    @checked
    bad_checked() = m[0];
    @ensure(42)
    bad_pred(x: int) -> int = x;
    @ensure
    missing_pred(x: int) -> int = x;
    S.bad_meth(x: int) -> int = \"wrong\";
    @note out <- 1;
    import unknown_mod;
    0
};
";
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), src_bad, &mut i2);
    let d2 = t2.diags.as_slice();
    for code in [
        E_UNHANDLED_FAILURE,
        E_CONTRACT_NOT_BOOL,
        E_TYPE_MISMATCH,
        E_RETURN_TYPE_MISMATCH,
    ] {
        assert!(d2.iter().any(|d| d.code == code), "missing {code}: {d2:?}");
    }

    let cap_rec =
        "f(a: int) -> int = { rec(n: int) -> int = if n <= 0 { a } else { rec(n - 1) }; rec(2) };";
    let mut i3 = Interner::new();
    let err_cap = elaborate_module_source(FileId(0), cap_rec, &mut i3);
    assert!(matches!(
        err_cap,
        Err(ElabError::UnsupportedExpr {
            kind: "capturing recursive local function",
            ..
        })
    ));

    let local_meth = "struct S { a: int } f() -> int = { S.m(x: int) -> int = this.a + x; 0 };";
    let mut i4 = Interner::new();
    let err_meth = elaborate_module_source(FileId(0), local_meth, &mut i4);
    assert!(matches!(
        err_meth,
        Err(ElabError::UnsupportedExpr {
            kind: "block-local method declaration",
            ..
        })
    ));

    let push_src = "f() -> int = { @note out <- 1; 0 };";
    let mut i5 = Interner::new();
    let _ = elaborate_module_source(FileId(0), push_src, &mut i5);
    Ok(())
}

#[test]
fn a4_20_constraints_and_collection_unions_plus_cone_walk() -> TestRes {
    let src_diags = "\
g(a: int) -> int = a;
ov(a: int) -> int = a;
ov(a: bool) -> int = 0;
test_all(x: int[0..=10]) -> int = {
    _ = g(\"bad\");
    _ = g(1, 2);
    _ = x(1);
    _ = ov(\"neither\");
    _ = if x { 1 } else { 2 };
    _ = Map(42);
    _ = Bytes(\"no\");
    _ = [1, 2][\"idx\"];
    _ = \"k\" in [1, 2];
    0
};
";
    let mut i1 = Interner::new();
    let (_, _, t1) = check_module_source(FileId(0), src_diags, &mut i1);
    let d1 = t1.diags.as_slice();
    for code in [E_TYPE_MISMATCH, E_ARITY_MISMATCH, E_NO_MATCHING_OVERLOAD] {
        assert!(
            d1.iter()
                .any(|d| d.code == code && !d.active_constraints.is_empty()),
            "missing active_constraints on {code}: {d1:?}"
        );
    }

    let src_unions = "\
map_union(c: bool) -> Map(int, Utf8String) = Map(if c { (1, \"a\") } else { (2, \"b\") });
map_bubble(m: Map(int, (int, Utf8String))) -> Map(int, Utf8String) | #notFound = Map(m[0]);
concat_both(c: bool) -> int = {
    a = (if c { [1] } else { [2, 3] }) ++ [4];
    b = [0] ++ (if c { [1] } else { [2, 3] });
    a.len() + b.len()
};
";
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), src_unions, &mut i2);
    assert!(
        !t2.has_errors(),
        "unexpected errors: {:?}",
        t2.diags.as_slice()
    );

    let bad_concat = "f(c: bool) -> any = (if c { [1] } else { 42 }) ++ [4];";
    let mut i3 = Interner::new();
    let (_, _, t3) = check_module_source(FileId(0), bad_concat, &mut i3);
    assert!(
        t3.has_errors(),
        "union containing non-array must reject `++`"
    );

    let cone_src = "\
k = 1;
f(m: Map(int, int)) -> int = {
    @note local z = k;
    type T = int;
    g(x: int = k) -> int = x;
    _ = m[k] else #notFound -> k;
    ;
    z
};
";
    let mut i4 = Interner::new();
    let parsed = parse_module(FileId(0), cone_src, &mut i4);
    let pre4 = PreludeConfig::standard(&mut i4);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &i4, &pre4);
    let k_def = resolved.decl_def(parsed.top_decls[0]).ok_or("k_def")?;
    let body = find_decl_expr(&parsed.arena, &parsed.top_decls, 1).ok_or("body")?;
    let mut barrier = PendingPeBarrier::new();
    barrier.block_def(k_def);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &i4,
        source: Some(cone_src),
    };
    let demands = find_pending_barriers(&inputs, &barrier, body);
    assert!(
        demands.len() >= 3,
        "expected >=3 demands, got {}",
        demands.len()
    );

    let cond_src = "f(x: int[0..=5]) -> int = if x { 1 } else { 2 };";
    let mut i5 = Interner::new();
    let p5 = parse_module(FileId(0), cond_src, &mut i5);
    let pre5 = PreludeConfig::standard(&mut i5);
    let r5 = resolve_unit(&p5.arena, &p5.top_decls, &i5, &pre5);
    let body5 = find_decl_expr(&p5.arena, &p5.top_decls, 0).ok_or("body5")?;
    let mut env5 = TypeEnv::new(&r5, &mut i5);
    let p0 = match p5.arena.decl(p5.top_decls[0]) {
        Some(Decl::Function { params, .. }) => params.first().ok_or("missing param")?,
        _ => return Err("expected Function decl".into()),
    };
    let x_def = env5.binder_def(p0.name, p0.span).ok_or("missing x_def")?;
    let rty = env5.arena.int_singleton(Int::from(5));
    let int_ty = env5.arena.int_ty;
    env5.set_def_type(x_def, int_ty);
    env5.bind_scope_sym(p0.name, x_def);
    env5.set_narrowed(x_def, rty);
    let inputs5 = CheckInputs {
        ast: &p5.arena,
        resolved: &r5,
        interner: &i5,
        source: Some(cond_src),
    };
    let _ = check_guard_frontier(
        &mut env5,
        &inputs5,
        &KnownFacts::new(),
        &PendingPeBarrier::new(),
        body5,
    );
    assert!(
        env5.diags.iter().any(|d| !d.active_constraints.is_empty()),
        "expected active_constraints on cone guard diag: {:?}",
        env5.diags
    );
    Ok(())
}

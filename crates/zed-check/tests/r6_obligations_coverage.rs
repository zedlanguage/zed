//! Targeted AST, surface-evaluator, `callLocation`, and `@deprecated`
//! branch-coverage tests for `zed_check::obligations`.

#![forbid(unsafe_code)]

use zed_check::obligations::{
    CheckBuildPolicy, SurfaceGrade, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

fn parse_ok(
    src: &str,
) -> (
    zed_syntax::ast::AstArena,
    Vec<zed_syntax::ast::DeclId>,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (parsed.arena, parsed.top_decls, interner)
}

#[test]
fn obligations_call_loc_hash_and_walk_ast_variants() {
    let base_src = r#"
top_bind = 42;
top_dp[i in 0..<3] = i with top_dp[0] = 0;

struct Boxed { v: int = 0 }

Boxed.read_self(x: int) -> int = {
    r = { a: 1, b: 2 };
    s = { 1, 2, 3 };
    m = { "k" -> 1, "m" -> 2 };
    t = (1, 2, 3);
    arr = [1, 2, 3];
    q = 1/2;
    fl = 1.5;
    st = "hi ${x}";
    at = #ok;
    bo = true;
    u = -x;
    f1 = r.a;
    f2 = r?.b;
    f3 = r::tag;
    ix = arr[0];
    wf = r with facet(x);
    wu = r with { a = x };
    rg = 0..<10;
    pb = true &&& false;
    is_t = x is int;
    opf = (+);
    inf = x ~plus~ 1;
    mc = arr.len();
    mm = arr*.push(1);
    el = (#err else #err -> 0);
    lam = (z: int = 1) -> z + 1;
    lp = loop step {
        initial k: int = 0;
        initial fb::frames[0].v = 1;
        initial idp[j in 0..<2] = j;
        while k < 1;
        dp[p in 0..<2] = p with dp[0] = 0;
        log[0] <- 1;
        out_sink[0] <- 2;
        break;
    };
    fr = for i in 0..<2 where i >= 0 { i };
    fr_wild = for _ in 0..<2 { 1 };
    rg_open = 0..;
    mt = match x {
        (n is int) where n > 0 -> n,
        (a, b) -> a + b,
        #tag(p, f: v, g:) -> p + v + g,
        Boxed(v: z, w:) -> z + w,
        { a: k, b: } -> k + b,
        [h, ..rest] -> h,
        (1 | 2) -> 9,
        _ -> 0,
    };
    @log x;
    helper_var = 3;
    @diagnostic
    nested_diag(loc: int = callLocation) -> int = {
        log(loc);
        1
    };
    @memoized
    nested_memo(p: int) -> int = p;
    nested_bind = 5;
    out_push[0] <- 9;
    if x > 0 {
        return this.v + mt + lp + fr + fr_wild + f1 + f2 + f3 + ix + u + mc + mm + el + lam(1) + helper_var;
    } else {
        0
    }
};

pure_hash_extra(x: int, loc: int = callLocation) -> int = {
    t = loc;
    r = { t: };
    log(loc);
    normal_call(x, loc);
    out_p[0] <- x;
    if x > 0 { return x; };
    x + 1
};

@diagnostic
diag_valid(loc: int = callLocation) -> int = {
    log(loc);
    @log loc;
    r = { callLocation: };
    log(callLocation:);
    log_stream[0] <- loc;
    loc
};

@memoized
memo_bad(a: int = callLocation) -> int = {
    x = a;
    log(x);
    0
};

pure_nested_bad(a: int) -> int = {
    r = { callLocation: };
    _ = log(callLocation:);
    _ = (x: int = callLocation) -> x;
    a
};
"#;
    let (ast, decls, interner) = parse_ok(base_src);
    let rep = check_unit_obligations(
        &ast,
        &decls,
        &interner,
        Some(base_src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep.call_location_uses_valid >= 1);
    assert!(!rep.call_location_violations.is_empty());
    let _digest_all = semantic_ast_digest_erasing_call_location(&ast, &decls, &interner);

    let src_a = r#"
@diagnostic
f(x: int, loc: int = callLocation) -> int = {
    t = loc;
    log(loc);
    x + 1
};
g(x: int) -> int = {
    y = x * 2;
    y + 1
};
"#;
    let src_b = r#"
@diagnostic
f(x: int, loc: int = callLocation) -> int = {
    x + 1
};
g(x: int) -> int = {
    y = x * 2;
    y + 1
};
"#;
    let (a1, d1, i1) = parse_ok(src_a);
    let (a2, d2, i2) = parse_ok(src_b);
    assert_eq!(
        semantic_ast_digest_erasing_call_location(&a1, &d1, &i1),
        semantic_ast_digest_erasing_call_location(&a2, &d2, &i2),
    );
}

#[test]
fn obligations_deprecated_and_repair_all_paths() {
    let src = r#"
@deprecated(use: "new_fn")
old_fn(x: int) -> int = x;

@deprecated(use: new_fn)
old_name_rep(x: int) -> int = x;

@deprecated(use: "if")
old_kw_rep(x: int) -> int = x;

@deprecated(use: "1bad")
old_digit_rep(x: int) -> int = x;

@deprecated(use: "a-b")
old_dash_rep(x: int) -> int = x;

@deprecated(use: "")
old_empty_rep(x: int) -> int = x;

@deprecated(use: "NewBox")
struct OldBox { v: int = 0 }

@deprecated(use: "NewAlias")
type OldAlias = int;

@deprecated(use: "new_val")
old_val = 7;

@deprecated(use: "new_op")
old_op(a: int, b: int) -> int = a + b;

@deprecated(use: 123)
old_int_rep(x: int) -> int = x;

@deprecated("no use label")
old_no_use(x: int) -> int = x;

@deprecated(use: "x")
_ = 1;

@deprecated(use: "x")
(1 + 1);

new_fn(x: int) -> int = x;
new_val = 8;

top_dp[i in 0..<2] = old_fn(i) with top_dp[0] = old_fn(0);

struct Holder { x: int = 0 }

caller(x: int) -> int = {
    a = old_fn(x);
    b = old_name_rep(x);
    c = old_kw_rep(x);
    d = old_digit_rep(x);
    e = old_dash_rep(x);
    f = old_empty_rep(x);
    inf = x ~old_op~ 1;
    inf2 = x ~other_op~ 1;
    mc = x.old_fn(1);
    mc2 = x.other_m(1);
    lam = (z: int = old_fn(1)) -> old_fn(z);
    lam2 = (z: int) -> z;
    an = @log old_fn(x);
    mp = { old_fn(1) -> old_fn(2) };
    rc = { k: old_fn(1), x: };
    iff = if old_fn(x) > 0 { old_fn(1) } else { old_fn(2) };
    el = (old_fn(x) else #e -> old_fn(0));
    rg = old_fn(0)..<old_fn(2);
    rg2 = old_fn(0)..;
    si = "v=${old_fn(x)}";
    wu = rc with { k = old_fn(3) };
    wf = rc with facet(old_fn(4), x:);
    mt = match x {
        (n is int) where old_fn(n) > 0 -> n,
        (p, q) -> p + q,
        #tag(u, f: v, g:) -> u + v + g,
        Holder(x: h, y:) -> h + y,
        { k: z, m: } -> z + m,
        [hd, ..rest] -> hd,
        [only] -> only,
        (1 | 2) -> 0,
        _ -> old_fn(9),
    };
    lp = loop step {
        initial k: int = old_fn(0);
        initial fb::frames[old_fn(0)].v = old_fn(1);
        initial idp[j in 0..<old_fn(2)] = old_fn(j);
        while old_fn(k) < 1;
        until old_fn(k) > 5;
        old_fn(k);
        out[old_fn(0)] <- old_fn(1);
        dp[p in 0..<old_fn(2)] = old_fn(p) with dp[old_fn(0)] = old_fn(0);
        break;
    };
    fr = for i in 0..<old_fn(2) where old_fn(i) >= 0 { old_fn(i) };
    fr2 = for _ in 0..<2 { 1 };
    pun = new_fn(old_val:);
    pun2 = new_fn(x:);
    @log
    nested_bind = old_fn(1);
    nested_fn(old_fn: int) -> int = {
        old_fn = 2;
        old_fn
    };
    if x > 10 {
        return old_fn(x);
    };
    a + b + c + d + e + f + inf + inf2 + mc + mc2 + lam(1) + lam2(1) + an + iff + el + mt + lp + fr + fr2 + pun + pun2 + old_int_rep(1) + old_no_use(1)
};
"#;
    let (ast, decls, interner) = parse_ok(src);
    let rep_with_src = check_unit_obligations(
        &ast,
        &decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep_with_src.deprecated_sites.len() >= 10);
    assert!(
        rep_with_src
            .deprecated_sites
            .iter()
            .any(|s| s.repair.is_some())
    );
    assert!(
        rep_with_src
            .deprecated_sites
            .iter()
            .any(|s| s.repair.is_none())
    );

    let rep_no_src =
        check_unit_obligations(&ast, &decls, &interner, None, CheckBuildPolicy::DEFAULT);
    assert_eq!(
        rep_no_src.deprecated_sites.len(),
        rep_with_src.deprecated_sites.len()
    );
    assert!(
        rep_no_src
            .deprecated_sites
            .iter()
            .all(|s| s.repair.is_none())
    );
}

#[test]
fn obligations_surface_eval_poly_wf_and_check_all_paths() {
    let src = r#"
@law(1 == 1)
law_arg_bind = 0;

@invariant(true)
fn_with_inv(x: int) -> int = {
    @assume @ensure(x + 0 == x) (x + 1)
};

@law
ground_false() -> bool = 1 == 2;

@law
ground_ops() -> bool =
    (-5 + 2 + 3 == 0)
    && (5 - 2 == 3)
    && (2 * 3 == 6)
    && (7 div 2 == 3)
    && (7 mod 2 == 1)
    && (1 < 2)
    && (2 <= 2)
    && (3 > 2)
    && (2 >= 2)
    && (1 != 2)
    && (false || true)
    && true.implies(true)
    && ((1 else #e -> 0) == 1)
    && (#e else _ -> true);

@law
ground_unhandled_atom() -> bool = (#a else #b -> true);

@law
ground_mismatches() -> bool = (1 == true);

@law
gm_and_lhs() -> bool = 1 && true;

@law
gm_or_lhs() -> bool = 1 || true;

@law
gm_imp_lhs() -> bool = 1.implies(true);

@law
gm_and_rhs() -> bool = true && 1;

@law
gm_or_rhs() -> bool = false || 1;

@law
gm_imp_rhs() -> bool = true.implies(1);

@law
gm_add_ty() -> bool = (1 + true) == 1;

@law
gm_neg_ty() -> bool = (-true) == 1;

@law
gm_else_miss() -> bool = ((#a else #b -> 1) else #a -> true);

@law
gm_pow() -> bool = (2 ^ 3) == 8;

@law
ground_annot() -> bool = (@log 1) == 1;

@law
non_cmp_bin(x: int) -> bool = x != x + 1;

@associative
bool_or_rev(a: bool, b: bool) -> bool = b || a;

@associative
min_rev(a: int, b: int) -> int = min(b, a);

@law
open_bool_prop(a: bool) -> bool = a == a.foo();

@law
eq_bool_lit(x: int) -> bool = ((x + 1 == x + 1) && true) == ((x + 1 == x + 1) && true);

@law
poly_fail_neg(x: int) -> bool = (-x.foo()) == 0;

@law
poly_fail_add(x: int) -> bool = (1 + x.foo()) == 0;

@law
poly_fail_sub(x: int) -> bool = (1 - x.foo()) == 0;

@law
poly_fail_mul(x: int) -> bool = (1 * x.foo()) == 0;

@law
eq_unary_nonpoly(x: int) -> bool = (-x.foo()) == (-x.foo());

@law
eq_annot_l(x: int) -> bool = (@log x.foo()) == x.foo();

@law
eq_annot_r(x: int) -> bool = x.foo() == (@log x.foo());

@law
poly_add_cancel(x: int) -> bool = (x + 1) + (-x + 2) == 3;

@law
poly_zero_samples(x: int) -> bool = x * (x - 1) * (x - 2) * (x + 1) == 0;

@law
tuple_param_ty(p: (int, int)) -> bool = p == p;

@associative
const_body_alg(a: int, b: int) -> int = 42;

@exhaustive
exh_block_wrap(b: bool) -> int {
    match b {
        true -> 1,
        false -> 0,
    }
}

@law
poly_mul_cancel(x: int) -> bool = (x + 1) * (x - 1) == x * x - 1;

@law
poly_underscores(x: int) -> bool = x + -1_000 == x - 1000;

@law
poly_non_poly(x: int) -> bool = x.foo() == 1;

@law
interval_le(x: u8) -> bool = x <= 255;

@law
interval_gt(x: u8) -> bool = x > -1;

@idempotent
proj_int(a: int, b: int) -> int = a;

@idempotent
proj_float(a: f64, b: f64) -> f64 = a;

@commutative
proj_comm(a: int, b: int) -> int = a;

@associative
bool_and(a: bool, b: bool) -> bool = a && b;

@associative
unary_bad_arity(a: int) -> int = a;

@associative
wrapped_add(a: int, b: int) -> int = @log a + b;

@associative
wrapped_block_add(a: int, b: int) -> int { a + b }

@idempotent
mul_not_idem(a: int, b: int) -> int = a * b;

@associative
sub_not_assoc(a: int, b: int) -> int = a - b;

@idempotent
sub_not_idem(a: int, b: int) -> int = a - b;

@commutative
eq_open(a: int, b: int) -> bool = a == b;

@exhaustive
exh_non_match(b: bool) -> int = 1;

@exhaustive
exh_or_bool(b: bool) -> int = match b {
    (true | false) -> 1,
};

@exhaustive
exh_mixed_pats(x: int) -> int = match x {
    true -> 1,
    false -> 0,
    0 -> 2,
};

@law
wf_all_subtrees(x: int, y: int) -> bool = {
    a = if 0 != x && 1 <= y { x div x + y div y } else { 0 };
    r = { k: 1, x: };
    rg = 0..<10;
    rg_open = 0..;
    inf = x ~plus~ y;
    mc_pun = x.m(y:);
    wf = r with facet(x, y:);
    wu = r with { k = x };
    st = { 1, 2 };
    mp = { 1 -> 2 };
    si = "x=${x}";
    lm = (z: int = 1) -> z;
    fr = for i in 0..<2 where i >= 0 { i };
    fr2 = for i in 0..<2 { i };
    pb = true &&& true;
    lp = loop {
        initial k: int = 0;
        initial idp[j in 0..<2] = j;
        initial fb::frames[0].v = 1;
        while k < 1;
        out[0] <- 1;
        dp[p in 0..<2] = p with dp[0] = 0;
        if k > 5 { return true; };
        break;
    };
    @log
    nested_bind = 1;
    nested_fn(z: int) -> int = z;
    nested_dp[i in 0..<2] = i;
    type LocalT = int;
    mt = match x {
        (#a | #b) -> true,
        _ -> true,
    };
    unused = (a, rg, rg_open, inf, mc_pun, wf, wu, st, mp, si, lm, fr, fr2, pb, lp);
    mt && (#e else _ -> true)
};
"#;
    let (ast, decls, interner) = parse_ok(src);
    let rep = check_unit_obligations(
        &ast,
        &decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );

    let find = |needle: &str| rep.obligations.iter().find(|o| o.name.contains(needle));
    assert!(find("ground_false").is_some_and(|o| o.refuted));
    assert!(find("ground_ops").is_some_and(|o| o.grade.is_proof_grade()));
    assert!(find("poly_mul_cancel").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("poly_underscores").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("interval_le").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("interval_gt").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("proj_int").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("proj_float").is_some_and(|o| !o.grade.is_proof_grade()));
    assert!(find("proj_comm").is_some_and(|o| !o.grade.is_proof_grade()));
    assert!(find("bool_and").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("wrapped_add").is_some_and(|o| o.grade == SurfaceGrade::Proved));
    assert!(find("mul_not_idem").is_some_and(|o| o.refuted));
    assert!(find("sub_not_assoc").is_some_and(|o| o.refuted));
    assert!(find("sub_not_idem").is_some_and(|o| o.refuted));
    assert!(find("exh_non_match").is_some_and(|o| !o.grade.is_proof_grade() && !o.refuted));
    assert!(find("exh_or_bool").is_some_and(|o| o.grade == SurfaceGrade::CheckedExhaustive));
    assert!(find("exh_mixed_pats").is_some_and(|o| !o.grade.is_proof_grade() && !o.refuted));
}

#[test]
fn obligations_top_level_decl_expr_and_poly_blowup() {
    let src = r#"
@law
poly_huge(a: int, b: int, c: int, d: int, e: int, f: int) -> bool =
    (a + b + c + d + e + f + 1) * (a + b + c + d + e + f + 2) * (a + b + c + d + e + f + 3) * (a + b + c + d + e + f + 4) * (a + b + c + d + e + f + 5) == 0;

@law(1 == 1)
(2 + 2 == 4);
"#;
    let (ast, decls, interner) = parse_ok(src);
    let rep = check_unit_obligations(
        &ast,
        &decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep.obligations.iter().any(|o| o.name.contains("poly_huge")));
}

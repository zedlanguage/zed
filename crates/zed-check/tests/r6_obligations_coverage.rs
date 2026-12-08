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
    local r = { a: 1, b: 2 };
    local s = { 1, 2, 3 };
    local m = { "k" -> 1, "m" -> 2 };
    local t = (1, 2, 3);
    local arr = [1, 2, 3];
    local q = 1/2;
    local fl = 1.5;
    local st = "hi ${x}";
    local at = #ok;
    local bo = true;
    local u = -x;
    local f1 = r.a;
    local f2 = r?.b;
    local f3 = r::tag;
    local ix = arr[0];
    local wf = r with facet(x);
    local wu = r with { a = x };
    local rg = 0..<10;
    local pb = true &&& false;
    local is_t = x is int;
    local opf = (+);
    local inf = x ~plus~ 1;
    local mc = arr.len();
    local mm = arr*.push(1);
    local el = (#err else #err -> 0);
    local lam = (z: int = 1) -> z + 1;
    local lp = loop step {
        initial k: int = 0;
        initial fb::frames[0].v = 1;
        initial idp[j in 0..<2] = j;
        while k < 1;
        dp[p in 0..<2] = p with dp[0] = 0;
        log[0] <- 1;
        out_sink[0] <- 2;
        break;
    };
    local fr = for i in 0..<2 where i >= 0 { i };
    local fr_wild = for _ in 0..<2 { 1 };
    local rg_open = 0..;
    local mt = match x {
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
    local helper_var = 3;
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
    local t = loc;
    local r = { t: };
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
    local r = { callLocation: };
    log(callLocation:);
    log_stream[0] <- loc;
    loc
};

@memoized
memo_bad(a: int = callLocation) -> int = {
    local x = a;
    log(x);
    0
};

pure_nested_bad(a: int) -> int = {
    local r = { callLocation: };
    local _ = log(callLocation:);
    local _ = (x: int = callLocation) -> x;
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
    local t = loc;
    log(loc);
    x + 1
};
g(x: int) -> int = {
    local y = x * 2;
    y + 1
};
"#;
    let src_b = r#"
@diagnostic
f(x: int, loc: int = callLocation) -> int = {
    x + 1
};
g(x: int) -> int = {
    local y = x * 2;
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
    local a = old_fn(x);
    local b = old_name_rep(x);
    local c = old_kw_rep(x);
    local d = old_digit_rep(x);
    local e = old_dash_rep(x);
    local f = old_empty_rep(x);
    local inf = x ~old_op~ 1;
    local inf2 = x ~other_op~ 1;
    local mc = x.old_fn(1);
    local mc2 = x.other_m(1);
    local lam = (z: int = old_fn(1)) -> old_fn(z);
    local lam2 = (z: int) -> z;
    local an = @log old_fn(x);
    local mp = { old_fn(1) -> old_fn(2) };
    local rc = { k: old_fn(1), x: };
    local iff = if old_fn(x) > 0 { old_fn(1) } else { old_fn(2) };
    local el = (old_fn(x) else #e -> old_fn(0));
    local rg = old_fn(0)..<old_fn(2);
    local rg2 = old_fn(0)..;
    local si = "v=${old_fn(x)}";
    local wu = rc with { k = old_fn(3) };
    local wf = rc with facet(old_fn(4), x:);
    local mt = match x {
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
    local lp = loop step {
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
    local fr = for i in 0..<old_fn(2) where old_fn(i) >= 0 { old_fn(i) };
    local fr2 = for _ in 0..<2 { 1 };
    local pun = new_fn(old_val:);
    local pun2 = new_fn(x:);
    @log
    nested_bind = old_fn(1);
    nested_fn(old_fn: int) -> int = {
        local old_fn = 2;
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
    local a = if 0 != x && 1 <= y { x div x + y div y } else { 0 };
    local r = { k: 1, x: };
    local rg = 0..<10;
    local rg_open = 0..;
    local inf = x ~plus~ y;
    local mc_pun = x.m(y:);
    local wf = r with facet(x, y:);
    local wu = r with { k = x };
    local st = { 1, 2 };
    local mp = { 1 -> 2 };
    local si = "x=${x}";
    local lm = (z: int = 1) -> z;
    local fr = for i in 0..<2 where i >= 0 { i };
    local fr2 = for i in 0..<2 { i };
    local pb = true &&& true;
    local lp = loop {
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
    local mt = match x {
        (#a | #b) -> true,
        _ -> true,
    };
    local unused = (a, rg, rg_open, inf, mc_pun, wf, wu, st, mp, si, lm, fr, fr2, pb, lp);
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

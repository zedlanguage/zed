//! Adversarial soundness regressions for `R6-R1-T3` (`U5`, `U7`, `U8`).
//!
//! Each test proves the exact counterexample fails closed under the fix and
//! preserves positive duals with zero false positives.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::cost_check::{CostCheckConfig, E_COST_CLAIM_EXCEEDED, check_unit_cost_plan};
use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::obligations::{
    CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_check::standard_prelude_with_collections;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn u5_self_recursion_amplifying_non_decreasing_param_fails_closed() -> TestRes {
    let src = r#"
@cost(O(m))
linear_loop(m: int) -> int = loop {
    initial i = 0;
    while i < m;
    i' = i + 1;
};

@cost(work: O(n * m))
blowup_mul(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { blowup_mul(n - 1, m * 2) };

@cost(work: O(n * m))
blowup_add(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { blowup_add(n - 1, m + 1) };

@cost(work: O(n * m))
blowup_swap(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { blowup_swap(n - 1, n) };

@cost(work: O(n * m))
blowup_shadow(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { local m = m * 2; blowup_shadow(n - 1, m) };

@cost(work: O(n * xs::len))
blowup_coll(n: int, xs: [int]) -> int =
    if n <= 0 { xs.map((x: int) -> x + 1).count() }
    else { blowup_coll(n - 1, xs.map((x: int) -> x)) };

@cost(atMost(2 * n * m))
const_exceeds_atmost(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { const_exceeds_atmost(n - 1, 1000) };

@cost(work: O(n * m))
ok_unchanged(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { ok_unchanged(n - 1, m) };

@cost(work: O(n * m))
ok_dec_both(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { ok_dec_both(n - 1, m - 1) };

@cost(work: O(n * m))
ok_halve_other(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { ok_halve_other(n - 1, m / 2) };

@cost(work: O(n * m))
ok_shr_other(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { ok_shr_other(n - 1, shr(m, 1)) };

@cost(work: O(n * m))
ok_const_other(n: int, m: int) -> int =
    if n <= 0 { linear_loop(m) } else { ok_const_other(n - 1, 5) };

@cost(work: O(n))
ok_tail_accum(n: int, acc: int) -> int =
    if n <= 0 { acc } else { ok_tail_accum(n - 1, acc + n) };

@cost(work: O(n * xs::len))
ok_coll_unchanged(n: int, xs: [int]) -> int =
    if n <= 0 { xs.map((x: int) -> x + 1).count() }
    else { ok_coll_unchanged(n - 1, xs) };
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );

    for bad in [
        "blowup_mul",
        "blowup_add",
        "blowup_swap",
        "blowup_shadow",
        "blowup_coll",
    ] {
        let f = rep.get_fn(bad).ok_or_else(|| format!("missing `{bad}`"))?;
        assert!(
            f.facets.cost_with_multipliers.is_unbounded(),
            "`{bad}` MUST fail closed to Unbounded, got {:?}",
            f.facets.cost_with_multipliers
        );
        assert!(
            rep.refusals.iter().any(|r| {
                r.code() == E_COST_CLAIM_EXCEEDED && r.to_diag().headline.contains(bad)
            }),
            "`{bad}` must emit E_COST_CLAIM_EXCEEDED, refusals: {:?}",
            rep.refusals
        );
    }

    assert!(
        rep.refusals.iter().any(|r| {
            r.code() == E_COST_CLAIM_EXCEEDED
                && r.to_diag().headline.contains("const_exceeds_atmost")
        }),
        "`const_exceeds_atmost` must NOT satisfy atMost(2 * n * m), refusals: {:?}",
        rep.refusals
    );

    for ok_fn in [
        "ok_unchanged",
        "ok_dec_both",
        "ok_halve_other",
        "ok_shr_other",
        "ok_const_other",
        "ok_tail_accum",
        "ok_coll_unchanged",
    ] {
        let f = rep
            .get_fn(ok_fn)
            .ok_or_else(|| format!("missing `{ok_fn}`"))?;
        assert!(
            !f.facets.cost_with_multipliers.is_unbounded(),
            "`{ok_fn}` should derive bounded cost, got Unbounded"
        );
        assert!(
            !rep.refusals
                .iter()
                .any(|r| r.to_diag().headline.contains(ok_fn)),
            "unexpected refusal for `{ok_fn}`: {:?}",
            rep.refusals
        );
    }
    Ok(())
}

#[test]
fn u7_erased_receiver_bypass_and_transitive_impure_calls_fail_closed() -> TestRes {
    let src_bad = r#"
struct Other { ghost: int = 0, v: int = 0 }

@erased(ghost)
struct Secret { ghost: int = 1, v: int = 2 }

struct Wrap { inner: Secret }

struct ArrWrap { items: [Secret] }

leak_field(w: Wrap) -> int = w.inner.ghost;
leak_index(xs: [Secret]) -> int = xs[0].ghost;
leak_field_index(aw: ArrWrap) -> int = aw.items[0].ghost;
leak_match(s: Secret, k: int) -> int = (match k { 0 -> s, _ -> s }).ghost;
leak_else(s: Secret) -> int = (s else #err -> s else _ -> s).ghost;
leak_untyped_lambda(s: Secret) -> int = ((b) -> b.ghost)(s);
leak_mixed_if(flag: bool, s: Secret, o: Other) -> int = (if flag { s } else { o }).ghost;

impure_helper() -> int = { out <- 1; 0 };
transitive_impure() -> int = impure_helper();
read_env_helper() -> int = envVar("HOME");

@erased(g, g2)
struct S2 {
    g: int = impure_helper(),
    g2: int = transitive_impure(),
    v: int = 0,
}

@erased
bad_env_bind: int = read_env_helper();
"#;
    let mut interner = Interner::new();
    let parsed_bad = parse_module(FileId(0), src_bad, &mut interner);
    assert!(
        parsed_bad.errors.is_empty(),
        "parse errors: {:?}",
        parsed_bad.errors
    );
    let rep_bad = check_unit_erased(&parsed_bad.arena, &parsed_bad.top_decls, &interner);
    let rt_reads = rep_bad
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_RUNTIME_READ)
        .count();
    let impures = rep_bad
        .refusals
        .iter()
        .filter(|r| r.code() == E_ERASED_IMPURE_EXPR)
        .count();
    assert_eq!(
        rt_reads, 7,
        "expected all 7 uninferred/nested/index/match/else/lambda/mixed-if reads refused, got {:?}",
        rep_bad.refusals
    );
    assert_eq!(
        impures, 3,
        "expected all 3 direct/transitive/env impure helper calls refused, got {:?}",
        rep_bad.refusals
    );

    let src_ok = r#"
struct Other { ghost: int = 0, v: int = 0 }

@erased(ghost)
struct Secret { ghost: int = 1, v: int = 2 }

struct PlainWrap { inner: Other }

struct PlainArrWrap { items: [Other] }

ok_field(pw: PlainWrap) -> int = pw.inner.ghost;
ok_index(os: [Other]) -> int = os[0].ghost;
ok_field_index(paw: PlainArrWrap) -> int = paw.items[0].ghost;
ok_match(o: Other, k: int) -> int = (match k { 0 -> o, _ -> o }).ghost;
ok_else(o: Other) -> int = (o else #err -> o else _ -> o).ghost;
ok_mixed_non_erased(flag: bool, s: Secret, o: Other) -> int = (if flag { s } else { o }).v;

pure_helper(x: int) -> int = x + 1;

@erased(g)
struct PureSpec {
    g: int = pure_helper(7),
    v: int = 0,
}

@erased
ok_pure_bind: int = pure_helper(42);
"#;
    let parsed_ok = parse_module(FileId(1), src_ok, &mut interner);
    assert!(
        parsed_ok.errors.is_empty(),
        "parse errors: {:?}",
        parsed_ok.errors
    );
    let rep_ok = check_unit_erased(&parsed_ok.arena, &parsed_ok.top_decls, &interner);
    assert!(
        rep_ok.is_ok(),
        "unexpected false positives on valid U7 duals: {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn u8_call_location_shadowed_diagnostic_and_semantic_hash_erasure() -> TestRes {
    let mut interner = Interner::new();

    // 1. Shadowed top-level pure `trace` MUST NOT act as a diagnostic sink!
    let src_top_shadow = r#"
trace(x: int) -> int = x;
leak(loc: int = callLocation) -> int = trace(loc);
leak_method(loc: int = callLocation) -> int = loc.trace();
leak_infix(loc: int = callLocation) -> int = loc ~trace~ 1;
"#;
    let p_top = parse_module(FileId(0), src_top_shadow, &mut interner);
    assert!(p_top.errors.is_empty(), "parse errors: {:?}", p_top.errors);
    let r_top = check_unit_obligations(
        &p_top.arena,
        &p_top.top_decls,
        &interner,
        Some(src_top_shadow),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        r_top
            .diagnostics
            .iter()
            .filter(|d| d.code.0 == E_CALL_LOCATION_ESCAPE)
            .count(),
        3,
        "shadowed top-level `trace` must reject call, method, and infix escapes: {:?}",
        r_top.call_location_violations
    );

    // 2. Locally shadowed `trace` / `log` (param, local bind, nested pure fn) MUST reject escapes!
    let src_local_shadow = r#"
leak_param(trace: int -> int, loc: int = callLocation) -> int = trace(loc);
leak_local(loc: int = callLocation) -> int = {
    local log = (x: int) -> x;
    log(loc)
};
leak_nested_fn(loc: int = callLocation) -> int = {
    assert(x: int) -> int = x;
    assert(loc)
};
"#;
    let p_loc = parse_module(FileId(1), src_local_shadow, &mut interner);
    assert!(p_loc.errors.is_empty(), "parse errors: {:?}", p_loc.errors);
    let r_loc = check_unit_obligations(
        &p_loc.arena,
        &p_loc.top_decls,
        &interner,
        Some(src_local_shadow),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        r_loc
            .diagnostics
            .iter()
            .filter(|d| d.code.0 == E_CALL_LOCATION_ESCAPE)
            .count(),
        3,
        "locally shadowed diagnostic names must reject all 3 escapes: {:?}",
        r_loc.call_location_violations
    );

    // 3. Semantic hash MUST NOT erase calls to shadowed pure `trace(1)` vs `trace(2)`!
    let src_t1 = "trace(x: int) -> int = x + 1;\nf() -> int = trace(1);\n";
    let src_t2 = "trace(x: int) -> int = x + 1;\nf() -> int = trace(2);\n";
    let p_t1 = parse_module(FileId(2), src_t1, &mut interner);
    let p_t2 = parse_module(FileId(3), src_t2, &mut interner);
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&p_t1.arena, &p_t1.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_t2.arena, &p_t2.top_decls, &interner),
        "shadowed pure `trace(1)` and `trace(2)` MUST have distinct semantic digests"
    );

    // 4. Semantic hash MUST erase user-defined `@diagnostic` calls AND local `callLocation` aliases!
    let src_user_diag = r#"
@diagnostic
my_diag(pos: int) -> int = pos;

compute(x: int, site: int = callLocation) -> int = {
    local alias = site;
    local direct = callLocation;
    my_diag(alias);
    log(direct);
    helper(x, alias)
};
"#;
    let src_plain_helper = r#"
compute(x: int) -> int = helper(x);
"#;
    let p_ud = parse_module(FileId(4), src_user_diag, &mut interner);
    let p_pl = parse_module(FileId(5), src_plain_helper, &mut interner);
    assert!(p_ud.errors.is_empty(), "parse errors: {:?}", p_ud.errors);
    assert!(p_pl.errors.is_empty(), "parse errors: {:?}", p_pl.errors);
    assert_eq!(
        semantic_ast_digest_erasing_call_location(&p_ud.arena, &p_ud.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_pl.arena, &p_pl.top_decls, &interner),
        "user `@diagnostic` calls and local `callLocation` aliases must erase completely"
    );

    // 5. Local untainting: rebinding `local site = x + 1` vs `x + 2` MUST produce distinct hashes!
    let src_u1 = "f(x: int, site: int = callLocation) -> int = { local site = x + 1; site };\n";
    let src_u2 = "f(x: int, site: int = callLocation) -> int = { local site = x + 2; site };\n";
    let p_u1 = parse_module(FileId(6), src_u1, &mut interner);
    let p_u2 = parse_module(FileId(7), src_u2, &mut interner);
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&p_u1.arena, &p_u1.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_u2.arena, &p_u2.top_decls, &interner),
        "rebound untainted local `site` must remain semantically distinct"
    );
    Ok(())
}

#[test]
fn t3_coverage_purity_hash_and_demand_cone_commutes() -> TestRes {
    use zed_check::{CheckConfig, check_module_source_with_config};

    // 1. `erased/purity.rs`: wildcard top-level bind, cyclic transitive impurity,
    // and annotated block push `@after(a) out <- 1;` inside a helper called from `@erased`.
    let src_purity = r#"
_ = 1;
cycle_a(x: int) -> int = { cycle_b(x); x };
cycle_b(x: int) -> int = { cycle_a(x); print(x); x };
push_annot(out: int, x: int) -> int = {
    local a = x;
    @after(a) out <- x;
    0
};
@erased
bad_erased_annot_push(out: int, x: int) -> int = push_annot(out, x) + cycle_a(x);
"#;
    let mut interner = Interner::new();
    let p_pur = parse_module(FileId(10), src_purity, &mut interner);
    assert!(p_pur.errors.is_empty(), "parse errors: {:?}", p_pur.errors);
    let r_pur = check_unit_erased(&p_pur.arena, &p_pur.top_decls, &interner);
    let impure_hits = r_pur
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_IMPURE_EXPR)
        .count();
    assert!(
        impure_hits >= 2,
        "annotated push and cyclic impure helper must both be flagged as E_ERASED_IMPURE_EXPR (got {impure_hits}): {:?}",
        r_pur.refusals
    );

    // 2. `obligations/call_loc_hash.rs`: RatLit, Expr::Annotated, Decl::Bind,
    // InitTarget::Names, nested taint/local_diag shadow pop, and inline diagnostic call.
    let src_hash_a = r#"
f(x: int, site: int = callLocation) -> int = {
    @erased local alias = site;
    local s = loop {
        initial acc = callLocation;
        while false;
        acc' = acc;
    };
    local nested = {
        local alias = x + 1;
        @diagnostic trace(p: int) -> int = p;
        local inner = {
            local trace = (p: int) -> p + 1;
            trace(alias)
        };
        inner
    };
    local pair = (1r, { @inline x + 1 }, trace(callLocation));
    nested
};
"#;
    let src_hash_b = r#"
f(x: int, site: int = callLocation) -> int = {
    @erased local alias = site;
    local s = loop {
        initial acc = callLocation;
        while false;
        acc' = acc;
    };
    local nested = {
        local alias = x + 1;
        @diagnostic trace(p: int) -> int = p;
        local inner = {
            local trace = (p: int) -> p + 1;
            trace(alias)
        };
        inner
    };
    local pair = (2r, { @inline x + 1 }, trace(callLocation));
    nested
};
"#;
    let p_ha = parse_module(FileId(11), src_hash_a, &mut interner);
    let p_hb = parse_module(FileId(12), src_hash_b, &mut interner);
    assert!(p_ha.errors.is_empty(), "parse errors: {:?}", p_ha.errors);
    assert!(p_hb.errors.is_empty(), "parse errors: {:?}", p_hb.errors);
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&p_ha.arena, &p_ha.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_hb.arena, &p_hb.top_decls, &interner),
        "distinct rational literals `1r` vs `2r` must yield distinct semantic digests"
    );

    // 3. `effects/demand_cone_collect.rs`: parameter port with `with commutes(#all)` pushed
    // in a block + annotated statement (`FinishAnnotated`) so `schedule_push` exercises the
    // `port_commutes_by_name` facet closure.
    let src_cone = r#"
struct Sink { tag: int }

sink_push(out: Sink with push() with commutes(#all), x: int) -> int {
    local a = x + 1;
    @after(a) local b = a + 2;
    out <- a;
    out <- b;
    b
}
"#;
    let (parsed_cone, _, _) = check_module_source_with_config(
        FileId(13),
        src_cone,
        &mut interner,
        CheckConfig::default(),
    );
    assert!(
        parsed_cone.errors.is_empty(),
        "parse errors: {:?}",
        parsed_cone.errors
    );
    Ok(())
}

#[test]
fn t3_round2_p0_1_p0_2_and_p1_regressions() -> TestRes {
    // 1. P0-1: Non-empty Block, Match/Else/For binder shadowing, overloaded fn/method returns,
    // and shadowed local closure / nested fn must ALL fail closed on runtime `@erased` reads.
    let src_p0_1 = r#"
@erased(ghost)
struct Secret { val: int, ghost: int }

struct Other { ghost: int }

pick(x: Secret) -> Secret = x;
pick(x: Other) -> Other = x;

make_other(x: Other) -> Other = x;

Other.get(x: Secret) -> Secret = x;
Other.get(x: Other) -> Other = x;

leak_block(s: Secret) -> int {
    local x = { ghost: 0 };
    ({ local x = s; x }).ghost
}

leak_match_expr(s: Secret) -> int {
    local x = { ghost: 0 };
    (match s { x -> x }).ghost
}

leak_match_body(s: Secret) -> int {
    local x = { ghost: 0 };
    match s { x -> x.ghost }
}

leak_else_body(s: Secret) -> int {
    local x = { ghost: 0 };
    s else #err(x) -> x.ghost
}

leak_else_expr(s: Secret) -> int {
    local x = { ghost: 0 };
    (s else #err(x) -> x).ghost
}

leak_for_body(xs: [Secret]) -> [int] {
    local x = { ghost: 0 };
    for x in xs { x.ghost }
}

leak_overload(s: Secret) -> int = pick(s).ghost;

leak_method_overload(o: Other, s: Secret) -> int = o.get(s).ghost;

leak_shadow_closure(s: Secret) -> int {
    local make_other = (y: Secret) -> y;
    make_other(s).ghost
}

leak_shadow_nested_fn(s: Secret) -> int {
    make_other(y: Secret) -> Secret = y;
    make_other(s).ghost
}

leak_pat_variants(s: Secret, xs: [Secret]) -> int {
    local x = { ghost: 0 };
    local a = match s { (x is Secret) -> x.ghost };
    local b = match xs { [head, ..rest] -> head.ghost };
    local c = match s { Secret(val: v) -> v };
    local d = match s { { val: } -> val };
    local e = match s { #ok(val:) -> val };
    a + b + c + d + e
}

ok_anon_and_no_binder(o: Other) -> int {
    local r = { ghost: 1 };
    local m = match 1 { 1 -> o, _ -> o };
    local el = o else #err -> o;
    r.ghost + m.ghost + el.ghost
}
"#;
    let mut interner = Interner::new();
    let p1 = parse_module(FileId(30), src_p0_1, &mut interner);
    assert!(p1.errors.is_empty(), "parse errors: {:?}", p1.errors);
    let r1 = check_unit_erased(&p1.arena, &p1.top_decls, &interner);
    let rt_reads = r1
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_RUNTIME_READ)
        .count();
    assert_eq!(
        rt_reads, 12,
        "all 12 P0-1 shadowing/overload bypasses must be rejected (and ok_anon_and_no_binder accepted): {:?}",
        r1.refusals
    );

    // 2. P0-2: Nested function, default parameter, and IndexedDef keys/boundaries impurity escape
    // inside `@erased` must all be flagged as `E_ERASED_IMPURE_EXPR`.
    let src_p0_2 = r#"
sneaky_nested(out: int) -> int {
    do_io() -> int = { out <- 1; 0 };
    do_io()
}

sneaky_default(x: int = envVar("HOME")) -> int = x;

sneaky_indexed_def(out: int, n: int) -> int {
    dp[i in 0..<envVar("N")] = i + 1 with dp[0] = 0;
    0
}

sneaky_decl_indexed(n: int) -> int {
    @inline dp2[0] = 1 with dp2[0] = envVar("M");
    0
}

@erased
bad_erased_p0_2(out: int, n: int) -> int =
    sneaky_nested(out) + sneaky_default(1) + sneaky_indexed_def(out, n) + sneaky_decl_indexed(n);
"#;
    let p2 = parse_module(FileId(31), src_p0_2, &mut interner);
    assert!(p2.errors.is_empty(), "parse errors: {:?}", p2.errors);
    let r2 = check_unit_erased(&p2.arena, &p2.top_decls, &interner);
    let impure_p2 = r2
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_IMPURE_EXPR)
        .count();
    assert_eq!(
        impure_p2, 4,
        "all 4 P0-2 nested/default/indexed impure helpers must be rejected in @erased: {:?}",
        r2.refusals
    );

    // 3. P1 polish (call_loc_walk.rs): `else #err(trace) -> trace(loc)` must treat `trace` as
    // locally shadowed and reject `callLocation` escape!
    let src_else_shadow = r#"
bad_else_shadow(v: int, loc: int = callLocation) -> int =
    v else #err(trace) -> trace(loc);
"#;
    let p_es = parse_module(FileId(32), src_else_shadow, &mut interner);
    assert!(p_es.errors.is_empty(), "parse errors: {:?}", p_es.errors);
    let r_es = check_unit_obligations(
        &p_es.arena,
        &p_es.top_decls,
        &interner,
        Some(src_else_shadow),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        r_es.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_CALL_LOCATION_ESCAPE)
            .count(),
        1,
        "else-arm pattern binding `trace` must shadow built-in diagnostic sink: {:?}",
        r_es.call_location_violations
    );

    // 4. P1 polish (derive_rec.rs): user-shadowed `shr(a, b) = a * 2` must NOT be treated as
    // built-in halving right-shift, plus `derive_rec` edge coverage (zero/negative const other
    // arg, wrong-arity/non-shr call, non-const sub step, and exponential step-var collection).
    let src_shr = r#"
shr(a: int, b: int) -> int = a * 2;
other_fn(a: int, b: int) -> int = a - b;

@cost(work: O(m))
lin_work(m: int) -> int = loop {
    initial i = 0;
    while i < m;
    i' = i + 1;
};

@cost(work: O(2^m))
exp_work(m: int) -> int = if m <= 0 { 1 } else { exp_work(m - 1) + exp_work(m - 1) };

@cost(work: O(log(n)))
fake_halve(n: int) -> int = if n <= 0 { 0 } else { fake_halve(shr(n, 1)) };

@cost(work: O(log(n)))
bad_non_shr(n: int) -> int = if n <= 0 { 0 } else { bad_non_shr(other_fn(n, 1)) };

@cost(work: O(log(n)))
bad_arity_call(n: int) -> int = if n <= 0 { 0 } else { bad_arity_call(other_fn(n)) };

@cost(work: O(n))
bad_dyn_sub(n: int, k: int) -> int = if n <= 0 { 0 } else { bad_dyn_sub(n - k, k) };

@cost(work: O(n * m))
ok_zero_other(n: int, m: int) -> int =
    if n <= 0 { lin_work(m) } else { ok_zero_other(n - 1, 0) };

@cost(work: O(n * m))
bad_neg_other(n: int, m: int) -> int =
    if n <= 0 { lin_work(m) } else { bad_neg_other(n - 1, -5) };

@cost(work: O(n * 2^m))
ok_exp_step(n: int, m: int) -> int =
    if n <= 0 { exp_work(m) } else { exp_work(m) + ok_exp_step(n - 1, m) };
"#;
    let p_shr = parse_module(FileId(33), src_shr, &mut interner);
    assert!(p_shr.errors.is_empty(), "parse errors: {:?}", p_shr.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let r_shr = resolve_unit(&p_shr.arena, &p_shr.top_decls, &interner, &prelude);
    let plan_shr = check_unit_cost_plan(
        &p_shr.arena,
        &p_shr.top_decls,
        &r_shr,
        &interner,
        CostCheckConfig::default(),
    );
    for bad in [
        "fake_halve",
        "bad_non_shr",
        "bad_arity_call",
        "bad_dyn_sub",
        "bad_neg_other",
    ] {
        let f = plan_shr
            .get_fn(bad)
            .ok_or_else(|| format!("missing `{bad}`"))?;
        assert!(
            f.facets.cost_with_multipliers.is_unbounded(),
            "`{bad}` must fail closed to Unbounded (got {:?})",
            f.facets.cost_with_multipliers
        );
    }
    for ok_fn in ["ok_zero_other", "ok_exp_step"] {
        let f = plan_shr
            .get_fn(ok_fn)
            .ok_or_else(|| format!("missing `{ok_fn}`"))?;
        assert!(
            !f.facets.cost_with_multipliers.is_unbounded(),
            "`{ok_fn}` should remain bounded (got {:?})",
            f.facets.cost_with_multipliers
        );
    }
    Ok(())
}

#[test]
fn t3_round3_p0_1_p0_2_p0_3_and_hash_regressions() -> TestRes {
    // 1. P0-1: Lambda body/default, closure bind, Stmt::Initial indexed keys, and top-level
    // Decl::IndexedDef impurity must all be caught by transitive `@erased` purity analysis.
    let src_p0_1 = r#"
sneaky_lambda_push(out: int) -> int = ((x: int) -> { out <- x; 0 })(1);
sneaky_lambda_env() -> int = ((x: int) -> envVar("HOME"))(0);
sneaky_lambda_default() -> int = ((x: int = envVar("HOME")) -> x)(1);
sneaky_closure_bind = (x: int) -> envVar("HOME");
sneaky_init(n: int) -> int = loop {
    initial a[envVar("I")] = 0;
    while false;
    a' = a;
};
top_impure_dp[i in 0..<envVar("N")] = i + 1;

@erased
bad_erased_r3_p0_1(out: int, n: int) -> int =
    sneaky_lambda_push(out)
    + sneaky_lambda_env()
    + sneaky_lambda_default()
    + sneaky_closure_bind(1)
    + sneaky_init(n)
    + top_impure_dp(0);
"#;
    let mut interner = Interner::new();
    let p1 = parse_module(FileId(40), src_p0_1, &mut interner);
    assert!(p1.errors.is_empty(), "parse errors: {:?}", p1.errors);
    let r1 = check_unit_erased(&p1.arena, &p1.top_decls, &interner);
    let imp1 = r1
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_IMPURE_EXPR)
        .count();
    assert_eq!(
        imp1, 6,
        "all 6 P0-1 lambda/closure/initial-key/top-indexed impure helpers must fail closed: {:?}",
        r1.refusals
    );

    // 2. P0-2: Direct `@erased` & runtime walker coverage for Decl::Push, Decl::IndexedDef,
    // Stmt::IndexedDef keys/boundaries, Stmt::Push keys, Stmt::Initial keys, and top-level
    // Decl::Push / Decl::IndexedDef.
    let src_p0_2 = r#"
@erased(ghost)
struct Secret { val: int, ghost: int }

@erased
bad_direct_annot_push(out: int, x: int) -> int {
    local a = x;
    @after(a) out <- x;
    0
}

@erased
bad_direct_annot_indexed() -> int {
    @inline dp[0] = envVar("HOME");
    0
}

@erased
bad_direct_stmt_indexed_key() -> int {
    dp[i in 0..<envVar("N")] = i;
    0
}

leak_annot_push(out: int, s: Secret) -> int {
    local a = 0;
    @after(a) out <- s.ghost;
    0
}

leak_annot_indexed(s: Secret) -> int {
    @inline dp[0] = s.ghost;
    0
}

leak_stmt_keys(out: int, s: Secret) -> int {
    dp[i in 0..<s.ghost] = i with dp[s.ghost] = 0;
    out[s.ghost] <- 1;
    local lp = loop {
        initial a[s.ghost] = 0;
        while false;
        a' = a;
    };
    0
}

top_out <- Secret(val: 1, ghost: 2).ghost;
top_dp[i in 0..<Secret(val: 1, ghost: 2).ghost] = i;
"#;
    let p2 = parse_module(FileId(41), src_p0_2, &mut interner);
    assert!(p2.errors.is_empty(), "parse errors: {:?}", p2.errors);
    let r2 = check_unit_erased(&p2.arena, &p2.top_decls, &interner);
    let imp2 = r2
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_IMPURE_EXPR)
        .count();
    let rt2 = r2
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_RUNTIME_READ)
        .count();
    assert_eq!(
        imp2, 3,
        "all 3 direct @erased Decl::Push / Decl::IndexedDef / Stmt::IndexedDef-key must fail closed: {:?}",
        r2.refusals
    );
    assert_eq!(
        rt2, 8,
        "all 8 runtime reads in Decl::Push, Decl::IndexedDef, Stmt keys, and top-level decls must fail closed: {:?}",
        r2.refusals
    );

    // 3. P0-3: UFCS method-vs-function overload collision and locally shadowed method name.
    let src_p0_3 = r#"
@erased(ghost)
struct Secret { val: int, ghost: int }

struct Other { ghost: int }

Other.get(s: Other) -> Other = s;
get(o: Other, s: Secret) -> Secret = s;

Other.pick(s: Other) -> Other = s;

leak_ufcs_collision(o: Other, s: Secret) -> int = o.get(s).ghost;

leak_local_shadow_method(o: Other, s: Secret) -> int {
    local pick = (x: Secret) -> x;
    o.pick(s).ghost
}
"#;
    let p3 = parse_module(FileId(42), src_p0_3, &mut interner);
    assert!(p3.errors.is_empty(), "parse errors: {:?}", p3.errors);
    let r3 = check_unit_erased(&p3.arena, &p3.top_decls, &interner);
    let rt3 = r3
        .diagnostics()
        .iter()
        .filter(|d| d.code.0 == E_ERASED_RUNTIME_READ)
        .count();
    assert_eq!(
        rt3, 2,
        "UFCS fn-vs-method collision and locally shadowed method must both fail closed: {:?}",
        r3.refusals
    );

    // 4. P1 polish (`call_loc_hash_ast.rs`): Match/Else/For binders named `trace` or `site`
    // must untaint and shadow diagnostic erasure in semantic AST digests.
    let src_h1 = r#"
f(v: int, xs: [int], site: int = callLocation) -> int {
    local a = match v {
        trace -> trace(1),
        (x is int) -> x,
        [h, ..rest] -> h,
        { k: } -> k,
        #ok(p:) -> p
    };
    local b = v else #err(site) -> site + 1;
    local c = for site in xs { site + 1 };
    a + b
}
"#;
    let src_h2 = r#"
f(v: int, xs: [int], site: int = callLocation) -> int {
    local a = match v {
        trace -> trace(2),
        (x is int) -> x,
        [h, ..rest] -> h,
        { k: } -> k,
        #ok(p:) -> p
    };
    local b = v else #err(site) -> site + 2;
    local c = for site in xs { site + 2 };
    a + b
}
"#;
    let ph1 = parse_module(FileId(43), src_h1, &mut interner);
    let ph2 = parse_module(FileId(44), src_h2, &mut interner);
    assert!(ph1.errors.is_empty(), "parse errors: {:?}", ph1.errors);
    assert!(ph2.errors.is_empty(), "parse errors: {:?}", ph2.errors);
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&ph1.arena, &ph1.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&ph2.arena, &ph2.top_decls, &interner),
        "Match/Else/For shadowed `trace` and `site` binders must not be erased from semantic hash"
    );
    Ok(())
}

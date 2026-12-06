//! Adversarial Round-2 soundness regression tests covering all four P0
//! groups across `R6-01b/taint-facet` and `R6-01b/order-cap`:
//! - `P0-1`: closure/fn-value laundering, HOF `fold` slots, `map(fn/sink)`, secret flow.
//! - `P0-2`: method `this`, punned records/args, loop `while`/`until`/primed updates,
//!   named-arg swap, `InfixCall`, exact `>64`-label SCC convergence, `@cryptosafe` secret publish.
//! - `P0-3`: local closure `@nonblocking` & capability tracking, block-scoped nonblocking
//!   port names, top-level decl capabilities, and `@foreign @pure` enforcement.
//! - `P0-4`: reverse-topological `order(...)` inference, `match`/`else` binders & `return`,
//!   and local `main` variable shadowing without false positives.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::order::{OrderKeyId, OrderRelation, SeqOrderFact};
use zed_check::order_facet::{
    CapabilityPolicy, E_CAPABILITY_DENIED, E_CAPABILITY_MAIN_VALUE, E_NONBLOCKING_ASSUMED_STRICT,
    E_NONBLOCKING_VIOLATION, E_ORDER_JOIN_CONFLICT, OrderCapConfig, OrderLevelFacet,
    check_typed_unit_order_cap,
};
use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintLabelId, TaintSinkKind, TaintSinkRule,
    check_typed_unit_taint, publish_taint_summaries_into_effects,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId};
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedBundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> CheckedBundle {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    CheckedBundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn def_by_name(bundle: &CheckedBundle, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw in &bundle.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = bundle.parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match bundle.parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| bundle.interner.resolve(s)) == Some(target) {
            return bundle
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn diag_codes(bag: &zed_diag::DiagBag) -> Vec<&str> {
    bag.as_slice().iter().map(|d| d.code.as_str()).collect()
}

#[test]
fn p0_1_closure_fn_values_sink_aliases_and_hof_combinators_never_launder() -> TestRes {
    let src = r#"
@sanitizer
clean_san(x: Utf8String) -> Utf8String with taint(#clean) = x;

need_clean(s: Utf8String with taint(#clean)) -> Utf8String = s;

apply(f: (Utf8String) -> Utf8String, x: Utf8String) -> Utf8String = f(x);

closure_id_launder(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local id = (s: Utf8String) -> s;
    sqlQuery(id(u))
}

hof_param_launder(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local id = (s: Utf8String) -> s;
    sqlQuery(apply(id, u))
}

local_lambda_sink(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local bad = (x: Utf8String) -> sqlQuery(x);
    bad(u)
}

local_sink_alias(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local q = sqlQuery;
    local q2 = q;
    q2(u)
}

alias_chain_hof(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] {
    local f = need_clean;
    local f2 = f;
    xs.map(f2)
}

fold_elem_sink(xs: [Utf8String] with taint(#untrusted)) -> Utf8String =
    xs.fold("", (acc, x) -> sqlQuery(x));

fold_init_launder(clean_xs: [Utf8String], u: Utf8String with taint(#untrusted)) -> Utf8String {
    local a = clean_xs.fold(u, (acc, x) -> acc);
    local b = clean_xs.foldr(u, (x, acc) -> acc);
    local c = clean_xs.reduce((x, y) -> x);
    a
}

map_param_bound_fail(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] =
    xs.map(need_clean);

map_sink_fail(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] =
    xs.map(sqlQuery);

map_sanitizer_ok(xs: [Utf8String] with taint(#untrusted)) -> [Utf8String] =
    xs.map(clean_san);

@cryptosafe
map_secret_preserved(xs: [int] with taint(#secret), ys: [Utf8String] with taint(#secret)) -> [int] {
    local _s = ys.map(clean_san);
    xs.map(x -> x)
}
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );

    let sink_count = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    // 6 distinct sinks: closure_id_launder, hof_param_launder, local_lambda_sink,
    // local_sink_alias, fold_elem_sink, map_sink_fail.
    assert_eq!(
        sink_count, 6,
        "expected 6 sink violations, got {sink_count}: {:?}",
        table.diags
    );
    let param_count = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_TAINT_PARAM_VIOLATION)
        .count();
    assert_eq!(
        param_count, 2,
        "expected map(need_clean) + alias_chain_hof param violations"
    );

    let d_fold_init = def_by_name(&bundle, "fold_init_launder")?;
    assert!(table.def_has_label(d_fold_init, TaintLabelId::UNTRUSTED));

    let d_san_ok = def_by_name(&bundle, "map_sanitizer_ok")?;
    assert!(table.def_is_clean(d_san_ok));
    assert_eq!(table.total_sanitizer_calls(), 2);

    let d_sec = def_by_name(&bundle, "map_secret_preserved")?;
    let sec_id = table
        .lattice
        .lookup_name("secret")
        .ok_or("missing #secret")?;
    assert!(table.lattice.le(
        table.lattice.singleton(sec_id),
        table.def_summary(d_sec).secret_taint
    ));
    Ok(())
}

#[test]
fn p0_2_method_this_punning_loops_named_args_infix_exact_scc_and_secret_publish() -> TestRes {
    let src = r#"
Utf8String.launder() -> Utf8String = this;

pick_second(a: Utf8String, b: Utf8String) -> Utf8String = b;

clean_pair(a: Utf8String with taint(#clean), b: Utf8String) -> Utf8String = b;

@sanitizer
declassify(x: int with taint(#secret)) -> int with taint(#clean) = x;

method_this_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(u.launder());

punned_record_bad(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local r = { u: };
    sqlQuery(r)
}

punned_call_bad(sql: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(sql:);

named_swap_bad(u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(pick_second(b: u, a: "ok"));

named_swap_ok(u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(pick_second(b: "ok", a: u));

infix_param_bad(u: Utf8String with taint(#untrusted)) -> Utf8String =
    u ~clean_pair~ "ok";

infix_sink_bad(u: Utf8String with taint(#untrusted)) -> Utf8String =
    u ~sqlQuery~ "ok";

infix_san_ok(u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(u ~sanitize~ "ok");

loop_guard_and_prime(u: Utf8String with taint(#untrusted), cond: bool with taint(#untrusted)) -> Utf8String {
    loop {
        initial s = "";
        while cond;
        s' = u;
        s'[0] <- u;
        until cond;
        break;
    }
}

@cryptosafe
cs_declassify(s: int with taint(#secret)) -> int = declassify(s);
"#;
    let mut bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );

    let sink_count = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    // 5 sinks: method_this_bad, punned_record_bad, punned_call_bad, named_swap_bad, infix_sink_bad (NOT named_swap_ok!).
    assert_eq!(
        sink_count, 5,
        "expected 5 sink violations, got {sink_count}: {:?}",
        table.diags
    );
    assert!(diag_codes(&table.diags).contains(&E_TAINT_PARAM_VIOLATION));

    let d_loop = def_by_name(&bundle, "loop_guard_and_prime")?;
    assert!(table.def_has_label(d_loop, TaintLabelId::UNTRUSTED));
    assert!(!table.def_summary(d_loop).domain_taint.is_clean());

    // `@cryptosafe` sanitized secret MUST be published into `EffectTable::def_facts`.
    let d_cs = def_by_name(&bundle, "cs_declassify")?;
    assert!(table.def_is_clean(d_cs));
    let mut effects = bundle.typed.effects.clone();
    publish_taint_summaries_into_effects(&table, &mut effects, &mut bundle.interner);
    let sym_secret = bundle.interner.intern("secret");
    assert!(effects.def_fact_summary(d_cs).has_taint(sym_secret));

    // Exact cyclic SCC convergence beyond 64 labels (70-node cycle carrying 70 distinct labels!).
    let mut cyc = String::new();
    let n = 70usize;
    for i in 0..n {
        let next = (i + 1) % n;
        let _ = writeln!(
            cyc,
            "c_{i}(k: int) -> int = if k <= 0 {{ 1 with taint(#lbl_{i}) }} else {{ c_{next}(k - 1) }};"
        );
    }
    let cyc_bundle = check_src(&cyc);
    let cyc_table = check_typed_unit_taint(
        &cyc_bundle.parsed.arena,
        &cyc_bundle.parsed.top_decls,
        &cyc_bundle.resolved,
        &cyc_bundle.typed,
        &cyc_bundle.interner,
    );
    let d_c0 = def_by_name(&cyc_bundle, "c_0")?;
    for i in 0..n {
        let lid = cyc_table
            .lattice
            .lookup_name(&format!("lbl_{i}"))
            .ok_or("missing cycle label")?;
        assert!(
            cyc_table.def_has_label(d_c0, lid),
            "cyclic SCC missed label #lbl_{i} (truncated early?)"
        );
    }
    Ok(())
}

#[test]
fn p0_3_closures_scoped_ports_top_decls_and_foreign_pure_enforce_nb_and_caps() -> TestRes {
    let src = r#"
@foreign
@pure
pure_c_ffi: (int) -> int;

@foreign
@pure
@nonblocking
pure_nb_ffi: (int) -> int;

top_evil_sock = connect("evil.com:80");
fs::files["a"] <- "x";

@nonblocking
closure_bypass() -> int {
    local g = () -> { local _s = connect("1.2.3.4:80"); 1 };
    g()
}

@nonblocking
dead_closure_ok() -> int {
    if false {
        local g = () -> { local _s = connect("1.2.3.4:80"); 1 };
        g()
    } else {
        1
    }
}

@nonblocking
fn_a_local_nb_port(x: int) {
    local p = 0 with outStream() with nonblocking() with overflow(#full);
    p <- x;
}

@nonblocking
fn_b_blocking_same_name(p: int, x: int) {
    p <- x;
}

@nonblocking
fn_c_sibling_branch_leak(cond: bool, p: int, x: int) {
    if cond {
        local p = 0 with outStream() with nonblocking() with overflow(#full);
        p <- x;
    } else {
        p <- x;
    }
}

@nonblocking
calls_pure_foreign(x: int) -> int = pure_c_ffi(x);

@nonblocking
calls_pure_nb_foreign(x: int) -> int = pure_nb_ffi(x);
"#;
    let bundle = check_src(src);
    let cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app.strict", []),
        strict_nonblocking: true,
    };
    let table = check_typed_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
        &cfg,
    );

    // 1. `fn_a_local_nb_port` and `dead_closure_ok` are clean nonblocking & grant-free.
    assert!(!table.def_is_blocking(def_by_name(&bundle, "fn_a_local_nb_port")?));
    assert!(!table.def_is_blocking(def_by_name(&bundle, "dead_closure_ok")?));
    assert!(
        table
            .def_capability_summary(def_by_name(&bundle, "dead_closure_ok")?)
            .is_empty()
    );

    // 2. Local closure, shadowed blocking port in fn_b & sibling branch in fn_c,
    //    and unannotated `@foreign @pure` ALL fail `@nonblocking`!
    let nb_fns: Vec<&str> = table
        .nonblocking_violations
        .iter()
        .map(|v| v.fn_name.as_str())
        .collect();
    for expected_bad in [
        "closure_bypass",
        "fn_b_blocking_same_name",
        "fn_c_sibling_branch_leak",
        "calls_pure_foreign",
        "calls_pure_nb_foreign",
    ] {
        assert!(
            nb_fns.contains(&expected_bad),
            "expected nonblocking violation for `{expected_bad}`, got {nb_fns:?}"
        );
    }
    assert!(diag_codes(&table.diags).contains(&E_NONBLOCKING_VIOLATION));
    assert!(diag_codes(&table.diags).contains(&E_NONBLOCKING_ASSUMED_STRICT));

    // 3. Capability enforcement catches local closure Socket, top-level bind Socket,
    //    top-level push Files, and `@foreign @pure` Foreign("c")!
    let cap_pairs: Vec<(&str, &Capability)> = table
        .capability_violations
        .iter()
        .map(|v| (v.decl_name.as_str(), &v.capability))
        .collect();
    let sock = Capability::Port("Socket".to_owned());
    let files = Capability::Port("Files".to_owned());
    let ffi_c = Capability::Foreign("c".to_owned());
    assert!(cap_pairs.contains(&("closure_bypass", &sock)));
    assert!(cap_pairs.contains(&("top_evil_sock", &sock)));
    assert!(cap_pairs.contains(&("<top-push>", &files)));
    assert!(cap_pairs.contains(&("calls_pure_foreign", &ffi_c)));
    assert!(cap_pairs.contains(&("calls_pure_nb_foreign", &ffi_c)));
    assert!(diag_codes(&table.diags).contains(&E_CAPABILITY_DENIED));
    Ok(())
}

#[test]
fn p0_4_order_topo_scc_match_binders_return_and_local_main_shadowing() -> TestRes {
    let src = r#"
// Declared BEFORE `make_sorted()` — must still catch conflicting `order(#asc)` vs `order(#desc)`!
caller_before_callee(raw: [int], desc_ys: [int] with order(#desc)) -> [int] =
    join(make_sorted(raw), desc_ys);

make_sorted(raw: [int]) -> [int] = raw.sort();

match_binder_conflict(sorted_xs: [int] with order(#asc), desc_ys: [int] with order(#desc)) -> [int] =
    match sorted_xs {
        xs -> join(xs, desc_ys),
    };

block_return_preserves(xs: [int] with order(#asc)) -> [int] {
    return xs;
}

list_rest_preserves(xs: [int] with order(#asc)) -> [int] =
    match xs {
        [h, ..rest] -> rest,
        _ -> xs,
    };

ord_cyc_a(n: int, xs: [int] with order(#asc)) -> [int] =
    if n <= 0 { xs } else { ord_cyc_b(n - 1, xs) };

ord_cyc_b(n: int, xs: [int] with order(#asc)) -> [int] =
    if n <= 0 { xs } else { ord_cyc_a(n - 1, xs) };

local_main_param_ok(main: int) -> int = main + 1;

local_main_var_ok() -> int {
    local main = 7;
    main + 2
}

real_main_call_bad() -> int = main();
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
        &OrderCapConfig::default(),
    );

    let asc = OrderLevelFacet::Sequence(SeqOrderFact::Ordered(OrderRelation::stable_asc(
        OrderKeyId::identity(),
    )));
    assert_eq!(
        table
            .def_order_facet(def_by_name(&bundle, "make_sorted")?)
            .canonical_label(),
        asc.canonical_label()
    );
    assert_eq!(
        table
            .def_order_facet(def_by_name(&bundle, "block_return_preserves")?)
            .canonical_label(),
        asc.canonical_label()
    );

    let join_errs = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_ORDER_JOIN_CONFLICT)
        .count();
    assert_eq!(
        join_errs, 2,
        "expected 2 E_ORDER_JOIN_CONFLICT (caller_before_callee + match_binder_conflict), got {join_errs}: {:?}",
        table.diags
    );

    let main_errs = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_CAPABILITY_MAIN_VALUE)
        .count();
    assert_eq!(
        main_errs, 1,
        "expected exactly 1 E_CAPABILITY_MAIN_VALUE (real_main_call_bad only, not local/param `main`): {:?}",
        table.diags
    );
    Ok(())
}

#[test]
fn p0_a_and_b_closure_captures_lambda_to_lambda_forward_aliases_and_top_decls() -> TestRes {
    let src = r#"
// P0-A: captured local & outer param inside closures MUST NOT launder `#untrusted` -> `#clean`.
cap_sink(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local x = u;
    local g = () -> sqlQuery(x);
    g()
}

cap_hof_sink(u: Utf8String with taint(#untrusted)) -> [Utf8String] {
    local x = u;
    [1].map(i -> sqlQuery(x))
}

cap_ret(u: Utf8String with taint(#untrusted)) -> Utf8String {
    local x = u;
    local g = () -> x;
    sqlQuery(g())
}

wrap(x: Utf8String) -> Utf8String {
    local g = () -> x;
    g()
}

wrap_bad(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(wrap(u));
wrap_clean_ok() -> Utf8String = sqlQuery(wrap("SELECT 1"));

// P0-B1: lambda-to-lambda call where callee lambda precedes caller lambda in AST.
lam_to_lam(u: Utf8String with taint(#untrusted)) -> [Utf8String] {
    local g = (y: Utf8String) -> sqlQuery(y);
    [u].map(a -> g(a))
}

// P0-B2: forward HOF named callback and forward local fn alias before callee declaration.
outer_hof(u: [Utf8String] with taint(#untrusted)) -> [Utf8String] = sqlQuery(caller_hof(u));
caller_hof(xs: [Utf8String]) -> [Utf8String] = xs.map(later_id);

outer_alias(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(caller_alias(u));
caller_alias(x: Utf8String) -> Utf8String {
    local f = later_id;
    f(x)
}

later_id(y: Utf8String) -> Utf8String = y;

// P0-B3: top-level value bind flowing into callable & unchecked top-level Decl::Expr.
top_u = readFile("x");
get_u() -> Utf8String = top_u;
bad_top_bind() -> Utf8String = sqlQuery(get_u());
sqlQuery(readFile("top_expr"));
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );

    // 9 exact sink violations: cap_sink, cap_hof_sink, cap_ret, wrap_bad (NOT wrap_clean_ok!),
    // lam_to_lam, outer_hof, outer_alias, bad_top_bind, and top-level Decl::Expr!
    let sink_count = diag_codes(&table.diags)
        .into_iter()
        .filter(|&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    assert_eq!(
        sink_count, 9,
        "expected 9 sink violations across P0-A & P0-B1..B3, got {sink_count}: {:?}",
        table.diags
    );
    assert!(table.def_has_label(def_by_name(&bundle, "get_u")?, TaintLabelId::UNTRUSTED));
    assert!(table.def_is_clean(def_by_name(&bundle, "wrap_clean_ok")?));
    Ok(())
}

#[test]
fn p0_c_and_d_order_cap_aliases_hofs_sequential_block_scoping_and_top_bind_order() -> TestRes {
    let src = r#"
// P0-C: local fn alias, local builtin alias, HOF named callback, and user HOF callback.
blocking_sock(x: int) -> int {
    local _s = connect("evil:80");
    x
}

apply(f: (int) -> int, x: int) -> int = f(x);

@nonblocking
bypass_alias(x: int) -> int {
    local f = blocking_sock;
    f(x)
}

@nonblocking
bypass_builtin() -> int {
    local c = connect;
    local _s = c("evil:80");
    1
}

@nonblocking
bypass_hof(xs: [int]) -> [int] = xs.map(blocking_sock);

@nonblocking
bypass_user_hof(x: int) -> int = apply(blocking_sock, x);

// P0-D: use-before-shadow MUST NOT time-travel a later `local p = nb_port` backwards!
@nonblocking
use_before_shadow(cond: bool, p: int, x: int) {
    if cond {
        p <- x;
    } else {};
    local p = 0 with outStream() with nonblocking() with overflow(#full);
    p <- x;
}

// P0-D: top-level push key capabilities MUST be scanned!
fs::files[connect("key_evil:80")] <- "x";

// P0-D: top-level sorted bind declared AFTER caller MUST still catch E_ORDER_JOIN_CONFLICT!
caller_before_top_bind(desc_ys: [int] with order(#desc)) -> [int] = join(top_sorted, desc_ys);
top_sorted = [3, 1, 2].sort();
"#;
    let bundle = check_src(src);
    let cfg = OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only("app.strict", []),
        strict_nonblocking: true,
    };
    let table = check_typed_unit_order_cap(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
        &cfg,
    );

    let nb_fns: Vec<&str> = table
        .nonblocking_violations
        .iter()
        .map(|v| v.fn_name.as_str())
        .collect();
    for expected in [
        "bypass_alias",
        "bypass_builtin",
        "bypass_hof",
        "bypass_user_hof",
        "use_before_shadow",
    ] {
        assert!(
            nb_fns.contains(&expected),
            "expected E_NONBLOCKING_VIOLATION for `{expected}`, got {nb_fns:?}"
        );
    }

    let sock = Capability::Port("Socket".to_owned());
    let files = Capability::Port("Files".to_owned());
    let cap_pairs: Vec<(&str, &Capability)> = table
        .capability_violations
        .iter()
        .map(|v| (v.decl_name.as_str(), &v.capability))
        .collect();
    for expected in [
        ("bypass_alias", &sock),
        ("bypass_builtin", &sock),
        ("bypass_hof", &sock),
        ("bypass_user_hof", &sock),
        ("<top-push>", &sock),
        ("<top-push>", &files),
    ] {
        assert!(
            cap_pairs.contains(&expected),
            "expected E_CAPABILITY_DENIED for {expected:?}, got {cap_pairs:?}"
        );
    }

    assert!(
        diag_codes(&table.diags).contains(&E_ORDER_JOIN_CONFLICT),
        "expected E_ORDER_JOIN_CONFLICT from caller_before_top_bind: {:?}",
        table.diags
    );
    Ok(())
}

#[test]
fn r6_r1_u3_ufcs_param_bounds_ufcs_sinks_and_unlisted_labels() -> TestRes {
    let src = r#"
exec_safe(q: Utf8String with taint(#clean)) -> Utf8String = q;
id_str(s: Utf8String) -> Utf8String = s;

bad_ufcs_param(u: Utf8String with taint(#untrusted)) -> Utf8String = u.exec_safe();
good_ufcs_param() -> Utf8String = "ok".exec_safe();

bad_ufcs_sink(u: Utf8String with taint(#untrusted)) -> Utf8String = u.sqlQuery();
bad_ufcs_sink_with_arg(u: Utf8String with taint(#untrusted)) -> Utf8String = u.sqlQuery("p");
good_ufcs_sink_bound(u: Utf8String with taint(#untrusted)) -> Utf8String = "SELECT $1".sqlQuery(u);
bad_ufcs_sink_labeled(u: Utf8String with taint(#untrusted)) -> Utf8String = "SELECT $1".sqlQuery(sql: u);

bad_handle_zero_arg(u: Utf8String with taint(#untrusted)) -> Utf8String = u.query();
good_handle_reordered(db: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    db.query(params: u, sql: "SELECT 1");
bad_handle_reordered(db: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    db.query(params: "p", sql: u);

bad_label_sql(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(stmt: u);
bad_label_spawn(u: Utf8String with taint(#untrusted)) -> int = spawn(args: [u, "--flag"]);
good_label_spawn(u: Utf8String with taint(#untrusted)) -> int = spawn(args: ["/bin/ls", u]);
good_label_spawn_env(u: Utf8String with taint(#untrusted)) -> int = spawn(env: u, argv: ["/bin/ls"]);
good_label_html_data(u: Utf8String with taint(#untrusted)) -> Utf8String =
    renderHtml(data: u, template: "<p/>");
good_label_regex_subj(u: Utf8String with taint(#untrusted)) -> Utf8String =
    compileRegex(subject: u, pattern: "[0-9]+");

wrap_ufcs_outer(x: Utf8String) -> Utf8String {
    local g = () -> x.id_str();
    sqlQuery(g())
}
call_wrap_ufcs_outer(u: Utf8String with taint(#untrusted)) -> Utf8String = wrap_ufcs_outer(u);
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    let codes = diag_codes(&table.diags);
    let param_errs = codes
        .iter()
        .filter(|&&c| c == E_TAINT_PARAM_VIOLATION)
        .count();
    let sink_errs = codes
        .iter()
        .filter(|&&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    // 2 param violations: `bad_ufcs_param` (declared bound on slot 0) + `call_wrap_ufcs_outer` (outer-owner UFCS sink demand).
    assert_eq!(
        param_errs, 2,
        "expected 2 E_TAINT_PARAM_VIOLATIONs, got {param_errs}: {:?}",
        table.diags
    );
    // 7 sink violations: bad_ufcs_sink, bad_ufcs_sink_with_arg, bad_ufcs_sink_labeled,
    // bad_handle_zero_arg, bad_handle_reordered, bad_label_sql, bad_label_spawn.
    assert_eq!(
        sink_errs, 7,
        "expected 7 E_TAINT_SINK_VIOLATIONs, got {sink_errs}: {:?}",
        table.diags
    );
    let custom = TaintSinkRule {
        name: "customEval".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["code".to_owned()],
        check_first_array_elem: false,
        allow_method_call: true,
    };
    assert!(custom.demands_clean_arg(0, Some("unlisted")));
    assert!(custom.demands_clean_arg(1, Some("unlisted")));
    assert!(!custom.demands_clean_arg(1, None));
    assert!(custom.demands_clean_arg(1, Some("code")));
    Ok(())
}

#[test]
fn r6_r2_u4_ufcs_command_sinks_and_reordered_unknown_labels() -> TestRes {
    let src = r#"
struct Job { tag: int }
Job.run(x: Utf8String) -> Utf8String = x;

bad_ufcs_spawn(u: Utf8String with taint(#untrusted)) -> int = [u, "--flag"].spawn();
bad_ufcs_os_spawn(u: Utf8String with taint(#untrusted)) -> int = [u].osSpawn();
bad_ufcs_run(u: Utf8String with taint(#untrusted)) -> int = [u, "--flag"].run();
bad_ufcs_run_env(u: Utf8String with taint(#untrusted)) -> int = [u, "--flag"].run(env: "A=1");
bad_handle_run(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.run([u, "--flag"]);
bad_ufcs_query_params(u: Utf8String with taint(#untrusted)) -> Utf8String = u.query(params: "p");

bad_reordered_unknown_sql(p: Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(params: p, stmt: u);
bad_reordered_unknown_spawn(u: Utf8String with taint(#untrusted)) -> int =
    spawn(env: "X=1", args: [u, "--flag"]);

good_ufcs_spawn_clean() -> int = ["/bin/ls"].spawn();
good_ufcs_spawn_arg(u: Utf8String with taint(#untrusted)) -> int = ["/bin/ls", u].spawn();
good_ufcs_os_spawn_clean() -> int = ["/bin/ls"].osSpawn();
good_ufcs_run_clean(u: Utf8String with taint(#untrusted)) -> int = ["/bin/ls", u].run();
good_handle_run_clean(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.run(["/bin/ls", u]);
good_user_method_run(j: Job, u: Utf8String with taint(#untrusted)) -> Utf8String = j.run(u);
good_reordered_sql_clean(u: Utf8String with taint(#untrusted)) -> Utf8String =
    sqlQuery(params: u, sql: "SELECT $1");
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    let sink_errs = diag_codes(&table.diags)
        .iter()
        .filter(|&&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    assert_eq!(
        sink_errs, 8,
        "expected all 8 UFCS CommandExec / query(params:) / reordered-label sink violations and 0 false positives on clean controls, got {sink_errs}: {:?}",
        table.diags
    );
    Ok(())
}

#[test]
fn r6_r2_u4_p0_1_unrecognized_option_ufcs_and_handle_spawn_sinks() -> TestRes {
    let src = r#"
struct Job { tag: int }
Job.run(x: Utf8String) -> Utf8String = x;

bad_ufcs_run_timeout(u: Utf8String with taint(#untrusted)) -> int = [u, "--flag"].run(timeout: 5);
bad_ufcs_query_timeout(u: Utf8String with taint(#untrusted)) -> Utf8String = u.query(timeout: 5);
bad_ufcs_exec_timeout(u: Utf8String with taint(#untrusted)) -> Utf8String = u.exec(timeout: 5);
bad_handle_spawn(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.spawn([u, "--flag"]);
bad_handle_os_spawn(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.osSpawn([u, "--flag"]);
bad_handle_spawn_named(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.spawn(argv: [u, "--flag"]);

good_ufcs_spawn_arg(u: Utf8String with taint(#untrusted)) -> int = ["/bin/ls", u].spawn();
good_ufcs_run_timeout(u: Utf8String with taint(#untrusted)) -> int = ["/bin/ls", u].run(timeout: 5);
good_handle_spawn_clean(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.spawn(["/bin/ls", u]);
good_handle_os_spawn_clean(proc_host: int, u: Utf8String with taint(#untrusted)) -> int =
    proc_host.osSpawn(["/bin/ls", u]);
good_db_query_named(db: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    db.query(sql: "SELECT $1", params: u);
good_db_query_timeout(db: int) -> Utf8String = db.query(sql: "SELECT $1", timeout: 5);
good_user_run(j: Job, u: Utf8String with taint(#untrusted)) -> Utf8String = j.run(u);
"#;
    let bundle = check_src(src);
    let table = check_typed_unit_taint(
        &bundle.parsed.arena,
        &bundle.parsed.top_decls,
        &bundle.resolved,
        &bundle.typed,
        &bundle.interner,
    );
    let sink_errs = diag_codes(&table.diags)
        .iter()
        .filter(|&&c| c == E_TAINT_SINK_VIOLATION)
        .count();
    assert_eq!(
        sink_errs, 6,
        "expected all 6 UFCS unrecognized-option and handle-receiver spawn/osSpawn violations and 0 false positives, got {sink_errs}: {:?}",
        table.diags
    );
    Ok(())
}

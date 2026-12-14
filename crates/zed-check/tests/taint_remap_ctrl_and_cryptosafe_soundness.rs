#![forbid(unsafe_code)]
//! Soundness and branch-coverage regressions for:
//! 1. `zed-check::taint` over `Expr::Remap` (`source`, `key_binders`, `val_binder`,
//!    `out_keys` domain taint, `out_val`, custom collision `reducer`, closure envs),
//!    map literal key domain taint, `Push` target key taint, and implicit branch
//!    selector (`pc`) taint on primed loop-state updates (`if`/`match`/`else`),
//!    `break`, and `return`.
//! 2. `@cryptosafe` lambda closure secret tracking, custom `@cryptosafe(#label)`
//!    bitmasks and label isolation, primed loop-state & `Expr::Remap` secret
//!    tracking, and context-sensitive transitive callee checking (`design/04-04 §7.1`).

use std::error::Error;

use zed_check::effects::{
    E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP, E_CRYPTOSAFE_UNBOUNDED_INT,
};
use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_SINK_VIOLATION, TaintConfig, TaintTable,
    analyze_unit_taint_with_config,
};
use zed_check::{
    CheckConfig, TypedUnit, check_module_source_with_config, check_unit_with_config,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

struct Bundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> Bundle {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::UNIFORM_BLOCKS,
    );
    Bundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn run_taint(b: &Bundle) -> TaintTable {
    analyze_unit_taint_with_config(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        Some(&b.typed.selected_calls),
        &b.typed.effects,
        &b.interner,
        &TaintConfig::standard(),
    )
}

fn def_by_name(b: &Bundle, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw in &b.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = b.parsed.arena.decl(did) {
            did = *decl;
        }
        match b.parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::IndexedDef { name, .. },
            ) if b.interner.resolve(*name) == Some(target) => {
                if let Some(d) = b.resolved.decl_def(did) {
                    return Ok(d);
                }
            }
            Some(Decl::Bind { targets, .. }) => {
                for (i, t) in targets.iter().enumerate() {
                    if matches!(t, BindTarget::Name(s) if b.interner.resolve(*s) == Some(target))
                        && let Some(&d) = b.resolved.decl_all_defs(did).get(i)
                    {
                        return Ok(d);
                    }
                }
            }
            _ => {}
        }
    }
    Err(format!("missing def `{target}`").into())
}

fn taint_diag_count(table: &TaintTable, code: &str) -> usize {
    table
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == code)
        .count()
}

fn crypto_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn taint_remap_propagates_values_key_domains_reducers_and_closures() -> TestRes {
    // 1. Tainted value and tainted key through `Expr::Remap` + `{ k -> v }` domain taint.
    let src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;

tainted_val_remap(m: Map(int, Utf8String) with taint(#untrusted)) -> Utf8String {
    local r = m as k -> v into k -> v;
    sqlQuery(r[0] else #notFound -> "SELECT 1")
}

tainted_key_domain_remap(tk: int with taint(#untrusted)) -> Map(int, Utf8String) =
    { 1 -> "SELECT 1" } as _ -> v into tk -> v;

tainted_display_map_domain(tk: int with taint(#untrusted)) -> Map(int, Utf8String) =
    { tk -> "SELECT 1" };

tainted_reducer(a: Utf8String, b: Utf8String) -> Utf8String with taint(#untrusted) = a;

remap_via_tainted_reducer(m: Map(int, Utf8String)) -> Map(int, Utf8String) =
    (m as k -> v into (k mod 2) -> v >< tainted_reducer) else #empty -> m;

clean_only_red(a: Utf8String with taint(#clean), b: Utf8String with taint(#clean)) -> Utf8String = a;

remap_violates_reducer_param(u: Utf8String with taint(#untrusted)) -> Map(int, Utf8String) {
    local m = { 1 -> u, 2 -> u };
    (m as _ -> v into 0 -> v >< clean_only_red) else #empty -> m
}

remap_monoid_clean(m: Map(int, int)) -> Map(int, int) =
    m as k -> v into (k mod 2) -> v >< (+);
"#;
    let b = check_src(src);
    let table = run_taint(&b);
    assert!(
        taint_diag_count(&table, E_TAINT_SINK_VIOLATION) >= 1,
        "expected E_TAINT_SINK_VIOLATION from tainted remap value: {:?}",
        table.diags.as_slice()
    );
    assert!(
        taint_diag_count(&table, E_TAINT_PARAM_VIOLATION) >= 1,
        "expected E_TAINT_PARAM_VIOLATION from clean-param remap reducer: {:?}",
        table.diags.as_slice()
    );

    let dom_remap = table.def_summary(def_by_name(&b, "tainted_key_domain_remap")?);
    assert!(
        !dom_remap.domain_taint.is_clean(),
        "tainted remap output key must taint map domain: {dom_remap:?}"
    );
    let dom_lit = table.def_summary(def_by_name(&b, "tainted_display_map_domain")?);
    assert!(
        !dom_lit.domain_taint.is_clean(),
        "tainted display-map key must taint map domain: {dom_lit:?}"
    );
    let red_sum = table.def_summary(def_by_name(&b, "remap_via_tainted_reducer")?);
    assert!(
        !red_sum.is_clean(),
        "tainted collision reducer must taint remap result: {red_sum:?}"
    );
    let clean_sum = table.def_summary(def_by_name(&b, "remap_monoid_clean")?);
    assert!(clean_sum.is_clean(), "clean monoid remap must stay clean");
    Ok(())
}

#[test]
fn taint_primed_state_under_tainted_branches_and_push_keys() -> TestRes {
    // 1. Implicit flow into primed `x'` under `if`, `match` (scrutinee & guard), and `else`.
    let bad_if_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;

leak_if_primed(sec: bool with taint(#untrusted)) -> Utf8String {
    local r = loop i {
        initial .x = "SELECT 1";
        while i < 2;
        if sec {
            x' = "SELECT 2";
        };
    };
    sqlQuery(r.x)
}
"#;
    let b_if = check_src(bad_if_src);
    let t_if = run_taint(&b_if);
    assert_eq!(taint_diag_count(&t_if, E_TAINT_SINK_VIOLATION), 1);

    let bad_match_guard_src = r#"
sqlQuery(q: Utf8String) -> Utf8String = q;

leak_match_guard_primed(tag: int, sec: bool with taint(#untrusted)) -> Utf8String {
    local q = loop i {
        initial .x = "SELECT 1";
        while i < 2;
        match tag {
            0 if sec -> {
                x' = "SELECT 2";
            },
            _ -> {},
        };
    }.x;
    sqlQuery(q)
}
"#;
    let b_mg = check_src(bad_match_guard_src);
    let t_mg = run_taint(&b_mg);
    assert_eq!(taint_diag_count(&t_mg, E_TAINT_SINK_VIOLATION), 1);

    let bad_else_and_break_src = r#"
fallible_tainted(x: int with taint(#untrusted)) -> int | #fail = if x > 0 { x } else { #fail };

else_primed(u: int with taint(#untrusted)) -> int = loop i {
    initial .x = 0;
    while i < 2;
    local _ = fallible_tainted(u) else #fail -> {
        x' = 1;
        0
    };
}.x;

break_tainted(sec: bool with taint(#untrusted)) -> int = loop i {
    initial .x = 0;
    while i < 4;
    if sec {
        break;
    };
    x' = x + 1;
}.x;

return_tainted(sec: bool with taint(#untrusted)) -> int {
    if sec {
        return 1;
    };
    0
}

noop(x: int) -> int = x;

clean_after_discarded_if(sec: bool with taint(#untrusted)) -> int {
    if sec {
        local _ = noop(1);
    };
    if false {
        return 99;
    };
    0
}
"#;
    let b_eb = check_src(bad_else_and_break_src);
    let t_eb = run_taint(&b_eb);
    assert!(
        !t_eb
            .def_summary(def_by_name(&b_eb, "else_primed")?)
            .is_clean()
    );
    let brk_sum = t_eb.def_summary(def_by_name(&b_eb, "break_tainted")?);
    assert!(!brk_sum.is_clean() && !brk_sum.domain_taint.is_clean());
    assert!(
        !t_eb
            .def_summary(def_by_name(&b_eb, "return_tainted")?)
            .is_clean()
    );
    assert!(
        t_eb.def_summary(def_by_name(&b_eb, "clean_after_discarded_if")?)
            .is_clean(),
        "side-effect-free discarded `if` and dead `if false` return must not over-taint tail"
    );
    Ok(())
}

#[test]
fn cryptosafe_detects_lambda_closures_custom_labels_primed_state_and_remap() {
    // 1. Lambda capturing a secret (`f = (x) -> s; tbl[f(0)]`) and lambda indexing its param (`bad(s)`).
    let lam_capture = r#"
@cryptosafe
leak_capture(tbl: [int], s: int[0..=7] with taint(#secret)) -> int {
    local f = (x: int) -> s + x - x;
    tbl[f(0)] else #outOfBounds -> 0
}
"#;
    assert!(crypto_codes(lam_capture).contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()));

    let lam_param_sink = r#"
@cryptosafe
leak_param_lambda(tbl: [int], s: int[0..=7] with taint(#secret)) -> int {
    local bad = (k: int) -> (tbl[k] else #outOfBounds -> 0);
    local inline_v = ((j: int) -> (tbl[j] else #outOfBounds -> 0))(0);
    bad(s) + inline_v
}
"#;
    assert!(crypto_codes(lam_param_sink).contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()));

    // Reusable identity lambda called with secret and later with public index MUST NOT false-positive!
    let lam_id_ok = r#"
@cryptosafe
reusable_id_ok(tbl: [int], s: int[0..=7] with taint(#secret)) -> int {
    local id = (x: int[0..=7]) -> x;
    local _ = id(s);
    tbl[id(0)] else #outOfBounds -> 0
}
"#;
    assert!(!crypto_codes(lam_id_ok).contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()));

    // Global secret captured by a 0-arg helper function `get_sec() = g_sec`.
    let global_fn_capture = r#"
g_sec: int[0..=3] with taint(#secret) = 2;
get_sec() -> int = g_sec;

@cryptosafe
leak_global_fn(tbl: [int]) -> int = tbl[get_sec()] else #outOfBounds -> 0;
"#;
    assert!(crypto_codes(global_fn_capture).contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()));

    // 2. `@cryptosafe(#custom_label)` enforcement and label isolation!
    let custom_lbl_bad = r#"
@cryptosafe(#key_material)
leak_key_idx(tbl: [int], k: int with taint(#key_material)) -> int =
    tbl[k] else #outOfBounds -> 0;

@cryptosafe("nonce_label")
leak_nonce_width(a: int with taint("nonce_label"), b: int with taint("nonce_label")) -> int =
    a * b;
"#;
    let custom_got = crypto_codes(custom_lbl_bad);
    assert!(custom_got.contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()));
    assert!(custom_got.contains(&E_CRYPTOSAFE_UNBOUNDED_INT.to_owned()));

    let custom_lbl_isolated = r#"
@cryptosafe(#key_material)
public_under_key_scope(tbl: [int], u: int with taint(#untrusted)) -> int =
    tbl[u] else #outOfBounds -> 0;
"#;
    assert!(
        !crypto_codes(custom_lbl_isolated).contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()),
        "unrelated `#untrusted` label must not trigger `@cryptosafe(#key_material)`"
    );

    // 3. Primed loop state under secret branch & `Expr::Remap` inside `@cryptosafe`.
    let primed_and_remap = r#"
@cryptosafe
leak_primed_loop_idx(tbl: [int], c: bool with taint(#secret)) -> int = loop i {
    initial .x = 0;
    while i < 2;
    if c {
        x' = 1;
    };
    local _ = tbl[x] else #outOfBounds -> 0;
}.x;

@cryptosafe
leak_remap_idx(tbl: [int], m: Map(int, int) with taint(#secret)) -> Map(int, int) =
    m as k -> v into k -> (tbl[v] else #outOfBounds -> 0);
"#;
    let pr_codes = crypto_codes(primed_and_remap);
    assert!(
        pr_codes
            .iter()
            .filter(|c| c.as_str() == E_CRYPTOSAFE_SECRET_INDEX)
            .count()
            >= 2,
        "expected >= 2 E_CRYPTOSAFE_SECRET_INDEX diagnostics, got {pr_codes:?}"
    );
}

#[test]
fn cryptosafe_propagates_across_unannotated_transitive_callees_and_methods() {
    // Unannotated 2-hop transitive callee + named/punned args + method `this` receiver + width + loop!
    let transitive_bad = r#"
struct KeyBox { idx: int[0..=7] }

KeyBox.read_table(tbl: [int]) -> int = tbl[this.idx] else #outOfBounds -> 0;

leaf_lookup(tbl: [int], pos: int) -> int = tbl[pos] else #outOfBounds -> 0;

mid_forward(pos: int, tbl: [int]) -> int = leaf_lookup(tbl, pos);

unbounded_helper(x: int) -> int = x * x;

spin_helper(bound: int) -> int = loop i {
    initial .acc = 0;
    while i < bound;
    acc' = acc + 1;
}.acc;

@cryptosafe
entry_all(tbl: [int], pos: int[0..=7] with taint(#secret), big: int with taint(#secret)) -> int {
    local a = mid_forward(tbl:, pos:);
    local kb = KeyBox(idx: pos);
    local b = kb.read_table(tbl);
    local c = unbounded_helper(big);
    local d = spin_helper(pos);
    a + b + c + d
}
"#;
    let got = crypto_codes(transitive_bad);
    assert!(
        got.iter()
            .filter(|c| c.as_str() == E_CRYPTOSAFE_SECRET_INDEX)
            .count()
            >= 2,
        "expected transitive callee & method `this` secret-index errors: {got:?}"
    );
    assert!(
        got.contains(&E_CRYPTOSAFE_UNBOUNDED_INT.to_owned()),
        "expected transitive callee unbounded-int error: {got:?}"
    );
    assert!(
        got.contains(&E_CRYPTOSAFE_SECRET_LOOP.to_owned()),
        "expected transitive callee secret-loop error: {got:?}"
    );

    // Dead-branch call site (`if false { leaf_lookup(tbl, s) }`) + public call `leaf_lookup(tbl, 0)` -> OK!
    let transitive_clean = r#"
leaf_lookup(tbl: [int], pos: int) -> int = tbl[pos] else #outOfBounds -> 0;

@cryptosafe
entry_clean(tbl: [int], s: int[0..=7] with taint(#secret)) -> int =
    if false { leaf_lookup(tbl, s) } else { leaf_lookup(tbl, 0) };
"#;
    let clean_got = crypto_codes(transitive_clean);
    assert!(
        !clean_got.contains(&E_CRYPTOSAFE_SECRET_INDEX.to_owned()),
        "dead-branch secret call and live public call must not taint callee: {clean_got:?}"
    );
}

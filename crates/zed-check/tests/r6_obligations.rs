//! Unit and adversarial tests for `zed_check::obligations`:
//! - Surface `@law`, `@ensure`, `@invariant` (struct & loop), `@exhaustive`,
//!   and algebraic claims (`@associative`/`@commutative`/`@idempotent`),
//! - Exact `bool` body, unhandled failure atoms, and forbidding `.refine(...)` inside `@ensure`,
//! - Diagnostic-only `callLocation` enforcement & erased semantic digest invariance,
//! - `@deprecated(use:)` `W_DEPRECATED` verified `BehaviorPreserving` repairs.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::obligations::{
    AlgebraicClaimKind, CallLocationEscapeKind, CheckBuildPolicy, CheckBuildTier,
    E_CALL_LOCATION_ESCAPE, E_ENSURE_FORBIDS_REFINE, E_OBLIGATION_NON_BOOL, E_OBLIGATION_REFUTED,
    E_OBLIGATION_UNHANDLED_ATOM, E_OBLIGATION_UNPROVED, N_UNNEEDED_WAIVER, SurfaceGrade,
    SurfaceObligationKind, W_DEPRECATED, W_OBLIGATION_WAIVER, check_unit_obligations,
    semantic_ast_digest_erasing_call_location,
};
use zed_diag::{RepairSafety, Severity};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn surface_obligations_laws_contracts_algebraic_claims_and_build_tiers() -> TestRes {
    let src = r#"
@law
add_comm(a: int, b: int) -> bool = a + b == b + a;

@law
bool_demorgan(a: bool, b: bool) -> bool = !(a && b) == (!a || !b);

@law
short_circuit_implies() -> bool = false.implies(1 div 0 == 1);

@law
guarded_div(a: int, b: int) -> bool = (b != 0).implies((a div b) == (a div b));

@law
handled_atom() -> bool = (#rejected else #rejected -> true);

@law
u8_nonneg(x: u8) -> bool = x >= 0;

@associative
@commutative
add_int(a: int, b: int) -> int = a + b;

@associative
@commutative
@idempotent
min_int(a: int, b: int) -> int = min(a, b);

@ensure(x + 0 == x)
id_fn(x: int) -> int = x;

@invariant(true)
struct Counter { val: int = 0 }

@exhaustive
match_bool(b: bool) -> int = match b {
    true -> 1,
    false -> 0,
};

loop_with_match(b: bool) -> int = {
    local r = @invariant(true) loop {
        initial k = 0;
        while k < 1;
        break;
    };
    local m = @exhaustive match b {
        true -> 1,
        false -> 0,
    };
    m + r
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let rep = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::TOTAL,
    );
    assert!(rep.is_ok(), "unexpected errors: {:?}", rep.diagnostics);
    assert_eq!(rep.warning_count(), 0);
    assert_eq!(rep.note_count(), 0);
    assert!(rep.obligations.len() >= 15);
    for ob in &rep.obligations {
        assert!(ob.grade.is_proof_grade(), "unproved: {ob:?}");
        assert_eq!(rep.lookup_obligation(ob.obligation_digest), Some(ob));
    }

    // Waivers on proved vs unproved vs refuted obligations across Default/Strict/Total!
    let src_waivers = r#"
@assume("redundant")
@law
always_true() -> bool = true;

@assume("opaque external property")
@law
opaque_law(x: int) -> bool = opaque_pred(x);
"#;
    let p_w = parse_module(FileId(1), src_waivers, &mut interner);
    assert!(p_w.errors.is_empty(), "parse errors: {:?}", p_w.errors);

    let rep_def = check_unit_obligations(
        &p_w.arena,
        &p_w.top_decls,
        &interner,
        Some(src_waivers),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep_def.is_ok());
    assert_eq!(rep_def.note_count(), 1);
    assert_eq!(rep_def.warning_count(), 1);
    assert!(
        rep_def
            .diagnostics
            .iter()
            .any(|d| d.code.0 == N_UNNEEDED_WAIVER)
    );
    assert!(
        rep_def
            .diagnostics
            .iter()
            .any(|d| d.code.0 == W_OBLIGATION_WAIVER)
    );

    let rep_strict = check_unit_obligations(
        &p_w.arena,
        &p_w.top_decls,
        &interner,
        Some(src_waivers),
        CheckBuildPolicy::STRICT,
    );
    assert!(rep_strict.has_errors());
    assert_eq!(
        rep_strict
            .diagnostics
            .iter()
            .filter(|d| d.code.0 == W_OBLIGATION_WAIVER && d.severity == Severity::Error)
            .count(),
        2
    );

    // Unproved without waiver is rejected on Default too!
    let src_unproved = r#"
@law
opaque_no_waiver(x: int) -> bool = opaque_pred(x);
"#;
    let p_u = parse_module(FileId(2), src_unproved, &mut interner);
    let rep_u = check_unit_obligations(
        &p_u.arena,
        &p_u.top_decls,
        &interner,
        Some(src_unproved),
        CheckBuildPolicy::DEFAULT.with_preallocated(true),
    );
    assert!(rep_u.has_errors());
    assert!(
        rep_u
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_OBLIGATION_UNPROVED)
    );
    assert_eq!(CheckBuildPolicy::DEFAULT.tier, CheckBuildTier::Default);
    assert_eq!(AlgebraicClaimKind::Associative.as_str(), "associative");
    assert_eq!(AlgebraicClaimKind::Commutative.as_str(), "commutative");
    assert_eq!(AlgebraicClaimKind::Idempotent.as_str(), "idempotent");
    assert_eq!(SurfaceGrade::Axiom.label(), "Axiom");
    assert_eq!(SurfaceGrade::Bounded.label(), "Bounded");
    assert_eq!(SurfaceGrade::Obligated.label(), "Obligated");
    Ok(())
}

#[test]
fn adversarial_well_formedness_and_refutation_overrides_assume() -> TestRes {
    let src = r#"
// 1. Non-bool law body -> E_OBLIGATION_NON_BOOL
@law
bad_non_bool(x: int) -> int = x + 1;

// 2. Unhandled bare failure atom -> E_OBLIGATION_UNHANDLED_ATOM
@law
bad_atom() -> bool = #rejected;

// 3. Unguarded div by zero (even `b >= 0` allows `b == 0`!) -> E_OBLIGATION_UNHANDLED_ATOM
@law
bad_div_ge_zero(a: int, b: int) -> bool = (b >= 0).implies((a div b) == 0);

// 4. Residual `.refine(...)` inside `@ensure` -> E_ENSURE_FORBIDS_REFINE
@ensure(x.refine(v -> v > 0) > 0)
bad_ensure_refine(x: int) -> int = x;

// 5. Refuted `@assume(@associative)` on `f64 +` MUST FAIL BUILD even with `@assume`!
@assume("float is close enough")
@associative
bad_float_add(a: f64, b: f64) -> f64 = a + b;

// 6. Refuted subtraction commutativity, addition idempotence, and false law
@commutative
bad_sub_comm(a: int, b: int) -> int = a - b;

@idempotent
bad_add_idemp(a: int, b: int) -> int = a + b;

@law
bad_bool_law(a: bool) -> bool = a && !a;

@law
bad_poly_law(a: int, b: int) -> bool = a - b == b - a;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let rep = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep.has_errors());
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_OBLIGATION_NON_BOOL)
    );
    assert_eq!(
        rep.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_OBLIGATION_UNHANDLED_ATOM)
            .count(),
        2
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_ENSURE_FORBIDS_REFINE)
    );
    let refuted_cnt = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.0 == E_OBLIGATION_REFUTED)
        .count();
    assert_eq!(
        refuted_cnt, 5,
        "expected 5 refutations: {:?}",
        rep.diagnostics
    );
    assert!(rep.obligations.iter().any(|o| {
        o.kind == SurfaceObligationKind::AlgebraicClaim(AlgebraicClaimKind::Associative)
            && o.refuted
            && o.waiver_span.is_some()
    }));
    Ok(())
}

#[test]
fn diagnostic_only_call_location_enforcement_and_erased_semantic_digest() -> TestRes {
    // 1. Valid diagnostic-only uses: `assert`, `log`, `@diagnostic` helper, defaulted `site = callLocation`,
    //    and lexical shadow restoration!
    let src_valid = r#"
@diagnostic
report_pos(x: int, site: int = callLocation) -> int = {
    log(site);
    x
};

@ensure(x >= 0)
checked_inc(x: int) -> int = {
    assert(x >= 0, callLocation);
    local loc = callLocation;
    log(loc);
    local _u = { local loc = 42; loc == 42 };
    x + 1
};
"#;
    let mut interner = Interner::new();
    let p_ok = parse_module(FileId(0), src_valid, &mut interner);
    assert!(p_ok.errors.is_empty(), "parse errors: {:?}", p_ok.errors);
    let rep_ok = check_unit_obligations(
        &p_ok.arena,
        &p_ok.top_decls,
        &interner,
        Some(src_valid),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        rep_ok.call_location_violations.is_empty(),
        "unexpected callLocation violations: {:?}",
        rep_ok.call_location_violations
    );
    assert!(rep_ok.call_location_uses_valid >= 3);

    // 2. Semantic digest invariance: adding/removing diagnostic `callLocation` produces IDENTICAL hash!
    let src_with_loc = r#"
compute(x: int, site: int = callLocation) -> int = {
    assert(x >= 0, callLocation);
    x * 2 + 1
};
"#;
    let src_without_loc = r#"
compute(x: int) -> int = x * 2 + 1;
"#;
    let p_a = parse_module(FileId(1), src_with_loc, &mut interner);
    let p_b = parse_module(FileId(2), src_without_loc, &mut interner);
    assert!(p_a.errors.is_empty(), "p_a parse errors: {:?}", p_a.errors);
    assert!(p_b.errors.is_empty(), "p_b parse errors: {:?}", p_b.errors);
    assert_eq!(
        semantic_ast_digest_erasing_call_location(&p_a.arena, &p_a.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_b.arena, &p_b.top_decls, &interner)
    );

    // 3. Adversarial escapes: pure return, `==`, `@memoized`, pure call, transitive alias, compound RHS!
    let src_bad = r#"
pure_helper(v: int) -> int = v;

leak_return() -> int = callLocation;

leak_eq() -> bool = callLocation == callLocation;

@memoized
leak_memo(x: int) -> int = {
    log(callLocation);
    x + 1
};

leak_pure_call() -> int = pure_helper(callLocation);

leak_alias_return() -> int = {
    local loc = callLocation;
    loc
};

leak_compound_tuple() -> int = {
    local _t = (callLocation == callLocation, 1);
    0
};

leak_infix() -> int = callLocation ~pure_helper~ 1;
"#;
    let p_bad = parse_module(FileId(3), src_bad, &mut interner);
    assert!(p_bad.errors.is_empty(), "parse errors: {:?}", p_bad.errors);
    let rep_bad = check_unit_obligations(
        &p_bad.arena,
        &p_bad.top_decls,
        &interner,
        Some(src_bad),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep_bad.has_errors());
    assert!(
        rep_bad
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::PureValueReturn)
    );
    assert!(
        rep_bad
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::EqualityOrComparison)
    );
    assert!(
        rep_bad
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::MemoizedKey)
    );
    assert!(
        rep_bad
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::PureComputation)
    );
    assert!(
        rep_bad
            .diagnostics
            .iter()
            .all(|d| d.code.0 == E_CALL_LOCATION_ESCAPE)
    );
    Ok(())
}

#[test]
fn deprecated_use_emits_w_deprecated_with_verified_behavior_preserving_repair() -> TestRes {
    let src = r#"
@deprecated(use: "new_add")
old_add(x: int, y: int) -> int = x + y;

new_add(x: int, y: int) -> int = x + y;

@deprecated
bare_old(x: int) -> int = x;

@deprecated(use: "if")
bad_kw_old(x: int) -> int = x;

@deprecated(use: "wrong_arity")
bad_arity_old(x: int) -> int = x;

wrong_arity(x: int, y: int) -> int = x + y;

@deprecated(use: "self_dep")
self_dep(x: int) -> int = x;

caller(a: int, b: int) -> int = {
    local r1 = old_add(a, b);
    local r2 = bare_old(a);
    local r3 = bad_kw_old(a);
    local r4 = bad_arity_old(a);
    local r5 = self_dep(a);
    local _shadowed = {
        local old_add = 99;
        old_add
    };
    r1 + r2 + r3 + r4 + r5 + _shadowed
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let rep = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(rep.is_ok(), "W_DEPRECATED must be warning, not error");
    assert_eq!(
        rep.deprecated_sites.len(),
        5,
        "shadowed `old_add` must not warn: {:?}",
        rep.deprecated_sites
    );
    assert_eq!(rep.warning_count(), 5);
    for d in &rep.diagnostics {
        assert_eq!(d.code.0, W_DEPRECATED);
        assert_eq!(d.severity, Severity::Warning);
    }

    // Valid `@deprecated(use: "new_add")` carries a verified `BehaviorPreserving` repair edit!
    let old_add_sym = interner.intern("old_add");
    let site = rep
        .deprecated_sites
        .iter()
        .find(|s| s.callee == old_add_sym)
        .ok_or("missing old_add site")?;
    assert_eq!(site.replacement.as_deref(), Some("new_add"));
    let repair = site
        .repair
        .as_ref()
        .ok_or("expected verified repair on old_add")?;
    assert_eq!(repair.safety, RepairSafety::BehaviorPreserving);
    assert!(repair.is_machine_applicable());

    // Applying the repair removes `old_add` call cleanly and re-parses with 0 errors!
    let patched = repair.apply(src, FileId(0))?;
    assert!(patched.contains("local r1 = new_add(a, b);"));
    let p_after = parse_module(FileId(0), &patched, &mut interner);
    assert!(p_after.errors.is_empty());
    let rep_after = check_unit_obligations(
        &p_after.arena,
        &p_after.top_decls,
        &interner,
        Some(&patched),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        !rep_after
            .deprecated_sites
            .iter()
            .any(|s| s.callee == old_add_sym)
    );

    // Bare, keyword, arity-mismatched, and self-referential `@deprecated` emit warning with NO broken repair!
    for other in rep
        .deprecated_sites
        .iter()
        .filter(|s| s.callee != old_add_sym)
    {
        assert!(
            other.repair.is_none(),
            "invalid/absent use: must not attach broken edit: {other:?}"
        );
    }
    Ok(())
}

#[test]
fn edge_paths_wf_intervals_call_loc_and_deprecated() -> TestRes {
    let mut interner = Interner::new();

    // 1. Short-circuit `&&`, `if`, `match` atom handling well-formedness (zero WF errors) + proved intervals/algebraic claims!
    let src_wf_ok = r#"
@law
and_guards(a: int, b: int) -> bool = (b > 0) && ((a div b) == (a div b));

@law
if_guard(a: int, b: int) -> bool = if b < 0 { (a div b) == (a div b) } else { true };

@law
match_atom() -> bool = match #ok { #ok -> true, _ -> false };
"#;
    let p_wf = parse_module(FileId(0), src_wf_ok, &mut interner);
    assert!(p_wf.errors.is_empty(), "parse errors: {:?}", p_wf.errors);
    let rep_wf = check_unit_obligations(
        &p_wf.arena,
        &p_wf.top_decls,
        &interner,
        Some(src_wf_ok),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        !rep_wf
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_OBLIGATION_UNHANDLED_ATOM || d.code.0 == E_OBLIGATION_NON_BOOL),
        "unexpected WF errors: {:?}",
        rep_wf.diagnostics
    );

    let src_ok = r#"
@law
ge1_guard(a: int, b: int) -> bool = (b >= 1).implies((a mod b) == (a mod b));

@law
lit_div(a: int) -> bool = (a div 2) == (a div 2);

@law
u16_gt(x: u16) -> bool = x + 1 > 0;

@law
u32_le(x: u32) -> bool = 0 <= x;

@law
u64_lt(x: u64) -> bool = -1 < x;

@associative
@commutative
mul_int(a: int, b: int) -> int = a * b;

@associative
@commutative
@idempotent
max_int(a: int, b: int) -> int = max(a, b);
"#;
    let p_ok = parse_module(FileId(4), src_ok, &mut interner);
    assert!(p_ok.errors.is_empty(), "parse errors: {:?}", p_ok.errors);
    let rep_ok = check_unit_obligations(
        &p_ok.arena,
        &p_ok.top_decls,
        &interner,
        Some(src_ok),
        CheckBuildPolicy::TOTAL,
    );
    assert!(
        rep_ok.is_ok(),
        "unexpected errors: {:?}",
        rep_ok.diagnostics
    );
    assert!(rep_ok.obligations.iter().all(|o| o.grade.is_proof_grade()));

    // 2. Non-bool string/float bodies + refuted non-commutative / non-idempotent / float `*` algebraic claims.
    let src_bad_obs = r#"
@law
str_body() -> bool = "not_bool";

@law
flt_body() -> bool = 1.5;

@commutative
sub_int(a: int, b: int) -> int = a - b;

@idempotent
add_not_idemp(a: int, b: int) -> int = a + b;

@associative
mul_f32(a: f32, b: f32) -> f32 = a * b;
"#;
    let p_bad = parse_module(FileId(1), src_bad_obs, &mut interner);
    assert!(p_bad.errors.is_empty(), "parse errors: {:?}", p_bad.errors);
    let rep_bad = check_unit_obligations(
        &p_bad.arena,
        &p_bad.top_decls,
        &interner,
        Some(src_bad_obs),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        rep_bad
            .diagnostics
            .iter()
            .filter(|d| d.code.0 == E_OBLIGATION_NON_BOOL)
            .count(),
        2
    );
    assert_eq!(
        rep_bad
            .diagnostics
            .iter()
            .filter(|d| d.code.0 == E_OBLIGATION_REFUTED)
            .count(),
        3
    );

    // 3. `callLocation` branch condition, non-diagnostic record field, compound RHS, and tuple/array/lambda walks.
    let src_loc_edges = r#"
branch_leak() -> int = if callLocation == 0 { 1 } else { 2 };

record_leak() -> int = {
    local r = { loc: callLocation };
    r
};

compound_rhs_leak() -> int = {
    local y = callLocation + 1;
    y
};

array_tuple_ok(x: int) -> int = {
    local a = [x, x + 1];
    local t = (x, a);
    log(callLocation);
    x
};
"#;
    let p_loc = parse_module(FileId(2), src_loc_edges, &mut interner);
    assert!(p_loc.errors.is_empty(), "parse errors: {:?}", p_loc.errors);
    let rep_loc = check_unit_obligations(
        &p_loc.arena,
        &p_loc.top_decls,
        &interner,
        Some(src_loc_edges),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        rep_loc
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::EqualityOrComparison)
    );
    assert!(
        rep_loc
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::PureComputation)
    );
    assert!(
        rep_loc
            .call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::PureValueReturn)
    );
    assert!(rep_loc.call_location_uses_valid >= 1);

    // 4. `@deprecated` edge cases: non-string arg, nested fn param shadowing, top-level bind caller.
    let src_dep_edges = r#"
@deprecated(use: 123)
bad_arg_fn(x: int) -> int = x;

@deprecated(use: "good_fn")
old_fn(x: int) -> int = x;

good_fn(x: int) -> int = x;

caller_bind = old_fn(1);

shadow_param(old_fn: int) -> int = {
    local a = bad_arg_fn(old_fn);
    a
};
"#;
    let p_dep = parse_module(FileId(3), src_dep_edges, &mut interner);
    assert!(p_dep.errors.is_empty(), "parse errors: {:?}", p_dep.errors);
    let rep_dep = check_unit_obligations(
        &p_dep.arena,
        &p_dep.top_decls,
        &interner,
        Some(src_dep_edges),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(rep_dep.deprecated_sites.len(), 2);
    assert!(rep_dep.deprecated_sites.iter().any(|s| s.repair.is_some()));
    assert!(rep_dep.deprecated_sites.iter().any(|s| s.repair.is_none()));
    Ok(())
}

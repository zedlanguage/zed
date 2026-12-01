//! Integration tests for `RepairSafety` classification, `active_constraints`
//! extraction, `DiagnosticFixPlan` filtering, and catalog completeness across
//! `zed-check`, `zed-syntax`, and `zed-diag`.

use zed_check::check_module_source;
use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_CONTRACT_NOT_BOOL, E_DUPLICATE_FIELD,
    E_GUARDED_OR_PAT_OVERLAP, E_INFIX_PRECEDENCE, E_INVALID_ELSE_PAT, E_INVALID_KEY_TYPE,
    E_INVALID_OPERATOR, E_INVALID_RANGE, E_MATCH_GUARD_NOT_BOOL, E_MISSING_FIELD,
    E_NO_MATCHING_OVERLOAD, E_NON_EXHAUSTIVE_MATCH, E_NON_FINITE_OP, E_NOT_CALLABLE,
    E_OR_PAT_BINDING_MISMATCH, E_OVERLOAD_OVERLAP, E_POSITIONAL_CTOR, E_RETURN_TYPE_MISMATCH,
    E_TYPE_MISMATCH, E_TYPE_REFUSAL, E_UNBOUND, E_UNDISCRIMINATED_PAT, E_UNHANDLED_FAILURE,
    E_UNKNOWN_FIELD, E_UNKNOWN_TYPE, E_UNREACHABLE_MATCH_ARM, W_UNREACHABLE_HANDLER,
};
use zed_check::diag_constraints::{
    MAX_ACTIVE_CONSTRAINTS, collect_active_constraints, is_refined_domain_type,
};
use zed_check::{E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, TypeEnv};
use zed_diag::{DiagnosticFixPlan, RepairSafety, lookup_rule, render_json, render_plain};
use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, SourceMap};
use zed_syntax::parse_module;
use zed_types::{FloatDomain, TypeArena};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn check_src(src: &str) -> (SourceMap, zed_check::TypedUnit) {
    let mut sources = SourceMap::new();
    let file = match sources.add_file_raw("test.zed", src) {
        Ok(f) => f,
        Err(_) => FileId(0),
    };
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(file, src, &mut interner);
    (sources, typed)
}

#[test]
fn repair_safety_classifications_cover_format_preserving_local_and_api_tiers() -> TestRes {
    // 1. FormatOnly on grouping-preserving parenthesization vs non-FormatOnly on competing groupings.
    let (_s1, t1) = check_src(
        "times(x: int, y: int) -> int = x * y;\nf(a: int, b: int) -> int = a ~times~ -b;\n",
    );
    let infix_diag = t1
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INFIX_PRECEDENCE)
        .ok_or("expected E_INFIX_PRECEDENCE")?;
    assert_eq!(infix_diag.repairs.len(), 1);
    assert_eq!(infix_diag.repairs[0].safety, RepairSafety::FormatOnly);

    let (_s1b, t1b) =
        check_src("times(x: int, y: int) -> int = x * y;\ng() -> int = 2 + 3 ~times~ 4;\n");
    let amb_infix = t1b
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INFIX_PRECEDENCE)
        .ok_or("expected E_INFIX_PRECEDENCE on mixed infix")?;
    assert_eq!(amb_infix.repairs.len(), 2);
    assert!(
        amb_infix
            .repairs
            .iter()
            .all(|r| r.safety == RepairSafety::LocalControlOrFallback),
        "competing infix groupings must not be FormatOnly, got {:?}",
        amb_infix.repairs
    );

    // 2. BehaviorPreserving: positional struct constructor labeling, field typo,
    //    unreachable match arm deletion, and guarded or-pattern split.
    let (_s2, t2) = check_src("struct Pt { x: int, y: int }\nmk() -> Pt = Pt(1, 2);\n");
    let pos_diag = t2
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_POSITIONAL_CTOR)
        .ok_or("expected E_POSITIONAL_CTOR")?;
    assert!(
        !pos_diag.repairs.is_empty()
            && pos_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::BehaviorPreserving)
    );

    let (_s3, t3) = check_src("struct Boxed { value: int }\nget(b: Boxed) -> int = b.valu;\n");
    let typo_diag = t3
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNKNOWN_FIELD)
        .ok_or("expected E_UNKNOWN_FIELD")?;
    assert!(
        !typo_diag.repairs.is_empty()
            && typo_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::BehaviorPreserving)
    );

    let (_s4, t4) = check_src("f(b: bool) -> int = match b { true -> 1, false -> 0, _ -> 2 };\n");
    let unreach_diag = t4
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNREACHABLE_MATCH_ARM)
        .ok_or("expected E_UNREACHABLE_MATCH_ARM")?;
    assert!(
        !unreach_diag.repairs.is_empty()
            && unreach_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::BehaviorPreserving)
    );

    let (_s5, t5) = check_src("f(x: int) -> int = match x { (a | a) where a > 0 -> a, _ -> 0 };\n");
    let or_diag = t5
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_GUARDED_OR_PAT_OVERLAP)
        .ok_or("expected E_GUARDED_OR_PAT_OVERLAP")?;
    assert!(
        !or_diag.repairs.is_empty()
            && or_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::BehaviorPreserving)
    );

    // 3. LocalControlOrFallback + ApiChanging on division-by-zero + FixPlan filtering.
    let (s6, t6) = check_src("f(x: int[0..=10], d: int) -> int = 10 / d;\n");
    let div_diag = t6
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .ok_or("expected E_UNHANDLED_FAILURE")?;
    let local_count = div_diag
        .repairs
        .iter()
        .filter(|r| r.safety == RepairSafety::LocalControlOrFallback)
        .count();
    let api_count = div_diag
        .repairs
        .iter()
        .filter(|r| r.safety == RepairSafety::ApiChanging)
        .count();
    assert_eq!(
        local_count, 2,
        "expected else + guard repairs as LocalControlOrFallback"
    );
    assert_eq!(
        api_count, 1,
        "expected widen return annotation as ApiChanging"
    );

    let plan_pres =
        DiagnosticFixPlan::from_diagnostics(t6.diags.as_slice(), RepairSafety::BehaviorPreserving);
    assert!(plan_pres.is_empty());
    assert_eq!(plan_pres.skipped_repairs, 3);

    let plan_local = DiagnosticFixPlan::from_diagnostics(
        t6.diags.as_slice(),
        RepairSafety::LocalControlOrFallback,
    );
    assert_eq!(plan_local.entries.len(), 2);
    assert_eq!(plan_local.skipped_repairs, 1);
    assert!(
        plan_local
            .render_json(&s6)
            .contains(r#""max_safety":"local-control-or-fallback""#)
    );

    let plan_api =
        DiagnosticFixPlan::from_diagnostics(t6.diags.as_slice(), RepairSafety::ApiChanging);
    assert_eq!(plan_api.entries.len(), 3);
    assert_eq!(plan_api.skipped_repairs, 0);

    // 4. LocalControlOrFallback: non-exhaustive match, local mismatch, remap collision.
    let (_s7, t7) = check_src("f(b: bool) -> int = match b { true -> 1 };\n");
    let ne_diag = t7
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_NON_EXHAUSTIVE_MATCH)
        .ok_or("expected E_NON_EXHAUSTIVE_MATCH")?;
    assert!(
        !ne_diag.repairs.is_empty()
            && ne_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::LocalControlOrFallback)
    );

    let (_s8, t8) = check_src("f() -> int = { x: int = true; 0 };\n");
    let local_mm = t8
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_TYPE_MISMATCH)
        .ok_or("expected E_TYPE_MISMATCH")?;
    assert!(
        !local_mm.repairs.is_empty()
            && local_mm
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::LocalControlOrFallback)
    );

    // 5. ApiChanging: return type mismatch & ambiguous overload disambiguation.
    let (_s9, t9) = check_src("f() -> int = true;\n");
    let ret_mm = t9
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_RETURN_TYPE_MISMATCH)
        .ok_or("expected E_RETURN_TYPE_MISMATCH")?;
    assert!(
        !ret_mm.repairs.is_empty()
            && ret_mm
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::ApiChanging)
    );

    let (_s10, t10) = check_src(
        "g(a: int, b: int | bool) -> int = a;\ng(a: int | bool, b: int) -> int = b;\nmain() -> int = g(1, 2);\n",
    );
    let amb_diag = t10
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_AMBIGUOUS_CALL)
        .ok_or("expected E_AMBIGUOUS_CALL")?;
    assert!(
        !amb_diag.repairs.is_empty()
            && amb_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::ApiChanging)
    );
    Ok(())
}

#[test]
fn active_constraints_populated_on_division_bounds_key_and_remap_failures() -> TestRes {
    // 1. Division failure inside live narrowed branch + unrefined params filtered out.
    let (s1, t1) = check_src(
        "f(x: int[0..=10], d: int, u: int) -> int = if x >= 5 { q: int = 10 / d; q } else { 0 };\n",
    );
    let div_diag = t1
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .ok_or("expected E_UNHANDLED_FAILURE")?;
    assert_eq!(div_diag.active_constraints, vec!["x: int[5..=10]"]);
    let plain = render_plain(div_diag, &s1);
    assert!(plain.contains("constraints: x: int[5..=10]"));
    let json = render_json(div_diag, &s1);
    assert!(json.contains(r#""active_constraints":["x: int[5..=10]"]"#));

    // 2. Narrowed variable ordered BEFORE declared refined domain premise.
    let (_s2, t2) = check_src(
        "f(a: int[0..=10], r: f64[0.0..=1.0]) -> int[0..=5] = if a >= 2 { return a; } else { 0 };\n",
    );
    let ret_diag = t2
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_RETURN_TYPE_MISMATCH)
        .ok_or("expected E_RETURN_TYPE_MISMATCH")?;
    assert!(
        ret_diag.active_constraints.len() == 2
            && ret_diag.active_constraints[0] == "a: int[2..=10]"
            && ret_diag.active_constraints[1].starts_with("r: f64["),
        "unexpected active_constraints: {:?}",
        ret_diag.active_constraints
    );

    // 3. Invalid NaN-capable float key carries live domain constraint.
    let (_s3, t3) = check_src("f(k: f64, lo: int[1..=4]) -> int = { m = Map((k, 1)); 0 };\n");
    let key_diag = t3
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_INVALID_KEY_TYPE)
        .ok_or("expected E_INVALID_KEY_TYPE")?;
    assert_eq!(key_diag.active_constraints, vec!["lo: int[1..=4]"]);

    // 4. Remap collision carries both refined key-parameter domain and enclosing domain.
    let (_s4, t4) = check_src(
        "f(n: int[1..=8], xs: Map(int[0..=5], int)) -> Map(int, int) = xs.rekey(k -> k mod 3);\n",
    );
    let remap_diag = t4
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_REMAP_COLLISION)
        .ok_or("expected E_REMAP_COLLISION")?;
    assert!(
        remap_diag
            .active_constraints
            .iter()
            .any(|c| c == "k: int[0..=5]"),
        "missing remap key constraint: {:?}",
        remap_diag.active_constraints
    );
    assert!(
        remap_diag
            .active_constraints
            .iter()
            .any(|c| c == "n: int[1..=8]"),
        "missing enclosing constraint: {:?}",
        remap_diag.active_constraints
    );
    assert!(
        !remap_diag.repairs.is_empty()
            && remap_diag
                .repairs
                .iter()
                .all(|r| r.safety == RepairSafety::LocalControlOrFallback)
    );

    // 5. Cap at MAX_ACTIVE_CONSTRAINTS (8) deterministically when >8 refined params exist,
    //    plus deduplication & cap when remap key-param constraint overlaps enclosing scope.
    let (_s5, t5) = check_src(
        "f(a1: int[0..=1], a2: int[0..=2], a3: int[0..=3], a4: int[0..=4], a5: int[0..=5], a6: int[0..=6], a7: int[0..=7], a8: int[0..=8], a9: int[0..=9], d: int) -> int = 10 / d;\n",
    );
    let capped = t5
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_UNHANDLED_FAILURE)
        .ok_or("expected E_UNHANDLED_FAILURE")?;
    assert_eq!(capped.active_constraints.len(), MAX_ACTIVE_CONSTRAINTS);
    assert_eq!(capped.active_constraints[0], "a1: int[0..=1]");
    assert_eq!(capped.active_constraints[7], "a8: int[0..=8]");

    let (_s6, t6) = check_src(
        "f(k: int[0..=5], a1: int[0..=1], a2: int[0..=2], a3: int[0..=3], a4: int[0..=4], a5: int[0..=5], a6: int[0..=6], a7: int[0..=7], a8: int[0..=8], xs: Map(int[0..=5], int)) -> Map(int, int) = xs.rekey(k -> k mod 3);\n",
    );
    let remap_capped = t6
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_REMAP_COLLISION)
        .ok_or("expected E_REMAP_COLLISION")?;
    assert_eq!(
        remap_capped.active_constraints.len(),
        MAX_ACTIVE_CONSTRAINTS
    );
    assert_eq!(
        remap_capped
            .active_constraints
            .iter()
            .filter(|c| c.as_str() == "k: int[0..=5]")
            .count(),
        1
    );

    // 6. Contract predicate error (`@ensure`) attaches active refined parameter constraints.
    let (_s7, t7) = check_src("@ensure(x + 1)\nf(x: int[0..=10]) -> int = x;\n");
    let contract_diag = t7
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_CONTRACT_NOT_BOOL)
        .ok_or("expected E_CONTRACT_NOT_BOOL")?;
    assert_eq!(contract_diag.active_constraints, vec!["x: int[0..=10]"]);
    Ok(())
}

#[test]
fn diag_constraints_unit_edges_and_catalog_coverage() -> TestRes {
    let mut arena = TypeArena::new();
    assert!(is_refined_domain_type(&arena, arena.never));
    assert!(!is_refined_domain_type(&arena, arena.int_ty));
    assert!(!is_refined_domain_type(&arena, arena.f64_ty));
    assert!(!is_refined_domain_type(&arena, arena.f32_ty));
    assert!(!is_refined_domain_type(&arena, arena.f16_ty));
    assert!(!is_refined_domain_type(&arena, arena.bf16_ty));
    assert!(!is_refined_domain_type(&arena, arena.bool_ty));
    assert!(!is_refined_domain_type(&arena, arena.str_ty));

    let iv = arena.int_interval(Interval::closed(
        zed_domains::Bound::Finite(Int::zero()),
        zed_domains::Bound::Finite(Int::from(10i64)),
    ));
    let zero = arena.int_singleton(Int::zero());
    let diff = arena.diff(arena.int_ty, zero);
    let f64_r = arena.float(FloatDomain::F64(FloatInterval64::nan_only()));
    let f32_r = arena.float(FloatDomain::F32(FloatInterval32::nan_only()));
    let f16_r = arena.float(FloatDomain::F16(FloatInterval16::nan_only()));
    let bf16_r = arena.float(FloatDomain::Bf16(FloatIntervalBf16::nan_only()));
    assert!(is_refined_domain_type(&arena, iv));
    assert!(is_refined_domain_type(&arena, diff));
    assert!(is_refined_domain_type(&arena, f64_r));
    assert!(is_refined_domain_type(&arena, f32_r));
    assert!(is_refined_domain_type(&arena, f16_r));
    assert!(is_refined_domain_type(&arena, bf16_r));

    // Empty TypeEnv returns empty active constraints.
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let env = TypeEnv::new(&resolved, &mut interner);
    assert!(collect_active_constraints(&env, &interner).is_empty());

    // Every zed-check diagnostic constant must exist in zed_diag::lookup_rule.
    let check_codes = [
        E_TYPE_MISMATCH,
        E_RETURN_TYPE_MISMATCH,
        E_UNHANDLED_FAILURE,
        E_UNBOUND,
        E_UNKNOWN_TYPE,
        E_INVALID_RANGE,
        E_NOT_CALLABLE,
        E_ARITY_MISMATCH,
        E_NO_MATCHING_OVERLOAD,
        E_AMBIGUOUS_CALL,
        E_OVERLOAD_OVERLAP,
        E_UNKNOWN_FIELD,
        E_DUPLICATE_FIELD,
        E_MISSING_FIELD,
        E_POSITIONAL_CTOR,
        E_INFIX_PRECEDENCE,
        E_INVALID_OPERATOR,
        E_CONTRACT_NOT_BOOL,
        E_TYPE_REFUSAL,
        E_NON_EXHAUSTIVE_MATCH,
        E_UNREACHABLE_MATCH_ARM,
        E_OR_PAT_BINDING_MISMATCH,
        E_GUARDED_OR_PAT_OVERLAP,
        E_MATCH_GUARD_NOT_BOOL,
        E_UNDISCRIMINATED_PAT,
        E_INVALID_KEY_TYPE,
        E_NON_FINITE_OP,
        E_INVALID_ELSE_PAT,
        W_UNREACHABLE_HANDLER,
        E_REMAP_COLLISION,
        E_REMAP_UNPROVED_INJECTIVE,
    ];
    for code in check_codes {
        assert!(
            lookup_rule(code).is_some(),
            "missing offline rule catalog entry for {code}"
        );
    }
    Ok(())
}

//! Regression tests for bounded morphism arrow lowering (`L .. U -> R`),
//! wildcard/anonymous `for`-loop `*.` mutating-call injectivity checks,
//! surface obligation statement-block guards, and content-addressed prelude
//! facet trust in `UserFacetChecker::with_prelude`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::diag::{E_INVALID_KEY_TYPE, E_INVALID_RANGE, E_TYPE_MISMATCH};
use zed_check::gen_check::disjoint_ast::{
    E_GEN_NON_INJECTIVE_MUT_KEY, find_non_injective_mut_calls,
};
use zed_check::obligations::{CheckBuildPolicy, SurfaceGrade, check_unit_obligations};
use zed_check::unit_check::{FacetReadStage, UserFacetChecker};
use zed_check::{
    E_GEN_NON_DISJOINT_MUT, check_module_source, check_unit, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetRegistry, FacetTarget, FiniteLattice,
    PRELUDE_FACET_COUNT, PrintedForm, TransferClass, TypeChangeKind,
};

type TestRes = Result<(), Box<dyn Error>>;

fn check_with_colls(src: &str) -> Vec<(String, String)> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors on `{src}`: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "unexpected resolve errors on `{src}`: {:?}",
        resolved.errors
    );
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| (d.code.0.to_owned(), d.headline.clone()))
        .collect()
}

fn assert_has_code(src: &str, code: &str, ctx: &str) {
    let diags = check_with_colls(src);
    assert!(
        diags.iter().any(|(c, _)| c == code),
        "{ctx}: expected `{code}`, got {diags:?}"
    );
}

fn assert_clean(src: &str, ctx: &str) {
    let diags = check_with_colls(src);
    assert!(
        diags.is_empty(),
        "{ctx}: expected clean check, got {diags:?}"
    );
}

#[test]
fn bounded_arrow_rejects_callable_and_wider_domain_and_accepts_exact_map() {
    // Open-permission callable `int -> int` must NOT subtype `0 .. 0 -> int`.
    assert_has_code(
        r#"
use_m(m: 0 .. 0 -> int) -> int = m[0];
bad() -> int = use_m(x -> 0);
"#,
        E_TYPE_MISMATCH,
        "callable int -> int must not satisfy bounded morphism 0 .. 0 -> int",
    );

    // `int .. int -> int` must NOT subtype `int[0..<10] .. int[0..<10] -> int`.
    assert_has_code(
        r#"
take_narrow(m: int[0..<10] .. int[0..<10] -> int) -> int = m[0];
pass_wide(w: int .. int -> int) -> int = take_narrow(w);
"#,
        E_TYPE_MISMATCH,
        "wider bounded morphism must not subtype narrower upper bound",
    );

    // Inverted bounds `1 .. 0 -> int` (`L` not subtype of `U`) must emit E_INVALID_RANGE.
    assert_has_code(
        "bad_bounds(m: 1 .. 0 -> int) -> int = 0;",
        E_INVALID_RANGE,
        "inverted bounded morphism bounds L > U must fail with E_INVALID_RANGE",
    );

    // Invalid NaN-capable upper bound `0 .. f64 -> int` emits E_INVALID_KEY_TYPE + E_INVALID_RANGE.
    assert_has_code(
        "bad_key(m: 0 .. f64 -> int) -> int = 0;",
        E_INVALID_KEY_TYPE,
        "NaN-capable float upper bound must emit E_INVALID_KEY_TYPE",
    );

    // Positive controls:
    // - Stronger guarantee (`int[0..<10] .. int[0..<10] -> int`) and narrower permission
    //   (`0 .. 0 -> int`) both satisfy `0 .. int[0..<10] -> int` and index totally at `0`;
    // - Map literal `{ 0 -> 42 }` (`never .. 0 -> 42`) satisfies `never .. 0 -> int`;
    // - Open upper bound `0 .. _ -> int` lowers cleanly without rejecting `Any` as a key.
    assert_clean(
        r#"
use_bounded(m: 0 .. int[0..<10] -> int) -> int = m[0];
pass_exact(e: 0 .. 0 -> int) -> int = use_bounded(e);
pass_wide_guar(e: int[0..<10] .. int[0..<10] -> int) -> int = use_bounded(e);
use_partial(m: Never .. 0 -> int) -> int = m[0] else #notFound -> 0;
ok_map() -> int = use_partial({ 0 -> 42 });
open_perm(m: 0 .. _ -> int) -> int = m[0];
"#,
        "bounded morphism positive controls must check cleanly",
    );
}

#[test]
fn wildcard_for_binders_enforce_mutating_call_injectivity() {
    assert_has_code(
        r#"
int.bump(n: int) -> int = this + n;
bad_wild(c: int) = for _ in 0..<2 { c*.bump(1) };
"#,
        E_GEN_NON_DISJOINT_MUT,
        "wildcard for over size > 1 must reject unindexed `*.` call",
    );

    assert_has_code(
        r#"
int.bump(n: int) -> int = this + n;
bad_mixed(c: [int]) = for _ in 0..<2, j in 0..<3 { c[j]*.bump(1) };
"#,
        E_GEN_NON_INJECTIVE_MUT_KEY,
        "mixed wildcard + named binder over size > 1 must reject non-injective `c[j]*.bump(1)`",
    );

    // Positive controls: single-element wildcard ranges remain sound and accepted.
    assert_clean(
        r#"
int.bump(n: int) -> int = this + n;
ok_single_wild(c: int) = for _ in 0..<1 { c*.bump(1) };
ok_single_mixed(c: [int]) = for _ in 0..<1, j in 0..<3 { c[j]*.bump(1) };
"#,
        "single-element wildcard ranges remain accepted",
    );

    // IndexedDef path (`indexed_check.rs`) also rejects unindexed `*.` over size > 1.
    assert_has_code(
        r#"
int.bump(n: int) -> int = this + n;
bad_idx(c: int) = { local out[i in 0..<2] = { _ = c*.bump(1); i }; out };
"#,
        E_GEN_NON_DISJOINT_MUT,
        "indexed def over size > 1 must reject unindexed `*.` call",
    );
    assert_clean(
        r#"
int.bump(n: int) -> int = this + n;
ok_idx(c: int) = { local out[i in 0..<1] = { _ = c*.bump(1); i }; out };
"#,
        "indexed def over size 1 remains accepted",
    );
}

#[test]
fn disjoint_mut_empty_key_params_still_rejects_indexed_and_unindexed_calls() {
    let src = r#"
int.bump(n: int) -> int = this + n;
f(c: int, arr: [int]) = {
    _ = c*.bump(1);
    _ = arr[0]*.bump(1);
    0
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    assert!(resolved.errors.is_empty());
    assert!(!typed.has_errors());

    let env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
    let inputs = zed_check::infer::CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let Some(zed_syntax::ast::Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[1])
    else {
        panic_impossible_decl(&parsed.top_decls);
        return;
    };
    let violations = find_non_injective_mut_calls(&env, &inputs, *body, &[]);
    assert_eq!(
        violations.len(),
        2,
        "empty key_params must report both unindexed and constant-indexed `*.` calls: {violations:?}"
    );
    assert!(violations.iter().all(|v| v.unindexed));
}

fn panic_impossible_decl(decls: &[zed_syntax::ast::DeclId]) {
    assert!(
        !decls.is_empty(),
        "expected function declaration at index 1"
    );
    assert_eq!(decls.len(), 0, "expected Decl::Function at top_decls[1]");
}

#[test]
fn surface_eval_blocks_with_statements_are_not_checked_exhaustive() {
    let src = r#"
@law
stmt_return_law(b: bool) -> bool {
    if b { return false; };
    true
}

@law
ground_stmt_law() -> bool {
    local x = false;
    true
}

@law
empty_block_law(b: bool) -> bool { true }
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let rep = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    let find = |needle: &str| rep.obligations.iter().find(|o| o.name.contains(needle));

    assert!(
        find("stmt_return_law").is_some_and(|o| o.grade != SurfaceGrade::CheckedExhaustive),
        "statement block law must never be graded CheckedExhaustive: {:?}",
        find("stmt_return_law")
    );
    assert!(
        find("ground_stmt_law").is_some_and(|o| o.grade != SurfaceGrade::CheckedExhaustive),
        "ground statement block law must never be graded CheckedExhaustive: {:?}",
        find("ground_stmt_law")
    );
    assert!(
        find("empty_block_law").is_some_and(|o| o.grade == SurfaceGrade::CheckedExhaustive),
        "empty-statement block law must still be graded CheckedExhaustive"
    );
}

#[test]
fn surface_wf_and_exhaustive_do_not_unwrap_statement_blocks() {
    let src = r#"
@law
non_bool_with_stmt() -> bool {
    if true { return true; };
    42
}

@law
non_bool_empty_block() -> bool { 42 }

@exhaustive
exh_with_stmt(b: bool) -> int {
    local x = 1;
    match b {
        true -> x,
        false -> 0,
    }
}

@exhaustive
exh_empty_block(b: bool) -> int {
    match b {
        true -> 1,
        false -> 0,
    }
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let rep = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    );
    let find = |needle: &str| rep.obligations.iter().find(|o| o.name.contains(needle));

    assert!(
        find("exh_with_stmt").is_some_and(|o| o.grade != SurfaceGrade::CheckedExhaustive),
        "@exhaustive over statement block must not unwrap past statements"
    );
    assert!(
        find("exh_empty_block").is_some_and(|o| o.grade == SurfaceGrade::CheckedExhaustive),
        "@exhaustive over empty-statement block must still grade CheckedExhaustive"
    );

    // `non_bool_empty_block` triggers `E_OBLIGATION_NON_BOOL`, whereas `non_bool_with_stmt`
    // must not be falsely flagged solely from its tail while statements remain uninspected.
    let non_bool_diags: Vec<(&str, &str)> = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.0 == "E_OBLIGATION_NON_BOOL")
        .map(|d| (d.code.0, d.headline.as_str()))
        .collect();
    assert_eq!(
        non_bool_diags.len(),
        1,
        "expected only empty-statement block `{{ 42 }}` to trigger non-bool check, got {non_bool_diags:?}"
    );
}

#[test]
fn user_facet_with_prelude_trusts_only_canonical_content_ids() -> TestRes {
    // Forged `Evidence` facet reusing prelude name `"associative"` with a custom lattice.
    let mut forged_reg = FacetRegistry::empty();
    let forged_def = FacetDef::new(FacetDefInput {
        name: "associative".into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: FiniteLattice::trivial("forged"),
        has_holds: true,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::FUNCTION,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let forged_id = forged_reg.register_facet(forged_def)?;

    let forged_checker = UserFacetChecker::with_prelude(&forged_reg);
    assert!(
        forged_checker.record(forged_id).is_none(),
        "forged facet with prelude name must not receive Proved trust"
    );
    let read_err = forged_checker.check_read_stage(
        &forged_reg,
        "associative",
        FacetReadStage::CompileTime,
        Span::synthetic(),
    );
    assert!(
        read_err.is_err(),
        "forged facet must fail verified read-stage lookup"
    );

    // Positive control: canonical prelude registry seeds all 24 Proved records.
    let canon_reg = FacetRegistry::with_prelude();
    let canon_checker = UserFacetChecker::with_prelude(&canon_reg);
    let mut proved_count = 0usize;
    for def in zed_types::prelude_facet_defs() {
        let rec = canon_checker.record(def.id);
        assert!(
            rec.is_some_and(|r| r.grade == zed_check::facet::ProofGrade::Proved),
            "canonical prelude facet `{}` must be seeded as Proved",
            def.name
        );
        proved_count += 1;
    }
    assert_eq!(proved_count, PRELUDE_FACET_COUNT);
    if let Some(assoc_id) = canon_reg.id_by_name("associative") {
        let assoc_rec = canon_checker.record(assoc_id);
        assert!(assoc_rec.is_some_and(|r| r.licenses_rewrite));
    }
    Ok(())
}

//! Adversarial soundness regressions for `zed_check::obligations` covering
//! every Round-2 soundness audit counterexample (`P0-3A..C`, `P0-4A..B`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::obligations::{
    CallLocationEscapeKind, CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, E_ENSURE_FORBIDS_REFINE,
    E_OBLIGATION_NON_BOOL, E_OBLIGATION_REFUTED, E_OBLIGATION_UNHANDLED_ATOM, SurfaceGrade,
    check_unit_obligations, semantic_ast_digest_erasing_call_location,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn p0_3_exhaustive_carrier_gating_algebraic_and_wf_subtrees() -> TestRes {
    let mut interner = Interner::new();

    // P0-3A: `@exhaustive` MUST NOT rubber-stamp incomplete or guarded matches!
    let src_ex = r#"
bad_match(b: bool) -> int = @exhaustive match b {
    true -> 1,
};

guarded_match(b: bool, c: bool) -> int = @exhaustive match b {
    true where c -> 1,
    false -> 0,
};

good_wild(x: int) -> int = @exhaustive match x {
    0 -> 1,
    _ -> 2,
};
"#;
    let p_ex = parse_module(FileId(0), src_ex, &mut interner);
    assert!(p_ex.errors.is_empty(), "parse errors: {:?}", p_ex.errors);
    let r_ex = check_unit_obligations(
        &p_ex.arena,
        &p_ex.top_decls,
        &interner,
        Some(src_ex),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        r_ex.obligations
            .iter()
            .any(|o| o.name.starts_with("bad_match") && o.refuted)
    );
    assert!(
        r_ex.diagnostics
            .iter()
            .any(|d| d.code.0 == E_OBLIGATION_REFUTED)
    );
    assert!(
        r_ex.obligations
            .iter()
            .any(|o| o.name.starts_with("guarded_match") && !o.grade.is_proof_grade())
    );
    assert!(
        r_ex.obligations
            .iter()
            .any(|o| o.name.starts_with("good_wild") && o.grade == SurfaceGrade::CheckedExhaustive)
    );

    // P0-3B: Float/Matrix laws and arbitrary `min` / projection algebraic claims!
    let src_carriers = r#"
@law
float_assoc(a: f64, b: f64, c: f64) -> bool = (a + b) + c == a + (b + c);

@law
float_inc(a: f64) -> bool = a + 1 > a;

@law
float_refl(a: f64) -> bool = a == a;

@law
mat_comm(a: Matrix, b: Matrix) -> bool = a * b == b * a;

@commutative
@idempotent
bad_min(a: int, b: int) -> int = min(a + 1, b + 2);

@commutative
mat_mul(a: Matrix, b: Matrix) -> Matrix = a * b;

@associative
float_proj(a: f64, b: f64) -> f64 = a;
"#;
    let p_c = parse_module(FileId(1), src_carriers, &mut interner);
    assert!(p_c.errors.is_empty(), "parse errors: {:?}", p_c.errors);
    let r_c = check_unit_obligations(
        &p_c.arena,
        &p_c.top_decls,
        &interner,
        Some(src_carriers),
        CheckBuildPolicy::DEFAULT,
    );
    for unproved_prefix in [
        "float_assoc",
        "float_inc",
        "float_refl",
        "mat_comm",
        "bad_min",
        "mat_mul",
    ] {
        assert!(
            r_c.obligations
                .iter()
                .filter(|o| o.name.starts_with(unproved_prefix))
                .all(|o| !o.grade.is_proof_grade()),
            "{unproved_prefix} MUST NOT be proved!"
        );
    }
    let proj_ob = r_c
        .obligations
        .iter()
        .find(|o| o.name.starts_with("float_proj"))
        .ok_or("missing float_proj obligation")?;
    assert!(!proj_ob.refuted && proj_ob.grade.is_proof_grade());

    // P0-3B: Unsigned `u8` refutation witness must be non-negative (never `-1`)!
    let src_u8 = "@law\nu8_bad(x: u8) -> bool = x + 1 == x + 2;\n";
    let p_u8 = parse_module(FileId(2), src_u8, &mut interner);
    assert!(p_u8.errors.is_empty());
    let r_u8 = check_unit_obligations(
        &p_u8.arena,
        &p_u8.top_decls,
        &interner,
        Some(src_u8),
        CheckBuildPolicy::DEFAULT,
    );
    let wit = r_u8.obligations[0]
        .refutation_witness
        .as_deref()
        .ok_or("expected u8 refutation witness")?;
    assert!(!wit.contains('-'), "u8 witness must be non-negative: {wit}");

    // P0-3C: `surface_wf` walks Block.stmts, Index, BinOp::Div, guarded Match, and `@law` ret_ty!
    let src_wf = r#"
@ensure({ local y = x.refine(x > 0); true })
ensure_block_refine(x: int) -> int = x;

@ensure(xs[x.refine(x > 0)] == 0)
ensure_index_refine(xs: [int], x: int) -> int = x;

@law
block_div_zero(x: int) -> bool = {
    local y = 1 / x;
    true
};

@law
guarded_atom_match() -> bool = match #err {
    #err where false -> true,
};

@law
bad_law_ret(x: int) -> int = x;
"#;
    let p_wf = parse_module(FileId(3), src_wf, &mut interner);
    assert!(p_wf.errors.is_empty(), "parse errors: {:?}", p_wf.errors);
    let r_wf = check_unit_obligations(
        &p_wf.arena,
        &p_wf.top_decls,
        &interner,
        Some(src_wf),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        r_wf.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_ENSURE_FORBIDS_REFINE)
            .count(),
        2
    );
    assert_eq!(
        r_wf.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_OBLIGATION_UNHANDLED_ATOM)
            .count(),
        2
    );
    assert!(
        r_wf.diagnostics
            .iter()
            .any(|d| d.code.0 == E_OBLIGATION_NON_BOOL)
    );
    Ok(())
}

#[test]
fn p0_4_call_location_completeness_digest_and_deprecated_capture_free() -> TestRes {
    let mut interner = Interner::new();

    // P0-4A: `callLocation` in Loop, For, With, and compound param default MUST be rejected!
    let src_cl = r#"
loop_escape() -> int = loop {
    return callLocation;
};

for_escape() -> [int] = for x in [callLocation] { x };

default_escape(x: bool = callLocation == callLocation) -> bool = x;

with_escape(r: Rec) -> Rec = r with { a = callLocation };
"#;
    let p_cl = parse_module(FileId(0), src_cl, &mut interner);
    assert!(p_cl.errors.is_empty(), "parse errors: {:?}", p_cl.errors);
    let r_cl = check_unit_obligations(
        &p_cl.arena,
        &p_cl.top_decls,
        &interner,
        Some(src_cl),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        r_cl.call_location_violations.len() >= 4,
        "expected >= 4 violations, got {:?}",
        r_cl.call_location_violations
    );
    assert!(
        r_cl.call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::PureValueReturn)
    );
    assert!(
        r_cl.call_location_violations
            .iter()
            .any(|v| v.kind == CallLocationEscapeKind::EqualityOrComparison)
    );
    assert!(
        r_cl.diagnostics
            .iter()
            .filter(|d| d.code.0 == E_CALL_LOCATION_ESCAPE)
            .count()
            >= 4
    );

    // P0-4A: Distinct AST forms MUST produce distinct semantic digests; erased `site` param matches!
    let d_if = "f(x: int) -> int = if x > 0 { 1 } else { 2 };\n";
    let d_arr = "f(x: int) -> int = [x, 1];\n";
    let d_with_site = "f(x: int, site: int = callLocation) -> int = { log(site); x + 1 };\n";
    let d_plain = "f(x: int) -> int = x + 1;\n";
    let (p_if, p_arr, p_site, p_plain) = (
        parse_module(FileId(1), d_if, &mut interner),
        parse_module(FileId(2), d_arr, &mut interner),
        parse_module(FileId(3), d_with_site, &mut interner),
        parse_module(FileId(4), d_plain, &mut interner),
    );
    assert_ne!(
        semantic_ast_digest_erasing_call_location(&p_if.arena, &p_if.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_arr.arena, &p_arr.top_decls, &interner)
    );
    assert_eq!(
        semantic_ast_digest_erasing_call_location(&p_site.arena, &p_site.top_decls, &interner),
        semantic_ast_digest_erasing_call_location(&p_plain.arena, &p_plain.top_decls, &interner)
    );

    // P0-4B: `@deprecated(use:)` capture prevention, Match pattern shadowing, and Loop/For traversal!
    let src_dep = r#"
@deprecated(use: "add_v2")
add_v1(a: int, b: int) -> int = a + b;

add_v2(a: int, b: int) -> int = a + b;

capture_hazard(x: int, y: int) -> int = {
    local add_v2 = 99;
    add_v1(x, y)
};

match_shadow(z: int) -> int = match z {
    add_v1 -> add_v1 + 1,
};

in_loop_and_for() -> int = {
    local a = loop {
        initial k = add_v1(1, 2);
        break;
    };
    local b = for i in [add_v1(3, 4)] { i };
    a
};
"#;
    let p_dep = parse_module(FileId(5), src_dep, &mut interner);
    assert!(p_dep.errors.is_empty(), "parse errors: {:?}", p_dep.errors);
    let r_dep = check_unit_obligations(
        &p_dep.arena,
        &p_dep.top_decls,
        &interner,
        Some(src_dep),
        CheckBuildPolicy::DEFAULT,
    );
    // Exactly 3 real sites: `capture_hazard` (NO repair due to local `add_v2` capture!), `loop`, `for` (both WITH repairs!);
    // `match_shadow` has 0 sites because `add_v1` is match-bound!
    assert_eq!(
        r_dep.deprecated_sites.len(),
        3,
        "sites: {:?}",
        r_dep.deprecated_sites
    );
    let with_repair = r_dep
        .deprecated_sites
        .iter()
        .filter(|s| s.repair.is_some())
        .count();
    let without_repair = r_dep
        .deprecated_sites
        .iter()
        .filter(|s| s.repair.is_none())
        .count();
    assert_eq!((with_repair, without_repair), (2, 1));
    Ok(())
}

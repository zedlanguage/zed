//! Soundness regression tests for `P0-8` (nested obligations walk), `NEW-P0-1`
//! (`reflexive_safe` `e == e` check), `P1-2` (targeted `@assume` waiver matching),
//! `P1-1` (annotated statements in four-form block checking), and `P1-5` (nested
//! `@erased` structs & type aliases).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::block_check::{E_MULTIPLE_BARE_EXPRESSIONS, E_UNMASKED_BLOCK_BINDING};
use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::obligations::{
    CheckBuildPolicy, E_OBLIGATION_REFUTED, E_OBLIGATION_UNPROVED, SurfaceGrade,
    W_OBLIGATION_WAIVER, check_unit_obligations,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn run_obligations(src: &str) -> zed_check::obligations::ObligationsReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::default(),
    )
}

fn check_blocks(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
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
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn p0_8_nested_decls_and_subexpressions_collect_obligations() -> TestRes {
    let src = "\
id(x: int) -> int = x;
outer_fn() -> int {
    @ensure(false)
    inner() -> int = 1;
    inner()
}
outer_call() -> int = id(@ensure(false) 1);
outer_ret() -> int {
    return @ensure(false) 1;
}
outer_arr() -> [int] = [@ensure(false) 1];
outer_tup() -> (int, int) = (1, @ensure(false) 2);
outer_lam() -> int -> int = (x: int = @ensure(false) 1) -> @ensure(false) x;
outer_bind = {
    @ensure(false)
    nested_in_bind() -> int = 1;
    nested_in_bind()
};
struct WithDef {
    x: int = @ensure(false) 1,
}
idx_def[i in 0..<2] = @ensure(false) i;
";
    let rep = run_obligations(src);
    let refuted_names: Vec<&str> = rep
        .obligations
        .iter()
        .filter(|o| o.refuted)
        .map(|o| o.name.as_str())
        .collect();
    assert!(
        refuted_names.len() >= 9,
        "expected >= 9 refuted nested obligations, got {refuted_names:?}"
    );
    let refuted_diags = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_OBLIGATION_REFUTED)
        .count();
    assert_eq!(refuted_diags, refuted_names.len());
    Ok(())
}

#[test]
fn new_p0_1_reflexive_eq_rejects_float_containers_globals_and_div() -> TestRes {
    let bad_cases = [
        ("float_array", "@law\nfl(xs: [f64]) -> bool = xs == xs;\n"),
        ("float_tuple", "@law\nft(p: (int, f64)) -> bool = p == p;\n"),
        (
            "global_nan",
            "Z = 0.0 / 0.0;\n@law\ng(x: int) -> bool = Z == Z;\n",
        ),
        (
            "alias_float",
            "type Real = f64;\n@law\na(r: Real) -> bool = r == r;\n",
        ),
        (
            "div_expr",
            "@law\nd(x: int, y: int) -> bool = (y != 0).implies((x / y) == (x / y));\n",
        ),
        (
            "call_expr",
            "f(x: int) -> int = x;\n@law\nc(x: int) -> bool = f(x) == f(x);\n",
        ),
    ];
    for (label, src) in bad_cases {
        let rep = run_obligations(src);
        assert_eq!(rep.obligations.len(), 1, "{label}");
        assert_eq!(
            rep.obligations[0].grade,
            SurfaceGrade::Unknown,
            "{label} must NOT be proved by syntactic reflexivity"
        );
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.as_str() == E_OBLIGATION_UNPROVED),
            "{label} must emit E_OBLIGATION_UNPROVED"
        );
    }
    Ok(())
}

#[test]
fn new_p0_1_reflexive_eq_exact_controls_and_refutations() -> TestRes {
    // Positive controls: exact non-float types, exact ops, literals, and ground laws stay Proved.
    let good_src = "\
@law
ok_int(x: int) -> bool = x == x;
@law
ok_arr(xs: [int]) -> bool = xs == xs;
@law
ok_tup(p: (int, bool)) -> bool = p == p;
@law
ok_str(s: Utf8String) -> bool = s == s;
@law
ok_neg(x: int) -> bool = (-x + 1) == (-x + 1);
@law
ok_not(b: bool) -> bool = (!b) == (!b);
@law
ok_ann(x: int) -> bool = (@doc(\"a\") x) == (@doc(\"a\") x);
@law
ok_rng(x: int[0..<10]) -> bool = x == x;
@law
ok_rat(r: rat) -> bool = r == r;
@law
ok_byte(b: byte) -> bool = b == b;
@law
ok_i8(x: i8) -> bool = x == x;
@law
ok_hex(x: int) -> bool = (x + 0x10) == (x + 0x10);
@law
ok_under(x: int) -> bool = (x + 1_000) == (x + 1_000);
@law
ok_ground() -> bool = ((-2) + 5 == 3) && ((6 div 2) == 3) && ((7 mod 4) == 3)
    && ((2 * 3) > 5) && ((5 - 2) >= 3) && (1 < 2) && (2 <= 2) && (1 != 2)
    && (true || false) && true.implies(true) && (true else _ -> false) && (#a else _ -> true);
";
    let good = run_obligations(good_src);
    assert_eq!(good.obligations.len(), 14);
    assert!(
        good.obligations.iter().all(|o| o.grade.is_proof_grade()),
        "exact reflexive and ground controls must stay Proved: {:?}",
        good.obligations
    );
    assert!(good.diagnostics.is_empty());

    // Extra coverage for refuted `@idempotent` subtraction, reflexive container/lit shapes, and else miss.
    let extra_bad = "\
@idempotent
sub_bad(a: int, b: int) -> int = a - b;
@law
fn_ref(f: (int) -> int) -> bool = f == f;
@law
lit_shapes(x: int) -> bool = (1r == 1r) && (\"a\" == \"a\") && (#ok == #ok);
@law
arr_lit(x: int) -> bool = [x, 1] == [x, 1];
@law
tup_lit(x: int) -> bool = (x, 1) == (x, 1);
@law
blk_lit(x: int) -> bool = { x + 0 } == { x + 0 };
@law
else_miss() -> bool = (#a else #b -> false);
";
    let eb = run_obligations(extra_bad);
    assert!(eb.obligations.iter().any(|o| o.refuted));
    assert!(
        eb.obligations
            .iter()
            .any(|o| o.grade == SurfaceGrade::Unknown)
    );
    Ok(())
}

#[test]
fn new_p0_1_surface_poly_blocks_hex_intervals_and_sampling() -> TestRes {
    let proved_src = "\
@law
under_comm(x: int) -> bool = (x + 1_000) == (1_000 + x);
@law
u8_gt(x: u8) -> bool = x + 1 > 0;
@law
u16_ge(x: u16) -> bool = x >= 0;
@law
u64_le(x: u64) -> bool = 0 <= x;
@law
u8_lt(x: u8) -> bool = 0 < x + 1;
@law
u8_sq(x: u8) -> bool = (x * x) >= 0;
";
    let pr = run_obligations(proved_src);
    assert_eq!(pr.obligations.len(), 6);
    assert!(
        pr.obligations.iter().all(|o| o.grade.is_proof_grade()),
        "exact poly/interval laws must prove: {:?}",
        pr.obligations
    );

    let open_or_refuted = "\
@law
hex_comm(x: int) -> bool = (x + 0x10) == (0x10 + x);
@law
blk_paren(x: int) -> bool = ({ x + 0 }) == ({ x + 0 });
@law
blk_nonempty(x: int) -> bool = ({ t = x; t }) == ({ t = x; t });
@law
vanish_4(x: int) -> bool = (x * (x - 1) * (x - 2) * (x + 1)) == 0;
@law
u8_refute(x: u8) -> bool = x == x + 1;
@law
i_open_ge(x: int) -> bool = x >= 0;
";
    let or_rep = run_obligations(open_or_refuted);
    assert_eq!(or_rep.obligations.len(), 6);
    assert_eq!(or_rep.obligations.iter().filter(|o| o.refuted).count(), 1);
    assert_eq!(
        or_rep
            .obligations
            .iter()
            .filter(|o| !o.refuted && o.grade == SurfaceGrade::Unknown)
            .count(),
        5
    );
    Ok(())
}

#[test]
fn p1_2_assume_waiver_matches_claim_target_precisely() -> TestRes {
    // Targeted `@assume(#commutative)` / `@assume(commutative)` / unknown arg MUST NOT waive `@ensure`.
    let mismatch_cases = [
        (
            "atom_mismatch",
            "opaque(x: int) -> bool = x > 0;\n@assume(#commutative)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "name_mismatch",
            "opaque(x: int) -> bool = x > 0;\n@assume(commutative)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "annot_arg_mismatch",
            "opaque(x: int) -> bool = x > 0;\n@assume(@commutative true)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "unknown_expr_arg",
            "opaque(x: int) -> bool = x > 0;\n@assume(1 + 2)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "expr_level_mismatch",
            "opaque(x: int) -> bool = x > 0;\nf(x: int) -> int = @assume(#exhaustive) @ensure(opaque(x)) (x + 1);\n",
        ),
    ];
    for (label, src) in mismatch_cases {
        let rep = run_obligations(src);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.as_str() == E_OBLIGATION_UNPROVED),
            "{label} must emit E_OBLIGATION_UNPROVED, got: {:?}",
            rep.diagnostics
        );
    }

    // Matching target `@assume(#ensure)` AND claim-free `@assume(reason: "...")` / `@assume("...")` waive.
    let match_cases = [
        (
            "targeted_ensure",
            "opaque(x: int) -> bool = x > 0;\n@assume(#ensure)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "targeted_annot_ensure",
            "opaque(x: int) -> bool = x > 0;\n@assume(@ensure true)\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "reason_labeled",
            "opaque(x: int) -> bool = x > 0;\n@assume(reason: \"external invariant\")\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "bare_string",
            "opaque(x: int) -> bool = x > 0;\n@assume(\"external invariant\")\n@ensure(opaque(x))\nf(x: int) -> int = x;\n",
        ),
        (
            "targeted_commutative",
            "ext(a: int, b: int) -> int = a;\n@assume(#commutative)\n@commutative\nf(a: int, b: int) -> int = ext(a, b);\n",
        ),
    ];
    for (label, src) in match_cases {
        let rep = run_obligations(src);
        assert!(
            !rep.diagnostics
                .iter()
                .any(|d| d.code.as_str() == E_OBLIGATION_UNPROVED),
            "{label} should be waived, got: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code.as_str() == W_OBLIGATION_WAIVER),
            "{label} must emit W_OBLIGATION_WAIVER"
        );
    }
    Ok(())
}

#[test]
fn p1_1_block_scanner_enforces_four_forms_on_annotated_decls() -> TestRes {
    let unmasked = check_blocks("f() -> int { @doc(\"a\") a = 1; 2 }\n");
    assert!(
        unmasked.iter().any(|c| c == E_UNMASKED_BLOCK_BINDING),
        "annotated exposed bind + tail must emit E_UNMASKED_BLOCK_BINDING: {unmasked:?}"
    );

    let multi_bare = check_blocks("f() -> int { @doc(\"a\") 1 + 2; 3 }\n");
    assert!(
        multi_bare.iter().any(|c| c == E_MULTIPLE_BARE_EXPRESSIONS),
        "annotated bare expr + tail must emit E_MULTIPLE_BARE_EXPRESSIONS: {multi_bare:?}"
    );

    let unmasked_idx = check_blocks("f() -> int { @doc(\"a\") q[i in 0..<2] = i; 1 }\n");
    assert!(
        unmasked_idx.iter().any(|c| c == E_UNMASKED_BLOCK_BINDING),
        "annotated exposed indexed def + tail must emit E_UNMASKED_BLOCK_BINDING: {unmasked_idx:?}"
    );

    let clean = check_blocks(
        "f() -> int {\n\
           @doc(\"a\") local x = 1;\n\
           @doc(\"b\") local q[i in 0..<2] = i;\n\
           x + q[0]\n\
         }\n",
    );
    assert!(
        clean.is_empty(),
        "annotated local bindings must pass cleanly: {clean:?}"
    );
    Ok(())
}

#[test]
fn p1_5_nested_erased_structs_and_aliases_are_audited() -> TestRes {
    // 1. Nested `@erased(g) struct Local` runtime field read is rejected.
    let src = "\
f() -> int {
    @erased(g)
    struct Local { g: int, x: int }
    s: Local = Local(g: 1, x: 2);
    s.g
}
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let rep = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    let local_sym = interner.intern("Local");
    let g_sym = interner.intern("g");
    assert!(rep.is_field_erased(local_sym, g_sym));
    let layout = rep
        .layout_for(local_sym)
        .ok_or("missing layout for Local")?;
    assert_eq!(layout.erased_fields.len(), 1);
    assert!(
        rep.diagnostics()
            .iter()
            .any(|d| d.code.as_str() == E_ERASED_RUNTIME_READ),
        "runtime read of nested @erased struct field must emit E_ERASED_RUNTIME_READ"
    );

    // 2. Nested `@erased(g)` struct with impure default on `g` is rejected.
    let impure_src = "\
f() -> int {
    @erased(g)
    struct LocalImp { g: int = readLine(), x: int = 1 }
    s: LocalImp = LocalImp(x: 2);
    s.x
}
";
    let mut int2 = Interner::new();
    let p2 = parse_module(FileId(0), impure_src, &mut int2);
    assert!(p2.errors.is_empty(), "parse: {:?}", p2.errors);
    let rep2 = check_unit_erased(&p2.arena, &p2.top_decls, &int2);
    assert!(
        rep2.diagnostics()
            .iter()
            .any(|d| d.code.as_str() == E_ERASED_IMPURE_EXPR),
        "impure default on nested @erased struct must emit E_ERASED_IMPURE_EXPR"
    );

    // 3. Valid spec-only read of nested `@erased` struct via nested type alias passes cleanly.
    let ok_src = "\
f() -> int {
    @erased(g)
    struct LocalOk { g: int = 1, x: int = 2 }
    type AliasOk = LocalOk;
    s: AliasOk = LocalOk(g: 3, x: 4);
    @ensure(s.g >= 0)
    s.x
}
";
    let mut int3 = Interner::new();
    let p3 = parse_module(FileId(0), ok_src, &mut int3);
    assert!(p3.errors.is_empty(), "parse: {:?}", p3.errors);
    let rep3 = check_unit_erased(&p3.arena, &p3.top_decls, &int3);
    assert!(rep3.is_ok(), "spec read must pass: {:?}", rep3.refusals);
    assert!(rep3.spec_reads_verified >= 1);
    Ok(())
}

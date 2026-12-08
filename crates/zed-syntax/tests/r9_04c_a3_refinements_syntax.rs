//! Syntax, AST, PEG, `Fmt`, `CanonFmt`, and `ast_eq` coverage for all 4
//! documented refinement-type surface forms (`R9-04c` Bucket `A3`):
//! 1. Open and named-binder comparison bounds (`f64[> 0.0]`, `int[<= 5]`, `int[x <= 5]`).
//! 2. Semantic float-class refinement (`f64[finite]`, `f32[finite]`, `f16[finite]`, `bf16[finite]`).
//! 3. Closed-vocabulary measure refinements (`len`, `card`, `num`, `den`).
//! 4. Parenthesized predicate refinements (`(s: Utf8String where !s.contains("\n"))`,
//!    `(x: int where x mod 2 == 0)`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_intern::StringInterner;
use zed_span::FileId;
use zed_syntax::ast::{
    BracketRefineItem, Decl, FloatClass, MeasureConstraint, RefineCmpOp, RefineMeasure, SyntaxMode,
    Type,
};
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::peg::{parse_peg, verify_peg};
use zed_syntax::{format_module, format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn roundtrip_both_modes(src: &str) -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mut int1 = StringInterner::new();
        let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
        assert!(
            p1.errors.is_empty(),
            "[{mode:?}] parse errors on `{src}`: {:?}",
            p1.errors
        );

        let plain = format_module(&p1.arena, &int1, &p1.top_decls);
        let mut int2 = StringInterner::new();
        let p2 = parse_module_with_mode(FileId(1), &plain, &mut int2, mode);
        assert!(
            p2.errors.is_empty(),
            "[{mode:?}] Fmt re-parse errors on `{plain}`: {:?}",
            p2.errors
        );
        check_modules_structurally_equal(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
        )
        .map_err(|e| format!("[{mode:?}] Fmt AST mismatch on `{src}` -> `{plain}`: {e}"))?;

        let canon = format_source_canonical_with_mode(FileId(0), src, mode)
            .map_err(|e| format!("[{mode:?}] CanonFmt failed on `{src}`: {e:?}"))?;
        let canon2 = format_source_canonical_with_mode(FileId(0), &canon.formatted, mode)
            .map_err(|e| format!("[{mode:?}] CanonFmt 2nd pass failed: {e:?}"))?;
        assert_eq!(
            canon.formatted, canon2.formatted,
            "[{mode:?}] CanonFmt not idempotent on `{src}`"
        );
        let mut int3 = StringInterner::new();
        let p3 = parse_module_with_mode(FileId(2), &canon.formatted, &mut int3, mode);
        assert!(p3.errors.is_empty());
        check_modules_structurally_equal(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p3.arena,
            &int3,
            &p3.top_decls,
        )
        .map_err(|e| format!("[{mode:?}] CanonFmt AST mismatch on `{src}`: {e}"))?;
    }
    Ok(())
}

#[test]
fn syntax_peg_verifies_cleanly_after_open_comparison_refinement_addition() -> TestRes {
    let peg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/syntax.peg");
    let text = fs::read_to_string(&peg_path)?;
    let grammar = parse_peg(&text).map_err(|e| format!("parse_peg failed: {e:?}"))?;
    verify_peg(&grammar, zed_syntax::SYNTAX_EXTERNAL_RULES)
        .map_err(|e| format!("verify_peg failed: {e:?}"))?;
    Ok(())
}

#[test]
fn form1_open_and_named_comparison_bounds_roundtrip_and_ast() -> TestRes {
    let cases = [
        "type PosF64 = f64[> 0.0];\n",
        "type NonNegF64 = f64[>= 0.0];\n",
        "type BelowOne = f64[< 1.0];\n",
        "type AtMostOne = f64[<= 1.0];\n",
        "type PosInt = int[> 0];\n",
        "type SmallInt = int[<= 5];\n",
        "type NamedInt = int[x <= 5];\n",
        "type NamedF64 = f64[x > 0.0];\n",
        "type ExactZero = int[== 0];\n",
        "type OpenUnit = f64[> 0.0, < 1.0];\n",
        "type Chained = f64[> 0.0][< 1.0];\n",
        "type Mixed = int[0..=10, > 2];\n",
    ];
    for src in cases {
        roundtrip_both_modes(src)?;
    }

    let mut interner = StringInterner::new();
    let parsed = parse_module_with_mode(
        FileId(0),
        "type A = f64[> 0.0];\ntype B = int[x <= 5];\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(parsed.errors.is_empty());
    let Some(Decl::TypeAlias { ty: ty_a, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected TypeAlias A".into());
    };
    let groups_a = parsed
        .arena
        .type_bracket_refines(*ty_a)
        .ok_or("missing bracket refinements on A")?;
    assert_eq!(groups_a.len(), 1);
    assert!(matches!(
        groups_a[0].as_slice(),
        [BracketRefineItem::Cmp {
            binder: None,
            op: RefineCmpOp::Gt,
            ..
        }]
    ));

    let Some(Decl::TypeAlias { ty: ty_b, .. }) = parsed.arena.decl(parsed.top_decls[1]) else {
        return Err("expected TypeAlias B".into());
    };
    let groups_b = parsed
        .arena
        .type_bracket_refines(*ty_b)
        .ok_or("missing bracket refinements on B")?;
    assert!(matches!(
        groups_b[0].as_slice(),
        [BracketRefineItem::Cmp {
            binder: Some(_),
            op: RefineCmpOp::Le,
            ..
        }]
    ));
    Ok(())
}

#[test]
fn form2_semantic_finite_float_class_is_not_point_range() -> TestRes {
    for src in [
        "type F64Fin = f64[finite];\n",
        "type F32Fin = f32[finite];\n",
        "type F16Fin = f16[finite];\n",
        "type Bf16Fin = bf16[finite];\n",
        "type PosFin = f64[> 0.0, finite];\n",
        "type Unknown = f64[bogus];\n",
    ] {
        roundtrip_both_modes(src)?;
    }

    let mut interner = StringInterner::new();
    let parsed = parse_module_with_mode(
        FileId(0),
        "type Fin = f64[finite];\ntype Bad = f64[bogus];\n",
        &mut interner,
        SyntaxMode::Legacy,
    );
    assert!(parsed.errors.is_empty());
    let Some(Decl::TypeAlias { ty: fin_ty, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected TypeAlias Fin".into());
    };
    assert!(matches!(parsed.arena.ty(*fin_ty), Some(Type::Name(_))));
    let groups = parsed
        .arena
        .type_bracket_refines(*fin_ty)
        .ok_or("expected semantic float-class refinement")?;
    assert!(matches!(
        groups[0].as_slice(),
        [BracketRefineItem::FloatClass {
            class: FloatClass::Finite,
            ..
        }]
    ));

    let Some(Decl::TypeAlias { ty: bad_ty, .. }) = parsed.arena.decl(parsed.top_decls[1]) else {
        return Err("expected TypeAlias Bad".into());
    };
    let bad_groups = parsed
        .arena
        .type_bracket_refines(*bad_ty)
        .ok_or("expected unknown-word refinement")?;
    assert!(matches!(
        bad_groups[0].as_slice(),
        [BracketRefineItem::UnknownWord { .. }]
    ));
    Ok(())
}

#[test]
fn form3_measure_refinements_roundtrip_and_ast() -> TestRes {
    let cases = [
        "type ShortStr = Utf8String[len 1..=80];\n",
        "type NonEmptyStr = Utf8String[len > 0];\n",
        "type SmallArr = [int][len 1..=16];\n",
        "type HalfOpenArr = [int][len 0..<4];\n",
        "type Packet = Bytes[len 0..=64];\n",
        "type BoundedSet = Set(int)[card 1..=8];\n",
        "type NonEmptyMap = Map(Utf8String, int)[card >= 1];\n",
        "type BoundedRat = rat[num 0.., den 1..=16];\n",
        "type UpperRat = rat[num _..=10, den > 0];\n",
    ];
    for src in cases {
        roundtrip_both_modes(src)?;
    }

    let mut interner = StringInterner::new();
    let parsed = parse_module_with_mode(
        FileId(0),
        "type R = rat[num 0.., den 1..=16];\ntype S = Utf8String[len > 0];\n",
        &mut interner,
        SyntaxMode::Legacy,
    );
    let Some(Decl::TypeAlias { ty: r_ty, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected TypeAlias R".into());
    };
    let groups = parsed
        .arena
        .type_bracket_refines(*r_ty)
        .ok_or("missing measure refinements on R")?;
    assert_eq!(groups[0].len(), 2);
    assert!(matches!(
        groups[0][0],
        BracketRefineItem::Measure {
            measure: RefineMeasure::Num,
            constraint: MeasureConstraint::Range { .. },
            ..
        }
    ));
    assert!(matches!(
        groups[0][1],
        BracketRefineItem::Measure {
            measure: RefineMeasure::Den,
            constraint: MeasureConstraint::Range { .. },
            ..
        }
    ));
    let Some(Decl::TypeAlias { ty: s_ty, .. }) = parsed.arena.decl(parsed.top_decls[1]) else {
        return Err("expected TypeAlias S".into());
    };
    let s_groups = parsed
        .arena
        .type_bracket_refines(*s_ty)
        .ok_or("missing measure refinements on S")?;
    assert!(matches!(
        s_groups[0].as_slice(),
        [BracketRefineItem::Measure {
            measure: RefineMeasure::Len,
            constraint: MeasureConstraint::Cmp {
                op: RefineCmpOp::Gt,
                ..
            },
            ..
        }]
    ));
    Ok(())
}

#[test]
fn form4_parenthesized_predicate_refinements_and_disambiguation() -> TestRes {
    let cases = [
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\n",
        "type Line = (s: Utf8String where !s.contains(\"\\n\") && !s.contains(\"\\r\"));\n",
        "type Even = (x: int where x mod 2 == 0);\n",
        "type OptEven = (x: int where x mod 2 == 0) | #none;\n",
        "type Nested = (x: (y: int where y > 0) where x < 10);\n",
        "type ArrowNamed = (x: int where x mod 2 == 0) -> int;\n",
        "type ArrowWrapped = ((x: int where x mod 2 == 0)) -> int;\n",
        "type BoundedWhere = (x: int where x > 0 for A in int);\n",
        "type TupleKeep = (int, f64);\n",
        "type OneTupleKeep = (int,);\n",
        "type UnitKeep = ();\n",
        "type AnyTupleKeep = (..);\n",
        "type GroupKeep = (int | f64) & !0;\n",
    ];
    for src in cases {
        roundtrip_both_modes(src)?;
    }

    let mut interner = StringInterner::new();
    let bad = parse_module_with_mode(
        FileId(0),
        "type Bad = (x: int);\n",
        &mut interner,
        SyntaxMode::Legacy,
    );
    assert!(!bad.errors.is_empty(), "(x: int) without where must error");
    Ok(())
}

#[test]
fn ast_eq_detects_refinement_differences_across_all_variants() -> TestRes {
    let pairs = [
        ("type T = f64[> 0.0];\n", "type T = f64[>= 0.0];\n"),
        ("type T = int[x <= 5];\n", "type T = int[<= 5];\n"),
        ("type T = f64[finite];\n", "type T = f64;\n"),
        (
            "type T = Utf8String[len 1..=80];\n",
            "type T = Utf8String[len > 0];\n",
        ),
        ("type T = rat[num 0..];\n", "type T = rat[den 1..];\n"),
        ("type T = f64[bogus];\n", "type T = f64[other];\n"),
        (
            "type T = (x: int where x mod 2 == 0);\n",
            "type T = (y: int where y mod 2 == 0);\n",
        ),
        ("type T = (x: int where x mod 2 == 0);\n", "type T = int;\n"),
    ];
    for (a, b) in pairs {
        let mut i1 = StringInterner::new();
        let mut i2 = StringInterner::new();
        let p1 = parse_module_with_mode(FileId(0), a, &mut i1, SyntaxMode::Legacy);
        let p2 = parse_module_with_mode(FileId(1), b, &mut i2, SyntaxMode::Legacy);
        assert!(p1.errors.is_empty() && p2.errors.is_empty());
        assert!(
            check_modules_structurally_equal(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
            )
            .is_err(),
            "ast_eq failed to distinguish `{a}` vs `{b}`"
        );
    }
    Ok(())
}

#[test]
fn fmt_and_canon_cover_auxiliary_type_and_pattern_forms() -> TestRes {
    let cases = [
        "type MixedBracket = int[0..=10, > 2];\n",
        "type Mat = [f64; rows: 3, _];\n",
        "type NegInt = -5;\n",
        "type BoundedMulti = int for A in int, B in f64;\n",
        "type PatAtom = #tag(..);\n",
        "type GrammarStr = Utf8String matching grammar { alpha+ };\n",
        "type TrailingWhere = int where true;\n",
        "type AuxTypes = #_ | true | false | \"hi\";\n",
        "type NestedDiff = (int \\ 0) \\ 1;\n",
        "type OpenRangeLo = int[_..=5];\n",
        "type BoundedArr = int .. int -> int;\n",
        "type PosFn = (positional x: int) -> int;\n",
        "f(xs: [int], t: (int, int), a: #ok(int, int) | #none, b: bool) -> int {\n  local r1 = match xs { [] -> 0, [x, y] -> x + y, [x, ..rest] -> x, _ -> 1 };\n  local r2 = match t { (p, q) -> p + q };\n  local r3 = match a { #ok(u, v) -> u + v, #none -> 0 };\n  local r4 = match b { true -> 1, false -> 0 };\n  r1 + r2 + r3 + r4\n}\n",
    ];
    for src in cases {
        let mut int1 = StringInterner::new();
        let p1 = parse_module_with_mode(FileId(0), src, &mut int1, SyntaxMode::Legacy);
        assert!(
            p1.errors.is_empty(),
            "parse errors on `{src}`: {:?}",
            p1.errors
        );
        let plain = format_module(&p1.arena, &int1, &p1.top_decls);
        let mut int2 = StringInterner::new();
        let p2 = parse_module_with_mode(FileId(1), &plain, &mut int2, SyntaxMode::Legacy);
        assert!(
            p2.errors.is_empty(),
            "Fmt re-parse errors on `{plain}`: {:?}",
            p2.errors
        );
        check_modules_structurally_equal(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
        )
        .map_err(|e| format!("Fmt mismatch on `{src}` -> `{plain}`: {e}"))?;
    }
    Ok(())
}

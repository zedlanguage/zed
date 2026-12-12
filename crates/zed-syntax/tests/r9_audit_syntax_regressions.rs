//! Adversarial audit regressions for `zed-syntax`:
//! 1. Canonical and plain formatters preserve parentheses around a bare lambda
//!    block tail `{ (x -> ...) }` (both single-line and multiline), preventing
//!    re-parse corruption into an invalid block.
//! 2. String interpolation sub-parser inherits parent `SyntaxMode` (`Legacy` vs
//!    `DotAssign`) instead of silently resetting to `DotAssign`.
//! 3. Binary user-grammar `OneOrMore` (`+`) combined with `@length(n)` enforces
//!    `n >= 1` uniformly across `parse_bytes`, `validate_bytes`, and `serialize_bytes`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::SyntaxMode;
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::format::{format_module, format_source_canonical_with_mode};
use zed_syntax::parser::parse_module_with_mode;
use zed_syntax::user_grammar::{CompiledUserGrammar, parse_user_grammar_spec, verify_user_grammar};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn formatter_preserves_parens_on_lambda_only_blocks_single_and_multiline() -> TestRes {
    let cases = [
        "f() = { (x -> x + 1) };\n",
        "f() = {\n  // keep multiline\n  (x -> x + 1)\n};\n",
        "f() = { (x -> x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x) };\n",
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for src in cases {
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
            assert!(
                parsed.errors.is_empty(),
                "input failed under {mode:?}: {:?}",
                parsed.errors
            );

            // Canonical formatter: parses cleanly, AST-equal, and strictly idempotent.
            let canon = format_source_canonical_with_mode(FileId(0), src, mode)?.formatted;
            let mut interner2 = Interner::new();
            let reparsed = parse_module_with_mode(FileId(1), &canon, &mut interner2, mode);
            assert!(
                reparsed.errors.is_empty(),
                "canonical output failed to re-parse under {mode:?}:\n{canon}\nerrors={:?}",
                reparsed.errors
            );
            assert!(
                check_modules_structurally_equal(
                    &parsed.arena,
                    &interner,
                    &parsed.top_decls,
                    &reparsed.arena,
                    &interner2,
                    &reparsed.top_decls,
                )
                .is_ok(),
                "AST mismatch after canonical format:\n{canon}"
            );
            let canon2 = format_source_canonical_with_mode(FileId(2), &canon, mode)?.formatted;
            assert_eq!(canon, canon2);

            // Direct plain formatter: also parses cleanly and preserves AST.
            let plain = format_module(&parsed.arena, &interner, &parsed.top_decls);
            let mut interner3 = Interner::new();
            let reparsed_plain = parse_module_with_mode(FileId(3), &plain, &mut interner3, mode);
            assert!(
                reparsed_plain.errors.is_empty(),
                "plain output failed to re-parse under {mode:?}:\n{plain}\nerrors={:?}",
                reparsed_plain.errors
            );
            assert!(
                check_modules_structurally_equal(
                    &parsed.arena,
                    &interner,
                    &parsed.top_decls,
                    &reparsed_plain.arena,
                    &interner3,
                    &reparsed_plain.top_decls,
                )
                .is_ok()
            );
        }
    }
    Ok(())
}

#[test]
fn string_interpolation_subparser_inherits_parent_syntax_mode() {
    // Under Legacy mode, `local x = 1; x` inside an interpolated block must succeed.
    let legacy_src = "msg = \"val=${{ local x = 1; x }}\";\n";
    let mut interner = Interner::new();
    let legacy_out =
        parse_module_with_mode(FileId(0), legacy_src, &mut interner, SyntaxMode::Legacy);
    assert!(
        legacy_out.errors.is_empty(),
        "Legacy interpolation should allow `local`: {:?}",
        legacy_out.errors
    );

    // Under DotAssign mode, retired `local` inside an interpolated block must be rejected.
    let mut interner_da = Interner::new();
    let da_bad = parse_module_with_mode(
        FileId(0),
        legacy_src,
        &mut interner_da,
        SyntaxMode::DotAssign,
    );
    assert!(
        !da_bad.errors.is_empty(),
        "DotAssign interpolation must still reject retired `local`"
    );

    // Under DotAssign mode, `.out = x` inside an interpolated block succeeds cleanly.
    let da_good_src = "msg = \"val=${{ x = 1; .out = x; }}\";\n";
    let mut interner_ok = Interner::new();
    let da_ok = parse_module_with_mode(
        FileId(0),
        da_good_src,
        &mut interner_ok,
        SyntaxMode::DotAssign,
    );
    assert!(
        da_ok.errors.is_empty(),
        "DotAssign interpolation with dot-exposed block failed: {:?}",
        da_ok.errors
    );
}

#[test]
fn binary_user_grammar_counted_one_or_more_rejects_zero_across_decode_validate_encode() -> TestRes {
    let spec_plus_src = r#"
        struct Pkt grammar {
            n: u8
            items: u8+ with length(n)
        }
    "#;
    let spec_plus = parse_user_grammar_spec(spec_plus_src)?;
    let report_plus = verify_user_grammar(&spec_plus)?;
    let compiled = CompiledUserGrammar::compile_with_report(&spec_plus, &report_plus)?;

    // n = 0 must fail decode AND validate!
    assert!(
        compiled.parse_bytes("Pkt", &[0u8]).is_err(),
        "parse_bytes must reject n=0 for `u8+ with length(n)`"
    );
    assert!(
        compiled.validate_bytes("Pkt", &[0u8]).is_err(),
        "validate_bytes must reject n=0 for `u8+ with length(n)`"
    );

    // n = 2 must succeed across parse_bytes, validate_bytes, and serialize_bytes roundtrip!
    let valid_wire = [2u8, 0xAA, 0xBB];
    assert_eq!(
        compiled.validate_bytes("Pkt", &valid_wire),
        Ok(valid_wire.len())
    );
    let doc = compiled.parse_bytes("Pkt", &valid_wire)?;
    let encoded = compiled.serialize_bytes(&doc)?;
    assert_eq!(encoded, valid_wire);

    // Contrast: `u8* with length(n)` accepts n = 0 across parse, validate, and serialize!
    let spec_star_src = r#"
        struct Pkt grammar {
            n: u8
            items: u8* with length(n)
        }
    "#;
    let spec_star = parse_user_grammar_spec(spec_star_src)?;
    let report_star = verify_user_grammar(&spec_star)?;
    let compiled_star = CompiledUserGrammar::compile_with_report(&spec_star, &report_star)?;
    assert_eq!(compiled_star.validate_bytes("Pkt", &[0u8]), Ok(1));
    let doc0 = compiled_star.parse_bytes("Pkt", &[0u8])?;
    assert_eq!(compiled_star.serialize_bytes(&doc0)?, vec![0u8]);

    // Handing the `n = 0, items = []` document to the `u8+ with length(n)` serializer must fail!
    assert!(
        compiled.serialize_bytes(&doc0).is_err(),
        "serialize_bytes must reject empty list for `u8+ with length(n)`"
    );
    Ok(())
}

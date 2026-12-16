//! Adversarial security, soundness, formatter-idempotence, and regression suite
//! for `zed-syntax` (`lexer`, `parser`, `peg`, `user_grammar`, `format`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::format::{
    CanonicalFormatError, format_source_canonical, reflow_comment_at_cursor, reflow_comment_block,
};
use zed_syntax::lexer::{decode_string_literal, lex_recovering};
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};
use zed_syntax::peg::{CompiledPeg, parse_peg, verify_peg};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, GrammarParseError, GrammarVerifyError, parse_user_grammar_spec,
    verify_user_grammar,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_valid_spans(src: &str) {
    let mut interner = Interner::new();
    let lexed = lex_recovering(FileId(0), src, &mut interner);
    for tok in &lexed.tokens {
        let s = tok.span.start.as_usize();
        let e = tok.span.end.as_usize();
        assert!(s <= e && e <= src.len(), "bad tok span {s}..{e}");
        assert!(src.is_char_boundary(s), "tok start {s} not utf8 boundary");
        assert!(src.is_char_boundary(e), "tok end {e} not utf8 boundary");
    }
    let parsed = parse_module(FileId(0), src, &mut interner);
    for err in &parsed.errors {
        let sp = err.span();
        let s = sp.start.as_usize();
        let e = sp.end.as_usize();
        assert!(s <= e && e <= src.len(), "bad err span {s}..{e}");
        assert!(src.is_char_boundary(s), "err start {s} not utf8 boundary");
        assert!(src.is_char_boundary(e), "err end {e} not utf8 boundary");
    }
}

#[test]
fn lexer_utf8_and_malformed_literals_keep_valid_spans() {
    let cases = [
        "\u{FEFF}f() = 1;",
        "f() = \"é\\u{}é\\u{110000}\\u{D800}\\u{0000001}\\q\\\";",
        "f() = \"\"\"\n  é${\"a\" + \"é\"}\n  \"\"\";",
        "f() = \"a\\n\" + \"${1 + /* nested /* é */ */ 2}\";",
        "f() = ~é~ 1;",
        "f() = #é;",
        "f() = @é;",
        "f() = 0x + 0x_1 + 0x1_ + 0x1__2 + 0b2 + 0o8 + 00 + 0_0 + 01.5 + 1.0e8m0 + 1e+ + 1f64;",
        "/* /* /* unclosed é",
        "f() = \"unterminated é\n",
        "f() = \"${unterminated é\n",
        "f() = \"\"\"\n\tbad indent é\n  \"\"\";",
    ];
    for src in cases {
        assert_valid_spans(src);
    }
    assert_eq!(decode_string_literal("\"\\u{41}\""), Some("A".to_owned()));
    assert_eq!(decode_string_literal("\\"), None);
    let mut interner = Interner::new();
    assert!(
        !lex_recovering(FileId(0), "\"\\u{D800}\"", &mut interner)
            .errors
            .is_empty()
    );
    assert!(
        !lex_recovering(FileId(0), "\"\\u{110000}\"", &mut interner)
            .errors
            .is_empty()
    );
}

#[test]
fn parser_deep_nesting_bounds_all_recursive_paths() {
    let depth = 500;
    let mut interner = Interner::new();

    for expr in [
        format!("{}1{}", "(".repeat(depth), ")".repeat(depth)),
        format!("{}1{}", "{".repeat(depth), "}".repeat(depth)),
        format!("{}1{}", "[".repeat(depth), "]".repeat(depth)),
        format!("{}1", "-".repeat(depth)),
        format!("{}true", "!".repeat(depth)),
        format!("{}1", "2 ^ ".repeat(depth)),
        format!("{}x", "x -> ".repeat(depth)),
        format!("{}1", "@a ".repeat(depth)),
        format!("{}1{}", "\"${".repeat(depth), "}\"".repeat(depth)),
    ] {
        let _ = parse_expr(FileId(0), &expr, &mut interner);
    }
    let (_, _, paren_errs) = parse_expr(
        FileId(0),
        &format!("{}1{}", "(".repeat(depth), ")".repeat(depth)),
        &mut interner,
    );
    assert!(
        !paren_errs.is_empty(),
        "expected depth bound error on nested parens"
    );

    for ty in [
        format!("{}int", "int -> ".repeat(depth)),
        format!("{}int", "!".repeat(depth)),
        format!("{}int", "int .. int -> ".repeat(depth)),
    ] {
        let (_, _, errs) = parse_type(FileId(0), &ty, &mut interner);
        assert!(!errs.is_empty(), "expected type depth bound error");
    }

    let pat_parens = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
    let _ = parse_pat(FileId(0), &pat_parens, &mut interner);

    let grammar_parens = format!(
        "struct G grammar {{ {}\"a\"{} }}",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let parsed_mod = parse_module(FileId(0), &grammar_parens, &mut interner);
    assert!(!parsed_mod.errors.is_empty());
}

#[test]
fn peg_empty_loops_terminate_without_infinite_recursion() -> TestRes {
    // Ordered choice: `""` matches first with 0 bytes, so `*` terminates immediately.
    let g1 = parse_peg("Top = (\"\" | \"a\"?)*\n")?;
    let _ = verify_peg(&g1, &[]);
    let c1 = CompiledPeg::compile(&g1)?;
    let r1 = c1.parse("Top", "aaa")?;
    assert_eq!(r1.matched_len, 0);

    // `("a" | "")*` consumes all `"a"` then stops on zero-length `""`.
    let g2 = parse_peg("Top = (\"a\" | \"\")*\n")?;
    let c2 = CompiledPeg::compile(&g2)?;
    let r2 = c2.parse("Top", "aaa")?;
    assert!(r2.full_match);
    assert_eq!(r2.matched_len, 3);
    Ok(())
}

#[test]
fn user_grammar_octal_i64_min_and_at_offset_bounds() -> TestRes {
    // Octal literals in `bytes(...)`, `with tagged(...)`, `with terminated(...)`, `with bits(...)`, `with at(...)`.
    let octal_spec = "\
struct P grammar {
  magic: bytes(0o10, 0O20)
  tag: u8 with bits(0o10)
  v: (u8 | u8) with tagged(tag, 0o1, 0O2)
  s: u8* with terminated(0o12) with at(0o4)
}
";
    let spec = parse_user_grammar_spec(octal_spec)?;
    let _ = verify_user_grammar(&spec)?;
    let compiled = CompiledUserGrammar::compile(&spec)?;
    let wire = [0o10u8, 0o20, 0o1, 0x55, b'h', b'i', 0o12];
    let doc = compiled.parse_bytes("P", &wire)?;
    let reencoded = compiled.serialize_bytes(&doc)?;
    assert_eq!(reencoded, wire);

    // `i64::MIN` and `i64::MAX` in `with tagged(...)` (decimal and hex).
    let min_spec = "\
struct MinMax grammar {
  tag: i64 with endian(#big)
  v: (u8 | u8 | u8) with tagged(tag, -9223372036854775808, 0, 9223372036854775807)
}
";
    let spec_mm = parse_user_grammar_spec(min_spec)?;
    let _ = verify_user_grammar(&spec_mm)?;
    let compiled_mm = CompiledUserGrammar::compile(&spec_mm)?;
    let mut wire_min = i64::MIN.to_be_bytes().to_vec();
    wire_min.push(42);
    let doc_min = compiled_mm.parse_bytes("MinMax", &wire_min)?;
    assert_eq!(compiled_mm.serialize_bytes(&doc_min)?, wire_min);

    let min_hex_spec = "\
struct MinHex grammar {
  tag: i64 with endian(#big)
  v: (u8 | u8) with tagged(tag, -0x8000_0000_0000_0000, 0x7FFF_FFFF_FFFF_FFFF)
}
";
    let spec_mh = parse_user_grammar_spec(min_hex_spec)?;
    let _ = verify_user_grammar(&spec_mh)?;

    // Negative controls: i64 overflow (both positive and below i64::MIN).
    for bad in [
        "struct O1 grammar { tag: i64 with endian(#big) v: (u8 | u8) with tagged(tag, 9223372036854775808, 0) }",
        "struct O2 grammar { tag: i64 with endian(#big) v: (u8 | u8) with tagged(tag, -9223372036854775809, 0) }",
        "struct O3 grammar { tag: i64 with endian(#big) v: (u8 | u8) with tagged(tag, 999999999999999999999, 0) }",
    ] {
        assert!(
            matches!(
                parse_user_grammar_spec(bad),
                Err(GrammarParseError::InvalidFacet { .. })
            ),
            "expected InvalidFacet overflow error for {bad}"
        );
    }

    // `with at(...)` bit-offset range bounds: max valid is `i64::MAX / 8`, max+1 fails closed.
    let ok_at = "struct OkAt grammar { a: u8 b: u8 with at(1152921504606846975) }";
    let _ = parse_user_grammar_spec(ok_at)?;

    for bad_at in [
        "struct BadAt1 grammar { a: u8 b: u8 with at(-1) }",
        "struct BadAt2 grammar { a: u8 b: u8 with at(1152921504606846976) }",
        "struct BadAt3 grammar { a: u8 b: u8 with at(4611686018427387904) }",
    ] {
        assert!(
            matches!(
                parse_user_grammar_spec(bad_at),
                Err(GrammarParseError::InvalidFacet { .. })
            ),
            "expected InvalidFacet for out-of-range at() in {bad_at}"
        );
    }
    Ok(())
}

#[test]
fn user_grammar_binary_scalar_bits_width_soundness() -> TestRes {
    // Negative controls: float width mismatch and fixed-width scalar overflow.
    for bad in [
        "struct BadF32Low grammar { x: f32 with bits(16) with endian(#big) }",
        "struct BadF32High grammar { x: f32 with bits(64) with endian(#big) }",
        "struct BadF64Low grammar { x: f64 with bits(32) with endian(#big) }",
        "struct BadU8 grammar { x: u8 with bits(16) with endian(#big) }",
        "struct BadI8 grammar { a: i8 with bits(12) with endian(#big) with bitorder(#msb) b: u8 with bits(4) with bitorder(#msb) }",
        "struct BadBool grammar { x: bool with bits(16) with endian(#big) }",
        "struct BadU16 grammar { x: u16 with bits(32) with endian(#big) }",
    ] {
        let spec = parse_user_grammar_spec(bad)?;
        assert!(
            matches!(
                verify_user_grammar(&spec),
                Err(GrammarVerifyError::InvalidFacet { .. })
            ),
            "expected InvalidFacet for {bad}"
        );
    }

    // Negative control: non-byte-multiple > 8 bits without `bitorder`.
    let missing_bo = parse_user_grammar_spec(
        "struct BadBo grammar { a: u16 with bits(13) with endian(#big) b: u8 with bits(3) with bitorder(#msb) }",
    )?;
    assert!(matches!(
        verify_user_grammar(&missing_bo),
        Err(GrammarVerifyError::MissingBitOrder { bits: 13, .. })
    ));

    // Positive controls: exact float widths, valid sub-width bitfields, and arbitrary `int with bits(n)`.
    for good in [
        "struct OkF32 grammar { x: f32 with bits(32) with endian(#big) }",
        "struct OkF64 grammar { x: f64 with bits(64) with endian(#little) }",
        "struct OkBits grammar { a: u8 with bits(4) with bitorder(#msb) b: bool with bits(1) with bitorder(#msb) c: u16 with bits(11) with endian(#big) with bitorder(#msb) }",
        "struct OkInt24 grammar { x: int with bits(24) with endian(#big) }",
    ] {
        let spec = parse_user_grammar_spec(good)?;
        let _ = verify_user_grammar(&spec)?;
    }
    Ok(())
}

#[test]
fn canonical_formatter_idempotence_and_comment_preservation() -> TestRes {
    let cases = [
        "f(x: int) -> int {\n  // before\n  x else {\n    // arm1\n    #a -> 1, // tail1\n    // arm2\n    #b -> 2 // tail2\n    // dangling\n  }\n}\n",
        "f(x: int) -> int {\n  match x {\n    0 -> g() else { #a -> 1, #b -> 2 },\n    _ -> 3,\n  }\n}\n",
        "/// This is a very long doc comment with a [link](https://example.com/a/b/c) and `inline code span` and $x + y = z$ and - dash trigger right near column 110 boundary for testing idempotence.\nf(alpha_param: int, beta_param: int, gamma_param: int, delta_param: int) -> int = alpha_param + beta_param + gamma_param + delta_param;\n",
        "f(a: int, b: int) = {\n  /* c1 */ a: a, // trailing a\n  /* c2 */ b: b,\n};\n",
        "f(c: bool) -> int {\n  if c {\n    1\n  } // between\n  else {\n    2\n  }\n}\n",
        "// line one\r\n// line two\r\nf(x: int) -> int = x + 1;\r\n",
        "f(r: { x: int, y: int }) = r with {\n  // update x\n  x = 1,\n  // update y\n  y = 2,\n};\n",
        "f(a: bool, b: bool) -> int = if a then if b then 1 else 2 else 3;\n",
        "f(a: int, b: int) = (\n  // first\n  a + /* mid */ b,\n  // second\n  [1, /* two */ 2, 3],\n);\n",
    ];
    for (idx, src) in cases.iter().enumerate() {
        let pass1 = format_source_canonical(FileId(idx as u32), src)?;
        let pass2 = format_source_canonical(FileId(100 + idx as u32), &pass1.formatted)?;
        assert_eq!(
            pass1.formatted, pass2.formatted,
            "formatter not idempotent on case {idx}"
        );
        assert!(!pass2.changed);
    }

    // Fail-closed invariant: comments inside `grammar { ... }` are rejected with CommentRelocated.
    let grammar_comment =
        "struct Msg grammar {\n  // leading comment\n  \"hi\" /* mid */ name: alpha+\n}\n";
    assert!(matches!(
        format_source_canonical(FileId(200), grammar_comment),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));

    // Comment reflow on CRLF and multi-byte UTF-8.
    let crlf_comment =
        "// hello world this is a long line that should wrap nicely\r\n// second line here\r\n";
    let ed = reflow_comment_at_cursor(crlf_comment, 0, 5, 40)
        .ok_or("expected reflow edit on long CRLF comment")?;
    assert!(!ed.replacement.contains('\r'));
    let utf8_reflow = reflow_comment_block("//", &["ééé ééé ééé ééé ééé ééé"], 0, 20);
    assert!(utf8_reflow.len() >= 2);

    // Selfhost mirror files touched in this audit must format idempotently with zero drift.
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("missing workspace root")?;
    for rel in [
        "zed/selfhost/syntax/user_grammar/parse_cursor.zed",
        "zed/selfhost/syntax/user_grammar/parse_facets.zed",
        "zed/selfhost/syntax/user_grammar/verify_binary_facets.zed",
    ] {
        let path = repo_root.join(rel);
        let src = std::fs::read_to_string(&path)?;
        let pass1 = format_source_canonical(FileId(300), &src)?;
        let pass2 = format_source_canonical(FileId(301), &pass1.formatted)?;
        assert_eq!(pass1.formatted, pass2.formatted, "non-idempotent: {rel}");
    }
    Ok(())
}

//! Regression tests for canonical token-based grammar facet serialization
//! (whitespace normalization and zero comment duplication on formatting).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_span::FileId;
use zed_syntax::format::{CanonicalFormatError, format_source_canonical};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn grammar_facet_args_normalize_whitespace_and_do_not_duplicate_comments() -> TestRes {
    let tight = "struct P grammar {\n  tag: u8\n  body: u16 with tagged(tag,10,20)\n}\n";
    let spaced = "struct P grammar {\n  tag: u8\n  body: u16 with tagged(tag, 10, 20)\n}\n";
    let f_tight = format_source_canonical(FileId(0), tight)?;
    let f_spaced = format_source_canonical(FileId(1), spaced)?;
    assert_eq!(f_tight.formatted, f_spaced.formatted);
    assert!(f_tight.formatted.contains("tagged(tag, 10, 20)"));

    let with_comment =
        "struct P grammar {\n  tag: u8\n  body: u16 with tagged(tag, /* c */ 10, 20)\n}\n";
    let err = format_source_canonical(FileId(2), with_comment);
    let CanonicalFormatError::CommentRelocated {
        formatted,
        index: 0,
    } = err
        .err()
        .ok_or("expected fail-closed CommentRelocated for comment inside grammar block")?
    else {
        return Err("expected CommentRelocated at index 0".into());
    };
    assert_eq!(
        formatted.matches("/* c */").count(),
        1,
        "comment inside grammar facet must not be duplicated:\n{formatted}"
    );

    // Cover full grammar-block operators (`*`, `+`, `?`, `sep`, `|`, `(GAlt)`),
    // `matching grammar { ... }`, unary minus / labeled facet args, and error recovery.
    let rich = "\
struct G grammar {
  a: \"x\"* sep \",\" | b: (\"y\"+ | \"z\"?) with tagged(tag, -1, k: 2)
}
type Tok = Utf8String matching grammar {
  tok: alpha+
};
";
    let f_rich = format_source_canonical(FileId(4), rich)?;
    let f_rich2 = format_source_canonical(FileId(5), &f_rich.formatted)?;
    assert_eq!(f_rich.formatted, f_rich2.formatted);
    assert!(f_rich.formatted.contains("tagged(tag, -1, k: 2)"));
    assert!(f_rich.formatted.contains("matching grammar"));

    let mut interner = zed_intern::Interner::new();
    for (idx, bad) in [
        "struct E1 grammar { }\n",
        "struct E2 grammar { a: \"x\" 123 }\n",
        "struct E3 grammar { a: \"x\" with 123 }\n",
        "struct E4 grammar { a: \"x\" with f(1 }\n",
        "struct E5 grammar { a: \"x\"\n",
        "struct E6 grammar { a: (\"x\" }\n",
        "struct E7 grammar { a: \"x\" with badFacet }\n",
        "struct E8 grammar { a: + }\n",
        "type E9 = Utf8String matching foo;\n",
        "type E10 = Utf8String matching grammar 123;\n",
    ]
    .iter()
    .enumerate()
    {
        let parsed = zed_syntax::parse_module(FileId(10 + idx as u32), bad, &mut interner);
        assert!(!parsed.errors.is_empty(), "expected error on `{bad}`");
    }
    Ok(())
}

#[test]
fn grammar_block_deep_nesting_hits_depth_bound_cleanly() -> TestRes {
    let mut deep = String::from("struct Deep grammar { a: ");
    deep.push_str(&"(".repeat(420));
    deep.push_str("\"x\"");
    deep.push_str(&")".repeat(420));
    deep.push_str(" }\n");
    let mut interner = zed_intern::Interner::new();
    let parsed = zed_syntax::parse_module(FileId(50), &deep, &mut interner);
    assert!(!parsed.errors.is_empty(), "expected depth error");
    Ok(())
}

#[test]
fn long_binary_grammar_formats_multiline_under_110_cols_idempotently() -> TestRes {
    let src = "\
struct IpHeader grammar {
  version: u8 with bits(4) with bitorder(#msb)
  headerSize: u8 with bits(4) with bitorder(#msb)
  typeOfService: u8
  length: u16 with endian(#big)
  identification: u16 with endian(#big)
  flags: u8 with bits(3) with bitorder(#msb)
  offset: u16 with bits(13) with endian(#big) with bitorder(#msb)
  timeToLive: u8
  protocol: u8
  checksum: u16 with endian(#big)
  sourceAddress: u32 with endian(#big)
  destinationAddress: u32 with endian(#big)
}
struct AltGrammar grammar {
  \"(\" escaped: \"a\\\"b\"
  | alt_item: (alpha | digit)+
  | tail: \"end\"
}
";
    let f1 = format_source_canonical(FileId(60), src)?;
    let f2 = format_source_canonical(FileId(61), &f1.formatted)?;
    assert_eq!(f1.formatted, f2.formatted);
    assert!(
        f1.formatted
            .contains("\n  version: u8 with bits(4) with bitorder(#msb)\n")
    );
    for (idx, line) in f1.formatted.lines().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "line {} exceeded 110 cols: {line}",
            idx + 1
        );
    }
    Ok(())
}

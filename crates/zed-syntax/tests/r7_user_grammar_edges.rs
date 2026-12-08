//! Exhaustive edge-case, error-path, and adversarial conformance tests for
//! `R7-03b/user-grammar` (`zed_syntax::user_grammar`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_syntax::user_grammar::{
    CharClass, CompiledUserGrammar, GrammarExecError, GrammarMode, GrammarParseError,
    GrammarVerifyError, ParsedNode, ParsedValueId, ScalarType, ScalarValue, documents_equal,
    parse_user_grammar_spec, run_corpus_json_lines,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn ir_metadata_helpers_and_compiled_getters_cover_all_variants() -> TestRes {
    assert_eq!(GrammarMode::Text.as_str(), "text");
    assert_eq!(GrammarMode::Binary.as_str(), "binary");

    for (cc, name, hit, miss) in [
        (CharClass::Alpha, "alpha", 'z', '9'),
        (CharClass::Digit, "digit", '7', 'a'),
        (CharClass::Alnum, "alnum", 'A', '!'),
        (CharClass::Space, "space", '\t', 'x'),
        (CharClass::Any, "any", '?', ' '),
    ] {
        assert_eq!(cc.as_str(), name);
        assert!(cc.matches(hit));
        if cc != CharClass::Any {
            assert!(!cc.matches(miss));
        }
    }

    for (sc, name, width) in [
        (ScalarType::Int, "int", None),
        (ScalarType::Bool, "bool", Some(8)),
        (ScalarType::F64, "f64", Some(64)),
        (ScalarType::F32, "f32", Some(32)),
        (ScalarType::U8, "u8", Some(8)),
        (ScalarType::U16, "u16", Some(16)),
        (ScalarType::U32, "u32", Some(32)),
        (ScalarType::U64, "u64", Some(64)),
        (ScalarType::I8, "i8", Some(8)),
        (ScalarType::I16, "i16", Some(16)),
        (ScalarType::I32, "i32", Some(32)),
        (ScalarType::I64, "i64", Some(64)),
    ] {
        assert_eq!(sc.as_str(), name);
        assert_eq!(sc.binary_bit_width(), width);
    }

    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        struct Elem grammar { v: u8 }
        struct Frame grammar { n: u8 xs: Elem* with length(n) }
    "#,
    )?)?;
    assert_eq!(g.mode(), GrammarMode::Binary);
    assert_eq!(g.rule_count(), 2);
    assert_eq!(g.rules().len(), 2);
    assert_eq!(g.constraints().len(), 1);
    assert!(run_corpus_json_lines(&g, "1").is_err());
    Ok(())
}

#[test]
fn spec_and_facet_parser_rejects_every_malformed_construct() -> TestRes {
    // Bad declarations, atoms, escapes, primaries, empty groups, and malformed facets.
    let bad_specs = [
        "fn not_a_grammar() = 1;",
        "struct Bad grammar { \"\\q\" }",
        "struct Bad grammar { sep }",
        "struct Bad grammar { 123 }",
        "struct Bad grammar { }",
        "struct Bad grammar { | \"a\" }",
        "struct Bad grammar { \"a\" | }",
        "struct Bad grammar { () }",
        "struct Bad grammar { (\"a\" | ) }",
        "struct Bad grammar { x: u16 with endian(#middle) }",
        "struct Bad grammar { x: u8 with bits(4) with bitorder(#center) }",
        "struct Bad grammar { x: u8 with bits(99999999999999999999999999) }",
        "struct Bad grammar { t: u8 b: (u8 | u8) with tagged(t,) }",
        "struct Bad grammar { x: int with unknown_facet(1) }",
        "struct Bad grammar { #badAtom }",
        "struct Bad grammar { x: u8 with endian(123) }",
        "struct Bad grammar { x: u8 with bitorder(123) }",
        "struct Bad grammar { x: u8 with at(\"nope\") }",
        "struct Bad grammar { x: u8 with terminated(999) }",
        "type Single = OnlyOne;",
        "struct Bad grammar { bytes(0x01) \"text\" }",
        // Additional parser & facet syntax error paths (`parse_spec.rs`, `parse_facets.rs`).
        "struct Bad grammar { bytes 0x01 }",
        "struct Bad grammar { bytes(\"bad\") }",
        "struct Bad grammar { bytes(0x01 }",
        "struct Bad grammar { x: u8 with 123 }",
        "struct Bad grammar { x: u8 with bits 8 }",
        "struct Bad grammar { x: u8 with length(123) }",
        "struct Bad grammar { x: u8 with terminated(\"x\") }",
        "struct Bad grammar { x: int with alt(123) }",
        "struct Bad grammar { x: u8 with bits(8 }",
        "struct Bad grammar { x: u8 with tagged(123) }",
        "struct Bad grammar { t: u8 x: u8 with tagged(t, \"bad\") }",
        "struct 123 grammar { \"a\" }",
        "struct S 123 { \"a\" }",
        "struct S grammar 123",
        "struct S grammar { \"a\"",
        "type 123 = A;",
        "type T 123 A;",
        "type T = Utf8String matching 123 { \"a\" };",
        "type T = Utf8String matching grammar 123",
        "type T = Utf8String matching grammar { };",
        "type T = Utf8String matching grammar { \"a\" ",
        "type T = Utf8String matching grammar { \"a\" }",
        "type T = A | 123;",
        "type T = A",
        "struct S grammar { a: Word sep 123 }",
    ];
    for (idx, src) in bad_specs.iter().enumerate() {
        let parsed = parse_user_grammar_spec(src);
        let ok = match parsed {
            Err(GrammarParseError::UnexpectedToken { .. })
            | Err(GrammarParseError::Lex(_))
            | Err(GrammarParseError::InvalidString { .. })
            | Err(GrammarParseError::InvalidFacet { .. }) => true,
            Ok(spec) => CompiledUserGrammar::compile(&spec).is_err(),
            Err(_) => true,
        };
        assert!(ok, "case #{idx} unexpectedly accepted: {src}");
    }

    // Valid single-arm type union compiles when the single rule exists.
    let single = parse_user_grammar_spec("struct A grammar { \"a\" }\ntype U = A;")?;
    let cg = CompiledUserGrammar::compile(&single)?;
    assert_eq!(cg.serialize_text(&cg.parse_text("U", "a")?)?, "a");
    Ok(())
}

#[test]
fn verifier_covers_binary_and_disjointness_edge_cases() -> TestRes {
    // Binary verifier error classes not yet hit.
    let bad_binary = [
        // `int` in binary without `with bits(n)`.
        "struct B grammar { a: u8 b: int }",
        // `< 8` bit scalar without `with bitorder(...)`.
        "struct B grammar { a: u8 with bits(4) b: u8 with bits(4) }",
        // `length(f)` on non-repeated item.
        "struct B grammar { n: u8 x: u8 with length(n) }",
        // `tagged(unknown, ...)` referencing undeclared tag field.
        "struct B grammar { t: u8 body: (u8 | u16 with endian(#big)) with tagged(missing, 1, 2) }",
        // Struct binary choice arms with invalid layout inside one arm.
        "struct B grammar { (a: u16) | (b: u8) }",
        // Uncaptured non-literal items inside struct trigger `describe_expr_short` variants.
        "struct U1 grammar { alpha }",
        "struct U2 grammar { int }",
        "struct U3 grammar { (\"a\" | \"b\") }",
        "struct U4 grammar { (\"a\" digit) }",
        "struct U5 grammar { bytes(0x01) u8 }",
    ];
    for (idx, src) in bad_binary.iter().enumerate() {
        let spec = parse_user_grammar_spec(src)?;
        let res = CompiledUserGrammar::compile(&spec);
        assert!(
            res.is_err(),
            "binary/invertibility case #{idx} unexpectedly compiled: {src}"
        );
    }

    // Composite TokenThenLit (`Choice`, `Seq`, `Literal`, `CharClass`, `RuleRef`) vs FixedLit.
    let composite_tok = r#"
        type Dig = Utf8String matching grammar { digit };
        type Ident = Utf8String matching grammar { (alpha | "_" | Dig) ("_" | "-" | alnum)* };
        struct Assign grammar { k: Ident "=" v: int }
        struct Missing grammar { "missing:" k: Ident }
        type Resp = Assign | Missing;
    "#;
    let cg = CompiledUserGrammar::compile(&parse_user_grammar_spec(composite_tok)?)?;
    assert_eq!(
        cg.serialize_text(&cg.parse_text("Resp", "a_1-b=7")?)?,
        "a_1-b=7"
    );
    assert_eq!(
        cg.serialize_text(&cg.parse_text("Resp", "missing:foo_2")?)?,
        "missing:foo_2"
    );

    // TokenThenLit fails when FixedLit consists solely of token chars (ambiguous prefix).
    let ambig_tok = r#"
        type Word = Utf8String matching grammar { alpha+ };
        struct A grammar { w: Word "=" v: int }
        struct B grammar { "alpha" v: int }
        type U = A | B;
    "#;
    assert!(matches!(
        CompiledUserGrammar::compile(&parse_user_grammar_spec(ambig_tok)?),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // FixedLit vs FixedLit disjoint ("foo" vs "bar") vs prefix-conflicting ("foo" vs "foobar").
    let disj_lit = r#"
        struct A grammar { "foo" x: int }
        struct B grammar { "bar" y: int }
        type U = A | B;
    "#;
    let dg = CompiledUserGrammar::compile(&parse_user_grammar_spec(disj_lit)?)?;
    assert_eq!(dg.serialize_text(&dg.parse_text("U", "foo 1")?)?, "foo1");
    assert_eq!(dg.serialize_text(&dg.parse_text("U", "bar 2")?)?, "bar2");

    let pref_lit = r#"
        struct A grammar { "foo" x: int }
        struct B grammar { "foobar" y: int }
        type U = A | B;
    "#;
    assert!(matches!(
        CompiledUserGrammar::compile(&parse_user_grammar_spec(pref_lit)?),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // Guarded LR with multi-char suffix literals ("++" vs "+-") succeeds, while ("+" vs "+=") fails.
    let lr_ok = r#"
        type N = Utf8String matching grammar { digit+ };
        struct P grammar { a: E "++" b: Atom }
        struct M grammar { a: E "+-" b: Atom }
        struct Atom grammar { n: N }
        type E = P | M | Atom;
    "#;
    let lrg = CompiledUserGrammar::compile(&parse_user_grammar_spec(lr_ok)?)?;
    assert_eq!(
        lrg.serialize_text(&lrg.parse_text("E", "1++2+-3")?)?,
        "1++2+-3"
    );

    let lr_bad = r#"
        type N = Utf8String matching grammar { digit+ };
        struct P grammar { a: E "+" b: Atom }
        struct Q grammar { a: E "+=" b: Atom }
        struct Atom grammar { n: N }
        type E = P | Q | Atom;
    "#;
    assert!(matches!(
        CompiledUserGrammar::compile(&parse_user_grammar_spec(lr_bad)?),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // Guarded LR rule referenced through a nullable-prefix sequence in `alt_starts_in_scc`.
    let lr_seq = r#"
        type N = Utf8String matching grammar { digit+ };
        struct Wrap grammar { ("+"? e: E) "-" r: Atom }
        struct Atom grammar { n: N }
        type E = Wrap | Atom;
    "#;
    assert!(CompiledUserGrammar::compile(&parse_user_grammar_spec(lr_seq)?).is_err());
    Ok(())
}

#[test]
fn text_engine_scalars_sep_one_lr_failures_and_recovery_edges() -> TestRes {
    // Text grammar covering `alnum`, `space`, `any`, `f32`, `RepeatKind::One` + `sep`, and unseparated repeat.
    let src = r#"
        type Word = Utf8String matching grammar { alnum+ };
        type Ws = Utf8String matching grammar { space+ };
        type OneChar = Utf8String matching grammar { any };
        struct Row grammar {
            head: Word
            vals: Word sep ","
            nums: int+
            ":" x: f32
            flag: bool
            c: OneChar
            sp: Ws?
        }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    let doc = g.parse_text("Row", "k1 a,b,c 1 2 : 3.5 true ! ")?;
    let printed = g.serialize_text(&doc)?;
    assert_eq!(printed, "k1 a,b,c 1 2:3.5true!");
    assert!(documents_equal(&doc, &g.parse_text("Row", &printed)?));

    // Scalar parse failures (`int`, `bool`, `f64`, `f32`) hit `note_fail` + scan failure paths.
    let sc_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        "struct I grammar { v: int }\n\
         struct B grammar { v: bool }\n\
         struct F6 grammar { v: f64 }\n\
         struct F3 grammar { v: f32 }",
    )?)?;
    assert!(matches!(
        sc_g.parse_text("I", "abc"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("I", "-"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("I", "999999999999999999999999999999999"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("B", "maybe"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("F6", "nope"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("F3", "nope"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        sc_g.parse_text("F3", "1.5e"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(sc_g.parse_text("F3", "1.25").is_ok());

    // Failing left-recursive parses hit memo mismatch & cycle-failure branches;
    // nested token rule `Dig` inside `Num` exercises non-capturing memoized rule exit (`engine_memo.rs`).
    let lr = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        type Dig = Utf8String matching grammar { digit };
        type Num = Utf8String matching grammar { Dig+ };
        struct Add grammar { a: E "+" b: Atom }
        struct Atom grammar { n: Num }
        type E = Add | Atom;
    "#,
    )?)?;
    assert!(matches!(
        lr.parse_text("E", ""),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        lr.parse_text("E", "1+"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        lr.parse_text("E", "1+*"),
        Err(GrammarExecError::Syntax(_))
    ));
    // Single-atom LR parse + captured literal hits `engine_memo::take_last_value` token fallback.
    assert_eq!(lr.serialize_text(&lr.parse_text("E", "7")?)?, "7");
    let lit_cap = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"struct LitCap grammar { k: "foo" }"#,
    )?)?;
    assert_eq!(
        lit_cap.serialize_text(&lit_cap.parse_text("LitCap", "foo")?)?,
        "foo"
    );
    // Re-evaluating the same LR rule at pos 0 hits cached `MATCH_MISMATCH` (`engine_memo.rs`).
    let lr_two = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        type Num = Utf8String matching grammar { digit+ };
        struct Add grammar { a: E "+" b: Atom }
        struct Atom grammar { n: Num }
        type E = Add | Atom;
        struct TopA grammar { e: E ";" }
        struct TopB grammar { e: E "!" }
        struct TopC grammar { x: TopA | y: TopB with alt(w) }
    "#,
    )?)?;
    assert!(matches!(
        lr_two.parse_text("TopC", "bad"),
        Err(GrammarExecError::Syntax(_))
    ));
    assert_eq!(
        lr_two.serialize_text(&lr_two.parse_text("TopC", "1+2!")?)?,
        "1+2!"
    );

    // Recovery edges: CRLF stripping, unknown rule, binary mode mismatch, and empty input.
    let batch = sc_g.parse_text_recovering("I", "10\r\nbad\r\n20\r\n", b'\n')?;
    assert_eq!(batch.ok_count, 2);
    assert_eq!(batch.error_count, 1);
    let empty_batch = sc_g.parse_text_recovering("I", "", b'\n')?;
    assert_eq!(empty_batch.records.len(), 0);
    assert!(matches!(
        sc_g.parse_text_recovering("NoSuch", "1", b'\n'),
        Err(GrammarExecError::UnknownRule { .. })
    ));
    let bin =
        CompiledUserGrammar::compile(&parse_user_grammar_spec("struct B grammar { x: u8 }")?)?;
    assert!(matches!(
        bin.parse_text_recovering("B", "1", b'\n'),
        Err(GrammarExecError::ModeMismatch { .. })
    ));
    Ok(())
}

#[test]
fn document_equality_and_text_printer_error_and_float_paths() -> TestRes {
    let src = r#"
        type W = Utf8String matching grammar { alpha+ };
        type Flag = Utf8String matching grammar { "+" };
        struct Pair grammar { a: W ":" b: int opt: Flag? xs: W+ }
        struct AltA grammar { "a" x: int }
        struct AltB grammar { "b" y: f64 z: f32 }
        type Choice = AltA | AltB;
        struct MultiChoice grammar { ("x" a: int) | ("y" b: int) }
        type SingleU = AltA;
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;

    let d1 = g.parse_text("Pair", "hi: 1 + p q")?;
    let d2 = g.parse_text("Pair", "hi: 1 p q")?;
    assert!(!documents_equal(&d1, &d2)); // Optional Some vs None
    assert!(d1.struct_fields(ParsedValueId(999)).is_empty());
    assert!(d1.token_text(d1.root).is_none());
    assert!(d1.byte_slice(d1.root).is_none());
    assert!(d1.list_items(d1.root).is_empty());

    // Structural inequality cases in `documents_equal`.
    let mut diff_root = d1.clone();
    diff_root.root_rule = diff_root.interner.intern("OtherRoot");
    assert!(!documents_equal(&d1, &diff_root));

    let mut diff_kind = d1.clone();
    diff_kind.nodes[diff_kind.root.0 as usize] = ParsedNode::Optional(None);
    assert!(!documents_equal(&d1, &diff_kind));

    let mut diff_alt = d1.clone();
    if let ParsedNode::Struct { alt_index, .. } = &mut diff_alt.nodes[diff_alt.root.0 as usize] {
        *alt_index = 2;
    }
    assert!(!documents_equal(&d1, &diff_alt));

    let mut diff_flen = d1.clone();
    if let ParsedNode::Struct { fields_len, .. } = &mut diff_flen.nodes[diff_flen.root.0 as usize] {
        *fields_len = 1;
    }
    assert!(!documents_equal(&d1, &diff_flen));

    let mut diff_fname = d1.clone();
    diff_fname.fields[0].name = diff_fname.interner.intern("renamed");
    assert!(!documents_equal(&d1, &diff_fname));

    let d_list_short = g.parse_text("Pair", "hi: 1 ok p")?;
    assert!(!documents_equal(&d1, &d_list_short));

    let d_list_diff = g.parse_text("Pair", "hi: 1 ok p z")?;
    assert!(!documents_equal(&d1, &d_list_diff));

    let ca = g.parse_text("Choice", "a 1")?;
    let cb = g.parse_text("Choice", "b 1.5 2.5")?;
    assert!(!documents_equal(&ca, &cb));
    let mut c_other_rule = ca.clone();
    if let ParsedNode::Union { rule, .. } = &mut c_other_rule.nodes[c_other_rule.root.0 as usize] {
        *rule = c_other_rule.interner.intern("OtherU");
    }
    assert!(!documents_equal(&ca, &c_other_rule));

    let su = g.parse_text("SingleU", "a 9")?;
    assert_eq!(g.serialize_text(&su)?, "a9");

    // Special float formatting (`NaN`, `inf`, `-inf`, `-0.0`, `1e20`, `f32`).
    let mut cb_special = cb.clone();
    if let Some(y_id) = cb_special.field_by_name(
        match cb_special.node(cb_special.root) {
            Some(ParsedNode::Union { inner, .. }) => inner,
            _ => ParsedValueId(0),
        },
        "y",
    ) {
        for val in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -0.0, 1e20] {
            cb_special.nodes[y_id.0 as usize] = ParsedNode::Scalar(ScalarValue::from_f64(val));
            let s = g.serialize_text(&cb_special)?;
            assert!(s.starts_with('b'));
        }
    }

    // Text printer fail-closed error paths on mutated documents.
    let mut bad_root_rule = d1.clone();
    bad_root_rule.root_rule = bad_root_rule.interner.intern("MissingRule");
    assert!(matches!(
        g.serialize_text(&bad_root_rule),
        Err(GrammarExecError::UnknownRule { .. })
    ));

    let mut bad_node_id = d1.clone();
    bad_node_id.root = ParsedValueId(9999);
    assert!(matches!(
        g.serialize_text(&bad_node_id),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));

    let mut bad_union_idx = ca.clone();
    if let ParsedNode::Union { alt_index, .. } =
        &mut bad_union_idx.nodes[bad_union_idx.root.0 as usize]
    {
        *alt_index = 99;
    }
    assert!(matches!(
        g.serialize_text(&bad_union_idx),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));

    let mc = g.parse_text("MultiChoice", "x 5")?;
    let mut bad_struct_alt = mc.clone();
    if let ParsedNode::Struct { alt_index, .. } =
        &mut bad_struct_alt.nodes[bad_struct_alt.root.0 as usize]
    {
        *alt_index = 99;
    }
    assert!(matches!(
        g.serialize_text(&bad_struct_alt),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));

    // Wrong node kind for rule, missing captured field, list/optional/scalar/token mismatches.
    assert!(g.serialize_text(&diff_kind).is_err());
    assert!(g.serialize_text(&diff_fname).is_err());

    let mut empty_list = d1.clone();
    if let Some(xs_id) = empty_list.field_by_name(empty_list.root, "xs") {
        empty_list.nodes[xs_id.0 as usize] = ParsedNode::List {
            items_start: 0,
            items_len: 0,
        };
        assert!(g.serialize_text(&empty_list).is_err());
        empty_list.nodes[xs_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(0));
        assert!(g.serialize_text(&empty_list).is_err());
    }

    let mut bad_opt = d1.clone();
    if let Some(opt_id) = bad_opt.field_by_name(bad_opt.root, "opt") {
        bad_opt.nodes[opt_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Bool(true));
        assert!(g.serialize_text(&bad_opt).is_err());
    }

    let mut bad_scalar = d1.clone();
    if let Some(b_id) = bad_scalar.field_by_name(bad_scalar.root, "b") {
        bad_scalar.nodes[b_id.0 as usize] = ParsedNode::Optional(None);
        assert!(g.serialize_text(&bad_scalar).is_err());
    }

    let mut bad_tok = d1.clone();
    if let Some(a_id) = bad_tok.field_by_name(bad_tok.root, "a") {
        bad_tok.nodes[a_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(1));
        assert!(g.serialize_text(&bad_tok).is_err());
    }
    Ok(())
}

#[test]
fn binary_codec_validate_decode_encode_and_union_edge_paths() -> TestRes {
    let src = r#"
        struct Sub grammar { v: u16 with endian(#big) }
        struct AltBin grammar { a: u8 }
        type BinMsg = Sub | AltBin;
        struct RichFrame grammar {
            bytes(0xAB)
            sub: Sub
            cnt: i8
            elems: u8* with length(cnt)
            tag: u8
            body: (Sub | bytes(0x7F) | u16 with endian(#little) | u8 with bits(8)) with tagged(tag, 1, 2, 3, 4)
            tail: u8* with terminated(0x00)
        }
        struct OffsetFrame grammar {
            a: u8
            b: u8 with at(2)
        }
        struct BadOffset grammar {
            a: u8
            b: u8 with at(5)
        }
        struct SubByteTail grammar {
            n: u8
            bits_field: u8 with bits(3) with bitorder(#lsb)
            rest_bits: u8 with bits(5) with bitorder(#lsb)
        }
        struct BitTagged grammar {
            t: u8
            v: (u8 with bits(4) with bitorder(#lsb) | u8 with bits(4) with bitorder(#lsb)) with tagged(t, 1, 2)
            pad: u8 with bits(4) with bitorder(#lsb)
        }
        struct VarSub grammar { s: u8* with terminated(0x00) }
        struct VarFrame grammar { inner: VarSub }
        struct VarTag grammar { t: u8 body: (VarSub | u8) with tagged(t, 1, 2) }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;

    // 1. RichFrame with tagged arm 1 (Sub), arm 2 (BytesLit), arm 3 (u16 le), arm 4 (u8).
    let w1: &[u8] = &[
        0xAB, 0x00, 0x05, 0x02, 0x11, 0x22, 0x01, 0x00, 0x09, b'o', b'k', 0x00,
    ];
    let w2: &[u8] = &[0xAB, 0x00, 0x05, 0x00, 0x02, 0x7F, b'x', 0x00];
    let w3: &[u8] = &[0xAB, 0x00, 0x05, 0x01, 0xFF, 0x03, 0x34, 0x12, 0x00];
    let w4: &[u8] = &[0xAB, 0x00, 0x05, 0x00, 0x04, 0x55, 0x00];
    for wire in [w1, w2, w3, w4] {
        assert_eq!(g.validate_bytes("RichFrame", wire)?, wire.len());
        let doc = g.parse_bytes("RichFrame", wire)?;
        assert_eq!(g.serialize_bytes(&doc)?, wire);
        assert!(documents_equal(&doc, &g.parse_bytes("RichFrame", wire)?));
    }

    // SubByteTail & BitTagged round-trip.
    let bt_wire: &[u8] = &[0x02, 0xA5];
    assert_eq!(g.validate_bytes("BitTagged", bt_wire)?, 2);
    let bt_doc = g.parse_bytes("BitTagged", bt_wire)?;
    assert_eq!(g.serialize_bytes(&bt_doc)?, bt_wire);

    let sb_wire: &[u8] = &[0x01, 0x5A];
    assert_eq!(g.validate_bytes("SubByteTail", sb_wire)?, 2);
    assert!(g.validate_bytes("SubByteTail", &[0x01]).is_err());

    // 2. `lookup_tagged_alt` hits and misses (unknown rule, union rule, unknown field, unknown tag).
    assert_eq!(g.lookup_tagged_alt("RichFrame", "body", 2), Some(1));
    assert_eq!(g.lookup_tagged_alt("RichFrame", "body", 99), None);
    assert_eq!(g.lookup_tagged_alt("RichFrame", "no_field", 1), None);
    assert_eq!(g.lookup_tagged_alt("BinMsg", "body", 1), None);
    assert_eq!(g.lookup_tagged_alt("MissingRule", "body", 1), None);

    // 3. Decode & validate error paths.
    assert!(matches!(
        g.parse_bytes("NoSuch", &[0]),
        Err(GrammarExecError::UnknownRule { .. })
    ));
    assert!(matches!(
        g.parse_bytes("BinMsg", &[0x00, 0x01]),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        g.validate_bytes("BinMsg", &[0x00, 0x01]),
        Err(GrammarExecError::Syntax(_))
    ));
    // Wrong `at(offset)` in both decode and validate.
    assert!(g.parse_bytes("OffsetFrame", &[1, 2, 3]).is_err());
    assert!(g.validate_bytes("OffsetFrame", &[1, 2, 3]).is_err());
    // Missing sentinel in `terminated(0x00)`.
    assert!(
        g.parse_bytes("RichFrame", &[0xAB, 0, 5, 0, 4, 0x55, b'a'])
            .is_err()
    );
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 0, 4, 0x55, b'a'])
            .is_err()
    );
    // Negative count (`i8 = -1 = 0xFF`).
    assert!(
        g.parse_bytes("RichFrame", &[0xAB, 0, 5, 0xFF, 4, 0x55, 0])
            .is_err()
    );
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 0xFF, 4, 0x55, 0])
            .is_err()
    );
    // Unknown tag (`tag = 99`).
    assert!(g.parse_bytes("RichFrame", &[0xAB, 0, 5, 0, 99, 0]).is_err());
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 0, 99, 0])
            .is_err()
    );
    // Bad `BytesLit` inside tagged arm 2 (`0x00 != 0x7F`).
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 0, 2, 0x00, 0])
            .is_err()
    );
    // Truncated scalar in tagged arm 3 & truncated length payload & truncated scalar.
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 0, 3, 0x34])
            .is_err()
    );
    assert!(
        g.validate_bytes("RichFrame", &[0xAB, 0, 5, 5, 1, 2])
            .is_err()
    );
    assert!(g.parse_bytes("RichFrame", &[0xAB, 0]).is_err());
    assert!(g.validate_bytes("RichFrame", &[0xAB, 0]).is_err());
    // Variable-width RuleRef inside struct & tagged union matches `parse_bytes` in `validate_bytes`.
    assert_eq!(g.validate_bytes("VarFrame", &[b'a', 0])?, 2);
    assert!(g.validate_bytes("VarFrame", b"ab").is_err());
    assert_eq!(g.validate_bytes("VarTag", &[1, b'a', 0])?, 3);
    assert!(g.validate_bytes("VarTag", &[1, b'a', b'b']).is_err());

    // 4. `serialize_bytes` fail-closed mismatch paths on mutated documents.
    let valid_doc = g.parse_bytes("RichFrame", w1)?;

    let mut bad_root = valid_doc.clone();
    bad_root.root_rule = bad_root.interner.intern("NoSuch");
    assert!(matches!(
        g.serialize_bytes(&bad_root),
        Err(GrammarExecError::UnknownRule { .. })
    ));

    let mut bad_union_root = valid_doc.clone();
    bad_union_root.root_rule = bad_union_root.interner.intern("BinMsg");
    assert!(matches!(
        g.serialize_bytes(&bad_union_root),
        Err(GrammarExecError::SerializeMismatch { .. })
    ));

    // Scalar node mismatch & variant mismatch (`cnt` is `i8`, pass `Bool` and `Optional`).
    let mut bad_sc_node = valid_doc.clone();
    if let Some(id) = bad_sc_node.field_by_name(bad_sc_node.root, "cnt") {
        bad_sc_node.nodes[id.0 as usize] = ParsedNode::Optional(None);
        assert!(g.serialize_bytes(&bad_sc_node).is_err());
        bad_sc_node.nodes[id.0 as usize] = ParsedNode::Scalar(ScalarValue::Bool(true));
        assert!(g.serialize_bytes(&bad_sc_node).is_err());
    }

    // CountedRepeat: wrong node kind and list length != count field.
    let mut bad_list = valid_doc.clone();
    if let Some(id) = bad_list.field_by_name(bad_list.root, "elems") {
        bad_list.nodes[id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(0));
        assert!(g.serialize_bytes(&bad_list).is_err());
        bad_list.nodes[id.0 as usize] = ParsedNode::List {
            items_start: 0,
            items_len: 0,
        };
        assert!(g.serialize_bytes(&bad_list).is_err());
    }

    // TaggedUnion: wrong node kind, branch disagrees with tag, branch out of range.
    let mut bad_tag = valid_doc.clone();
    if let Some(id) = bad_tag.field_by_name(bad_tag.root, "body") {
        bad_tag.nodes[id.0 as usize] = ParsedNode::Optional(None);
        assert!(g.serialize_bytes(&bad_tag).is_err());
        let inner = match valid_doc.node(id) {
            Some(ParsedNode::Union { inner, .. }) => inner,
            _ => ParsedValueId(0),
        };
        let rsym = bad_tag.interner.intern("body");
        bad_tag.nodes[id.0 as usize] = ParsedNode::Union {
            rule: rsym,
            alt_index: 2,
            inner,
        };
        assert!(g.serialize_bytes(&bad_tag).is_err());
        // Out-of-range tagged branch with unmatched tag value hits `alts.get(alt_index)` check.
        if let Some(tid) = bad_tag.field_by_name(bad_tag.root, "tag") {
            bad_tag.nodes[tid.0 as usize] = ParsedNode::Scalar(ScalarValue::UInt(99));
        }
        bad_tag.nodes[id.0 as usize] = ParsedNode::Union {
            rule: rsym,
            alt_index: 99,
            inner,
        };
        assert!(g.serialize_bytes(&bad_tag).is_err());
    }

    // TerminatedBytes: wrong node kind and payload containing sentinel byte `0x00`.
    let mut bad_term = valid_doc.clone();
    if let Some(id) = bad_term.field_by_name(bad_term.root, "tail") {
        bad_term.nodes[id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(0));
        assert!(g.serialize_bytes(&bad_term).is_err());
        let start = bad_term.byte_pool.len() as u32;
        bad_term.byte_pool.extend_from_slice(&[b'a', 0x00, b'b']);
        bad_term.nodes[id.0 as usize] = ParsedNode::Bytes {
            bytes_start: start,
            bytes_len: 3,
        };
        assert!(g.serialize_bytes(&bad_term).is_err());
    }

    // Missing field error.
    let mut missing_f = valid_doc.clone();
    missing_f.fields[0].name = missing_f.interner.intern("renamed_field");
    assert!(g.serialize_bytes(&missing_f).is_err());

    // `AtOffset` wrong offset during encode (construct a `BadOffset` document).
    let mut bad_off = g.parse_bytes("AltBin", &[1])?;
    bad_off.root_rule = bad_off.interner.intern("BadOffset");
    let b_sym = bad_off.interner.intern("b");
    let b_val = bad_off.nodes.len() as u32;
    bad_off.nodes.push(ParsedNode::Scalar(ScalarValue::UInt(2)));
    let f_start = bad_off.fields.len() as u32;
    let first_f = bad_off.fields[0];
    bad_off.fields.push(first_f);
    bad_off.fields.push(zed_syntax::user_grammar::ParsedField {
        name: b_sym,
        value: ParsedValueId(b_val),
    });
    if let ParsedNode::Struct {
        fields_start,
        fields_len,
        ..
    } = &mut bad_off.nodes[bad_off.root.0 as usize]
    {
        *fields_start = f_start;
        *fields_len = 2;
    }
    assert!(g.serialize_bytes(&bad_off).is_err());

    // Bytes structural inequality in `documents_equal`.
    let doc_a = g.parse_bytes("RichFrame", w1)?;
    let mut doc_b = doc_a.clone();
    if let Some(id) = doc_b.field_by_name(doc_b.root, "tail") {
        let s = doc_b.byte_pool.len() as u32;
        doc_b.byte_pool.extend_from_slice(b"no");
        doc_b.nodes[id.0 as usize] = ParsedNode::Bytes {
            bytes_start: s,
            bytes_len: 2,
        };
        assert!(!documents_equal(&doc_a, &doc_b));
    }
    Ok(())
}

#[test]
fn covers_remaining_binary_disjoint_and_encode_edge_paths() -> TestRes {
    // 1. `verify_binary.rs` & `compile_binary.rs` edges:
    //    - binary struct choice arms, non-scalar `bits(<8)` missing bitorder,
    //      non-integer tag field, single-arm binary union, single-arm tagged, `bytes* with length`.
    let bin_choice = parse_user_grammar_spec(
        "struct BinChoice grammar { (bytes(0x01) a: u8) | (bytes(0x02) b: u8) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&bin_choice),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    let non_scalar_bits = parse_user_grammar_spec(
        "struct Sub grammar { v: u8 }\nstruct B grammar { a: Sub with bits(4) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&non_scalar_bits),
        Err(GrammarVerifyError::MissingBitOrder { .. })
    ));

    let non_int_tag = parse_user_grammar_spec(
        "struct B grammar { t: f32 with endian(#big) body: (u8 | u8) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&non_int_tag),
        Err(GrammarVerifyError::UnknownTagField { .. })
    ));

    let single_bin_src = r#"
        struct Sub grammar { v: u16 with endian(#big) }
        type SingleBin = Sub;
        struct SingleTag grammar {
            t: u8
            body: u8 with tagged(t, 7) with at(1)
            t2: u8
            body2: (u8 with alt(w) | u16 with endian(#big)) with tagged(t2, 1, 2)
            n: u8
            raw: bytes(0xAA)* with length(n)
            m: u8 with alt(w)
        }
        struct BigSub grammar { a: u32 with endian(#big) }
        struct BigWrap grammar { s: BigSub }
    "#;
    let sbg = CompiledUserGrammar::compile(&parse_user_grammar_spec(single_bin_src)?)?;
    assert_eq!(sbg.lookup_tagged_alt("SingleTag", "body", 7), Some(0));
    assert_eq!(sbg.lookup_tagged_alt("SingleTag", "t", 7), None);
    assert!(sbg.validate_bytes("NoSuch", &[0]).is_err());
    assert!(sbg.validate_bytes("BigWrap", &[0, 1]).is_err());

    // 2. `binary.rs` RepeatElem error + `binary_bits.rs` cross-sign scalar encoding +
    //    `binary_encode.rs` missing field across RuleRef/CountedRepeat/TaggedUnion/TerminatedBytes.
    let rich_src = r#"
        struct Sub grammar { v: u16 with endian(#big) }
        struct Rich grammar {
            sub: Sub
            cnt: i8
            elems: u8* with length(cnt)
            tag: u8
            body: (Sub | bytes(0x7F)) with tagged(tag, 1, 2)
            tail: u8* with terminated(0x00)
        }
    "#;
    let rg = CompiledUserGrammar::compile(&parse_user_grammar_spec(rich_src)?)?;
    // `parse_bytes` failing inside `RepeatElem` on bad `BytesLit` inside tagged arm 2.
    assert!(rg.parse_bytes("Rich", &[0, 1, 0, 2, 0x00, 0]).is_err());

    let w_ok: &[u8] = &[0, 5, 1, 9, 1, 0, 7, b'x', 0];
    let doc = rg.parse_bytes("Rich", w_ok)?;
    // Cross-sign scalar encoding (`Int` for `u8`, `UInt` for `i8`) exercises `binary_bits.rs`.
    let mut xsign = doc.clone();
    if let Some(cnt_id) = xsign.field_by_name(xsign.root, "cnt") {
        xsign.nodes[cnt_id.0 as usize] = ParsedNode::Scalar(ScalarValue::UInt(1));
    }
    if let Some(tag_id) = xsign.field_by_name(xsign.root, "tag") {
        xsign.nodes[tag_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(1));
    }
    assert_eq!(rg.serialize_bytes(&xsign)?, w_ok);

    // Rename each field one by one to hit `resolve_field_val` error in RuleRef/CountedRepeat/TaggedUnion/TerminatedBytes.
    for idx in 0..doc.fields.len() {
        let mut bad = doc.clone();
        bad.fields[idx].name = bad.interner.intern("missing_renamed");
        assert!(rg.serialize_bytes(&bad).is_err());
    }

    // 3. `verify_disjoint.rs` edges:
    //    - `Seq` with nullable prefix + nested `Choice` inside `alt_starts_in_scc`,
    //    - LR arms with non-literal overlapping suffixes (`suffixes_disjoint` -> false),
    //    - `PrefixShape::Other` on non-literal `Seq`, `leading_literal` through nested `Seq`,
    //    - `token_all_chars` returning `None` on non-Token RuleRef and on scalar.
    let disj_bad_cases = [
        // LR struct with `Seq` arms starting in SCC + non-literal overlapping suffixes (`alt_starts_in_scc` Seq + `suffixes_disjoint` false).
        r#"
            type N = Utf8String matching grammar { digit+ };
            struct E grammar { a: E r: N | b: E s: N | c: N }
        "#,
        // LR struct with nested `Choice` arm starting in SCC (`alt_starts_in_scc` Choice + `lr_suffix_first_and_lit` empty).
        r#"
            type N = Utf8String matching grammar { digit+ };
            struct Add grammar { a: E "+" r: N }
            struct Sub grammar { a: E "-" r: N }
            struct Mul grammar { a: E "*" r: N }
            struct E grammar { x: (Add | Sub) | y: Mul | z: N }
        "#,
        // Two non-literal `Seq` arms hitting `PrefixShape::Other`.
        r#"
            struct A grammar { x: int y: int }
            struct B grammar { p: int q: int }
            type U = A | B;
        "#,
        // Non-Token RuleRef before `"="` hits `token_all_chars` non-token `return None`.
        r#"
            struct Sub grammar { x: int }
            struct A grammar { s: Sub "=" y: int }
            struct B grammar { "1" y: int }
            type U = A | B;
        "#,
        // Token rule containing `int` scalar hits `token_all_chars` `_ => return None`.
        r#"
            type BadTok = Utf8String matching grammar { int };
            struct A grammar { k: BadTok "=" y: int }
            struct B grammar { "1" y: int }
            type U = A | B;
        "#,
        // Nested `Seq` inside `leading_literal` with conflicting prefix `"a"` vs `"ab"`.
        r#"
            struct A grammar { (("a" "b") x: int) | (("a" "b" "c") y: int) }
        "#,
    ];
    for (idx, src) in disj_bad_cases.iter().enumerate() {
        let spec = parse_user_grammar_spec(src)?;
        assert!(
            CompiledUserGrammar::compile(&spec).is_err(),
            "disjoint case #{idx} unexpectedly compiled"
        );
    }
    // Nested `Seq` inside `leading_literal` with disjoint literals `"ax"` vs `"ay"` succeeds!
    let nested_seq_ok = parse_user_grammar_spec(
        r#"
            type Px = Utf8String matching grammar { "ax" "1" };
            type Py = Utf8String matching grammar { "ay" "2" };
            struct A grammar { (p: Px x: int) | (q: Py y: int) }
        "#,
    )?;
    let nsg = CompiledUserGrammar::compile(&nested_seq_ok)?;
    assert_eq!(nsg.serialize_text(&nsg.parse_text("A", "ax1 5")?)?, "ax15");
    Ok(())
}

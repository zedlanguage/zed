//! Comprehensive functional, bijectivity, Corpus `#7` JSON, Corpus `#30` RPC,
//! Squirrel-LR, deep-nesting, error-recovery, binary-layout, and static-refusal
//! test suite for `zed_syntax::user_grammar` (`R7-03b/user-grammar`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_syntax::user_grammar::{
    CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, CompiledUserGrammar, GrammarExecError, GrammarMode,
    GrammarParseError, GrammarVerifyError, ParsedNode, RelationalConstraint, RuleKind, ScalarValue,
    canonicalize_f32_bits, canonicalize_f64_bits, compile_corpus_json_grammar,
    compile_corpus_rpc_grammar, corpus_json_grammar_spec, corpus_rpc_grammar_spec, documents_equal,
    fmt_canon_f64, format_scalar_canonical, parse_user_grammar_spec, run_corpus_json_lines,
    verify_user_grammar,
};

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

#[test]
fn corpus_07_json_file_matches_expected_output_byte_for_byte() -> TestRes {
    let root = repo_root();
    let grammar_src = fs::read_to_string(root.join("zed/corpus/07-json-parser/json.zed"))?;
    let input_text = fs::read_to_string(root.join("zed/corpus/07-json-parser.in"))?;
    let expected_out = fs::read_to_string(root.join("zed/corpus/07-json-parser.out"))?;

    let spec = parse_user_grammar_spec(&grammar_src)?;
    let report = verify_user_grammar(&spec)?;
    assert_eq!(report.mode, GrammarMode::Text);
    assert!(report.left_recursive_sccs.is_empty());
    assert_eq!(report.rules.len(), 7);

    let compiled = CompiledUserGrammar::compile_with_report(&spec, &report)?;
    let actual_out = run_corpus_json_lines(&compiled, &input_text)?;
    assert_eq!(actual_out, expected_out);

    // Every valid line must satisfy parse(serialize(parse(line))) == parse(line).
    let batch = compiled.parse_text_recovering("Json", &input_text, b'\n')?;
    assert_eq!(batch.ok_count, 4);
    assert_eq!(batch.error_count, 3);
    for rec in &batch.records {
        if let Ok(doc) = &rec.outcome {
            let printed = compiled.serialize_text(doc)?;
            let reparsed = compiled.parse_text("Json", &printed)?;
            assert!(documents_equal(doc, &reparsed));
            assert_eq!(compiled.serialize_text(&reparsed)?, printed);
        }
    }
    Ok(())
}

#[test]
fn builtin_corpus_json_and_rpc_helpers_roundtrip_all_lines() -> TestRes {
    let json_spec = corpus_json_grammar_spec()?;
    assert_eq!(json_spec.rules.len(), 7);
    let json = compile_corpus_json_grammar()?;
    let doc = json.parse_text(
        "Json",
        r#"{"a": 1, "b": [true, false, null], "c": {"d": "x y"}}"#,
    )?;
    let printed = json.serialize_text(&doc)?;
    assert_eq!(printed, r#"{"a":1,"b":[true,false,null],"c":{"d":"x y"}}"#);
    let reparsed = json.parse_text("Json", &printed)?;
    assert!(documents_equal(&doc, &reparsed));
    assert!(doc.node_count() > 0);

    let rpc_spec = corpus_rpc_grammar_spec()?;
    assert_eq!(rpc_spec.rules.len(), 8);
    let rpc = compile_corpus_rpc_grammar()?;
    let root = repo_root();
    let rpc_in = fs::read_to_string(root.join("zed/corpus/30-client-server.in"))?;
    let batch = rpc.parse_text_recovering("Request", &rpc_in, b'\n')?;
    assert_eq!(batch.ok_count, 4);
    assert_eq!(batch.error_count, 2);

    // Verify exact Corpus #30 Request & Response error offsets and round-trips.
    let err4 = batch.records[4]
        .outcome
        .as_ref()
        .err()
        .ok_or("expected err on line 5")?;
    assert_eq!(err4.pos, 0);
    let err5 = batch.records[5]
        .outcome
        .as_ref()
        .err()
        .ok_or("expected err on line 6")?;
    assert_eq!(err5.pos, 3);

    for resp_line in ["apple=3", "pear=20", "missing:kiwi", "plum=20"] {
        let rdoc = rpc.parse_text("Response", resp_line)?;
        let out = rpc.serialize_text(&rdoc)?;
        assert_eq!(out, resp_line);
        let rdoc2 = rpc.parse_text("Response", &out)?;
        assert!(documents_equal(&rdoc, &rdoc2));
    }
    Ok(())
}

#[test]
fn deep_10000_nested_json_arrays_and_objects_roundtrip_iteratively() -> TestRes {
    let json = compile_corpus_json_grammar()?;

    // 10,000-deep nested arrays: [[[[...0...]]]]
    let depth = 10_000usize;
    let mut deep_arr = String::with_capacity(depth * 2 + 1);
    for _ in 0..depth {
        deep_arr.push('[');
    }
    deep_arr.push('0');
    for _ in 0..depth {
        deep_arr.push(']');
    }
    let arr_doc = json.parse_text("Json", &deep_arr)?;
    let arr_printed = json.serialize_text(&arr_doc)?;
    assert_eq!(arr_printed, deep_arr);
    let arr_reparsed = json.parse_text("Json", &arr_printed)?;
    assert!(documents_equal(&arr_doc, &arr_reparsed));

    // 10,000-deep nested objects: {"a":{"a":...1...}}
    let mut deep_obj = String::with_capacity(depth * 6 + 1);
    for _ in 0..depth {
        deep_obj.push_str(r#"{"a":"#);
    }
    deep_obj.push('1');
    for _ in 0..depth {
        deep_obj.push('}');
    }
    let obj_doc = json.parse_text("Json", &deep_obj)?;
    let obj_printed = json.serialize_text(&obj_doc)?;
    assert_eq!(obj_printed, deep_obj);
    let obj_reparsed = json.parse_text("Json", &obj_printed)?;
    assert!(documents_equal(&obj_doc, &obj_reparsed));
    Ok(())
}

#[test]
fn squirrel_left_recursive_expression_grammar_roundtrips_with_cycle_stats() -> TestRes {
    let src = r#"
        type Num = Utf8String matching grammar { digit+ };
        struct AddExpr grammar { lhs: Expr "+" rhs: Atom }
        struct SubExpr grammar { lhs: Expr "-" rhs: Atom }
        struct Atom    grammar { n: Num }
        type Expr = AddExpr | SubExpr | Atom;
    "#;
    let spec = parse_user_grammar_spec(src)?;
    let report = verify_user_grammar(&spec)?;
    assert_eq!(report.left_recursive_sccs.len(), 1);
    assert!(
        report
            .rules
            .iter()
            .any(|r| r.name == "Expr" && r.left_recursive)
    );

    let compiled = CompiledUserGrammar::compile_with_report(&spec, &report)?;
    let (doc, stats) = compiled.parse_text_with_stats("Expr", "10 + 20 - 3 + 4")?;
    assert!(stats.cycles_closed > 0, "expected Squirrel cycle closing");
    assert!(stats.lr_expansions > 0, "expected bottom-up LR expansion");

    let printed = compiled.serialize_text(&doc)?;
    assert_eq!(printed, "10+20-3+4");
    let reparsed = compiled.parse_text("Expr", &printed)?;
    assert!(documents_equal(&doc, &reparsed));

    // Verify left-associativity: outermost node is AddExpr with rhs = Atom("4").
    let ParsedNode::Union {
        alt_index, inner, ..
    } = doc.node(doc.root).ok_or("missing root")?
    else {
        return Err("expected Union at root".into());
    };
    assert_eq!(alt_index, 0); // AddExpr
    let rhs_id = doc.field_by_name(inner, "rhs").ok_or("missing rhs")?;
    let n_id = doc.field_by_name(rhs_id, "n").ok_or("missing n")?;
    assert_eq!(doc.token_text(n_id), Some("4"));
    Ok(())
}

#[test]
fn text_scalars_canonical_nan_floats_and_minimal_whitespace_boundary() -> TestRes {
    let vec_src = r#"
        struct Vec3 grammar { "(" x: f64 "," y: f64 "," z: f64 ")" }
    "#;
    let vec_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(vec_src)?)?;
    for input in [
        "(1.0, 2.5, -3.25)",
        "(-0.0, 0.0, 1e-7)",
        "(inf, -inf, nan)",
        "(1.5e22, -nan, 42)",
    ] {
        let doc = vec_g.parse_text("Vec3", input)?;
        let out = vec_g.serialize_text(&doc)?;
        let doc2 = vec_g.parse_text("Vec3", &out)?;
        assert!(
            documents_equal(&doc, &doc2),
            "failed round-trip for {input} -> {out}"
        );
    }
    assert_eq!(canonicalize_f64_bits(f64::NAN), CANON_F64_NAN_BITS);
    assert_eq!(canonicalize_f64_bits(-f64::NAN), CANON_F64_NAN_BITS);
    assert_eq!(canonicalize_f32_bits(f32::NAN), CANON_F32_NAN_BITS);
    assert_eq!(fmt_canon_f64(f64::NAN), "nan");
    assert_eq!(fmt_canon_f64(f64::INFINITY), "inf");
    assert_eq!(fmt_canon_f64(f64::NEG_INFINITY), "-inf");
    assert_eq!(fmt_canon_f64(-0.0), "-0.0");
    assert_eq!(fmt_canon_f64(0.0), "0.0");
    assert_eq!(fmt_canon_f64(1.25e-8), "1.25e-8");
    assert_eq!(fmt_canon_f64(0.0005), "0.0005");
    assert_eq!(fmt_canon_f64(100.0), "100.0");
    assert_eq!(format_scalar_canonical(ScalarValue::Bool(true)), "true");
    assert_eq!(format_scalar_canonical(ScalarValue::Bool(false)), "false");
    assert_eq!(format_scalar_canonical(ScalarValue::Int(-7)), "-7");
    assert_eq!(format_scalar_canonical(ScalarValue::UInt(9)), "9");
    assert_eq!(format_scalar_canonical(ScalarValue::from_f32(1.5)), "1.5");

    // Adjacent greedy tokens insert a single space only when re-lexing would merge
    // (Word+Word, Word+bool, int+int), and omit space where boundary is disjoint.
    let pair_src = r#"
        type Word = Utf8String matching grammar { alpha+ };
        struct Pair grammar { a: Word b: Word flag: bool c1: int c2: int opt: Word? }
    "#;
    let pair_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(pair_src)?)?;
    let pdoc = pair_g.parse_text("Pair", "foo   bar   true  -42   7   baz")?;
    let printed = pair_g.serialize_text(&pdoc)?;
    assert_eq!(printed, "foo bar true-42 7baz");
    let pdoc2 = pair_g.parse_text("Pair", &printed)?;
    assert!(documents_equal(&pdoc, &pdoc2));

    // Optional absent case (`#none`) round-trips cleanly.
    let pdoc_none = pair_g.parse_text("Pair", "alpha beta false 0 9")?;
    let printed_none = pair_g.serialize_text(&pdoc_none)?;
    assert_eq!(printed_none, "alpha beta false0 9");
    let pdoc_none2 = pair_g.parse_text("Pair", &printed_none)?;
    assert!(documents_equal(&pdoc_none, &pdoc_none2));
    assert!(!documents_equal(&pdoc, &pdoc_none));
    Ok(())
}

#[test]
fn structured_syntax_error_reports_codepoint_pos_expected_and_open_rules() -> TestRes {
    let json = compile_corpus_json_grammar()?;
    // Trailing comma error at offset 8 inside Json -> JsonObj
    let Err(GrammarExecError::Syntax(err)) = json.parse_text("Json", r#"{"a": 1,}"#) else {
        return Err("expected syntax error".into());
    };
    assert_eq!(err.pos, 8);
    assert_eq!(err.byte_pos, 8);
    assert!(!err.expected.is_empty());
    assert!(err.open.iter().any(|r| r == "JsonObj"));

    // Multi-byte UTF-8 code-point offset check (`é` = 2 bytes, 1 code point)
    let utf8_src = r#"
        struct Greet grammar { "café" ":" name: Word }
        type Word = Utf8String matching grammar { alpha+ };
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(utf8_src)?)?;
    let ok = g.parse_text("Greet", "café: world")?;
    assert_eq!(g.serialize_text(&ok)?, "café:world");

    let Err(GrammarExecError::Syntax(uerr)) = g.parse_text("Greet", "café!world") else {
        return Err("expected utf8 syntax error".into());
    };
    assert_eq!(uerr.pos, 4, "code-point offset of `!` after `café` is 4");
    assert_eq!(uerr.byte_pos, 5, "byte offset of `!` after `café` is 5");
    assert!(uerr.expected.iter().any(|e| e.contains(':')));

    // Trailing unconsumed input reports end-of-input expectation.
    let Err(GrammarExecError::Syntax(trail)) = json.parse_text("Json", "42 extra") else {
        return Err("expected trailing syntax error".into());
    };
    assert_eq!(trail.pos, 2);
    assert!(trail.expected.iter().any(|e| e == "end of input"));
    Ok(())
}

#[test]
fn binary_wire_grammar_endian_bitorder_length_tagged_terminated_and_nan() -> TestRes {
    let src = r#"
        struct SubItem grammar {
            val: u16 with endian(#little)
        }
        struct Packet grammar {
            bytes(0xAB, 0xCD)
            hi: int with bits(4) with bitorder(#msb)
            lo: int with bits(4) with bitorder(#msb)
            be32: u32 with endian(#big)
            fp: f64 with endian(#big)
            count: u8
            elems: SubItem* with length(count)
            tag: u8
            body: (u16 with endian(#big) | u32 with endian(#little)) with tagged(tag, 10, 20)
            label: u8 with terminated(0)
        }
    "#;
    let spec = parse_user_grammar_spec(src)?;
    let report = verify_user_grammar(&spec)?;
    assert_eq!(report.mode, GrammarMode::Binary);
    assert_eq!(report.rules[0].kind, RuleKind::BinaryStruct);
    assert_eq!(report.rules[0].fixed_bit_width, Some(16));
    assert!(report.constraints.iter().any(|c| matches!(
        c,
        RelationalConstraint::FieldCount {
            count_field,
            elem_bit_width: 16,
            ..
        } if count_field == "count"
    )));
    assert!(report.constraints.iter().any(|c| matches!(
        c,
        RelationalConstraint::TaggedUnion { tag_field, .. } if tag_field == "tag"
    )));

    let g = CompiledUserGrammar::compile_with_report(&spec, &report)?;
    assert_eq!(g.lookup_tagged_alt("Packet", "body", 10), Some(0));
    assert_eq!(g.lookup_tagged_alt("Packet", "body", 20), Some(1));
    assert_eq!(g.lookup_tagged_alt("Packet", "body", 99), None);

    // Build wire packet with non-canonical NaN bits -> canonicalized on serialize!
    let non_canon_nan = 0x7ff8_0000_0000_0007u64;
    let mut wire = Vec::new();
    wire.extend_from_slice(&[0xAB, 0xCD]); // magic
    wire.push(0xA5); // hi=0xA, lo=0x5 in MSB order
    wire.extend_from_slice(&0x0102_0304u32.to_be_bytes());
    wire.extend_from_slice(&non_canon_nan.to_be_bytes());
    wire.push(2); // count = 2
    wire.extend_from_slice(&0x1234u16.to_le_bytes());
    wire.extend_from_slice(&0x5678u16.to_le_bytes());
    wire.push(20); // tag = 20 -> alt 1 (u32 little endian)
    wire.extend_from_slice(&0xDEAD_BEEFu32.to_le_bytes());
    wire.extend_from_slice(b"zed\0"); // terminated(0)

    let doc = g.parse_bytes("Packet", &wire)?;
    let validated = g.validate_bytes("Packet", &wire)?;
    assert_eq!(validated, wire.len());
    let serialized = g.serialize_bytes(&doc)?;
    let doc2 = g.parse_bytes("Packet", &serialized)?;
    assert!(documents_equal(&doc, &doc2));
    // Re-serializing canonical bytes is idempotent.
    assert_eq!(g.serialize_bytes(&doc2)?, serialized);

    // Also test LSB bitorder and `at(offset)` assertion.
    let lsb_src = r#"
        struct Flags grammar {
            a: int with bits(3) with bitorder(#lsb)
            b: int with bits(5) with bitorder(#lsb)
            tail: u16 with endian(#big) with at(1)
        }
    "#;
    let lsb_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(lsb_src)?)?;
    // Signed two's-complement LSB packed byte: a = 0b101 (-3), b = 0b10011 (-13) -> 0x9D
    let raw = [0x9D, 0x00, 0x2A];
    let fdoc = lsb_g.parse_bytes("Flags", &raw)?;
    assert_eq!(lsb_g.validate_bytes("Flags", &raw)?, 3);
    assert_eq!(lsb_g.serialize_bytes(&fdoc)?, raw);
    let a_val = fdoc.field_by_name(fdoc.root, "a").ok_or("missing a")?;
    let b_val = fdoc.field_by_name(fdoc.root, "b").ok_or("missing b")?;
    assert_eq!(
        fdoc.node(a_val),
        Some(ParsedNode::Scalar(ScalarValue::Int(-3)))
    );
    assert_eq!(
        fdoc.node(b_val),
        Some(ParsedNode::Scalar(ScalarValue::Int(-13)))
    );

    // Truncated `length(count)` fails immediately in O(1) without scanning.
    let mut trunc = Vec::new();
    trunc.extend_from_slice(&[0xAB, 0xCD, 0xA5, 0, 0, 0, 1]);
    trunc.extend_from_slice(&0.0f64.to_be_bytes());
    trunc.push(250); // claims 250 u16s = 500 bytes, but 0 follow!
    assert!(matches!(
        g.validate_bytes("Packet", &trunc),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        g.parse_bytes("Packet", &trunc),
        Err(GrammarExecError::Syntax(_))
    ));
    Ok(())
}

#[test]
fn mode_separation_and_unknown_rule_errors_report_exact_mode() -> TestRes {
    let json = compile_corpus_json_grammar()?;
    let err_bin = json
        .parse_bytes("Json", b"{}")
        .err()
        .ok_or("expected mode error")?;
    assert_eq!(
        err_bin,
        GrammarExecError::ModeMismatch {
            grammar_mode: GrammarMode::Text,
            requested_mode: GrammarMode::Binary,
        }
    );
    let doc = json.parse_text("Json", "42")?;
    assert_eq!(
        json.serialize_bytes(&doc),
        Err(GrammarExecError::ModeMismatch {
            grammar_mode: GrammarMode::Text,
            requested_mode: GrammarMode::Binary,
        })
    );
    assert!(matches!(
        json.parse_text("DoesNotExist", "42"),
        Err(GrammarExecError::UnknownRule { .. })
    ));

    let bin_g =
        CompiledUserGrammar::compile(&parse_user_grammar_spec("struct Byte grammar { b: u8 }")?)?;
    assert_eq!(
        bin_g.parse_text("Byte", "x").err(),
        Some(GrammarExecError::ModeMismatch {
            grammar_mode: GrammarMode::Binary,
            requested_mode: GrammarMode::Text,
        })
    );
    let bdoc = bin_g.parse_bytes("Byte", &[7])?;
    assert_eq!(
        bin_g.serialize_text(&bdoc),
        Err(GrammarExecError::ModeMismatch {
            grammar_mode: GrammarMode::Binary,
            requested_mode: GrammarMode::Text,
        })
    );
    Ok(())
}

#[test]
fn static_verifier_rejects_every_invalid_grammar_class() -> TestRes {
    // 1. Duplicate rule
    let dup = parse_user_grammar_spec(r#"struct A grammar { "x" } struct A grammar { "y" }"#)?;
    assert!(matches!(
        verify_user_grammar(&dup),
        Err(GrammarVerifyError::DuplicateRule { .. })
    ));

    // 2. Undefined rule
    let undef = parse_user_grammar_spec(r#"struct A grammar { x: Missing }"#)?;
    assert!(matches!(
        verify_user_grammar(&undef),
        Err(GrammarVerifyError::UndefinedRule { .. })
    ));

    // 3. Duplicate capture field
    let dup_f = parse_user_grammar_spec(
        r#"type W = Utf8String matching grammar { alpha+ }; struct A grammar { x: W ":" x: W }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&dup_f),
        Err(GrammarVerifyError::DuplicateCaptureField { .. })
    ));

    // 4. Optional with `sep`
    let opt_sep = parse_user_grammar_spec(
        r#"type W = Utf8String matching grammar { alpha+ }; struct A grammar { xs: W? sep "," }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&opt_sep),
        Err(GrammarVerifyError::InvalidSeparatedOptional { .. })
    ));

    // 5. Nullable repetition `p*`
    let null_rep = parse_user_grammar_spec(r#"type T = Utf8String matching grammar { ("a"?)* };"#)?;
    assert!(matches!(
        verify_user_grammar(&null_rep),
        Err(GrammarVerifyError::NullableRepetition { .. })
    ));

    // 6. Nullable separated list (`p` and `q` both nullable)
    let null_sep =
        parse_user_grammar_spec(r#"type T = Utf8String matching grammar { ("a"?) sep ("b"?) };"#)?;
    assert!(matches!(
        verify_user_grammar(&null_sep),
        Err(GrammarVerifyError::NullableSeparatedList { .. })
    ));

    // 7. Unguarded left recursion (no base alternative & zero-consumption cycle)
    let unguarded = parse_user_grammar_spec(r#"struct A grammar { a: A "x" }"#)?;
    assert!(matches!(
        verify_user_grammar(&unguarded),
        Err(GrammarVerifyError::UnguardedLeftRecursion { .. })
    ));
    let zero_lr = parse_user_grammar_spec(r#"type A = A | B; struct B grammar { "z" }"#)?;
    assert!(matches!(
        verify_user_grammar(&zero_lr),
        Err(GrammarVerifyError::UnguardedLeftRecursion { .. })
    ));

    // 8. Mixed text and binary items
    let mixed =
        parse_user_grammar_spec(r#"struct Bad grammar { "hdr" x: u32 with endian(#big) }"#)?;
    assert!(matches!(
        verify_user_grammar(&mixed),
        Err(GrammarVerifyError::MixedTextAndBinary { .. })
    ));

    // 9. Missing endianness on multi-byte binary scalar
    let no_endian = parse_user_grammar_spec(r#"struct Bad grammar { x: u32 }"#)?;
    assert!(matches!(
        verify_user_grammar(&no_endian),
        Err(GrammarVerifyError::MissingEndianness { .. })
    ));

    // 10. Missing bitorder on sub-byte binary scalar
    let no_bitorder = parse_user_grammar_spec(r#"struct Bad grammar { x: int with bits(4) }"#)?;
    assert!(matches!(
        verify_user_grammar(&no_bitorder),
        Err(GrammarVerifyError::MissingBitOrder { bits: 4, .. })
    ));

    // 11. Unaligned bit width
    let unaligned = parse_user_grammar_spec(
        r#"struct Bad grammar { x: int with bits(3) with bitorder(#msb) }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&unaligned),
        Err(GrammarVerifyError::UnalignedBitWidth { total_bits: 3, .. })
    ));

    // 12. Unknown / non-integer / variable-width `length(f)`
    let unk_len = parse_user_grammar_spec(r#"struct Bad grammar { xs: u8* with length(n) }"#)?;
    assert!(matches!(
        verify_user_grammar(&unk_len),
        Err(GrammarVerifyError::UnknownLengthField { .. })
    ));
    let non_int_len = parse_user_grammar_spec(
        r#"struct Bad grammar { f: f32 with endian(#big) xs: u8* with length(f) }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&non_int_len),
        Err(GrammarVerifyError::NonIntegerLengthField { .. })
    ));
    let var_elem = parse_user_grammar_spec(
        r#"
            struct Dyn grammar { s: u8 with terminated(0) }
            struct Bad grammar { n: u8 xs: Dyn* with length(n) }
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&var_elem),
        Err(GrammarVerifyError::VariableWidthLengthElement { .. })
    ));

    // 13. `tagged(f, ...)` unknown field, duplicate tags, count mismatch
    let unk_tag =
        parse_user_grammar_spec(r#"struct Bad grammar { b: (u8 | i8) with tagged(t, 1, 2) }"#)?;
    assert!(matches!(
        verify_user_grammar(&unk_tag),
        Err(GrammarVerifyError::UnknownTagField { .. })
    ));
    let dup_tag = parse_user_grammar_spec(
        r#"struct Bad grammar { t: u8 b: (u8 | i8) with tagged(t, 5, 5) }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&dup_tag),
        Err(GrammarVerifyError::DuplicateUnionTag { tag: 5, .. })
    ));
    let cnt_tag =
        parse_user_grammar_spec(r#"struct Bad grammar { t: u8 b: (u8 | i8) with tagged(t, 1) }"#)?;
    assert!(matches!(
        verify_user_grammar(&cnt_tag),
        Err(GrammarVerifyError::TagCountMismatch {
            tags: 1,
            alts: 2,
            ..
        })
    ));

    // 14. Non-invertible uncaptured variable item
    let non_inv = parse_user_grammar_spec(
        r#"type W = Utf8String matching grammar { alpha+ }; struct Bad grammar { a: W ":" W }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&non_inv),
        Err(GrammarVerifyError::UncapturedVariableItem { .. })
    ));

    // 15. Overlapping ordered choice rejected without witness, accepted with `with alt(...)`
    let overlap = parse_user_grammar_spec(
        r#"
            type W = Utf8String matching grammar { alpha+ };
            struct A grammar { w: W }
            struct B grammar { "get" }
            type U = A | B;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&overlap),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));
    let witnessed = parse_user_grammar_spec(
        r#"struct S grammar { ("a" x: int) | ("ab" y: int with alt(ab_branch)) }"#,
    )?;
    assert!(verify_user_grammar(&witnessed).is_ok());

    // 16. Parser error cases (empty spec, unknown facet)
    assert!(matches!(
        parse_user_grammar_spec("   // empty only"),
        Err(GrammarParseError::EmptySpec)
    ));
    assert!(matches!(
        parse_user_grammar_spec(r#"struct S grammar { x: u8 with mystery(1) }"#),
        Err(GrammarParseError::InvalidFacet { .. })
    ));
    Ok(())
}

#[test]
fn covers_all_binary_scalars_validation_errors_and_document_inequality() -> TestRes {
    let src = r#"
        struct WideBin grammar {
            bytes(0x01, 0b10)
            s8: i8
            s16: i16 with endian(#big)
            s32: i32 with endian(#little)
            s64: i64 with endian(#big)
            u64v: u64 with endian(#little)
            f32v: f32 with endian(#big)
            flag: bool
            tag: i8
            choice: (u8 | i16 with endian(#big)) with tagged(tag, -1, 2)
        }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    let mut wire = Vec::new();
    wire.extend_from_slice(&[0x01, 0x02]);
    wire.push((-5i8) as u8);
    wire.extend_from_slice(&(-300i16).to_be_bytes());
    wire.extend_from_slice(&(-100_000i32).to_le_bytes());
    wire.extend_from_slice(&(-9_000_000_000i64).to_be_bytes());
    wire.extend_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    wire.extend_from_slice(&1.5f32.to_be_bytes());
    wire.push(1); // bool true
    wire.push((-1i8) as u8); // tag = -1 -> alt 0 (u8)
    wire.push(0x42);

    let doc = g.parse_bytes("WideBin", &wire)?;
    assert_eq!(g.validate_bytes("WideBin", &wire)?, wire.len());
    assert_eq!(g.serialize_bytes(&doc)?, wire);

    // Negative wire tests: wrong magic, bad tag, trailing extra byte.
    let mut bad_magic = wire.clone();
    bad_magic[0] = 0xFF;
    assert!(matches!(
        g.parse_bytes("WideBin", &bad_magic),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        g.validate_bytes("WideBin", &bad_magic),
        Err(GrammarExecError::Syntax(_))
    ));

    let mut bad_tag = wire.clone();
    let tag_idx = bad_tag.len() - 2;
    bad_tag[tag_idx] = 77;
    assert!(matches!(
        g.parse_bytes("WideBin", &bad_tag),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        g.validate_bytes("WideBin", &bad_tag),
        Err(GrammarExecError::Syntax(_))
    ));

    let mut trailing = wire.clone();
    trailing.push(0x00);
    assert!(matches!(
        g.parse_bytes("WideBin", &trailing),
        Err(GrammarExecError::Syntax(_))
    ));
    assert!(matches!(
        g.validate_bytes("WideBin", &trailing),
        Err(GrammarExecError::Syntax(_))
    ));

    // Struct-choice printing & document inequality across branches/types.
    let choice_src = r#"
        type Id = Utf8String matching grammar { alpha alnum* };
        type Sp = Utf8String matching grammar { space+ };
        type Ch = Utf8String matching grammar { "'" any "'" };
        struct Cmd grammar {
            ("get" k: Id) | ("gossip" k: Id ":" m: Ch)
        }
    "#;
    let cg = CompiledUserGrammar::compile(&parse_user_grammar_spec(choice_src)?)?;
    let c0 = cg.parse_text("Cmd", "get abc1")?;
    let c1 = cg.parse_text("Cmd", "gossip xyz9 : '!'")?;
    assert_eq!(cg.serialize_text(&c0)?, "getabc1");
    assert_eq!(cg.serialize_text(&c1)?, "gossipxyz9:'!'");
    assert!(!documents_equal(&c0, &c1));
    assert_eq!(c0.struct_fields(c0.root).len(), 1);
    assert!(c0.list_items(c0.root).is_empty());
    assert!(c0.byte_slice(c0.root).is_none());

    // Parenthesized `sep`, invalid facet ranges, and overlapping LR suffix check.
    let sep_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"type N = Utf8String matching grammar { digit+ }; struct L grammar { xs: N+ sep (",") }"#,
    )?)?;
    let ldoc = sep_g.parse_text("L", "1, 2, 3")?;
    assert_eq!(sep_g.serialize_text(&ldoc)?, "1,2,3");
    let xs_id = ldoc.field_by_name(ldoc.root, "xs").ok_or("missing xs")?;
    assert_eq!(ldoc.list_items(xs_id).len(), 3);

    for bad in [
        r#"struct S grammar { x: int with bits(0) }"#,
        r#"struct S grammar { x: u16 with endian(#middle) }"#,
        r#"struct S grammar { x: int with bits(4) with bitorder(#mid) }"#,
        r#"struct S grammar { x: u8 with at(-1) }"#,
        r#"struct S grammar { x: u8 with terminated(300) }"#,
        r#"struct S grammar { t: u8 x: u8 with tagged(t) }"#,
        r#"struct S grammar { bytes(300) }"#,
    ] {
        assert!(parse_user_grammar_spec(bad).is_err(), "should fail: {bad}");
    }

    let bad_lr = parse_user_grammar_spec(
        r#"
            type N = Utf8String matching grammar { digit+ };
            struct A1 grammar { l: E "+" r: N }
            struct A2 grammar { l: E "+" r: N }
            struct Base grammar { n: N }
            type E = A1 | A2 | Base;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&bad_lr),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));
    Ok(())
}

#[test]
fn disjointness_signed_bits_and_packrat_repeat_memo_regressions() -> TestRes {
    // 1. Transitive nested token RuleRef in `token_all_chars`: `Tok = digit Sub` where `Sub = "a" "!"`
    //    overlaps `"1a!:"` and MUST be rejected with OverlappingChoice.
    let nested_tok = parse_user_grammar_spec(
        r#"
            type Sub = Utf8String matching grammar { ("a" | "b") "!" };
            type Tok = Utf8String matching grammar { digit Sub };
            struct A grammar { t: Tok ":" }
            struct B grammar { "1a!:" }
            type R = A | B;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&nested_tok),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // 2. Whitespace-aware `TokenThenLit` vs `FixedLit`: `Ident ":"` overlaps `"let :"`.
    let kw_colon = parse_user_grammar_spec(
        r#"
            type Ident = Utf8String matching grammar { alpha+ };
            struct KeyVal grammar { k: Ident ":" v: Ident }
            struct KwColon grammar { "let :" v: Ident }
            type U = KeyVal | KwColon;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&kw_colon),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // 3. Unverified `with alt(...)` on genuinely overlapping branches MUST be rejected.
    let bogus_alt = parse_user_grammar_spec(
        r#"
            type W = Utf8String matching grammar { alpha+ };
            struct A grammar { w: W }
            struct B grammar { "get" with alt(bogus) }
            type U = A | B;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&bogus_alt),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));
    for bad_alt in [
        r#"struct S grammar { ("a" x: int) | ("a" y: int with alt(dup)) }"#,
        r#"struct S grammar { "a" | ("ab" y: int with alt(empty_tail)) }"#,
        r#"struct S grammar { ("k" x: int) | ("k" y: int z: int with alt(prefix_seq)) }"#,
        r#"
            type Tok = Utf8String matching grammar { alpha+ };
            struct A grammar { a: Tok }
            struct B grammar { b: Tok with alt(same_tok) }
            type U = A | B;
        "#,
    ] {
        let bad_alt_spec = parse_user_grammar_spec(bad_alt)?;
        assert!(
            matches!(
                verify_user_grammar(&bad_alt_spec),
                Err(GrammarVerifyError::OverlappingChoice { .. })
            ),
            "overlapping `with alt(...)` must fail closed: {bad_alt}"
        );
    }
    // Disjoint `with alt(...)` cases covering reversed prefix order, equal leading literal,
    // and non-prefix literal distinction pass cleanly.
    for ok_alt in [
        r#"struct RevAlt grammar { ("ab" x: int) | ("a" y: int with alt(rev_ok)) }"#,
        r#"struct EqLead grammar { ("tag" "x" a: int) | ("tag" "y" b: int with alt(eq_lead)) }"#,
        r#"struct DiffLit grammar { ("cat" a: int) | ("car" b: int with alt(diff_lit)) }"#,
    ] {
        let ok_spec = parse_user_grammar_spec(ok_alt)?;
        verify_user_grammar(&ok_spec)?;
    }

    // 4. Nullable earlier choice arm shadows later arm -> MUST be rejected (even with `with alt`).
    let null_arm = parse_user_grammar_spec(
        r#"
            type W = Utf8String matching grammar { alpha+ };
            struct OptA grammar { a: W? }
            struct LitB grammar { "1" }
            type U = OptA | LitB;
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&null_arm),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // 5. Signed two's-complement `int with bits(5)` round-trips -1, -16, +15 cleanly
    //    and fails closed on out-of-range values (-17, +16).
    let bits_src = r#"
        struct SignedBits grammar {
            v: int with bits(5) with bitorder(#msb)
            pad: u8 with bits(3) with bitorder(#msb)
        }
    "#;
    let bits_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(bits_src)?)?;
    // v = -1 (0b11111), pad = 0b000 -> byte 0xF8
    let d_neg1 = bits_g.parse_bytes("SignedBits", &[0xF8])?;
    let v_id = d_neg1.field_by_name(d_neg1.root, "v").ok_or("missing v")?;
    assert_eq!(
        d_neg1.node(v_id),
        Some(ParsedNode::Scalar(ScalarValue::Int(-1)))
    );
    assert_eq!(bits_g.serialize_bytes(&d_neg1)?, vec![0xF8]);
    // v = -16 (0b10000), pad = 0b101 (5) -> 0x85
    let d_min = bits_g.parse_bytes("SignedBits", &[0x85])?;
    let vmin = d_min.field_by_name(d_min.root, "v").ok_or("missing v")?;
    let pval = d_min
        .field_by_name(d_min.root, "pad")
        .ok_or("missing pad")?;
    assert_eq!(
        d_min.node(vmin),
        Some(ParsedNode::Scalar(ScalarValue::Int(-16)))
    );
    assert_eq!(
        d_min.node(pval),
        Some(ParsedNode::Scalar(ScalarValue::UInt(5)))
    );
    assert_eq!(bits_g.serialize_bytes(&d_min)?, vec![0x85]);
    // Out-of-range int (16 or -17 in 5-bit signed) fails closed during serialize_bytes.
    let mut bad_doc = d_neg1.clone();
    bad_doc.nodes[v_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(16));
    assert!(bits_g.serialize_bytes(&bad_doc).is_err());
    bad_doc.nodes[v_id.0 as usize] = ParsedNode::Scalar(ScalarValue::Int(-17));
    assert!(bits_g.serialize_bytes(&bad_doc).is_err());

    // 6. Packrat memoization enabled for `ZeroOrMore`/`OneOrMore` prevents O(2^N) backtracking
    //    on `A = "(" Exp "+"; B = "(" Exp "-"; Exp = (A* B) | "0";`.
    let memo_src = r#"
        struct A grammar { "(" e: Exp "+" }
        struct B grammar { "(" e: Exp "-" }
        struct Wrap grammar { xs: A* b: B }
        struct Zero grammar { "0" }
        type Exp = Wrap | Zero;
    "#;
    let memo_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(memo_src)?)?;
    let n = 20usize;
    let input = format!("{}0{}", "(".repeat(n), "-".repeat(n));
    let (doc, stats) = memo_g.parse_text_with_stats("Exp", &input)?;
    let printed = memo_g.serialize_text(&doc)?;
    let reparsed = memo_g.parse_text("Exp", &printed)?;
    assert!(documents_equal(&doc, &reparsed));
    assert!(
        stats.cache_hits > 0,
        "expected Packrat memo hits on ZeroOrMore recursion, got {stats:?}"
    );
    assert!(
        stats.rule_evals < 1_000,
        "expected linear O(N) rule_evals, got {}",
        stats.rule_evals
    );

    // 7. Token separator chars (`sep ":"`) must be included in `token_all_chars` so an
    //    overlapping literal alternative (`"1:2="`) fails closed with `OverlappingChoice`.
    let sep_tok_src = r#"
        type SepTok = Utf8String matching grammar { digit+ sep ":" };
        struct A grammar { t: SepTok "=" }
        struct B grammar { "1:2=" }
        type R = A | B;
    "#;
    let sep_spec = parse_user_grammar_spec(sep_tok_src)?;
    assert!(matches!(
        verify_user_grammar(&sep_spec),
        Err(GrammarVerifyError::OverlappingChoice { .. })
    ));

    // 8. Non-prefix-free `RuleRef`s (OneOrMore `Tok+`, Optional `"b"?`, non-prefix-free
    //    Choice, whitespace-consuming Token, cyclic/LR-wrapping StructPhrase, and colliding/
    //    non-prefix-free LR extensions) MUST fail closed with `OverlappingChoice`.
    for non_pf in [
        "type Tok = Utf8String matching grammar { alpha+ }; struct Inner grammar { xs: Tok+ } struct ArmA grammar { p: Inner \":\" } struct ArmB grammar { p: Inner \"k\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "struct Inner grammar { head: \"a\" tail: \"b\"? } struct ArmA grammar { p: Inner \":\" } struct ArmB grammar { p: Inner \"b\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "struct Inner grammar { (\"a\" x: int) | (\"ab\" y: int with alt(ab_arm)) } struct ArmA grammar { p: Inner \":\" } struct ArmB grammar { p: Inner \";\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "type WsTok = Utf8String matching grammar { (alpha | space)+ }; struct Inner grammar { t: WsTok } struct ArmA grammar { p: Inner \":\" } struct ArmB grammar { p: Inner \"k\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "type WsTok = Utf8String matching grammar { (alpha | space)+ }; struct ArmA grammar { t: WsTok \":\" } struct ArmB grammar { t: WsTok \"k\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "struct Rec grammar { (\"(\" r: Rec \")\") | \"0\" } struct ArmA grammar { x: Rec \":\" } struct ArmB grammar { x: Rec \";\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "type Num = Utf8String matching grammar { digit+ }; struct Add grammar { a: E \"+\" b: Atom } struct Atom grammar { n: Num } type E = Add | Atom; struct BadA grammar { e: E \";\" } struct BadB grammar { e: E \"+\" n: Num \";\" } struct BadRoot grammar { x: BadA | y: BadB with alt(w) }",
        "type Num = Utf8String matching grammar { digit+ }; struct Add grammar { a: E \"+\" b: Atom } struct Atom grammar { n: Num } type E = Add | Atom; struct Wrap grammar { e: E } struct BadA grammar { w: Wrap \";\" } struct BadB grammar { w: Wrap \"!\" } struct BadRoot grammar { x: BadA | y: BadB with alt(w) }",
        "type Num = Utf8String matching grammar { digit+ }; struct Add grammar { a: E \"+\" b: Atom } struct Atom grammar { n: Num } type E = Add | Atom; struct BadA grammar { e: E } struct BadB grammar { e: E \"!\" } struct BadRoot grammar { x: BadA | y: BadB with alt(w) }",
        "type Num = Utf8String matching grammar { digit+ }; struct Add grammar { a: E \"+\" b: Atom } struct Atom grammar { ns: Num+ } type E = Add | Atom; struct BadA grammar { e: E \";\" } struct BadB grammar { e: E \"!\" } struct BadRoot grammar { x: BadA | y: BadB with alt(w) }",
        "type Num = Utf8String matching grammar { digit+ }; struct Add grammar { a: E \"+\" b: Num+ } struct Atom grammar { n: Num } type E = Add | Atom; struct BadA grammar { e: E \";\" } struct BadB grammar { e: E \"!\" } struct BadRoot grammar { x: BadA | y: BadB with alt(w) }",
        "type OptB = Utf8String matching grammar { \"b\"? }; struct ArmA grammar { t: OptB \":\" } struct ArmB grammar { t: OptB \"b\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "type OptB = Utf8String matching grammar { \"b\"? }; struct Inner grammar { head: \"a\" tail: OptB } struct ArmA grammar { p: Inner \":\" } struct ArmB grammar { p: Inner \"b\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        "type OptTok = Utf8String matching grammar { alpha* }; struct ArmA grammar { t: OptTok \":\" } struct ArmB grammar { t: OptTok \"k\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
        // Grammar L4 (VD_lr_nonlr_alt): non-LR base alternative inside LR SCC has non-prefix-free optional tail.
        "type N = Utf8String matching grammar { digit+ }; type B = Utf8String matching grammar { \"b\" }; struct Add grammar { l: E \"+\" r: N } struct Base grammar { n: N t: B? } type E = Add | Base; struct ArmA grammar { e: E \":\" } struct ArmB grammar { e: E \"b\" \":\" } struct Root grammar { a: ArmA | b: ArmB with alt(bb) }",
        // Empty literal (VD_pf_empty_literal): `""` inside shared phrase rule is not prefix-free.
        "struct P grammar { \"\" x: int } struct ArmA grammar { p: P \":\" } struct ArmB grammar { p: P \";\" } struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }",
    ] {
        let spec = parse_user_grammar_spec(non_pf)?;
        assert!(
            matches!(
                verify_user_grammar(&spec),
                Err(GrammarVerifyError::OverlappingChoice { .. })
            ),
            "non-prefix-free shared RuleRef must fail closed: {non_pf}"
        );
    }

    // Valid prefix-free fixed-arity StructPhrase (Scalar + disjoint Choice + Token) round-trips!
    let pf_ok_src = r#"
        type Tok = Utf8String matching grammar { alpha+ };
        struct Inner grammar { head: "a" n: int tag: ("x" | "y") t: Tok }
        struct ArmA grammar { p: Inner ":" }
        struct ArmB grammar { p: Inner ";" }
        struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }
    "#;
    let pf_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(pf_ok_src)?)?;
    for sample in ["a 7 x foo:", "a 9 y bar;"] {
        let doc = pf_g.parse_text("Root", sample)?;
        let out = pf_g.serialize_text(&doc)?;
        let reparsed = pf_g.parse_text("Root", &out)?;
        assert!(documents_equal(&doc, &reparsed));
    }
    Ok(())
}

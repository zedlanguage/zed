//! Round-2 regression tests for `zed_syntax::user_grammar` covering:
//! - Printer boundary-set preservation across skipped `Optional(None)` and empty `Repeat(*)`
//! - Strict binary verification inside `tagged(...)` arms, nested leaves, and running alignment
//! - `validate_bytes` vs `parse_bytes` 100% parity (magic bytes, nested unions, >16 fields, spill)
//! - Non-ASCII sync delimiter fail-closed rejection
//! - Mutated `ParsedDocument` bounds-safe comparison (`documents_equal`)
//! - Iterative binary width/lowering depth stress and fail-closed `compile_with_report`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_syntax::user_grammar::{
    CompiledUserGrammar, GExpr, GrammarExecError, GrammarVerifyError, ParsedNode, documents_equal,
    parse_user_grammar_spec, verify_user_grammar,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn printer_preserves_boundary_continuation_across_empty_optional_and_repeat() -> TestRes {
    // Regression: when `opt` is `None` or `tags` is empty between two greedy `int`/`Word`
    // fields, the printer MUST NOT overwrite `pending_continue` with empty and merge `a` & `b`.
    let src = r#"
        type Word = Utf8String matching grammar { alpha+ };
        type Comma = Utf8String matching grammar { "," };
        type Semi = Utf8String matching grammar { ";" };
        struct OptGap grammar { a: int opt: Comma? b: int }
        struct RepGap grammar { a: Word tags: Comma* b: Word }
        struct DoubleGap grammar { a: int gap1: Comma? gap2: Semi* b: int }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;

    for (rule, input) in [
        ("OptGap", "1 2"),
        ("OptGap", "1 , 2"),
        ("RepGap", "foo bar"),
        ("RepGap", "foo , , bar"),
        ("DoubleGap", "42 99"),
    ] {
        let doc = g.parse_text(rule, input)?;
        let printed = g.serialize_text(&doc)?;
        let reparsed = g.parse_text(rule, &printed)?;
        assert!(
            documents_equal(&doc, &reparsed),
            "round-trip drift for {rule} on {input:?}: printed {printed:?}"
        );
    }

    let doc_opt = g.parse_text("OptGap", "1 2")?;
    assert_eq!(g.serialize_text(&doc_opt)?, "1 2");
    let doc_rep = g.parse_text("RepGap", "foo bar")?;
    assert_eq!(g.serialize_text(&doc_rep)?, "foo bar");
    let doc_dbl = g.parse_text("DoubleGap", "42 99")?;
    assert_eq!(g.serialize_text(&doc_dbl)?, "42 99");
    Ok(())
}

#[test]
fn rejects_invalid_binary_tagged_arms_alignment_and_nested_facets() -> TestRes {
    // 1. Missing `endian` on multi-byte scalar inside `tagged(...)` arm.
    let s1 = parse_user_grammar_spec(
        "struct BadArmEndian grammar { t: u8 v: (u8 | u16) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s1),
        Err(GrammarVerifyError::MissingEndianness { .. })
    ));

    // 2. Missing `bitorder` on sub-byte scalar inside `tagged(...)` arm.
    let s2 = parse_user_grammar_spec(
        "struct BadArmBitOrder grammar { t: u8 v: (u8 | int with bits(4)) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s2),
        Err(GrammarVerifyError::MissingBitOrder { bits: 4, .. })
    ));

    // 3. Bare `int` without `bits(n)` inside `tagged(...)` arm or top-level struct.
    let s3 = parse_user_grammar_spec(
        "struct BadArmInt grammar { t: u8 v: (u8 | int) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s3),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    let s3b = parse_user_grammar_spec("struct BadBareInt grammar { bytes(0x01) v: int }")?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s3b),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 4. Non-leaf sequence inside `tagged(...)` arm, nested repeat inside arm, nested facet.
    let s4 = parse_user_grammar_spec(
        "struct BadArmSeq grammar { t: u8 v: (u8 | (u8 u8)) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s4),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    let s4b = parse_user_grammar_spec(
        "struct BadArmRep grammar { t: u8 v: (u8 | u8*) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s4b),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    let s4c = parse_user_grammar_spec(
        "struct BadArmRel grammar { t: u8 v: (u8 | (u8* with terminated(0))) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s4c),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    let s4d = parse_user_grammar_spec(
        "struct BadArmNestRel grammar { t: u8 v: (u8 | (u8 with terminated(0))) with tagged(t, 1, 2) }",
    )?;
    assert!(matches!(
        CompiledUserGrammar::compile(&s4d),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 5. Sub-byte offset before byte-aligned items (`bytes(...)`, `terminated`, `at`, `u16`, `RuleRef`, `u8` without `bitorder`).
    for bad_align in [
        "struct U1 grammar { a: int with bits(4) with bitorder(#msb) bytes(0xAA) b: int with bits(4) with bitorder(#msb) }",
        "struct U2 grammar { a: int with bits(4) with bitorder(#msb) s: u8* with terminated(0) b: int with bits(4) with bitorder(#msb) }",
        "struct U3 grammar { a: int with bits(4) with bitorder(#msb) x: u16 with endian(#big) b: int with bits(4) with bitorder(#msb) }",
        "struct U4 grammar { a: int with bits(4) with bitorder(#msb) x: u8 with at(1) b: int with bits(4) with bitorder(#msb) }",
        "struct Sub grammar { v: u8 }\nstruct U5 grammar { a: int with bits(4) with bitorder(#msb) s: Sub b: int with bits(4) with bitorder(#msb) }",
        "struct U6 grammar { a: int with bits(4) with bitorder(#msb) x: u8 b: int with bits(4) with bitorder(#msb) }",
        "struct U7 grammar { s: u8* with terminated(0) a: int with bits(4) with bitorder(#msb) }",
        "struct U8 grammar { n: u8 xs: (int with bits(4) with bitorder(#msb))* with length(n) }",
        "struct U9 grammar { t: u8 v: (u8 | int with bits(4) with bitorder(#msb)) with tagged(t, 1, 2) }",
        "struct U10 grammar { a: int with bits(4) with bitorder(#msb) t: u8 with bitorder(#msb) v: (u8 | u16 with endian(#big)) with tagged(t, 1, 2) b: int with bits(4) with bitorder(#msb) }",
        "struct U11 grammar { a: int with bits(4) with bitorder(#msb) n: u8 with bitorder(#msb) xs: u16* with endian(#big) with length(n) b: int with bits(4) with bitorder(#msb) }",
    ] {
        let spec = parse_user_grammar_spec(bad_align)?;
        assert!(
            matches!(
                CompiledUserGrammar::compile(&spec),
                Err(GrammarVerifyError::UnalignedBitWidth { .. })
            ),
            "expected UnalignedBitWidth for: {bad_align}"
        );
    }
    Ok(())
}

#[test]
fn validate_bytes_matches_parse_bytes_for_magic_nested_unions_and_wide_headers() -> TestRes {
    let src = r#"
        struct MagicElem grammar {
            bytes(0xCA, 0xFE)
            v: u8
        }
        struct MagicFrame grammar {
            e: MagicElem
        }
        struct MagicList grammar {
            n: u8
            xs: MagicElem* with length(n)
        }
        struct NestedTagInner grammar {
            t: u8
            body: (u8 | u8) with tagged(t, 1, 2)
        }
        struct NestedTagOuter grammar {
            inner: NestedTagInner
        }
        struct PureSub grammar {
            a: u8
            b: u8
        }
        struct PureWrap grammar {
            s: PureSub
            n: u8
            xs: PureSub* with length(n)
        }
        struct WideHeader grammar {
            h01: u8 h02: u8 h03: u8 h04: u8 h05: u8 h06: u8
            h07: u8 h08: u8 h09: u8 h10: u8 h11: u8 h12: u8
            h13: u8 h14: u8 h15: u8 h16: u8 h17: u8 h18: u8
            count: u8
            xs: u8* with length(count)
            tag: u8
            body: (u8 | u16 with endian(#big)) with tagged(tag, 1, 2)
        }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;

    // 1. MagicElem inside RuleRef and inside CountedRepeat: corrupt magic rejected by BOTH!
    let ok_frame = [0xCA, 0xFE, 0x42];
    let bad_frame = [0x00, 0x00, 0x42];
    assert_eq!(g.validate_bytes("MagicFrame", &ok_frame)?, 3);
    assert!(g.parse_bytes("MagicFrame", &ok_frame).is_ok());
    assert!(g.validate_bytes("MagicFrame", &bad_frame).is_err());
    assert!(g.parse_bytes("MagicFrame", &bad_frame).is_err());

    let ok_list = [2, 0xCA, 0xFE, 0x01, 0xCA, 0xFE, 0x02];
    let bad_list = [2, 0xCA, 0xFE, 0x01, 0xDE, 0xAD, 0x02];
    assert_eq!(g.validate_bytes("MagicList", &ok_list)?, ok_list.len());
    assert!(g.parse_bytes("MagicList", &ok_list).is_ok());
    assert!(g.validate_bytes("MagicList", &bad_list).is_err());
    assert!(g.parse_bytes("MagicList", &bad_list).is_err());
    // Count == 0 on impure repeat succeeds cleanly.
    assert_eq!(g.validate_bytes("MagicList", &[0])?, 1);

    // 2. Fixed-width nested TaggedUnion with invalid tag rejected by BOTH!
    let ok_nt = [2, 0x55];
    let bad_nt = [99, 0x55];
    assert_eq!(g.validate_bytes("NestedTagOuter", &ok_nt)?, 2);
    assert!(g.parse_bytes("NestedTagOuter", &ok_nt).is_ok());
    assert!(g.validate_bytes("NestedTagOuter", &bad_nt).is_err());
    assert!(g.parse_bytes("NestedTagOuter", &bad_nt).is_err());

    // 3. Pure nested struct still takes O(1) fast path and validates accurately.
    let ok_pure = [1, 2, 2, 3, 4, 5, 6];
    assert_eq!(g.validate_bytes("PureWrap", &ok_pure)?, ok_pure.len());
    assert!(g.validate_bytes("PureWrap", &[1, 2, 2, 3, 4]).is_err());

    // 4. Wide header with 18 leading u8 fields before `count` and `tag` NEVER drops control fields.
    let mut wide_wire = vec![0x11u8; 18];
    wide_wire.extend_from_slice(&[3, 0xA, 0xB, 0xC, 2, 0x12, 0x34]);
    assert_eq!(g.validate_bytes("WideHeader", &wide_wire)?, wide_wire.len());
    let wide_doc = g.parse_bytes("WideHeader", &wide_wire)?;
    assert_eq!(g.serialize_bytes(&wide_doc)?, wide_wire);
    // Bad tag after 18 header fields must be rejected by BOTH!
    let mut bad_wide = wide_wire.clone();
    bad_wide[22] = 99;
    assert!(g.validate_bytes("WideHeader", &bad_wide).is_err());
    assert!(g.parse_bytes("WideHeader", &bad_wide).is_err());
    Ok(())
}

#[test]
fn validate_bytes_spills_deep_nesting_and_many_control_fields_without_drop() -> TestRes {
    // 1. 40-level nested impure binary chain exercises InlineStack spill (> 32 tasks, > 16 bases).
    let mut deep_src = String::from("struct L0 grammar { bytes(0x5A) v: u8 }\n");
    for i in 1..=40 {
        deep_src.push_str(&format!("struct L{i} grammar {{ inner: L{} }}\n", i - 1));
    }
    let dg = CompiledUserGrammar::compile(&parse_user_grammar_spec(&deep_src)?)?;
    assert_eq!(dg.validate_bytes("L40", &[0x5A, 0x07])?, 2);
    assert!(dg.parse_bytes("L40", &[0x5A, 0x07]).is_ok());
    assert!(dg.validate_bytes("L40", &[0x00, 0x07]).is_err());

    // 2. 20 distinct `length(c_i)` control fields in one struct exercises `int_scope` spill (> 16).
    let mut many_ctrl = String::from("struct ManyCtrl grammar {\n");
    for i in 0..20 {
        many_ctrl.push_str(&format!("  c{i}: u8\n"));
    }
    for i in 0..20 {
        many_ctrl.push_str(&format!("  a{i}: u8* with length(c{i})\n"));
    }
    many_ctrl.push_str("}\n");
    let mg = CompiledUserGrammar::compile(&parse_user_grammar_spec(&many_ctrl)?)?;
    let mut wire = vec![1u8; 20];
    wire.extend(0u8..20u8);
    assert_eq!(mg.validate_bytes("ManyCtrl", &wire)?, wire.len());
    let doc = mg.parse_bytes("ManyCtrl", &wire)?;
    assert_eq!(mg.serialize_bytes(&doc)?, wire);
    // Truncated 20th array rejected by both!
    assert!(
        mg.validate_bytes("ManyCtrl", &wire[..wire.len() - 1])
            .is_err()
    );
    assert!(mg.parse_bytes("ManyCtrl", &wire[..wire.len() - 1]).is_err());
    Ok(())
}

#[test]
fn recovering_parser_rejects_non_ascii_sync_delimiter_without_panicking() -> TestRes {
    let src = r#"
        type Word = Utf8String matching grammar { alpha+ };
        struct S grammar { w: Word }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    // `0xA9` is the second UTF-8 byte of `'é'` in `"café"`; must fail closed, never panic!
    let err = g.parse_text_recovering("S", "café", 0xA9);
    assert!(matches!(
        err,
        Err(GrammarExecError::InvalidSyncDelimiter { byte: 0xA9 })
    ));
    let err_ff = g.parse_text_recovering("S", "abc", 0x80);
    assert!(matches!(
        err_ff,
        Err(GrammarExecError::InvalidSyncDelimiter { byte: 0x80 })
    ));
    Ok(())
}

#[test]
fn documents_equal_is_bounds_safe_on_mutated_indices() -> TestRes {
    let src = r#"
        type W = Utf8String matching grammar { alpha+ };
        struct List grammar { "[" xs: W* sep "," "]" }
    "#;
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(src)?)?;
    let base = g.parse_text("List", "[a, b]")?;
    assert!(documents_equal(&base, &base));

    // Corrupt struct fields_start/fields_len (overflow + OOB).
    let mut bad_struct = base.clone();
    if let Some(ParsedNode::Struct {
        fields_start,
        fields_len,
        ..
    }) = bad_struct.nodes.get_mut(bad_struct.root.0 as usize)
    {
        *fields_start = u32::MAX;
        *fields_len = 2;
    }
    assert!(!documents_equal(&base, &bad_struct));
    assert!(!documents_equal(&bad_struct, &base));

    // Corrupt list items_start/items_len.
    let mut bad_list = base.clone();
    for node in &mut bad_list.nodes {
        if let ParsedNode::List {
            items_start,
            items_len,
        } = node
        {
            *items_start = u32::MAX - 1;
            *items_len = 5;
        }
    }
    assert!(!documents_equal(&base, &bad_list));

    // Corrupt token text_start/text_len.
    let mut bad_tok = base.clone();
    for node in &mut bad_tok.nodes {
        if let ParsedNode::Token {
            text_start,
            text_len,
            ..
        } = node
        {
            *text_start = u32::MAX;
            *text_len = 4;
        }
    }
    assert!(!documents_equal(&base, &bad_tok));

    // Corrupt binary Bytes node bytes_start/bytes_len.
    let bin_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        "struct B grammar { s: u8* with terminated(0) }",
    )?)?;
    let bin_doc = bin_g.parse_bytes("B", b"hi\0")?;
    let mut bad_bytes = bin_doc.clone();
    for node in &mut bad_bytes.nodes {
        if let ParsedNode::Bytes {
            bytes_start,
            bytes_len,
        } = node
        {
            *bytes_start = u32::MAX;
            *bytes_len = 3;
        }
    }
    assert!(!documents_equal(&bin_doc, &bad_bytes));
    Ok(())
}

#[test]
fn compile_with_report_fails_closed_on_mismatched_unlowerable_binary_spec() -> TestRes {
    let valid_spec = parse_user_grammar_spec("struct S grammar { a: u8 }")?;
    let report = verify_user_grammar(&valid_spec)?;

    // Length-mismatched spec/report fails closed without panicking.
    let bad_spec =
        parse_user_grammar_spec("struct S grammar { (bytes(0x01) a: u8) | (bytes(0x02) b: u8) }")?;
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&bad_spec, &report),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // Duplicate pure sub-rule dependency exercises dedup in `compute_pure_binary_rules`.
    let pair_spec = parse_user_grammar_spec(
        "struct Sub grammar { v: u8 }\nstruct Pair grammar { a: Sub b: Sub }",
    )?;
    let pair_g = CompiledUserGrammar::compile(&pair_spec)?;
    assert!(pair_g.rules()[1].is_pure_unconstrained_bits);

    // Same-shape mutated binary specs exercise every fail-closed lowering guard in `compile_binary.rs`.
    let rich = parse_user_grammar_spec(
        "struct Sub grammar { v: u8 }\n\
         struct S grammar { n: u8 xs: u8* with length(n) t: u8 v: (u8 | u8) with tagged(t, 1, 2) a: Sub }\n\
         type U = Sub;",
    )?;
    let rich_rep = verify_user_grammar(&rich)?;

    // 1. Corrupt struct body item to non-`GExpr::Item`.
    let mut m1 = rich.clone();
    if let GExpr::Seq { start, .. } = m1.exprs[m1.rules[1].body.0 as usize] {
        let first_item = m1.children[start as usize];
        m1.exprs[first_item.0 as usize] = GExpr::Literal("bad".to_owned());
    }
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m1, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 2. Corrupt `length(n)` element primary to unlowerable `GExpr::Literal`.
    let mut m2 = rich.clone();
    if let GExpr::Seq { start, .. } = m2.exprs[m2.rules[1].body.0 as usize] {
        let len_item = m2.children[start as usize + 1];
        if let GExpr::Item { primary, .. } = m2.exprs[len_item.0 as usize] {
            m2.exprs[primary.0 as usize] = GExpr::Literal("bad".to_owned());
        }
    }
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m2, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 3. Corrupt a `tagged(...)` arm primary to unlowerable `GExpr::Literal`.
    let mut m3 = rich.clone();
    if let GExpr::Seq { start, .. } = m3.exprs[m3.rules[1].body.0 as usize] {
        let tag_item = m3.children[start as usize + 3];
        if let GExpr::Item { primary, .. } = m3.exprs[tag_item.0 as usize]
            && let GExpr::Choice { start: cstart, .. } = m3.exprs[primary.0 as usize]
        {
            let arm = m3.children[cstart as usize];
            m3.exprs[arm.0 as usize] = GExpr::Literal("bad".to_owned());
        }
    }
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m3, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 4. Corrupt struct `RuleRef` to unknown symbol.
    let mut m4 = rich.clone();
    let missing_sym = m4.interner.intern("NoSuchRule");
    if let GExpr::Seq { start, .. } = m4.exprs[m4.rules[1].body.0 as usize] {
        let ref_item = m4.children[start as usize + 4];
        if let GExpr::Item { primary, .. } = m4.exprs[ref_item.0 as usize] {
            m4.exprs[primary.0 as usize] = GExpr::RuleRef(missing_sym);
        }
    }
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m4, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));

    // 5. Corrupt binary union body to non-`RuleRef` and to unknown `RuleRef`.
    let mut m5 = rich.clone();
    let u_body = m5.rules[2].body;
    m5.exprs[u_body.0 as usize] = GExpr::Literal("bad".to_owned());
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m5, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    let mut m6 = rich.clone();
    let u_missing = m6.interner.intern("NoSuchUnionMember");
    let u_body6 = m6.rules[2].body;
    m6.exprs[u_body6.0 as usize] = GExpr::RuleRef(u_missing);
    assert!(matches!(
        CompiledUserGrammar::compile_with_report(&m6, &rich_rep),
        Err(GrammarVerifyError::InvalidFacet { .. })
    ));
    Ok(())
}

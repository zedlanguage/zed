//! Comprehensive coverage tests for `zed_rt::user_grammar_rt` (`binary.rs`,
//! `decode.rs`, `print.rs`, `parse_step.rs`, `parse.rs`, and `user_grammar_rt.rs`).

use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarRule, RtGrammarVal, RtRepeatKind, RtRuleKind, RtScalarType, ZUG1_MAGIC, decode_zug1,
    parse_bytes, parse_text, parse_text_recovering, serialize_bytes, serialize_text,
};
use zed_rt::word::CANON_NAN_BITS;

fn base_prog(
    mode: RtGrammarMode,
    rules: Vec<RtGrammarRule>,
    exprs: Vec<RtGExpr>,
    children: Vec<u32>,
    tags: Vec<i64>,
) -> RtGrammarProgram {
    RtGrammarProgram {
        mode,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
        rules,
        exprs,
        children,
        tags,
    }
}

fn rule(
    name: &str,
    kind: RtRuleKind,
    is_lr: bool,
    root_expr: u32,
    field_syms: Vec<u32>,
) -> RtGrammarRule {
    RtGrammarRule {
        name: name.to_owned(),
        kind,
        is_lr,
        root_expr,
        field_syms,
    }
}

fn item(capture_sym: Option<u32>, primary: u32, repeat: RtRepeatKind) -> RtGExpr {
    RtGExpr::Item {
        capture_sym,
        primary,
        repeat,
        sep: None,
        endian: RtEndian::None,
        length_field_sym: None,
        tagged_field_sym: None,
        tags_start: 0,
        tags_len: 0,
    }
}

pub(super) fn encode_zug1(prog: &RtGrammarProgram) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(ZUG1_MAGIC);
    b.push(match prog.mode {
        RtGrammarMode::Text => 0,
        RtGrammarMode::Binary => 1,
    });
    for s in [
        prog.syntax_error_sym,
        prog.pos_sym,
        prog.expected_sym,
        prog.none_sym,
    ] {
        b.extend_from_slice(&s.to_le_bytes());
    }
    b.extend_from_slice(&(prog.rules.len() as u32).to_le_bytes());
    for r in &prog.rules {
        b.extend_from_slice(&(r.name.len() as u16).to_le_bytes());
        b.extend_from_slice(r.name.as_bytes());
        b.push(match r.kind {
            RtRuleKind::StructPhrase => 0,
            RtRuleKind::StructBinary => 1,
            RtRuleKind::Token => 2,
            RtRuleKind::Union => 3,
        });
        b.push(u8::from(r.is_lr));
        b.extend_from_slice(&r.root_expr.to_le_bytes());
        b.extend_from_slice(&(r.field_syms.len() as u16).to_le_bytes());
        for &fs in &r.field_syms {
            b.extend_from_slice(&fs.to_le_bytes());
        }
    }
    b.extend_from_slice(&(prog.exprs.len() as u32).to_le_bytes());
    for e in &prog.exprs {
        match e {
            RtGExpr::Literal(s) => {
                b.push(0);
                b.extend_from_slice(&(s.len() as u16).to_le_bytes());
                b.extend_from_slice(s.as_bytes());
            }
            RtGExpr::BytesLit(bs) => {
                b.push(1);
                b.extend_from_slice(&(bs.len() as u16).to_le_bytes());
                b.extend_from_slice(bs);
            }
            RtGExpr::CharClass(cc) => {
                b.push(2);
                b.push(match cc {
                    RtCharClass::Alpha => 0,
                    RtCharClass::Digit => 1,
                    RtCharClass::Alnum => 2,
                    RtCharClass::Space => 3,
                    RtCharClass::Any => 4,
                });
            }
            RtGExpr::Scalar(sc) => {
                b.push(3);
                b.push(match sc {
                    RtScalarType::Int => 0,
                    RtScalarType::U8 => 1,
                    RtScalarType::U16 => 2,
                    RtScalarType::U32 => 3,
                    RtScalarType::U64 => 4,
                    RtScalarType::I8 => 5,
                    RtScalarType::I16 => 6,
                    RtScalarType::I32 => 7,
                    RtScalarType::I64 => 8,
                    RtScalarType::F32 => 9,
                    RtScalarType::F64 => 10,
                    RtScalarType::Bool => 11,
                });
            }
            RtGExpr::RuleRef(ri) => {
                b.push(4);
                b.extend_from_slice(&ri.to_le_bytes());
            }
            RtGExpr::Seq { start, len } => {
                b.push(5);
                b.extend_from_slice(&start.to_le_bytes());
                b.extend_from_slice(&len.to_le_bytes());
            }
            RtGExpr::Choice { start, len } => {
                b.push(6);
                b.extend_from_slice(&start.to_le_bytes());
                b.extend_from_slice(&len.to_le_bytes());
            }
            RtGExpr::Item {
                capture_sym,
                primary,
                repeat,
                sep,
                endian,
                length_field_sym,
                tagged_field_sym,
                tags_start,
                tags_len,
            } => {
                b.push(7);
                b.extend_from_slice(&capture_sym.unwrap_or(u32::MAX).to_le_bytes());
                b.extend_from_slice(&primary.to_le_bytes());
                b.push(match repeat {
                    RtRepeatKind::Once => 0,
                    RtRepeatKind::ZeroOrMore => 1,
                    RtRepeatKind::OneOrMore => 2,
                    RtRepeatKind::Optional => 3,
                });
                b.extend_from_slice(&sep.unwrap_or(u32::MAX).to_le_bytes());
                b.push(match endian {
                    RtEndian::None => 0,
                    RtEndian::Big => 1,
                    RtEndian::Little => 2,
                });
                b.extend_from_slice(&length_field_sym.unwrap_or(u32::MAX).to_le_bytes());
                b.extend_from_slice(&tagged_field_sym.unwrap_or(u32::MAX).to_le_bytes());
                b.extend_from_slice(&tags_start.to_le_bytes());
                b.extend_from_slice(&tags_len.to_le_bytes());
            }
            RtGExpr::BitField {
                capture_sym,
                scalar,
                bits,
                lsb,
            } => {
                b.push(8);
                b.extend_from_slice(&capture_sym.unwrap_or(u32::MAX).to_le_bytes());
                b.push(match scalar {
                    RtScalarType::Int => 0,
                    RtScalarType::U8 => 1,
                    RtScalarType::U16 => 2,
                    RtScalarType::U32 => 3,
                    RtScalarType::U64 => 4,
                    RtScalarType::I8 => 5,
                    RtScalarType::I16 => 6,
                    RtScalarType::I32 => 7,
                    RtScalarType::I64 => 8,
                    RtScalarType::F32 => 9,
                    RtScalarType::F64 => 10,
                    RtScalarType::Bool => 11,
                });
                b.push(*bits);
                b.push(u8::from(*lsb));
            }
        }
    }
    b.extend_from_slice(&(prog.children.len() as u32).to_le_bytes());
    for &c in &prog.children {
        b.extend_from_slice(&c.to_le_bytes());
    }
    b.extend_from_slice(&(prog.tags.len() as u32).to_le_bytes());
    for &t in &prog.tags {
        b.extend_from_slice(&t.to_le_bytes());
    }
    b
}

#[test]
fn decode_zug1_covers_all_tags_and_rejects_malformed_blobs() {
    let mut exprs = vec![
        RtGExpr::Literal("hi".to_owned()),
        RtGExpr::BytesLit(vec![0xAB, 0xCD]),
        RtGExpr::CharClass(RtCharClass::Alpha),
        RtGExpr::CharClass(RtCharClass::Digit),
        RtGExpr::CharClass(RtCharClass::Alnum),
        RtGExpr::CharClass(RtCharClass::Space),
        RtGExpr::CharClass(RtCharClass::Any),
        RtGExpr::RuleRef(0),
        RtGExpr::Seq { start: 0, len: 2 },
        RtGExpr::Choice { start: 0, len: 2 },
    ];
    for sc in [
        RtScalarType::Int,
        RtScalarType::U8,
        RtScalarType::U16,
        RtScalarType::U32,
        RtScalarType::U64,
        RtScalarType::I8,
        RtScalarType::I16,
        RtScalarType::I32,
        RtScalarType::I64,
        RtScalarType::F32,
        RtScalarType::F64,
        RtScalarType::Bool,
    ] {
        exprs.push(RtGExpr::Scalar(sc));
    }
    for (rep, end) in [
        (RtRepeatKind::Once, RtEndian::None),
        (RtRepeatKind::ZeroOrMore, RtEndian::Big),
        (RtRepeatKind::OneOrMore, RtEndian::Little),
        (RtRepeatKind::Optional, RtEndian::None),
    ] {
        exprs.push(RtGExpr::Item {
            capture_sym: Some(7),
            primary: 0,
            repeat: rep,
            sep: Some(1),
            endian: end,
            length_field_sym: Some(8),
            tagged_field_sym: Some(9),
            tags_start: 0,
            tags_len: 1,
        });
    }
    let rules = vec![
        rule("P", RtRuleKind::StructPhrase, false, 8, vec![7]),
        rule("B", RtRuleKind::StructBinary, false, 1, vec![]),
        rule("T", RtRuleKind::Token, true, 0, vec![]),
        rule("U", RtRuleKind::Union, false, 9, vec![]),
    ];
    let prog = base_prog(RtGrammarMode::Binary, rules, exprs, vec![0, 1], vec![42]);
    let blob = encode_zug1(&prog);
    assert_eq!(decode_zug1(&blob), Some(prog.clone()));

    // Bad magic, short blob, bad mode, trailing byte.
    assert!(decode_zug1(b"BAD!").is_none());
    assert!(decode_zug1(b"ZUG").is_none());
    let mut bad_mode = blob.clone();
    bad_mode[4] = 9;
    assert!(decode_zug1(&bad_mode).is_none());
    let mut trailing = blob.clone();
    trailing.push(0);
    assert!(decode_zug1(&trailing).is_none());

    // Invalid rule kind, char class, scalar, expr tag, repeat, endian.
    let tiny = base_prog(
        RtGrammarMode::Text,
        vec![rule("A", RtRuleKind::Token, false, 0, vec![])],
        vec![RtGExpr::Literal("x".to_owned())],
        vec![],
        vec![],
    );
    let tb = encode_zug1(&tiny);
    // Rule kind byte offset: 4 magic + 1 mode + 16 syms + 4 rules_len + 2 name_len + 1 'A' = 28.
    let mut bad_rk = tb.clone();
    bad_rk[28] = 7;
    assert!(decode_zug1(&bad_rk).is_none());
    // Invalid UTF-8 in rule name.
    let mut bad_utf8 = tb.clone();
    bad_utf8[27] = 0xFF;
    assert!(decode_zug1(&bad_utf8).is_none());

    // Helper for corrupting expr tag / inner enum tag in 1-expr program.
    let expr_off = 4 + 1 + 16 + 4 + (2 + 1 + 1 + 1 + 4 + 2) + 4;
    let mut bad_etag = tb.clone();
    bad_etag[expr_off] = 99;
    assert!(decode_zug1(&bad_etag).is_none());

    let cc_blob = encode_zug1(&base_prog(
        RtGrammarMode::Text,
        vec![rule("A", RtRuleKind::Token, false, 0, vec![])],
        vec![RtGExpr::CharClass(RtCharClass::Alpha)],
        vec![],
        vec![],
    ));
    let mut bad_cc = cc_blob;
    bad_cc[expr_off + 1] = 9;
    assert!(decode_zug1(&bad_cc).is_none());

    let sc_blob = encode_zug1(&base_prog(
        RtGrammarMode::Binary,
        vec![rule("A", RtRuleKind::StructBinary, false, 0, vec![])],
        vec![RtGExpr::Scalar(RtScalarType::U8)],
        vec![],
        vec![],
    ));
    let mut bad_sc = sc_blob;
    bad_sc[expr_off + 1] = 99;
    assert!(decode_zug1(&bad_sc).is_none());

    let it_blob = encode_zug1(&base_prog(
        RtGrammarMode::Text,
        vec![rule("A", RtRuleKind::Token, false, 1, vec![])],
        vec![
            RtGExpr::Literal("a".to_owned()),
            item(None, 0, RtRepeatKind::Once),
        ],
        vec![],
        vec![],
    ));
    let item_off = expr_off + (1 + 2 + 1);
    let mut bad_rep = it_blob.clone();
    bad_rep[item_off + 1 + 4 + 4] = 9;
    assert!(decode_zug1(&bad_rep).is_none());
    let mut bad_end = it_blob;
    bad_end[item_off + 1 + 4 + 4 + 1 + 4] = 9;
    assert!(decode_zug1(&bad_end).is_none());

    // validate_program failures: root_expr OOB, RuleRef OOB, Seq OOB / bad child, Item OOB primary/sep/tags.
    for invalid in [
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 5, vec![])],
            vec![RtGExpr::Literal("a".to_owned())],
            vec![],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 0, vec![])],
            vec![RtGExpr::RuleRef(5)],
            vec![],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 0, vec![])],
            vec![RtGExpr::Seq { start: 0, len: 2 }],
            vec![0],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 0, vec![])],
            vec![RtGExpr::Choice { start: 0, len: 1 }],
            vec![99],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 0, vec![])],
            vec![item(None, 99, RtRepeatKind::Once)],
            vec![],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 1, vec![])],
            vec![
                RtGExpr::Literal("a".to_owned()),
                RtGExpr::Item {
                    capture_sym: None,
                    primary: 0,
                    repeat: RtRepeatKind::Once,
                    sep: Some(99),
                    endian: RtEndian::None,
                    length_field_sym: None,
                    tagged_field_sym: None,
                    tags_start: 0,
                    tags_len: 0,
                },
            ],
            vec![],
            vec![],
        ),
        base_prog(
            RtGrammarMode::Text,
            vec![rule("R", RtRuleKind::Token, false, 1, vec![])],
            vec![
                RtGExpr::Literal("a".to_owned()),
                RtGExpr::Item {
                    capture_sym: None,
                    primary: 0,
                    repeat: RtRepeatKind::Once,
                    sep: None,
                    endian: RtEndian::None,
                    length_field_sym: None,
                    tagged_field_sym: None,
                    tags_start: 0,
                    tags_len: 2,
                },
            ],
            vec![],
            vec![],
        ),
    ] {
        assert!(decode_zug1(&encode_zug1(&invalid)).is_none());
    }
}

#[test]
fn binary_parse_and_serialize_cover_all_scalars_endian_length_tagged_and_errors() {
    // Mode mismatch on text program.
    let txt_prog = base_prog(
        RtGrammarMode::Text,
        vec![rule("T", RtRuleKind::Token, false, 0, vec![])],
        vec![RtGExpr::Literal("x".to_owned())],
        vec![],
        vec![],
    );
    assert_eq!(parse_bytes(&txt_prog, 0, b""), RtGrammarOutcome::Invalid);
    assert_eq!(
        serialize_bytes(&txt_prog, 0, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );

    // Build a comprehensive binary program:
    // Rule 0: Inner { v: u8 } (single non-Seq root_expr!)
    // Rule 1: Packet { magic(uncaptured BytesLit), u8, i8, b0, b1, u16be, i16le, u32be, i32le, f32be, f32le, i64be, u64le, f64be, f64le, n: u8, items: Inner* with length(n), tag: u8, payload: (u8 | Item(u16, Little)) with tagged(tag, [1, 2]), sub: Inner }
    // Expr indices:
    let exprs = vec![
        RtGExpr::Scalar(RtScalarType::U8),    // 0
        RtGExpr::Scalar(RtScalarType::I8),    // 1
        RtGExpr::Scalar(RtScalarType::Bool),  // 2
        RtGExpr::Scalar(RtScalarType::U16),   // 3
        RtGExpr::Scalar(RtScalarType::I16),   // 4
        RtGExpr::Scalar(RtScalarType::U32),   // 5
        RtGExpr::Scalar(RtScalarType::I32),   // 6
        RtGExpr::Scalar(RtScalarType::F32),   // 7
        RtGExpr::Scalar(RtScalarType::I64),   // 8
        RtGExpr::Scalar(RtScalarType::U64),   // 9
        RtGExpr::Scalar(RtScalarType::F64),   // 10
        RtGExpr::BytesLit(vec![0xDE, 0xAD]),  // 11
        RtGExpr::RuleRef(0),                  // 12 (Inner)
        item(Some(1), 0, RtRepeatKind::Once), // 13 (Inner root: v: u8)
        // Packet items (14..):
        item(None, 11, RtRepeatKind::Once), // 14 uncaptured BytesLit
        item(Some(10), 0, RtRepeatKind::Once), // 15 u8
        item(Some(11), 1, RtRepeatKind::Once), // 16 i8
        item(Some(12), 2, RtRepeatKind::Once), // 17 bool false
        item(Some(13), 2, RtRepeatKind::Once), // 18 bool true
        RtGExpr::Item {
            capture_sym: Some(14),
            primary: 3,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 19 u16 be
        RtGExpr::Item {
            capture_sym: Some(15),
            primary: 4,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 20 i16 le
        RtGExpr::Item {
            capture_sym: Some(16),
            primary: 5,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 21 u32 be
        RtGExpr::Item {
            capture_sym: Some(17),
            primary: 6,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 22 i32 le
        RtGExpr::Item {
            capture_sym: Some(18),
            primary: 7,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 23 f32 be
        RtGExpr::Item {
            capture_sym: Some(19),
            primary: 7,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 24 f32 le (NaN)
        RtGExpr::Item {
            capture_sym: Some(20),
            primary: 8,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 25 i64 be
        RtGExpr::Item {
            capture_sym: Some(21),
            primary: 9,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 26 u64 le
        RtGExpr::Item {
            capture_sym: Some(22),
            primary: 10,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 27 f64 be
        RtGExpr::Item {
            capture_sym: Some(23),
            primary: 10,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 28 f64 le (NaN)
        item(Some(24), 0, RtRepeatKind::Once), // 29 n: u8
        RtGExpr::Item {
            capture_sym: Some(25),
            primary: 12,
            repeat: RtRepeatKind::ZeroOrMore,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: Some(24),
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 30 items: Inner* with length(n)
        item(Some(26), 0, RtRepeatKind::Once), // 31 tag: u8
        RtGExpr::Item {
            capture_sym: None,
            primary: 3,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Little,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 32 wrapped u16 little
        RtGExpr::Choice { start: 0, len: 2 }, // 33 choice(0=u8, 32=u16le)
        item(None, 33, RtRepeatKind::Once), // 34 item wrapping choice
        RtGExpr::Item {
            capture_sym: Some(27),
            primary: 34,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: Some(26),
            tags_start: 0,
            tags_len: 2,
        }, // 35 tagged payload
        RtGExpr::Item {
            capture_sym: Some(28),
            primary: 36,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::Big,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 36->37 nested item inheriting endian: wait let's put inner item at 36 and outer at 37!
        item(None, 12, RtRepeatKind::Once), // 37 nested item(RuleRef(0)) with Endian::None
        RtGExpr::Seq { start: 2, len: 20 }, // 38 packet seq
        // Rule 2: Direct BytesLit (non-Item in Seq)
        RtGExpr::Seq { start: 22, len: 1 }, // 39
        // Rule 3: Deep recursion rule (depth > 64)
        RtGExpr::RuleRef(3), // 40
        // Rule 4: Bad binary items (unbounded repeat, missing length, neg length, missing tag, bad choice, bad primary)
        item(Some(1), 0, RtRepeatKind::ZeroOrMore), // 41 unbounded repeat
        RtGExpr::Literal("nope".to_owned()),        // 42 unsupported primary
        item(Some(1), 42, RtRepeatKind::Once),      // 43 item(Literal)
        RtGExpr::Item {
            capture_sym: Some(1),
            primary: 0,
            repeat: RtRepeatKind::ZeroOrMore,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: Some(999),
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 44 missing length field
        RtGExpr::Item {
            capture_sym: Some(1),
            primary: 0,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: Some(999),
            tags_start: 0,
            tags_len: 2,
        }, // 45 missing tag field
        RtGExpr::Item {
            capture_sym: Some(1),
            primary: 0,
            repeat: RtRepeatKind::Once,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: Some(11),
            tags_start: 0,
            tags_len: 2,
        }, // 46 tagged non-choice primary
        RtGExpr::Seq { start: 23, len: 2 },         // 47 [i8(11), length_field=11] for neg length
        RtGExpr::Item {
            capture_sym: Some(2),
            primary: 0,
            repeat: RtRepeatKind::ZeroOrMore,
            sep: None,
            endian: RtEndian::None,
            length_field_sym: Some(11),
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 48
        RtGExpr::Seq { start: 25, len: 2 },         // 49 [i8(11), tagged(11) non-choice(46)]
        item(None, 42, RtRepeatKind::Once),         // 50 uncaptured non-BytesLit (encode fail)
    ];
    // Fix expr 36 to point to 37:
    let mut exprs = exprs;
    exprs[36] = RtGExpr::Item {
        capture_sym: Some(28),
        primary: 37,
        repeat: RtRepeatKind::Once,
        sep: None,
        endian: RtEndian::Big,
        length_field_sym: None,
        tagged_field_sym: None,
        tags_start: 0,
        tags_len: 0,
    };
    let children = vec![
        0, 32, // 0..2: choice arms
        // 2..22: 20 packet items
        14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36,
        11, // 22: raw BytesLit
        16, 48, // 23..25: i8 + length(i8)
        16, 46, // 25..27: i8 + tagged(i8) non-choice
    ];
    let rules = vec![
        rule("Inner", RtRuleKind::StructBinary, false, 13, vec![1]),
        rule("Packet", RtRuleKind::StructBinary, false, 38, vec![]),
        rule("RawLit", RtRuleKind::StructBinary, false, 39, vec![]),
        rule("Rec", RtRuleKind::StructBinary, false, 40, vec![]),
        rule("Unb", RtRuleKind::StructBinary, false, 41, vec![]),
        rule("BadPrim", RtRuleKind::StructBinary, false, 43, vec![]),
        rule("MissLen", RtRuleKind::StructBinary, false, 44, vec![]),
        rule("MissTag", RtRuleKind::StructBinary, false, 45, vec![]),
        rule("NegLen", RtRuleKind::StructBinary, false, 47, vec![]),
        rule("BadTagArm", RtRuleKind::StructBinary, false, 49, vec![]),
        rule("UncapBad", RtRuleKind::StructBinary, false, 50, vec![]),
        rule("NonItemBad", RtRuleKind::StructBinary, false, 42, vec![]),
    ];
    let prog = base_prog(RtGrammarMode::Binary, rules, exprs, children, vec![1, 2]);

    // Out-of-range rule index.
    assert_eq!(parse_bytes(&prog, 99, b""), RtGrammarOutcome::Invalid);
    assert_eq!(
        serialize_bytes(&prog, 99, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );

    // Construct valid Packet record (tag = 2 -> arm 1 -> u16 little endian; NaNs for f32/f64).
    let pkt_rec = RtGrammarVal::Record(vec![
        (10, RtGrammarVal::Int(200)),
        (11, RtGrammarVal::Int(-5)),
        (12, RtGrammarVal::Bool(false)),
        (13, RtGrammarVal::Bool(true)),
        (14, RtGrammarVal::Int(0x1234)),
        (15, RtGrammarVal::Int(-321)),
        (16, RtGrammarVal::Int(0x0102_0304)),
        (17, RtGrammarVal::Int(-100_000)),
        (18, RtGrammarVal::F64(1.5)),
        (19, RtGrammarVal::F64(f64::NAN)),
        (20, RtGrammarVal::Int(-9_000_000_000)),
        (21, RtGrammarVal::Int(77)),
        (22, RtGrammarVal::F64(-2.25)),
        (23, RtGrammarVal::F64(f64::NAN)),
        (24, RtGrammarVal::Int(1)),
        (
            25,
            RtGrammarVal::List(vec![RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(9))])]),
        ),
        (26, RtGrammarVal::Int(2)),
        (27, RtGrammarVal::Int(0x55AA)),
        (28, RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(33))])),
    ]);
    let ser_out = serialize_bytes(&prog, 1, &pkt_rec);
    let RtGrammarOutcome::Ok(RtGrammarVal::Bytes(wire)) = &ser_out else {
        assert!(matches!(
            ser_out,
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(_))
        ));
        return;
    };
    let parsed = parse_bytes(&prog, 1, wire);
    let RtGrammarOutcome::Ok(RtGrammarVal::Record(fields)) = &parsed else {
        assert!(matches!(parsed, RtGrammarOutcome::Ok(_)));
        return;
    };
    // Verify canonical NaN bits on f32 and f64 NaN fields (19 and 23).
    assert!(fields.iter().any(
        |(k, v)| *k == 19 && matches!(v, RtGrammarVal::F64(f) if f.to_bits() == CANON_NAN_BITS)
    ));
    assert!(fields.iter().any(
        |(k, v)| *k == 23 && matches!(v, RtGrammarVal::F64(f) if f.to_bits() == CANON_NAN_BITS)
    ));

    // Trailing byte -> SyntaxError("end of bytes"), bad bool byte -> SyntaxError, bad magic -> SyntaxError.
    let mut extra = wire.clone();
    extra.push(0);
    assert!(matches!(
        parse_bytes(&prog, 1, &extra),
        RtGrammarOutcome::SyntaxError(_)
    ));
    let mut bad_bool = wire.clone();
    bad_bool[4] = 2; // b0 offset: 2 (magic) + 1 (u8) + 1 (i8) = 4
    assert!(matches!(
        parse_bytes(&prog, 1, &bad_bool),
        RtGrammarOutcome::SyntaxError(_)
    ));
    let mut bad_magic = wire.clone();
    bad_magic[0] = 0x00;
    assert!(matches!(
        parse_bytes(&prog, 1, &bad_magic),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 1, &wire[..10]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Also test tag=1 (arm 0) and invalid tag=99 on both parse & serialize.
    let mut bad_tag_wire = wire.clone();
    let tag_pos = wire.len() - 4;
    bad_tag_wire[tag_pos] = 99;
    assert!(matches!(
        parse_bytes(&prog, 1, &bad_tag_wire),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Direct BytesLit rule (2) parse & serialize, depth limit rule (3), error rules (4..11).
    assert!(matches!(
        parse_bytes(&prog, 2, &[0xDE, 0xAD]),
        RtGrammarOutcome::Ok(_)
    ));
    assert_eq!(
        serialize_bytes(&prog, 2, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(vec![0xDE, 0xAD]))
    );
    assert!(matches!(
        parse_bytes(&prog, 3, &[]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert_eq!(
        serialize_bytes(&prog, 3, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert!(matches!(
        parse_bytes(&prog, 4, &[1]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 5, &[1]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 6, &[1]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 7, &[1]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 8, &[0xFF]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_bytes(&prog, 9, &[1]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Encode failure branches: non-Record, missing field, wrong scalar range/type, bad length/tag/primary/uncaptured.
    assert_eq!(
        serialize_bytes(&prog, 0, &RtGrammarVal::Int(1)),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(&prog, 0, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(300))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Bool(true))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            5,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            6,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::List(vec![]))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            7,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            8,
            &RtGrammarVal::Record(vec![(11, RtGrammarVal::Int(1)), (2, RtGrammarVal::Int(0))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            9,
            &RtGrammarVal::Record(vec![(11, RtGrammarVal::Int(1)), (1, RtGrammarVal::Int(0))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &prog,
            9,
            &RtGrammarVal::Record(vec![(11, RtGrammarVal::Int(99)), (1, RtGrammarVal::Int(0))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(&prog, 10, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(&prog, 11, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
}

#[test]
fn text_parse_recover_and_print_cover_all_branches_lr_unions_choices_and_errors() {
    // Mode mismatch on binary program.
    let bin_prog = base_prog(
        RtGrammarMode::Binary,
        vec![rule("B", RtRuleKind::StructBinary, false, 0, vec![])],
        vec![RtGExpr::Scalar(RtScalarType::U8)],
        vec![],
        vec![],
    );
    assert_eq!(parse_text(&bin_prog, 0, "a"), RtGrammarOutcome::Invalid);
    assert_eq!(parse_text_recovering(&bin_prog, 0, "a", "\n"), None);
    assert_eq!(
        serialize_text(&bin_prog, 0, &RtGrammarVal::Str("a".to_owned())),
        RtGrammarOutcome::Invalid
    );

    // Rich text grammar covering:
    // Rule 0: Ident (Token) = alpha+
    // Rule 1: Num (Token) = digit+
    // Rule 2: TokMix (Token) = alnum space any
    // Rule 3: SepRule (Token) = ","
    // Rule 4: Pair (StructPhrase, fields [1, 2, 3, 4]) = a: Ident b: Num? c: (Ident* sep SepRule) d: (Num+ sep ",") ""
    // Rule 5: AltRec (StructPhrase, fields [5]) = "alt" x: Ident
    // Rule 6: U (Union) = U_inner | Ident   (with cyclic ref back to U to exercise visited!)
    // Rule 7: U_inner (Union) = Pair | AltRec | U
    // Rule 8: LrExpr (StructPhrase, is_lr=true) = (l: LrExpr "+" r: Num) | (n: Num)
    // Rule 9: BinInText (StructBinary) = BytesLit
    // Rule 10: EmptySeqChoice (StructPhrase) = Choice(Seq(), BytesLit)
    // Rule 11: ChoiceRec (StructPhrase, fields [1, 5]) = Choice(a: Ident, x: Ident)
    let exprs = vec![
        RtGExpr::CharClass(RtCharClass::Alpha),    // 0
        RtGExpr::CharClass(RtCharClass::Digit),    // 1
        RtGExpr::CharClass(RtCharClass::Alnum),    // 2
        RtGExpr::CharClass(RtCharClass::Space),    // 3
        RtGExpr::CharClass(RtCharClass::Any),      // 4
        item(None, 0, RtRepeatKind::OneOrMore),    // 5 alpha+
        item(None, 1, RtRepeatKind::OneOrMore),    // 6 digit+
        RtGExpr::Seq { start: 0, len: 3 },         // 7 alnum space any
        RtGExpr::Literal(",".to_owned()),          // 8 ","
        RtGExpr::RuleRef(0),                       // 9 Ident
        RtGExpr::RuleRef(1),                       // 10 Num
        RtGExpr::RuleRef(3),                       // 11 SepRule
        item(Some(1), 9, RtRepeatKind::Once),      // 12 a: Ident
        item(Some(2), 10, RtRepeatKind::Optional), // 13 b: Num?
        RtGExpr::Item {
            capture_sym: Some(3),
            primary: 9,
            repeat: RtRepeatKind::ZeroOrMore,
            sep: Some(11),
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 14 c: Ident* sep SepRule (non-literal sep!)
        RtGExpr::Item {
            capture_sym: Some(4),
            primary: 10,
            repeat: RtRepeatKind::OneOrMore,
            sep: Some(8),
            endian: RtEndian::None,
            length_field_sym: None,
            tagged_field_sym: None,
            tags_start: 0,
            tags_len: 0,
        }, // 15 d: Num+ sep "," (literal sep!)
        RtGExpr::Literal(String::new()),           // 16 "" (empty token)
        item(None, 16, RtRepeatKind::Optional),    // 17 uncaptured optional
        RtGExpr::Seq { start: 3, len: 6 },         // 18 Pair body
        RtGExpr::Literal("alt".to_owned()),        // 19 "alt"
        item(Some(5), 9, RtRepeatKind::Once),      // 20 x: Ident
        RtGExpr::Seq { start: 9, len: 2 },         // 21 AltRec body
        RtGExpr::RuleRef(7),                       // 22 U_inner
        RtGExpr::Choice { start: 11, len: 2 },     // 23 U: U_inner | Ident
        RtGExpr::RuleRef(4),                       // 24 Pair
        RtGExpr::RuleRef(5),                       // 25 AltRec
        RtGExpr::RuleRef(6),                       // 26 U (cycle)
        item(None, 24, RtRepeatKind::Once),        // 27 wrapped RuleRef(Pair)
        RtGExpr::Choice { start: 13, len: 3 },     // 28 U_inner: item(Pair) | AltRec | U
        RtGExpr::RuleRef(8),                       // 29 LrExpr
        RtGExpr::Literal("+".to_owned()),          // 30 "+"
        item(Some(6), 29, RtRepeatKind::Once),     // 31 l: LrExpr
        item(Some(7), 10, RtRepeatKind::Once),     // 32 r: Num
        RtGExpr::Seq { start: 16, len: 3 },        // 33 l + r
        item(Some(8), 10, RtRepeatKind::Once),     // 34 n: Num
        RtGExpr::Choice { start: 19, len: 2 },     // 35 LrExpr body
        RtGExpr::BytesLit(vec![1]),                // 36 BytesLit
        RtGExpr::Seq { start: 0, len: 0 },         // 37 empty Seq
        RtGExpr::Choice { start: 0, len: 0 },      // 38 empty Choice
        RtGExpr::Choice { start: 21, len: 2 },     // 39 Choice(a: Ident, x: Ident)
        item(None, 20, RtRepeatKind::Once),        // 40 item(None, x: Ident)
        RtGExpr::Choice { start: 23, len: 2 },     // 41 Choice(12, 40)
    ];
    let children = vec![
        2, 3, 4, // 0..3: TokMix
        12, 13, 14, 15, 16, 17, // 3..9: Pair
        19, 20, // 9..11: AltRec
        22, 9, // 11..13: U
        27, 25, 26, // 13..16: U_inner
        31, 30, 32, // 16..19: l + r
        33, 34, // 19..21: LrExpr choice
        12, 20, // 21..23: ChoiceRec
        12, 40, // 23..25: ChoiceRec2
    ];
    let rules = vec![
        rule("Ident", RtRuleKind::Token, false, 5, vec![]),
        rule("Num", RtRuleKind::Token, false, 6, vec![]),
        rule("TokMix", RtRuleKind::Token, false, 7, vec![]),
        rule("SepRule", RtRuleKind::Token, false, 8, vec![]),
        rule(
            "Pair",
            RtRuleKind::StructPhrase,
            false,
            18,
            vec![1, 2, 3, 4],
        ),
        rule("AltRec", RtRuleKind::StructPhrase, false, 21, vec![5]),
        rule("U", RtRuleKind::Union, false, 23, vec![]),
        rule("U_inner", RtRuleKind::Union, false, 28, vec![]),
        rule("LrExpr", RtRuleKind::StructPhrase, true, 35, vec![6, 7]),
        rule("BinInText", RtRuleKind::StructBinary, false, 36, vec![]),
        rule("EmptySeq", RtRuleKind::StructPhrase, false, 37, vec![]),
        rule("EmptyChoice", RtRuleKind::StructPhrase, false, 38, vec![]),
        rule("ChoiceRec", RtRuleKind::StructPhrase, false, 41, vec![5]),
        rule("CharRule", RtRuleKind::StructPhrase, false, 0, vec![]),
    ];
    let prog = base_prog(RtGrammarMode::Text, rules, exprs, children, vec![]);

    // Out-of-range rule index.
    assert_eq!(parse_text(&prog, 99, "a"), RtGrammarOutcome::Invalid);
    assert_eq!(parse_text_recovering(&prog, 99, "a", "\n"), None);
    assert_eq!(
        serialize_text(&prog, 99, &RtGrammarVal::Str("a".to_owned())),
        RtGrammarOutcome::Invalid
    );

    // CharClass matches & failures (Alpha, Digit, Alnum, Space, Any, EOF).
    assert!(matches!(
        parse_text(&prog, 2, "a !"),
        RtGrammarOutcome::Ok(_)
    ));
    for bad in ["! !", "a!x", "a ", ""] {
        assert!(matches!(
            parse_text(&prog, 2, bad),
            RtGrammarOutcome::SyntaxError(_)
        ));
    }
    assert!(matches!(
        parse_text(&prog, 0, "1"),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        parse_text(&prog, 1, "a"),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Pair with optional present + multi-sep list, and optional absent (NoneAtom).
    let p1 = parse_text(&prog, 4, " foo 12 a,b 3,4 ");
    let RtGrammarOutcome::Ok(v1) = p1 else {
        assert!(matches!(p1, RtGrammarOutcome::Ok(_)));
        return;
    };
    let s1 = serialize_text(&prog, 4, &v1);
    assert!(matches!(s1, RtGrammarOutcome::Ok(RtGrammarVal::Str(_))));

    let p2 = parse_text(&prog, 4, "foo a 7");
    let RtGrammarOutcome::Ok(v2) = p2 else {
        assert!(matches!(p2, RtGrammarOutcome::Ok(_)));
        return;
    };
    assert!(matches!(
        serialize_text(&prog, 4, &v2),
        RtGrammarOutcome::Ok(RtGrammarVal::Str(_))
    ));
    // Trailing separator fails (`cur != pre_sep_pos`).
    assert!(matches!(
        parse_text(&prog, 4, "foo 3,"),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Union parse & print (Record via nested Union, Str, cyclic miss, non-matching val).
    assert!(matches!(
        parse_text(&prog, 6, " alt hello "),
        RtGrammarOutcome::Ok(RtGrammarVal::Record(_))
    ));
    assert!(matches!(
        parse_text(&prog, 6, "hello"),
        RtGrammarOutcome::Ok(RtGrammarVal::Str(_))
    ));
    let alt_rec = RtGrammarVal::Record(vec![(5, RtGrammarVal::Str("world".to_owned()))]);
    assert_eq!(
        serialize_text(&prog, 6, &alt_rec),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("alt world".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 6, &RtGrammarVal::Str("tok".to_owned())),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("tok".to_owned()))
    );
    assert_eq!(
        serialize_text(
            &prog,
            6,
            &RtGrammarVal::Record(vec![(99, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 6, &RtGrammarVal::Int(1)),
        RtGrammarOutcome::Invalid
    );

    // Left-recursive rule: seed + grow + unseeded failure.
    assert!(matches!(
        parse_text(&prog, 8, "1 + 2 + 3"),
        RtGrammarOutcome::Ok(_)
    ));
    assert!(matches!(
        parse_text(&prog, 8, "nope"),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Binary/EmptySeq/EmptyChoice/ChoiceRec/CharClass print & parse edge cases.
    assert!(matches!(
        parse_text(&prog, 9, "x"),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert_eq!(
        serialize_text(&prog, 9, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert!(matches!(parse_text(&prog, 10, ""), RtGrammarOutcome::Ok(_)));
    assert!(matches!(
        parse_text(&prog, 11, ""),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert_eq!(
        serialize_text(&prog, 11, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 12, &alt_rec),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("world".to_owned()))
    );
    // Fallback to first choice arm for non-matching record or non-record.
    assert_eq!(
        serialize_text(
            &prog,
            12,
            &RtGrammarVal::Record(vec![(99, RtGrammarVal::Int(0))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 12, &RtGrammarVal::Int(0)),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 13, &RtGrammarVal::Str("z".to_owned())),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("z".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 13, &RtGrammarVal::Int(0)),
        RtGrammarOutcome::Invalid
    );
    // Token print with non-Str, Pair print with bad OneOrMore empty/non-list, missing field.
    assert_eq!(
        serialize_text(&prog, 0, &RtGrammarVal::Int(1)),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 4, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(
            &prog,
            4,
            &RtGrammarVal::Record(vec![
                (1, RtGrammarVal::Str("a".to_owned())),
                (2, RtGrammarVal::NoneAtom),
                (3, RtGrammarVal::Int(0)),
                (4, RtGrammarVal::List(vec![])),
            ])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(
            &prog,
            4,
            &RtGrammarVal::Record(vec![
                (1, RtGrammarVal::Str("a".to_owned())),
                (2, RtGrammarVal::NoneAtom),
                (3, RtGrammarVal::List(vec![])),
                (4, RtGrammarVal::List(vec![])),
            ])
        ),
        RtGrammarOutcome::Invalid
    );

    // parse_text_recovering: empty delim, empty input, trailing delim, multi-record.
    assert_eq!(
        parse_text_recovering(&prog, 0, "abc", "").map(|v| v.len()),
        Some(1)
    );
    assert_eq!(
        parse_text_recovering(&prog, 0, "\n", "\n").map(|v| v.len()),
        Some(0)
    );
    assert_eq!(
        parse_text_recovering(&prog, 0, "a\n1\nb\n", "\n").map(|v| v.len()),
        Some(3)
    );

    // Exhaustive ZUG1 prefix truncation sweep to hit every `?` early-return in decode.rs.
    let mut full_blob_prog = prog.clone();
    full_blob_prog.tags = vec![1, -2];
    full_blob_prog.exprs.push(RtGExpr::Scalar(RtScalarType::U8));
    let full_blob = encode_zug1(&full_blob_prog);
    assert!(decode_zug1(&full_blob).is_some());
    for cut in 0..full_blob.len() {
        assert!(decode_zug1(&full_blob[..cut]).is_none());
    }

    // Extra parse_step.rs branches:
    // - RtCharClass::Any failing at EOF -> expected "any"
    // - ZeroOrMore sep matched then next item fails -> rollback to pre_sep_pos
    // - Token rule referencing Union + StructBinary + repeated item with ph == false
    let mut p_extra = prog;
    let any_e = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::CharClass(RtCharClass::Any));
    let any_rule = p_extra.rules.len() as u32;
    p_extra
        .rules
        .push(rule("AnyChar", RtRuleKind::Token, false, any_e, vec![]));
    assert!(matches!(
        parse_text(&p_extra, any_rule, ""),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // ZeroOrMore separated list `c: Ident* sep SepRule` where sep `,` matches then `7` fails
    assert!(matches!(
        parse_text(&p_extra, 4, "foo a, 7"),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Token calling Union (prev_phrase = false) and StructBinary
    let ref_u = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::RuleRef(6));
    let tok_u = p_extra.rules.len() as u32;
    p_extra
        .rules
        .push(rule("TokU", RtRuleKind::Token, false, ref_u, vec![]));
    assert!(matches!(
        parse_text(&p_extra, tok_u, "abc"),
        RtGrammarOutcome::Ok(_)
    ));

    let ref_bin = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::RuleRef(9));
    let tok_bin = p_extra.rules.len() as u32;
    p_extra
        .rules
        .push(rule("TokBin", RtRuleKind::Token, false, ref_bin, vec![]));
    assert!(matches!(
        parse_text(&p_extra, tok_bin, "x"),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // Left-recursive Token rule (L294) & left-recursive Union rule (L295)
    let lr_tok_r = p_extra.rules.len() as u32;
    let lr_tok_ref = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::RuleRef(lr_tok_r));
    let lit_x = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Literal("x".to_owned()));
    let c_seq = p_extra.children.len() as u32;
    p_extra.children.extend([lr_tok_ref, lit_x]);
    let seq_lr = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Seq {
        start: c_seq,
        len: 2,
    });
    let c_ch = p_extra.children.len() as u32;
    p_extra.children.extend([seq_lr, lit_x]);
    let ch_lr = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Choice {
        start: c_ch,
        len: 2,
    });
    p_extra
        .rules
        .push(rule("LrTok", RtRuleKind::Token, true, ch_lr, vec![]));
    assert!(matches!(
        parse_text(&p_extra, lr_tok_r, "xx"),
        RtGrammarOutcome::Ok(_)
    ));

    let lr_uni_r = p_extra.rules.len() as u32;
    let lr_uni_ref = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::RuleRef(lr_uni_r));
    let c_useq = p_extra.children.len() as u32;
    p_extra.children.extend([lr_uni_ref, lit_x]);
    let useq = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Seq {
        start: c_useq,
        len: 2,
    });
    let c_uch = p_extra.children.len() as u32;
    p_extra.children.extend([useq, lit_x]);
    let uch = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Choice {
        start: c_uch,
        len: 2,
    });
    p_extra
        .rules
        .push(rule("LrUni", RtRuleKind::Union, true, uch, vec![]));
    assert!(matches!(
        parse_text(&p_extra, lr_uni_r, "xx"),
        RtGrammarOutcome::Ok(_)
    ));

    // ZeroOrMore of nullable Choice("x" | "") -> 1st consumes "x", 2nd hits m.end <= st.cur with !vals.is_empty() (L404)!
    // And StructPhrase with unseparated ZeroOrMore (ph == true, L420)!
    let lit_emp = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Literal(String::new()));
    let c_nc = p_extra.children.len() as u32;
    p_extra.children.extend([lit_x, lit_emp]);
    let nc = p_extra.exprs.len() as u32;
    p_extra.exprs.push(RtGExpr::Choice {
        start: c_nc,
        len: 2,
    });
    let many_nc = p_extra.exprs.len() as u32;
    p_extra.exprs.push(item(None, nc, RtRepeatKind::ZeroOrMore));
    let phrase_many_r = p_extra.rules.len() as u32;
    p_extra.rules.push(rule(
        "PhraseManyNull",
        RtRuleKind::StructPhrase,
        false,
        many_nc,
        vec![],
    ));
    assert!(matches!(
        parse_text(&p_extra, phrase_many_r, "x x"),
        RtGrammarOutcome::Ok(_)
    ));
}

#[test]
fn cov_bitfield_decode_parse_print_and_error_paths() {
    // 1. ZUG1 tag 8 encode/decode round-trip (MSB + LSB + Bool + Signed + Unsigned + 64-bit).
    let bf_exprs = vec![
        RtGExpr::BitField {
            capture_sym: Some(1),
            scalar: RtScalarType::U8,
            bits: 4,
            lsb: false,
        },
        RtGExpr::BitField {
            capture_sym: Some(2),
            scalar: RtScalarType::I8,
            bits: 4,
            lsb: false,
        },
        RtGExpr::BitField {
            capture_sym: Some(3),
            scalar: RtScalarType::Bool,
            bits: 1,
            lsb: true,
        },
        RtGExpr::BitField {
            capture_sym: Some(4),
            scalar: RtScalarType::U8,
            bits: 7,
            lsb: true,
        },
        RtGExpr::BitField {
            capture_sym: Some(5),
            scalar: RtScalarType::I64,
            bits: 64,
            lsb: false,
        },
        RtGExpr::Seq { start: 0, len: 5 },
    ];
    let prog = base_prog(
        RtGrammarMode::Binary,
        vec![rule(
            "Bf",
            RtRuleKind::StructBinary,
            false,
            5,
            vec![1, 2, 3, 4, 5],
        )],
        bf_exprs,
        vec![0, 1, 2, 3, 4],
        vec![],
    );
    let blob = encode_zug1(&prog);
    assert_eq!(decode_zug1(&blob), Some(prog.clone()));

    // Round-trip: nibble(0xA)=10, signed4(-3 => 0b1101) => byte 0 = 0xAD;
    // lsb bool(true) + lsb 7-bit(0x55) => byte 1 = (0x55 << 1) | 1 = 0xAB;
    // 64-bit signed (-42).
    let sample = RtGrammarVal::Record(vec![
        (1, RtGrammarVal::Int(10)),
        (2, RtGrammarVal::Int(-3)),
        (3, RtGrammarVal::Bool(true)),
        (4, RtGrammarVal::Int(0x55)),
        (5, RtGrammarVal::Int(-42)),
    ]);
    let ser_bf = serialize_bytes(&prog, 0, &sample);
    let wire = match &ser_bf {
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(w)) => w.clone(),
        other => {
            assert!(
                matches!(other, RtGrammarOutcome::Ok(RtGrammarVal::Bytes(_))),
                "valid bitfield struct prints: {other:?}"
            );
            Vec::new()
        }
    };
    assert_eq!(wire[0], 0xAD);
    assert_eq!(wire[1], 0xAB);
    assert_eq!(&wire[2..10], (-42i64).to_be_bytes());
    let parsed = match parse_bytes(&prog, 0, &wire) {
        RtGrammarOutcome::Ok(v) => v,
        other => {
            assert!(
                matches!(other, RtGrammarOutcome::Ok(_)),
                "expected bitfield parse ok: {other:?}"
            );
            RtGrammarVal::NoneAtom
        }
    };
    assert_eq!(parsed, sample);

    // 2. Truncated input fails closed.
    assert!(matches!(
        parse_bytes(&prog, 0, &wire[..3]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    // 3. Out-of-range & wrong-kind encode fail closed (Bool/signed/unsigned/float/missing field/no capture).
    for bad_fields in [
        vec![
            (1, RtGrammarVal::Int(-1)),
            (2, RtGrammarVal::Int(0)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Int(16)),
            (2, RtGrammarVal::Int(0)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Bool(true)),
            (2, RtGrammarVal::Int(0)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Int(1)),
            (2, RtGrammarVal::Int(-9)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Int(1)),
            (2, RtGrammarVal::Int(8)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Int(1)),
            (2, RtGrammarVal::Bool(false)),
            (3, RtGrammarVal::Bool(false)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![
            (1, RtGrammarVal::Int(1)),
            (2, RtGrammarVal::Int(0)),
            (3, RtGrammarVal::Int(1)),
            (4, RtGrammarVal::Int(0)),
            (5, RtGrammarVal::Int(0)),
        ],
        vec![(1, RtGrammarVal::Int(1))],
    ] {
        assert!(matches!(
            serialize_bytes(&prog, 0, &RtGrammarVal::Record(bad_fields)),
            RtGrammarOutcome::Invalid
        ));
    }

    // 4. Invalid bit widths (0 / 65), float scalar, u64 overflow (> i64::MAX), no-capture, and misaligned non-bitfield.
    for (expr, bytes_in) in [
        (
            RtGExpr::BitField {
                capture_sym: Some(1),
                scalar: RtScalarType::U8,
                bits: 0,
                lsb: false,
            },
            vec![0u8],
        ),
        (
            RtGExpr::BitField {
                capture_sym: Some(1),
                scalar: RtScalarType::U64,
                bits: 65,
                lsb: false,
            },
            vec![0u8; 16],
        ),
        (
            RtGExpr::BitField {
                capture_sym: Some(1),
                scalar: RtScalarType::F32,
                bits: 8,
                lsb: false,
            },
            vec![0u8],
        ),
        (
            RtGExpr::BitField {
                capture_sym: Some(1),
                scalar: RtScalarType::U64,
                bits: 64,
                lsb: false,
            },
            vec![0xFFu8; 8],
        ),
        (
            RtGExpr::BitField {
                capture_sym: None,
                scalar: RtScalarType::U8,
                bits: 8,
                lsb: false,
            },
            vec![0u8],
        ),
    ] {
        let p = base_prog(
            RtGrammarMode::Binary,
            vec![rule("Bad", RtRuleKind::StructBinary, false, 0, vec![1])],
            vec![expr],
            vec![],
            vec![],
        );
        let dummy = RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(0))]);
        if matches!(
            p.exprs[0],
            RtGExpr::BitField {
                capture_sym: None,
                ..
            }
        ) {
            assert!(matches!(
                parse_bytes(&p, 0, &bytes_in),
                RtGrammarOutcome::Ok(_)
            ));
            assert!(matches!(
                serialize_bytes(&p, 0, &dummy),
                RtGrammarOutcome::Invalid
            ));
        } else {
            assert!(matches!(
                parse_bytes(&p, 0, &bytes_in),
                RtGrammarOutcome::SyntaxError(_)
            ));
            if !matches!(
                p.exprs[0],
                RtGExpr::BitField {
                    scalar: RtScalarType::U64,
                    bits: 64,
                    ..
                }
            ) {
                assert!(matches!(
                    serialize_bytes(&p, 0, &dummy),
                    RtGrammarOutcome::Invalid
                ));
            }
        }
    }

    // 5. Misaligned non-bitfield item after a 3-bit bitfield fails closed on both parse & print.
    let mis = base_prog(
        RtGrammarMode::Binary,
        vec![rule("Mis", RtRuleKind::StructBinary, false, 3, vec![1, 2])],
        vec![
            RtGExpr::BitField {
                capture_sym: Some(1),
                scalar: RtScalarType::U8,
                bits: 3,
                lsb: false,
            },
            RtGExpr::Scalar(RtScalarType::U8),
            item(Some(2), 1, RtRepeatKind::Once),
            RtGExpr::Seq { start: 0, len: 2 },
        ],
        vec![0, 2],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&mis, 0, &[0xFF, 0xFF]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        serialize_bytes(
            &mis,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1)), (2, RtGrammarVal::Int(2)),])
        ),
        RtGrammarOutcome::Invalid
    ));

    // 6. Unclosed trailing bitfield (5 bits != byte boundary) fails closed on parse & print.
    let unclosed = base_prog(
        RtGrammarMode::Binary,
        vec![rule("Unc", RtRuleKind::StructBinary, false, 0, vec![1])],
        vec![RtGExpr::BitField {
            capture_sym: Some(1),
            scalar: RtScalarType::U8,
            bits: 5,
            lsb: false,
        }],
        vec![],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&unclosed, 0, &[0xFF]),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        serialize_bytes(
            &unclosed,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    ));

    // 7. ZUG1 corrupt tag-8 bitfield decode fails closed (bad scalar / bits=0 / bits=65 / bad lsb flag).
    let single_bf = base_prog(
        RtGrammarMode::Binary,
        vec![rule("A", RtRuleKind::StructBinary, false, 0, vec![1])],
        vec![RtGExpr::BitField {
            capture_sym: Some(1),
            scalar: RtScalarType::U8,
            bits: 8,
            lsb: false,
        }],
        vec![],
        vec![],
    );
    let b = encode_zug1(&single_bf);
    // Trailing 8 bytes are empty children_len (u32) + tags_len (u32).
    let expr_end = b.len() - 8;
    for (idx, bad_val) in [
        (expr_end - 3, 99u8),
        (expr_end - 2, 0u8),
        (expr_end - 2, 65u8),
        (expr_end - 1, 2u8),
    ] {
        let mut corrupt = b.clone();
        corrupt[idx] = bad_val;
        assert!(decode_zug1(&corrupt).is_none());
    }
    assert!(decode_zug1(&b[..expr_end - 1]).is_none());

    // 8. Text parser/printer reject BitField cleanly without panicking.
    let txt_bf = base_prog(
        RtGrammarMode::Text,
        vec![rule("T", RtRuleKind::StructPhrase, false, 0, vec![1])],
        vec![RtGExpr::BitField {
            capture_sym: Some(1),
            scalar: RtScalarType::U8,
            bits: 4,
            lsb: false,
        }],
        vec![],
        vec![],
    );
    assert!(matches!(
        parse_text(&txt_bf, 0, "a"),
        RtGrammarOutcome::SyntaxError(_)
    ));
    assert!(matches!(
        serialize_text(
            &txt_bf,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    ));
}

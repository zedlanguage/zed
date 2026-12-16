//! Regression tests for BUG-01: `struct ... grammar` `serialize_text` choice selection
//! must accurately match all `RtGrammarVal` variants and fail closed when no alternative matches.

#![forbid(unsafe_code)]

use zed_rt::user_grammar_rt::{parse_text, serialize_text};
use zed_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarRule, RtGrammarVal, RtRepeatKind, RtRuleKind,
};

fn item(capture_sym: Option<u32>, primary: u32) -> RtGExpr {
    RtGExpr::Item {
        capture_sym,
        primary,
        repeat: RtRepeatKind::Once,
        sep: None,
        endian: RtEndian::None,
        length_field_sym: None,
        tagged_field_sym: None,
        tags_start: 0,
        tags_len: 0,
    }
}

fn rule(name: &str, kind: RtRuleKind, root_expr: u32, field_syms: Vec<u32>) -> RtGrammarRule {
    RtGrammarRule {
        name: name.to_owned(),
        kind,
        is_lr: false,
        root_expr,
        field_syms,
    }
}

fn build_choice_test_program() -> RtGrammarProgram {
    let exprs = vec![
        RtGExpr::Literal("x".to_owned()),       // 0
        RtGExpr::Literal("y".to_owned()),       // 1
        RtGExpr::Choice { start: 0, len: 2 },   // 2: ("x" | "y")
        item(Some(1), 2),                       // 3: b: ("x" | "y")
        RtGExpr::Literal("a".to_owned()),       // 4
        RtGExpr::Literal("b".to_owned()),       // 5
        RtGExpr::Literal("c".to_owned()),       // 6
        RtGExpr::Choice { start: 2, len: 2 },   // 7: ("b" | "c")
        RtGExpr::Choice { start: 4, len: 2 },   // 8: ("a" | ("b" | "c"))
        item(Some(1), 8),                       // 9: b: ("a" | ("b" | "c"))
        RtGExpr::Literal("foo".to_owned()),     // 10
        RtGExpr::Literal("bar".to_owned()),     // 11
        RtGExpr::Seq { start: 6, len: 2 },      // 12: ("foo" "bar")
        RtGExpr::Literal("baz".to_owned()),     // 13
        item(None, 13),                         // 14: uncaptured "baz"
        RtGExpr::Literal("qux".to_owned()),     // 15
        RtGExpr::Seq { start: 8, len: 2 },      // 16: ("baz" "qux")
        RtGExpr::Seq { start: 10, len: 1 },     // 17: nested Seq([Seq(["foo","bar"])])
        RtGExpr::Choice { start: 11, len: 2 },  // 18: (("foo" "bar") | ("baz" "qux"))
        item(Some(1), 18),                      // 19
        RtGExpr::CharClass(RtCharClass::Alpha), // 20
        RtGExpr::CharClass(RtCharClass::Digit), // 21
        RtGExpr::CharClass(RtCharClass::Space), // 22
        RtGExpr::CharClass(RtCharClass::Alnum), // 23
        RtGExpr::CharClass(RtCharClass::Any),   // 24
        RtGExpr::Choice { start: 13, len: 3 },  // 25: (alpha | digit | space)
        item(Some(1), 25),                      // 26
        RtGExpr::Choice { start: 16, len: 2 },  // 27: (alnum | any)
        item(Some(1), 27),                      // 28
        RtGExpr::RuleRef(6),                    // 29: TokenNum (`0` | `1`)
        RtGExpr::RuleRef(7),                    // 30: TokenAlpha (`a` | `b` | `c`)
        RtGExpr::Choice { start: 18, len: 2 },  // 31: (TokenNum | TokenAlpha)
        item(Some(1), 31),                      // 32
        RtGExpr::Literal("0".to_owned()),       // 33
        RtGExpr::Literal("1".to_owned()),       // 34
        RtGExpr::Choice { start: 20, len: 2 },  // 35: TokenNum root
        item(Some(2), 4),                       // 36: x: "a" (RecA)
        item(Some(3), 5),                       // 37: y: "b" (RecB)
        RtGExpr::RuleRef(8),                    // 38: StructPhrase RecA
        RtGExpr::RuleRef(9),                    // 39: StructPhrase RecB
        RtGExpr::Choice { start: 22, len: 2 },  // 40: Union RecAB
        RtGExpr::RuleRef(10),                   // 41: Union RecAB
        item(None, 38),                         // 42: uncaptured RuleRef(RecA)
        RtGExpr::Choice { start: 24, len: 2 },  // 43: Choice([uncaptured RecA, Union RecAB])
        RtGExpr::Choice { start: 26, len: 2 },  // 44: Nested record Choice
        RtGExpr::RuleRef(11),                   // 45: StructBinary (rejected in text choice)
        RtGExpr::Choice { start: 28, len: 3 },  // 46: Mixed Choice([Binary, Token, RecB])
        RtGExpr::Seq { start: 31, len: 2 },     // 47: Non-literal Seq (Token + Literal)
        RtGExpr::Choice { start: 33, len: 2 },  // 48: Choice([non-lit Seq, "y"])
        item(Some(1), 48),                      // 49
    ];
    let children = vec![
        0, 1, // 0..2
        5, 6, // 2..4
        4, 7, // 4..6
        10, 11, // 6..8
        14, 15, // 8..10
        12, // 10..11
        17, 16, // 11..13
        20, 21, 22, // 13..16
        23, 24, // 16..18
        29, 30, // 18..20
        33, 34, // 20..22
        38, 39, // 22..24
        42, 41, // 24..26
        36, 43, // 26..28
        45, 29, 39, // 28..31
        29, 10, // 31..33
        47, 1, // 33..35
    ];
    let rules = vec![
        rule("xy", RtRuleKind::StructPhrase, 3, vec![1]),
        rule("nested", RtRuleKind::StructPhrase, 9, vec![1]),
        rule("seq_choice", RtRuleKind::StructPhrase, 19, vec![1]),
        rule("cc1", RtRuleKind::StructPhrase, 26, vec![1]),
        rule("cc2", RtRuleKind::StructPhrase, 28, vec![1]),
        rule("tok_choice", RtRuleKind::StructPhrase, 32, vec![1]),
        rule("tok_num", RtRuleKind::Token, 35, vec![]),
        rule("tok_alpha", RtRuleKind::Token, 8, vec![]),
        rule("rec_a", RtRuleKind::StructPhrase, 36, vec![2]),
        rule("rec_b", RtRuleKind::StructPhrase, 37, vec![3]),
        rule("union_ab", RtRuleKind::Union, 40, vec![]),
        rule("bin_a", RtRuleKind::StructBinary, 36, vec![2]),
        rule("rec_choice", RtRuleKind::StructPhrase, 44, vec![2, 3]),
        rule("mixed_choice", RtRuleKind::StructPhrase, 46, vec![3]),
        rule("nonlit_seq", RtRuleKind::StructPhrase, 49, vec![1]),
    ];
    RtGrammarProgram {
        mode: RtGrammarMode::Text,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
        rules,
        exprs,
        children,
        tags: vec![],
    }
}

fn field_b(v: RtGrammarVal) -> RtGrammarVal {
    RtGrammarVal::Record(vec![(1, v)])
}

#[test]
fn bug01_choice_literal_nested_seq_roundtrip_and_fail_closed() {
    let prog = build_choice_test_program();

    // Direct BUG-01 repro: `b: ("x" | "y")` must round-trip BOTH "x" and "y".
    for tok in ["x", "y"] {
        let val = field_b(RtGrammarVal::Str(tok.to_owned()));
        assert_eq!(parse_text(&prog, 0, tok), RtGrammarOutcome::Ok(val.clone()));
        assert_eq!(
            serialize_text(&prog, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(tok.to_owned()))
        );
    }
    // Unmatched string or wrong value variant must fail closed (Invalid), never emit "x".
    assert_eq!(
        serialize_text(&prog, 0, &field_b(RtGrammarVal::Str("z".to_owned()))),
        RtGrammarOutcome::Invalid
    );
    for bad in [
        RtGrammarVal::Int(1),
        RtGrammarVal::Bool(true),
        RtGrammarVal::F64(1.0),
        RtGrammarVal::Bytes(vec![1]),
        RtGrammarVal::NoneAtom,
        RtGrammarVal::List(vec![]),
    ] {
        assert_eq!(
            serialize_text(&prog, 0, &field_b(bad)),
            RtGrammarOutcome::Invalid
        );
    }

    // Nested choices: `b: ("a" | ("b" | "c"))`.
    for tok in ["a", "b", "c"] {
        assert_eq!(
            serialize_text(&prog, 1, &field_b(RtGrammarVal::Str(tok.to_owned()))),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(tok.to_owned()))
        );
    }
    assert_eq!(
        serialize_text(&prog, 1, &field_b(RtGrammarVal::Str("d".to_owned()))),
        RtGrammarOutcome::Invalid
    );

    // Literal-sequence choices: `b: (("foo" "bar") | ("baz" "qux"))`.
    assert_eq!(
        serialize_text(&prog, 2, &field_b(RtGrammarVal::Str("foo bar".to_owned()))),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("foo bar".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 2, &field_b(RtGrammarVal::Str("baz qux".to_owned()))),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("baz qux".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 2, &field_b(RtGrammarVal::Str("foo baz".to_owned()))),
        RtGrammarOutcome::Invalid
    );

    // Non-literal seq alternative skipped cleanly in favor of matching "y".
    assert_eq!(
        serialize_text(&prog, 14, &field_b(RtGrammarVal::Str("y".to_owned()))),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("y".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 14, &field_b(RtGrammarVal::Str("0 foo".to_owned()))),
        RtGrammarOutcome::Invalid
    );
}

#[test]
fn bug01_choice_charclass_token_and_record_rule_refs() {
    let prog = build_choice_test_program();

    // CharClass choice: (Alpha | Digit | Space) and (Alnum | Any).
    for ch in ["k", "7", " "] {
        assert_eq!(
            serialize_text(&prog, 3, &field_b(RtGrammarVal::Str(ch.to_owned()))),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(ch.to_owned()))
        );
    }
    assert_eq!(
        serialize_text(&prog, 3, &field_b(RtGrammarVal::Str("!".to_owned()))),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_text(&prog, 3, &field_b(RtGrammarVal::Str("ab".to_owned()))),
        RtGrammarOutcome::Invalid
    );
    for ch in ["9", "!"] {
        assert_eq!(
            serialize_text(&prog, 4, &field_b(RtGrammarVal::Str(ch.to_owned()))),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(ch.to_owned()))
        );
    }

    // Token RuleRef choice: (TokenNum | TokenAlpha).
    for tok in ["0", "1", "a", "b", "c"] {
        assert_eq!(
            serialize_text(&prog, 5, &field_b(RtGrammarVal::Str(tok.to_owned()))),
            RtGrammarOutcome::Ok(RtGrammarVal::Str(tok.to_owned()))
        );
    }
    assert_eq!(
        serialize_text(&prog, 5, &field_b(RtGrammarVal::Str("9".to_owned()))),
        RtGrammarOutcome::Invalid
    );

    // Nested record Choice with uncaptured StructPhrase + Union RuleRefs.
    let rec_a = RtGrammarVal::Record(vec![(2, RtGrammarVal::Str("a".to_owned()))]);
    let rec_b = RtGrammarVal::Record(vec![(3, RtGrammarVal::Str("b".to_owned()))]);
    let rec_bad = RtGrammarVal::Record(vec![(99, RtGrammarVal::Str("z".to_owned()))]);
    assert_eq!(
        serialize_text(&prog, 12, &rec_a),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("a".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 12, &rec_b),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("b".to_owned()))
    );
    assert_eq!(
        serialize_text(&prog, 12, &rec_bad),
        RtGrammarOutcome::Invalid
    );

    // Mixed Choice([StructBinary, Token, StructPhrase RecB]) skips Binary & Token for Record.
    assert_eq!(
        serialize_text(&prog, 13, &rec_b),
        RtGrammarOutcome::Ok(RtGrammarVal::Str("b".to_owned()))
    );
    assert_eq!(serialize_text(&prog, 13, &rec_a), RtGrammarOutcome::Invalid);
}

//! Regressions for `R7-R3-U3` (`zed-syntax::user_grammar::verify_disjoint` + `verify_sets`):
//! - Probes 2A & 2B: nullable leading items before left-recursive calls fail closed.
//! - G1 (`N2`, `N3`, `N7`, `N9`, `N10`, `L5`, `N1b`): iterative cross-rule `FOLLOW` sets
//!   enforce emission-disjointness on optional/repeated items and empty-capable choices.
//! - Preserves valid grammars (including `Wrap` `A* B`, separated lists, and `Token` pairs).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_syntax::user_grammar::{
    CompiledUserGrammar, GrammarVerifyError, documents_equal, parse_user_grammar_spec,
    verify_user_grammar,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_overlapping(src: &str, label: &str) -> TestRes {
    let spec = parse_user_grammar_spec(src)?;
    let res = verify_user_grammar(&spec);
    assert!(
        matches!(res, Err(GrammarVerifyError::OverlappingChoice { .. })),
        "{label}: expected OverlappingChoice, got {res:?}"
    );
    Ok(())
}

#[test]
fn u3_o_r3_02_nullable_prefix_before_lr_probes_2a_and_2b_rejected() -> TestRes {
    // Probe 2A (`is_lr_delimited`): nullable `"~"?` before `E` in `Add`.
    assert_overlapping(
        r#"
        type Num = Utf8String matching grammar { digit+ };
        struct Add grammar { p: "~"? a: E "*" b: Num }
        struct Base grammar { n: Num }
        type E = Add | Base;
        struct ArmA grammar { e: E ";" }
        struct ArmB grammar { e: E "*" n: Num ";" }
        struct Root grammar { a: ArmA | b: ArmB with alt(w) }
        "#,
        "Probe 2A",
    )?;

    // Probe 2B (`alts_disjoint`): nullable `"~"?` before `E` shadows `A2`.
    assert_overlapping(
        r#"
        type Num = Utf8String matching grammar { digit+ };
        struct A1 grammar { p: "~"? l: E "+" r: Num }
        struct A2 grammar { l: E "+" r: Num }
        struct Base grammar { n: Num }
        type E = A1 | A2 | Base;
        "#,
        "Probe 2B",
    )?;

    // Probe 2D (`CharClass::Space` in `is_prefix_free` under `ws == true`).
    assert_overlapping(
        r#"
        struct Inner grammar { s: space x: int }
        struct ArmA grammar { p: Inner ":" }
        struct ArmB grammar { p: Inner ";" }
        struct Root grammar { a: ArmA | b: ArmB with alt(b_arm) }
        "#,
        "CharClass::Space non-prefix-free",
    )?;
    Ok(())
}

const G1_FOLLOW_CASES: &[(&str, &str)] = &[
    (
        "N2: optional B? followed by B",
        r#"
        type B = Utf8String matching grammar { "b" };
        struct S grammar { "a" t: B? u: B }
        "#,
    ),
    (
        "N3: ZeroOrMore B* followed by B",
        r#"
        type B = Utf8String matching grammar { "b" };
        struct S grammar { xs: B* u: B }
        "#,
    ),
    (
        "N7: optional int? followed by int",
        r#"struct S grammar { "v" a: int? b: int }"#,
    ),
    (
        "N9: DoubleGap Comma? followed by Comma*",
        r#"
        type Comma = Utf8String matching grammar { "," };
        struct DoubleGap grammar { a: int gap1: Comma? gap2: Comma* b: int }
        "#,
    ),
    (
        "N10: Pair opt: W? followed by xs: W+",
        r#"
        type W = Utf8String matching grammar { alpha+ };
        struct Pair grammar { a: W ":" b: int opt: W? xs: W+ }
        "#,
    ),
    (
        "L5: cross-rule FOLLOW clash into Base optional tail",
        r#"
        type N = Utf8String matching grammar { digit+ };
        type B = Utf8String matching grammar { "b" };
        struct Add grammar { l: E "+" r: N }
        struct Base grammar { n: N t: B? }
        type E = Add | Base;
        struct Root grammar { e: E "b" ":" }
        "#,
    ),
    (
        "N1b: empty-capable later choice alternative clashes with FOLLOW(Head)",
        r#"
        type B = Utf8String matching grammar { "b" };
        struct K grammar { "k" x: int }
        struct O grammar { y: B? }
        type Head = K | O;
        struct S grammar { h: Head "k" n: int }
        "#,
    ),
    (
        "Separated ZeroOrMore with overlapping separator and continuation",
        r#"
        type W = Utf8String matching grammar { alpha+ };
        struct S grammar { xs: W* sep "," "," tail: int }
        "#,
    ),
    (
        "Token-internal optional clash propagates within Token rules",
        r#"
        type Sub = Utf8String matching grammar { "a"? };
        type Bad = Utf8String matching grammar { Sub "a" };
        "#,
    ),
    (
        "Unbalanced recursive Wrap with identical closing delimiter rejected",
        r#"
        struct A grammar { "(" e: Exp "+" }
        struct B grammar { "(" e: Exp "+" }
        struct Wrap grammar { xs: A* b: B }
        struct Zero grammar { "0" }
        type Exp = Wrap | Zero;
        "#,
    ),
    (
        "Nullable intermediate tail between repeat and clashing follower rejected",
        r#"
        struct A grammar { "(" x: int "+" }
        struct C grammar { "(" x: int "-" }
        struct S grammar { xs: A* c: C? a: A }
        "#,
    ),
    (
        "Nullable Token followed by overlapping literal in StructPhrase rejected",
        r#"
        type OptB = Utf8String matching grammar { "b"? };
        struct S grammar { "a" t: OptB "b" }
        "#,
    ),
    (
        "Whitespace-consuming Token followed by overlapping literal in StructPhrase rejected",
        r#"
        type WsTok = Utf8String matching grammar { (alpha | space)+ };
        struct S grammar { t: WsTok "a" }
        "#,
    ),
];

#[test]
fn u3_g1_optional_repeat_and_empty_choice_follow_clashes_rejected() -> TestRes {
    for &(label, src) in G1_FOLLOW_CASES {
        assert_overlapping(src, label)?;
    }
    Ok(())
}

#[test]
fn u3_valid_disjoint_repeats_tokens_and_balanced_wrap_roundtrip() -> TestRes {
    // 1. Separated OneOrMore `int+ sep ","` followed by `int` (separator `,` != `int`) is disjoint.
    let sep_src = r#"
        struct Row grammar { xs: int+ sep "," tail: int }
    "#;
    let g_sep = CompiledUserGrammar::compile(&parse_user_grammar_spec(sep_src)?)?;
    for input in ["1, 2 3", "9 4"] {
        let doc = g_sep.parse_text("Row", input)?;
        let out = g_sep.serialize_text(&doc)?;
        assert!(documents_equal(&doc, &g_sep.parse_text("Row", &out)?));
    }

    // 2. Adjacent Token rules with internal repetition stay accepted (whitespace-delimited).
    let tok_src = r#"
        type Ident = Utf8String matching grammar { alpha (alpha | digit)* };
        struct Pair grammar { a: Ident b: Ident }
    "#;
    let g_tok = CompiledUserGrammar::compile(&parse_user_grammar_spec(tok_src)?)?;
    let doc = g_tok.parse_text("Pair", "foo1 bar2")?;
    let out = g_tok.serialize_text(&doc)?;
    assert!(documents_equal(&doc, &g_tok.parse_text("Pair", &out)?));

    // 3. Repeat item disambiguated by prefix shape (`"a" int` vs `"ab" int` or `A* B`).
    let pref_src = r#"
        struct A grammar { "(" x: int "+" }
        struct B grammar { "(" x: int "-" }
        struct S grammar { xs: A* b: B }
    "#;
    let g_pref = CompiledUserGrammar::compile(&parse_user_grammar_spec(pref_src)?)?;
    for input in ["(1-)", "(1+)(2-)"].iter().map(|s| s.replace(')', "")) {
        let doc = g_pref.parse_text("S", &input)?;
        let out = g_pref.serialize_text(&doc)?;
        assert!(documents_equal(&doc, &g_pref.parse_text("S", &out)?));
    }
    // 4. Space-matching optional Token followed by disjoint delimiter stays accepted.
    let sp_src = r#"
        type W = Utf8String matching grammar { alnum+ };
        type Sp = Utf8String matching grammar { space+ };
        type Ch = Utf8String matching grammar { any };
        struct AllText grammar { ("a" x: int b: bool) | ("ab" y: W s: Sp? ":" c: Ch with alt(w)) }
    "#;
    let g_sp = CompiledUserGrammar::compile(&parse_user_grammar_spec(sp_src)?)?;
    let doc_sp = g_sp.parse_text("AllText", "ab foo9 : X")?;
    let out_sp = g_sp.serialize_text(&doc_sp)?;
    assert!(documents_equal(
        &doc_sp,
        &g_sp.parse_text("AllText", &out_sp)?
    ));
    Ok(())
}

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
    // 4. Delimited space-containing and `any`-containing Tokens remain accepted & round-trip even on `" "`.
    let sp_src = r#"
        type W = Utf8String matching grammar { alnum+ };
        type Sp = Utf8String matching grammar { "[" space+ "]" };
        type Ch = Utf8String matching grammar { "'" any "'" };
        struct AllText grammar { ("a" x: int b: bool) | ("ab" y: W s: Sp? ":" c: Ch with alt(w)) }
    "#;
    let g_sp = CompiledUserGrammar::compile(&parse_user_grammar_spec(sp_src)?)?;
    for sample in ["ab foo9 [ ] : 'X'", "ab foo9 [  ] : ' '", "ab foo9 : ' '"] {
        let doc_sp = g_sp.parse_text("AllText", sample)?;
        let out_sp = g_sp.serialize_text(&doc_sp)?;
        assert!(documents_equal(
            &doc_sp,
            &g_sp.parse_text("AllText", &out_sp)?
        ));
    }
    Ok(())
}

#[test]
fn r7_r4_u3_continuation_lr_ext_and_nullable_sep_regressions() -> TestRes {
    // 1. Nullable `Choice` and separated `Item` continuation sets (`R7-R4-U3`).
    let cont_src = r#"
        type Opt = Utf8String matching grammar { "a" | "" };
        type Num = Utf8String matching grammar { digit+ };
        struct S1 grammar { o: Opt b: "b" }
        struct S2 grammar { xs: Num* sep "," ";" }
        struct S3 grammar { ys: Num+ sep "" ";" }
    "#;
    let rep = verify_user_grammar(&parse_user_grammar_spec(cont_src)?)?;
    assert!(rep.rules[0].can_continue.contains_byte(b'a'));
    let s2_body = rep.rules[2].can_continue;
    let _ = s2_body;
    let g_cont = CompiledUserGrammar::compile(&parse_user_grammar_spec(cont_src)?)?;
    for (rule, sample) in [("S1", "b"), ("S1", "a b"), ("S2", ";"), ("S2", "1,2;")] {
        let doc = g_cont.parse_text(rule, sample)?;
        let out = g_cont.serialize_text(&doc)?;
        assert!(documents_equal(&doc, &g_cont.parse_text(rule, &out)?));
    }

    // 2. Token LR rule `E = (E "+" digit) | digit` followed by `"+"` in StructPhrase
    //    inserts canonical space via `lr_ext` in `can_continue` and round-trips bijectively!
    let tok_lr_src = r#"
        type E = Utf8String matching grammar { (E "+" digit) | digit };
        struct S grammar { e: E "+" k: digit }
    "#;
    let tok_lr_rep = verify_user_grammar(&parse_user_grammar_spec(tok_lr_src)?)?;
    assert!(tok_lr_rep.rules[0].can_continue.contains_byte(b'+'));
    let g_tok_lr = CompiledUserGrammar::compile(&parse_user_grammar_spec(tok_lr_src)?)?;
    let doc_tlr = g_tok_lr.parse_text("S", "1 + 2")?;
    let out_tlr = g_tok_lr.serialize_text(&doc_tlr)?;
    assert_eq!(out_tlr, "1 +2");
    assert!(documents_equal(
        &doc_tlr,
        &g_tok_lr.parse_text("S", &out_tlr)?
    ));

    // 3. StructPhrase LR rule followed by its own extension `"+"` (direct, indirect,
    //    right-recursive `E "+" E`, or Token LR inside Token caller) MUST fail closed!
    for (label, src) in [
        (
            "struct_lr_direct_follow",
            r#"
            type Num = Utf8String matching grammar { digit+ };
            struct Add grammar { l: E "+" r: Num }
            struct Lit grammar { n: Num }
            type E = Add | Lit;
            struct Wrap grammar { e: E "+" k: Num }
            "#,
        ),
        (
            "struct_lr_indirect_follow",
            r#"
            type Num = Utf8String matching grammar { digit+ };
            struct Add grammar { l: E "+" r: Num }
            struct Lit grammar { n: Num }
            type E = Add | Lit;
            struct Inner grammar { e: E }
            struct Outer grammar { x: Inner "+" k: Num }
            "#,
        ),
        (
            "struct_lr_right_rec_ambiguous",
            r#"
            type Num = Utf8String matching grammar { digit+ };
            struct Add grammar { l: E "+" r: E }
            struct Lit grammar { n: Num }
            type E = Add | Lit;
            "#,
        ),
        (
            "token_lr_inside_token_caller",
            r#"
            type E = Utf8String matching grammar { (E "+" digit) | digit };
            type Bad = Utf8String matching grammar { E "+" digit };
            "#,
        ),
        (
            "struct_lr_int_minus_follow_clash",
            r#"
            struct Add grammar { l: E r: int }
            struct Base grammar { "b" }
            type E = Add | Base;
            struct R grammar { e: E "-" n: int }
            "#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }

    // 4. Nullable primary under `ZeroOrMore` with `sep` fails closed.
    let null_sep_star = parse_user_grammar_spec(
        r#"
        type Opt = Utf8String matching grammar { "a"? };
        struct S grammar { xs: Opt* sep "," }
        "#,
    )?;
    assert!(matches!(
        verify_user_grammar(&null_sep_star),
        Err(GrammarVerifyError::NullableSeparatedList { .. })
    ));
    Ok(())
}

#[test]
fn r7_r4_u3_invertibility_whitespace_and_memo_capture_regressions() -> TestRes {
    // 1. Variable separators & unroundtrippable captured groups fail closed.
    for (label, src) in [
        (
            "var_sep_choice",
            r#"struct S grammar { xs: int+ sep ("," | ";") }"#,
        ),
        (
            "var_sep_ruleref",
            r#"
            type Sep = Utf8String matching grammar { "," | ";" };
            struct S grammar { xs: int+ sep Sep }
            "#,
        ),
        (
            "nested_var_sep",
            r#"struct S grammar { xs: (int+ sep ("," | ";"))? }"#,
        ),
        (
            "captured_seq_with_inner_capture",
            r#"struct S grammar { xs: ("(" a: int ")")* }"#,
        ),
        (
            "captured_seq_literals",
            r#"struct S grammar { k: ("a" "b") x: int }"#,
        ),
        ("nested_capture_item", r#"struct S grammar { x: (y: int) }"#),
        (
            "captured_non_token_choice",
            r#"struct S grammar { k: (int | bool) }"#,
        ),
    ] {
        let spec = parse_user_grammar_spec(src)?;
        let res = verify_user_grammar(&spec);
        assert!(
            matches!(res, Err(GrammarVerifyError::UncapturedVariableItem { .. })),
            "{label}: expected UncapturedVariableItem, got {res:?}"
        );
    }

    // 2. Whitespace-starting item at Seq k>=1 or repeated/separated item in StructPhrase fails closed.
    for (label, src) in [
        (
            "seq_k1_optional_space",
            r#"
            type Sp = Utf8String matching grammar { space+ };
            struct S grammar { a: int s: Sp? ":" }
            "#,
        ),
        (
            "seq_k1_any",
            r#"
            type Ch = Utf8String matching grammar { any };
            struct S grammar { ":" c: Ch }
            "#,
        ),
        (
            "repeat_primary_space",
            r#"
            type Ch = Utf8String matching grammar { any };
            struct S grammar { xs: Ch* }
            "#,
        ),
        (
            "repeat_sep_space",
            r#"struct S grammar { xs: int+ sep " " }"#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }

    // 3. Uncaptured memo entry later hit while capturing lazily materializes Token value.
    let memo_tok_src = r#"
        type T0 = Utf8String matching grammar { "a" "a" };
        type T1 = Utf8String matching grammar { digit (T0 "-")? };
        struct S3 grammar { f0: T1 f1: T0 }
    "#;
    let g_mt = CompiledUserGrammar::compile(&parse_user_grammar_spec(memo_tok_src)?)?;
    let (doc_mt, stats_mt) = g_mt.parse_text_with_stats("S3", "2aa")?;
    assert!(
        stats_mt.cache_hits >= 1,
        "expected lazy uncaptured->captured Token memo hit, got {:?}",
        stats_mt
    );
    let f1_id = doc_mt
        .field_by_name(doc_mt.root, "f1")
        .ok_or("missing f1 field")?;
    assert_eq!(doc_mt.token_text(f1_id), Some("aa"));
    let out_mt = g_mt.serialize_text(&doc_mt)?;
    assert_eq!(out_mt, "2 aa");
    assert!(documents_equal(&doc_mt, &g_mt.parse_text("S3", &out_mt)?));

    // Token referencing a StructPhrase is NOT ws-delimited (`ws_tok == false`), so FOLLOW propagates.
    assert_overlapping(
        r#"
        struct Inner grammar { a: "a" b: "a" }
        type T1 = Utf8String matching grammar { digit (Inner "-")? };
        struct S4 grammar { f0: T1 f1: Inner }
        "#,
        "token_referencing_struct_propagates_follow",
    )?;
    Ok(())
}

#[test]
fn r7_r4_u3_nested_lr_ext_spine_descent_regressions() -> TestRes {
    // 1. Grouped left-recursive sequence `((E "+") digit) | digit` propagates `'+'` into
    //    `can_continue[E]` so `struct S { e: E "+" d: digit }` round-trips bijectively!
    let grouped_lr_src = r#"
        type E = Utf8String matching grammar { ((E "+") digit) | digit };
        struct S grammar { e: E "+" d: digit }
    "#;
    let rep = verify_user_grammar(&parse_user_grammar_spec(grouped_lr_src)?)?;
    assert!(rep.rules[0].can_continue.contains_byte(b'+'));
    let g = CompiledUserGrammar::compile(&parse_user_grammar_spec(grouped_lr_src)?)?;
    let doc = g.parse_text("S", "1 + 2")?;
    let out = g.serialize_text(&doc)?;
    assert_eq!(out, "1 +2");
    assert!(documents_equal(&doc, &g.parse_text("S", &out)?));

    // 2. Unparseable token-in-token clash on grouped LR fails closed.
    assert_overlapping(
        r#"
        type E = Utf8String matching grammar { ((E "+") digit) | digit };
        type Bad = Utf8String matching grammar { E "+" digit };
        "#,
        "grouped_lr_token_follow_clash",
    )?;

    // 3. Nullable inner suffix `((E "+"?) digit) | digit` propagates BOTH `'+'` and `digit`.
    let opt_suf_src = r#"
        type E = Utf8String matching grammar { ((E "+"?) digit) | digit };
        struct S grammar { e: E "+" d: digit }
    "#;
    let opt_rep = verify_user_grammar(&parse_user_grammar_spec(opt_suf_src)?)?;
    assert!(opt_rep.rules[0].can_continue.contains_byte(b'+'));
    assert!(opt_rep.rules[0].can_continue.contains_byte(b'0'));
    assert!(opt_rep.rules[0].can_continue.contains_byte(b'9'));

    // 4. Leading nullable child before LR ref and repeated/separated LR primaries propagate `LR_EXT`.
    for (label, src) in [
        (
            "lr_leading_nullable_seq",
            r#"
            type E = Utf8String matching grammar { ("-"? E "+" digit) | digit };
            type Bad = Utf8String matching grammar { E "+" digit };
            "#,
        ),
        (
            "lr_repeat_no_sep",
            r#"
            type E = Utf8String matching grammar { (E+ "!") | digit };
            "#,
        ),
        (
            "lr_repeat_with_sep",
            r#"
            type E = Utf8String matching grammar { ((E+ sep ",") "!") | digit };
            "#,
        ),
        (
            "lr_repeat_with_nullable_sep",
            r#"
            type OptC = Utf8String matching grammar { ","? };
            type E = Utf8String matching grammar { ((E+ sep OptC) "!") | digit };
            "#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }
    Ok(())
}

#[test]
fn u3_r5_bijection_lr_order_mixed_base_multihop_and_boundary_follow_regressions() -> TestRes {
    // 1. Base-before-LR ordering MUST fail closed.
    for (label, src) in [
        (
            "base_before_lr_union",
            r#"
            type Num = Utf8String matching grammar { digit+ };
            struct Lit grammar { n: Num }
            struct Add grammar { l: E "+" r: Num }
            type E = Lit | Add;
            "#,
        ),
        (
            "base_before_lr_inline_struct",
            r#"
            type Num = Utf8String matching grammar { digit+ };
            struct E grammar { n: Num | (l: E "+" r: Num) }
            "#,
        ),
        (
            "base_before_lr_inline_token",
            r#"type E = Utf8String matching grammar { digit | (E "+" digit) };"#,
        ),
        (
            "mutual_lr_overlapping_base",
            r#"struct A grammar { "a" } struct Add grammar { lhs: E "+" rhs: A } type H = Add | A; type E = H | A;"#,
        ),
        (
            "multihop_lr_overlap",
            r#"type Num = Utf8String matching grammar { digit+ };
            struct Inner grammar { l: E "+" } struct ArmA grammar { i: Inner "x" }
            struct ArmB grammar { l: E "+" "x" } struct Lit grammar { n: Num }
            type E = ArmA | ArmB | Lit;"#,
        ),
        (
            "grouped_lr_overlap",
            r#"type E = Utf8String matching grammar { ((E "+") "x") | (E "+" "x") | digit };"#,
        ),
        (
            "union_wrap_tok_lr_follow",
            r#"type E = Utf8String matching grammar { (E "+" digit) | digit };
            type U = E; type Bad = Utf8String matching grammar { U "+" digit };"#,
        ),
        (
            "union_wrap_tok_repeat_follow",
            r#"type Sub = Utf8String matching grammar { "a"+ };
            type U = Sub; type Bad = Utf8String matching grammar { U "a" };"#,
        ),
        (
            "struct_wrap_tok_repeat_follow",
            r#"type Sub = Utf8String matching grammar { "a"+ };
            struct Wrap grammar { s: Sub } type Bad = Utf8String matching grammar { Wrap "a" };"#,
        ),
        (
            "lit_prefix_reverse_order",
            r#"struct S grammar { ("ab" x: int) | ("a" y: int) }"#,
        ),
        (
            "lit_vs_other_clash",
            r#"type A = Utf8String matching grammar { "a"+ };
            struct S grammar { ("a" x: int) | (a: A y: int) }"#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }
    Ok(())
}

#[test]
fn u3_r5_bijection_positive_controls_roundtrip() -> TestRes {
    let mixed_ok = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        struct A grammar { "a" }
        struct B grammar { "b" }
        struct Add grammar { lhs: E "+" rhs: A }
        type H = Add | A;
        type E = H | B;
        "#,
    )?)?;
    for sample in ["a", "b", "a+a", "b+a"] {
        let doc = mixed_ok.parse_text("E", sample)?;
        let out = mixed_ok.serialize_text(&doc)?;
        assert!(documents_equal(&doc, &mixed_ok.parse_text("E", &out)?));
    }
    let multihop_ok = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        type Num = Utf8String matching grammar { digit+ };
        struct Inner grammar { l: E "+" }
        struct ArmA grammar { i: Inner "x" }
        struct ArmB grammar { l: E "-" "x" }
        struct Lit grammar { n: Num }
        type E = ArmA | ArmB | Lit;
        "#,
    )?)?;
    let mh_doc = multihop_ok.parse_text("E", "1+x-x")?;
    let mh_out = multihop_ok.serialize_text(&mh_doc)?;
    assert!(documents_equal(
        &mh_doc,
        &multihop_ok.parse_text("E", &mh_out)?
    ));
    let ws_wrap_ok = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"
        type Sub = Utf8String matching grammar { "a"+ };
        struct Wrap grammar { s: Sub }
        struct OkOuter grammar { w: Wrap "a" }
        "#,
    )?)?;
    let w_doc = ws_wrap_ok.parse_text("OkOuter", "aa a")?;
    let w_out = ws_wrap_ok.serialize_text(&w_doc)?;
    assert!(documents_equal(
        &w_doc,
        &ws_wrap_ok.parse_text("OkOuter", &w_out)?
    ));
    Ok(())
}

#[test]
fn u3_r5_r2_diamond_lr_ext_and_mixed_lr_pair_regressions() -> TestRes {
    for (label, src) in [
        (
            "diamond_lr_ext_diff_char",
            r#"type Dig = Utf8String matching grammar { digit+ };
            type N = E; struct MA grammar { n: N "a" } struct MB grammar { n: N "b" }
            type M = MA | MB; struct Arm2 grammar { e: E "a" }
            struct Base grammar { d: Dig } type E = M | Arm2 | Base;"#,
        ),
        (
            "diamond_lr_ext_same_first_char",
            r#"type Dig = Utf8String matching grammar { digit+ };
            type N = E; struct MA grammar { n: N "aa" } struct MB grammar { n: N "ab" }
            type M = MA | MB; struct Arm2 grammar { e: E "ab" }
            struct Base grammar { d: Dig } type E = M | Arm2 | Base;"#,
        ),
        (
            "mixed_lr_pair_with_third_base",
            r#"struct A grammar { "a" } struct B grammar { "b" }
            struct Add grammar { l: E "+" r: A } struct Sub grammar { l: E "-" r: A }
            type H1 = Add | A; type H2 = Sub | A; type E = H1 | H2 | B;"#,
        ),
        (
            "mixed_lr_pair_only",
            r#"struct A grammar { "a" }
            struct Add grammar { l: E "+" r: A } struct Sub grammar { l: E "-" r: A }
            type H1 = Add | A; type H2 = Sub | A; type E = H1 | H2;"#,
        ),
        (
            "mixed_lr_before_later_lr_shadows",
            r#"struct A grammar { "a" } struct B grammar { "b" }
            struct Add grammar { l: E "+" r: A } struct Sub grammar { l: E "-" r: A }
            type H1 = Add | A; type H2 = Sub | B; type E = H1 | H2;"#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }
    // Positive control: purely-LR `Sub` before mixed-LR `H1` + disjoint non-LR `B` roundtrips!
    let ok_g = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"struct A grammar { "a" } struct B grammar { "b" }
        struct Add grammar { l: E "+" r: A } struct Sub grammar { l: E "-" r: A }
        type H1 = Add | A; type E = Sub | H1 | B;"#,
    )?)?;
    for sample in ["a", "b", "a+a", "b-a", "a-a+a", "b+a-a"] {
        let doc = ok_g.parse_text("E", sample)?;
        let out = ok_g.serialize_text(&doc)?;
        assert!(documents_equal(&doc, &ok_g.parse_text("E", &out)?));
    }
    Ok(())
}

#[test]
fn u3_r6_non_ascii_disjointness_deep_alias_chains_and_nullable_optional_rejected() -> TestRes {
    // 1. Non-ASCII UTF-8 overlap across all 3 previously byte-only paths MUST fail closed.
    for (label, src) in [
        (
            "non_ascii_lit_vs_any_other",
            r#"type AnyOne = Utf8String matching grammar { any };
            struct S grammar { "é" | a: AnyOne }"#,
        ),
        (
            "non_ascii_lit_vs_non_ascii_tok",
            r#"type Acc = Utf8String matching grammar { "é"+ };
            struct S grammar { "é" | a: Acc }"#,
        ),
        (
            "non_ascii_seqs_disjoint_hint_prefix",
            r#"type Acc = Utf8String matching grammar { "é" };
            struct ArmA grammar { "a" x: Acc }
            struct ArmB grammar { "aé" }
            struct S grammar { a: ArmA | b: ArmB with alt(w) }"#,
        ),
        (
            "non_ascii_token_then_lit_clash",
            r#"type Tok = Utf8String matching grammar { "é"+ };
            struct ArmA grammar { t: Tok ":" }
            struct ArmB grammar { "é:" }
            struct S grammar { a: ArmA | b: ArmB with alt(w) }"#,
        ),
        (
            "non_ascii_token_then_non_ascii_delim_clash",
            r#"type Tok = Utf8String matching grammar { "é"+ };
            struct ArmA grammar { t: Tok "é" }
            struct ArmB grammar { "éé" }
            struct S grammar { a: ArmA | b: ArmB with alt(w) }"#,
        ),
        (
            "deep_12_hop_alias_chain_lit_overlap",
            r#"struct L0 grammar { "ab" }
            type A1 = L0; type A2 = A1; type A3 = A2; type A4 = A3;
            type A5 = A4; type A6 = A5; type A7 = A6; type A8 = A7;
            type A9 = A8; type A10 = A9; type A11 = A10; type A12 = A11;
            struct L1 grammar { "ab" }
            struct Root grammar { a: A12 | b: L1 with alt(w) }"#,
        ),
        (
            "deep_9_hop_alias_chain_hint_seq_overlap",
            r#"struct P0 grammar { "a" "b" }
            type H1 = P0; type H2 = H1; type H3 = H2; type H4 = H3;
            type H5 = H4; type H6 = H5; type H7 = H6; type H8 = H7; type H9 = H8;
            struct P1 grammar { "a" "b" }
            struct Root grammar { a: H9 | b: P1 with alt(w) }"#,
        ),
    ] {
        assert_overlapping(src, label)?;
    }
    Ok(())
}

#[test]
fn u3_r6_nullable_optional_rejected_and_deep_non_ascii_positive_controls() -> TestRes {
    let deep_ok = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"struct L0 grammar { "ab" }
        type A1 = L0; type A2 = A1; type A3 = A2; type A4 = A3;
        type A5 = A4; type A6 = A5; type A7 = A6; type A8 = A7;
        type A9 = A8; type A10 = A9; type A11 = A10; type A12 = A11;
        struct L1 grammar { "cd" }
        type Root = A12 | L1;"#,
    )?)?;
    for s in ["ab", "cd"] {
        let d = deep_ok.parse_text("Root", s)?;
        assert!(documents_equal(
            &d,
            &deep_ok.parse_text("Root", &deep_ok.serialize_text(&d)?)?
        ));
    }
    let na_ok = CompiledUserGrammar::compile(&parse_user_grammar_spec(
        r#"type Tok = Utf8String matching grammar { "é"+ };
        struct A grammar { t: Tok ":" }
        struct B grammar { "é;" }
        type Root = A | B;"#,
    )?)?;
    for s in ["é:", "éé:", "é;"] {
        let d = na_ok.parse_text("Root", s)?;
        assert!(documents_equal(
            &d,
            &na_ok.parse_text("Root", &na_ok.serialize_text(&d)?)?
        ));
    }
    // Optional `p?` over nullable `p` MUST fail closed (`NullableRepetition`).
    let null_opt_spec = parse_user_grammar_spec(
        r#"struct R3 grammar { f0: R1? "a" }
        struct R1 grammar { f0: R4* }
        struct R4 grammar { "-" f0: R4 "b" }"#,
    )?;
    assert!(matches!(
        verify_user_grammar(&null_opt_spec),
        Err(GrammarVerifyError::NullableRepetition { .. })
    ));
    Ok(())
}

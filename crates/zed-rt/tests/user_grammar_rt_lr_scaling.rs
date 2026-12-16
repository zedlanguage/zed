//! Hardware-PMU `1x -> 8x` linear-scaling and deep-nesting regression tests for
//! direct and mutual left-recursive `ZUG1` user-grammar text parsing
//! (`zed-rt::user_grammar_rt`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling_allocating,
};
use zed_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarRule, RtRepeatKind, RtRuleKind, rt_grammar_parse_text,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_item(capture_sym: Option<u32>, primary: u32, repeat: RtRepeatKind) -> RtGExpr {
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

/// Direct left-recursive grammar:
/// - Rule 0 (`Expr`, `Union`, `is_lr = true`): `Add | Num`
/// - Rule 1 (`Add`, `StructPhrase`, `is_lr = true`): `lhs:Expr "+" rhs:Num`
/// - Rule 2 (`Num`, `Token`, `is_lr = false`): `Digit+`
fn build_direct_lr_grammar() -> RtGrammarProgram {
    let exprs = vec![
        RtGExpr::RuleRef(0),                       // 0: Expr
        RtGExpr::Literal("+".to_owned()),          // 1: "+"
        RtGExpr::RuleRef(2),                       // 2: Num
        mk_item(Some(10), 0, RtRepeatKind::Once),  // 3: lhs:Expr
        mk_item(None, 1, RtRepeatKind::Once),      // 4: "+"
        mk_item(Some(20), 2, RtRepeatKind::Once),  // 5: rhs:Num
        RtGExpr::Seq { start: 0, len: 3 },         // 6: lhs "+" rhs
        RtGExpr::RuleRef(1),                       // 7: Add
        RtGExpr::Choice { start: 3, len: 2 },      // 8: Add | Num
        RtGExpr::CharClass(RtCharClass::Digit),    // 9: Digit
        mk_item(None, 9, RtRepeatKind::OneOrMore), // 10: Digit+
    ];
    let children = vec![3, 4, 5, 7, 2];
    RtGrammarProgram {
        mode: RtGrammarMode::Text,
        syntax_error_sym: 1,
        pos_sym: 2,
        expected_sym: 3,
        none_sym: 4,
        rules: vec![
            RtGrammarRule {
                name: "Expr".to_owned(),
                kind: RtRuleKind::Union,
                is_lr: true,
                root_expr: 8,
                field_syms: Vec::new(),
            },
            RtGrammarRule {
                name: "Add".to_owned(),
                kind: RtRuleKind::StructPhrase,
                is_lr: true,
                root_expr: 6,
                field_syms: vec![10, 20],
            },
            RtGrammarRule {
                name: "Num".to_owned(),
                kind: RtRuleKind::Token,
                is_lr: false,
                root_expr: 10,
                field_syms: Vec::new(),
            },
        ],
        exprs,
        children,
        tags: Vec::new(),
    }
}

/// Mutual left-recursive grammar:
/// - Rule 0 (`A`, `StructPhrase`, `is_lr = true`): `lhs:B "+" rhs:Num` | `v:Num`
/// - Rule 1 (`B`, `StructPhrase`, `is_lr = true`): `lhs:A "-" rhs:Num` | `a:A`
/// - Rule 2 (`Num`, `Token`, `is_lr = false`): `Digit+`
fn build_mutual_lr_grammar() -> RtGrammarProgram {
    let exprs = vec![
        RtGExpr::RuleRef(0),                        // 0: A
        RtGExpr::RuleRef(1),                        // 1: B
        RtGExpr::RuleRef(2),                        // 2: Num
        RtGExpr::Literal("+".to_owned()),           // 3: "+"
        RtGExpr::Literal("-".to_owned()),           // 4: "-"
        mk_item(Some(10), 1, RtRepeatKind::Once),   // 5: lhs:B
        mk_item(None, 3, RtRepeatKind::Once),       // 6: "+"
        mk_item(Some(20), 2, RtRepeatKind::Once),   // 7: rhs:Num
        RtGExpr::Seq { start: 0, len: 3 },          // 8: lhs:B "+" rhs:Num
        mk_item(Some(30), 2, RtRepeatKind::Once),   // 9: v:Num
        RtGExpr::Choice { start: 3, len: 2 },       // 10: A root
        mk_item(Some(10), 0, RtRepeatKind::Once),   // 11: lhs:A
        mk_item(None, 4, RtRepeatKind::Once),       // 12: "-"
        RtGExpr::Seq { start: 5, len: 3 },          // 13: lhs:A "-" rhs:Num
        mk_item(Some(40), 0, RtRepeatKind::Once),   // 14: a:A
        RtGExpr::Choice { start: 8, len: 2 },       // 15: B root
        RtGExpr::CharClass(RtCharClass::Digit),     // 16: Digit
        mk_item(None, 16, RtRepeatKind::OneOrMore), // 17: Digit+
    ];
    let children = vec![5, 6, 7, 8, 9, 11, 12, 7, 13, 14];
    RtGrammarProgram {
        mode: RtGrammarMode::Text,
        syntax_error_sym: 1,
        pos_sym: 2,
        expected_sym: 3,
        none_sym: 4,
        rules: vec![
            RtGrammarRule {
                name: "A".to_owned(),
                kind: RtRuleKind::StructPhrase,
                is_lr: true,
                root_expr: 10,
                field_syms: vec![10, 20, 30],
            },
            RtGrammarRule {
                name: "B".to_owned(),
                kind: RtRuleKind::StructPhrase,
                is_lr: true,
                root_expr: 15,
                field_syms: vec![10, 20, 40],
            },
            RtGrammarRule {
                name: "Num".to_owned(),
                kind: RtRuleKind::Token,
                is_lr: false,
                root_expr: 17,
                field_syms: Vec::new(),
            },
        ],
        exprs,
        children,
        tags: Vec::new(),
    }
}

fn build_plus_chain(terms: usize) -> String {
    let mut s = String::with_capacity(terms * 4);
    for i in 0..terms {
        if i > 0 {
            s.push_str(" + ");
        }
        s.push_str(&(i % 97).to_string());
    }
    s
}

fn build_alternating_chain(terms: usize) -> String {
    let mut s = String::with_capacity(terms * 4);
    for i in 0..terms {
        if i > 0 {
            s.push_str(if i % 2 == 1 { " - " } else { " + " });
        }
        s.push_str(&(i % 89).to_string());
    }
    s
}

#[test]
fn left_recursive_user_grammar_parses_in_linear_work_and_bytes() -> TestRes {
    let direct_prog = build_direct_lr_grammar();
    let rep_direct = check_scaling_allocating(
        "user_grammar_rt_direct_lr_256_to_2048",
        256,
        3,
        build_plus_chain,
        |src| {
            let out = rt_grammar_parse_text(&direct_prog, 0, src);
            assert!(matches!(out, RtGrammarOutcome::Ok(_)));
            black_box(out)
        },
    )?;
    rep_direct.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_direct.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_direct.work_ratio <= PREFERRED_RATIO,
        "direct LR work_ratio {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_direct.work_ratio
    );
    if let Some(br) = rep_direct.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "direct LR bytes_ratio {br:.2}x > {PREFERRED_RATIO:.2}x",
        );
    }

    let mutual_prog = build_mutual_lr_grammar();
    let rep_mutual = check_scaling_allocating(
        "user_grammar_rt_mutual_lr_256_to_2048",
        256,
        3,
        build_alternating_chain,
        |src| {
            let out = rt_grammar_parse_text(&mutual_prog, 1, src);
            assert!(matches!(out, RtGrammarOutcome::Ok(_)));
            black_box(out)
        },
    )?;
    rep_mutual.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_mutual.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_mutual.work_ratio <= PREFERRED_RATIO,
        "mutual LR work_ratio {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_mutual.work_ratio
    );
    if let Some(br) = rep_mutual.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "mutual LR bytes_ratio {br:.2}x > {PREFERRED_RATIO:.2}x",
        );
    }

    // Deep 15,000-term left-recursive parse & iterative RtGrammarVal drop (`O(1)` stack).
    let deep_src = build_plus_chain(15_000);
    let deep_out = rt_grammar_parse_text(&direct_prog, 0, &deep_src);
    assert!(matches!(deep_out, RtGrammarOutcome::Ok(_)));
    drop(deep_out);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

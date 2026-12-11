//! Phase C binary user-grammar decoder & wire-codec edge regression tests
//! covering `ZUG1` decoding/validation boundaries, length-prefixed repetition,
//! tagged unions, direct scalar/rule roots, and fail-closed serializer checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::user_grammar_rt::{
    RtEndian, RtGExpr, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram, RtGrammarRule,
    RtGrammarVal, RtRepeatKind, RtRuleKind, RtScalarType, ZUG1_MAGIC, decode_zug1, parse_bytes,
    serialize_bytes,
};

type TestRes = Result<(), Box<dyn Error>>;

fn push_u32(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}

fn push_u16(v: &mut Vec<u8>, x: u16) {
    v.extend_from_slice(&x.to_le_bytes());
}

fn mk_rule(name: &str, kind: RtRuleKind, root_expr: u32, fields: &[u32]) -> RtGrammarRule {
    RtGrammarRule {
        name: name.to_owned(),
        kind,
        is_lr: false,
        root_expr,
        field_syms: fields.to_vec(),
    }
}

fn mk_item(
    cap: Option<u32>,
    primary: u32,
    repeat: RtRepeatKind,
    endian: RtEndian,
    len_f: Option<u32>,
    tag_f: Option<u32>,
    t_len: u16,
) -> RtGExpr {
    RtGExpr::Item {
        capture_sym: cap,
        primary,
        repeat,
        sep: None,
        endian,
        length_field_sym: len_f,
        tagged_field_sym: tag_f,
        tags_start: 0,
        tags_len: t_len,
    }
}

fn bin_item(cap: Option<u32>, primary: u32, endian: RtEndian) -> RtGExpr {
    mk_item(cap, primary, RtRepeatKind::Once, endian, None, None, 0)
}

fn mk_prog(
    rules: Vec<RtGrammarRule>,
    exprs: Vec<RtGExpr>,
    children: Vec<u32>,
    tags: Vec<i64>,
) -> RtGrammarProgram {
    RtGrammarProgram {
        mode: RtGrammarMode::Binary,
        rules,
        exprs,
        children,
        tags,
        syntax_error_sym: 100,
        pos_sym: 101,
        expected_sym: 102,
        none_sym: 103,
    }
}

#[test]
fn zug1_decode_validation_truncation_and_invalid_tag_edges() -> TestRes {
    let mut full = Vec::new();
    full.extend_from_slice(ZUG1_MAGIC);
    full.push(1);
    for sym in [1u32, 2, 3, 4] {
        push_u32(&mut full, sym);
    }
    push_u32(&mut full, 2);
    push_u16(&mut full, 1);
    full.extend_from_slice(&[b'P', 0, 0]);
    push_u32(&mut full, 0);
    push_u16(&mut full, 1);
    push_u32(&mut full, 10);
    push_u16(&mut full, 1);
    full.extend_from_slice(&[b'U', 3, 0]);
    push_u32(&mut full, 1);
    push_u16(&mut full, 0);
    push_u32(&mut full, 5);
    full.push(4);
    push_u32(&mut full, 0);
    full.push(5);
    push_u32(&mut full, 0);
    push_u16(&mut full, 1);
    full.push(6);
    push_u32(&mut full, 0);
    push_u16(&mut full, 1);
    for &(cap, rep, sep, end, lf, tf, tl) in &[
        (10u32, 0u8, u32::MAX, 1u8, u32::MAX, u32::MAX, 0u16),
        (u32::MAX, 3, 0, 2, 10, 10, 1),
    ] {
        full.push(7);
        push_u32(&mut full, cap);
        push_u32(&mut full, 0);
        full.push(rep);
        push_u32(&mut full, sep);
        full.push(end);
        push_u32(&mut full, lf);
        push_u32(&mut full, tf);
        push_u32(&mut full, 0);
        push_u16(&mut full, tl);
    }
    push_u32(&mut full, 1);
    push_u32(&mut full, 0);
    push_u32(&mut full, 1);
    full.extend_from_slice(&42i64.to_le_bytes());
    let dec_full = decode_zug1(&full).ok_or("decode_zug1 full")?;
    assert_eq!(
        (
            dec_full.rules.len(),
            dec_full.exprs.len(),
            dec_full.tags.len()
        ),
        (2, 5, 1)
    );
    let mut extra_tail = full.clone();
    extra_tail.push(0);
    assert!(decode_zug1(&extra_tail).is_none());
    for cut in 0..full.len() {
        assert!(decode_zug1(&full[..cut]).is_none());
    }

    let mut d2 = Vec::new();
    d2.extend_from_slice(ZUG1_MAGIC);
    d2.push(1);
    for sym in [1u32, 2, 3, 4] {
        push_u32(&mut d2, sym);
    }
    push_u32(&mut d2, 1);
    push_u16(&mut d2, 1);
    d2.extend_from_slice(&[b'X', 1, 0]);
    push_u32(&mut d2, 0);
    push_u16(&mut d2, 0);
    push_u32(&mut d2, 2);
    for rep_code in [1u8, 2u8] {
        d2.push(7);
        push_u32(&mut d2, u32::MAX);
        push_u32(&mut d2, 0);
        d2.push(rep_code);
        push_u32(&mut d2, u32::MAX);
        d2.push(0);
        push_u32(&mut d2, u32::MAX);
        push_u32(&mut d2, u32::MAX);
        push_u32(&mut d2, 0);
        push_u16(&mut d2, 0);
    }
    push_u32(&mut d2, 0);
    push_u32(&mut d2, 0);
    assert!(decode_zug1(&d2).is_some());
    for cut in 0..d2.len() {
        assert!(decode_zug1(&d2[..cut]).is_none());
    }
    let mut bad_rk = d2.clone();
    bad_rk[28] = 99;
    assert!(decode_zug1(&bad_rk).is_none());
    let mut bad_root = d2.clone();
    bad_root[30..34].copy_from_slice(&999u32.to_le_bytes());
    assert!(decode_zug1(&bad_root).is_none());
    let mut bad_rep = d2.clone();
    bad_rep[49] = 99;
    assert!(decode_zug1(&bad_rep).is_none());
    let mut bad_end = d2.clone();
    bad_end[54] = 99;
    assert!(decode_zug1(&bad_end).is_none());
    let mut bad_prim = d2.clone();
    bad_prim[45..49].copy_from_slice(&999u32.to_le_bytes());
    assert!(decode_zug1(&bad_prim).is_none());

    // Text mode + Token rule + Literal + out-of-bounds Seq children rejected by `validate_program`.
    let mut oob_seq = Vec::new();
    oob_seq.extend_from_slice(ZUG1_MAGIC);
    oob_seq.push(0);
    for sym in [1u32, 2, 3, 4] {
        push_u32(&mut oob_seq, sym);
    }
    push_u32(&mut oob_seq, 1);
    push_u16(&mut oob_seq, 1);
    oob_seq.extend_from_slice(&[b'T', 2, 0]);
    push_u32(&mut oob_seq, 0);
    push_u16(&mut oob_seq, 0);
    push_u32(&mut oob_seq, 2);
    oob_seq.push(0);
    push_u16(&mut oob_seq, 1);
    oob_seq.push(b'a');
    oob_seq.push(5);
    push_u32(&mut oob_seq, 0);
    push_u16(&mut oob_seq, 5);
    push_u32(&mut oob_seq, 0);
    push_u32(&mut oob_seq, 0);
    assert!(decode_zug1(&oob_seq).is_none());
    Ok(())
}

#[test]
fn binary_grammar_repeat_tagged_union_and_fail_closed_serialize_edges() -> TestRes {
    let bool_p = mk_prog(
        vec![mk_rule("B", RtRuleKind::StructBinary, 0, &[10])],
        vec![
            bin_item(Some(10), 1, RtEndian::Big),
            RtGExpr::Scalar(RtScalarType::Bool),
        ],
        vec![],
        vec![],
    );
    assert_eq!(
        parse_bytes(&bool_p, 0, &[0]),
        RtGrammarOutcome::Ok(RtGrammarVal::Record(vec![(10, RtGrammarVal::Bool(false))]))
    );
    let f64_p = mk_prog(
        vec![mk_rule("F", RtRuleKind::StructBinary, 0, &[10])],
        vec![
            bin_item(Some(10), 1, RtEndian::Big),
            RtGExpr::Scalar(RtScalarType::F64),
        ],
        vec![],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&f64_p, 0, &f64::NAN.to_be_bytes()),
        RtGrammarOutcome::Ok(_)
    ));

    let rep_prog = mk_prog(
        vec![
            mk_rule("Frame", RtRuleKind::StructBinary, 0, &[1, 2]),
            mk_rule("Byte", RtRuleKind::StructBinary, 4, &[3]),
        ],
        vec![
            RtGExpr::Seq { start: 0, len: 2 },
            bin_item(Some(1), 3, RtEndian::Big),
            mk_item(
                Some(2),
                5,
                RtRepeatKind::ZeroOrMore,
                RtEndian::Big,
                Some(1),
                None,
                0,
            ),
            RtGExpr::Scalar(RtScalarType::U8),
            bin_item(Some(3), 3, RtEndian::Big),
            RtGExpr::RuleRef(1),
        ],
        vec![1, 2],
        vec![],
    );
    let rp = parse_bytes(&rep_prog, 0, &[2, 10, 20]);
    assert!(matches!(rp, RtGrammarOutcome::Ok(_)));
    if let RtGrammarOutcome::Ok(val) = rp {
        assert_eq!(
            serialize_bytes(&rep_prog, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(vec![2, 10, 20]))
        );
    }

    // Scalar-item length-prefixed repetition (0-count uncaptured + non-empty nested Endian::None).
    let sc_rep = mk_prog(
        vec![mk_rule("SR", RtRuleKind::StructBinary, 0, &[1, 2])],
        vec![
            RtGExpr::Seq { start: 0, len: 3 },
            bin_item(Some(1), 4, RtEndian::Big),
            mk_item(
                Some(2),
                5,
                RtRepeatKind::ZeroOrMore,
                RtEndian::Big,
                Some(1),
                None,
                0,
            ),
            mk_item(
                None,
                4,
                RtRepeatKind::ZeroOrMore,
                RtEndian::Big,
                Some(1),
                None,
                0,
            ),
            RtGExpr::Scalar(RtScalarType::U8),
            bin_item(None, 4, RtEndian::None),
        ],
        vec![1, 2, 3],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&sc_rep, 0, &[0]),
        RtGrammarOutcome::Ok(_)
    ));
    let sc_rep2 = mk_prog(
        vec![mk_rule("SR2", RtRuleKind::StructBinary, 0, &[1, 2])],
        vec![
            RtGExpr::Seq { start: 0, len: 2 },
            bin_item(Some(1), 3, RtEndian::Big),
            mk_item(
                Some(2),
                4,
                RtRepeatKind::ZeroOrMore,
                RtEndian::Big,
                Some(1),
                None,
                0,
            ),
            RtGExpr::Scalar(RtScalarType::U8),
            bin_item(None, 3, RtEndian::None),
        ],
        vec![1, 2],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&sc_rep2, 0, &[2, 7, 8]),
        RtGrammarOutcome::Ok(_)
    ));

    let tagged_prog = mk_prog(
        vec![mk_rule("Msg", RtRuleKind::StructBinary, 0, &[1, 2])],
        vec![
            RtGExpr::Seq { start: 0, len: 3 },
            bin_item(None, 7, RtEndian::Big),
            bin_item(Some(1), 5, RtEndian::Big),
            mk_item(
                Some(2),
                4,
                RtRepeatKind::Once,
                RtEndian::Big,
                None,
                Some(1),
                2,
            ),
            RtGExpr::Choice { start: 3, len: 2 },
            RtGExpr::Scalar(RtScalarType::U8),
            RtGExpr::Scalar(RtScalarType::U16),
            RtGExpr::BytesLit(vec![0xFF]),
        ],
        vec![1, 2, 3, 5, 6],
        vec![1, 2],
    );
    if let RtGrammarOutcome::Ok(val) = parse_bytes(&tagged_prog, 0, &[0xFF, 1, 77]) {
        assert_eq!(
            serialize_bytes(&tagged_prog, 0, &val),
            RtGrammarOutcome::Ok(RtGrammarVal::Bytes(vec![0xFF, 1, 77]))
        );
    }
    assert!(matches!(
        parse_bytes(&tagged_prog, 0, &[0xFF, 2, 1, 2]),
        RtGrammarOutcome::Ok(_)
    ));
    assert!(matches!(
        parse_bytes(&tagged_prog, 0, &[0xFF, 99, 0]),
        RtGrammarOutcome::SyntaxError(_)
    ));

    let err_cases = [
        (
            mk_prog(
                vec![mk_rule("ML", RtRuleKind::StructBinary, 0, &[2])],
                vec![
                    mk_item(
                        Some(2),
                        1,
                        RtRepeatKind::ZeroOrMore,
                        RtEndian::Big,
                        Some(99),
                        None,
                        0,
                    ),
                    RtGExpr::Scalar(RtScalarType::U8),
                ],
                vec![],
                vec![],
            ),
            &[1u8][..],
        ),
        (
            mk_prog(
                vec![mk_rule("NL", RtRuleKind::StructBinary, 0, &[1, 2])],
                vec![
                    RtGExpr::Seq { start: 0, len: 2 },
                    bin_item(Some(1), 3, RtEndian::Big),
                    mk_item(
                        Some(2),
                        4,
                        RtRepeatKind::ZeroOrMore,
                        RtEndian::Big,
                        Some(1),
                        None,
                        0,
                    ),
                    RtGExpr::Scalar(RtScalarType::I8),
                    RtGExpr::Scalar(RtScalarType::U8),
                ],
                vec![1, 2],
                vec![],
            ),
            &[0xFF],
        ),
        (
            mk_prog(
                vec![mk_rule("MT", RtRuleKind::StructBinary, 0, &[2])],
                vec![
                    mk_item(
                        Some(2),
                        1,
                        RtRepeatKind::Once,
                        RtEndian::Big,
                        None,
                        Some(99),
                        1,
                    ),
                    RtGExpr::Choice { start: 0, len: 1 },
                    RtGExpr::Scalar(RtScalarType::U8),
                ],
                vec![2],
                vec![1],
            ),
            &[1],
        ),
        (
            mk_prog(
                vec![mk_rule("BA", RtRuleKind::StructBinary, 0, &[1, 2])],
                vec![
                    RtGExpr::Seq { start: 0, len: 2 },
                    bin_item(Some(1), 3, RtEndian::Big),
                    mk_item(
                        Some(2),
                        3,
                        RtRepeatKind::Once,
                        RtEndian::Big,
                        None,
                        Some(1),
                        1,
                    ),
                    RtGExpr::Scalar(RtScalarType::U8),
                ],
                vec![1, 2],
                vec![1],
            ),
            &[1, 2],
        ),
        (
            mk_prog(
                vec![mk_rule("UB", RtRuleKind::StructBinary, 0, &[1])],
                vec![
                    mk_item(
                        Some(1),
                        1,
                        RtRepeatKind::ZeroOrMore,
                        RtEndian::Big,
                        None,
                        None,
                        0,
                    ),
                    RtGExpr::Scalar(RtScalarType::U8),
                ],
                vec![],
                vec![],
            ),
            &[1, 2],
        ),
        (
            mk_prog(
                vec![mk_rule("BP", RtRuleKind::StructBinary, 0, &[])],
                vec![RtGExpr::Literal("x".to_owned())],
                vec![],
                vec![],
            ),
            &[1],
        ),
        (
            mk_prog(
                vec![
                    mk_rule("ZO", RtRuleKind::StructBinary, 0, &[1, 2]),
                    mk_rule("ZE", RtRuleKind::StructBinary, 4, &[]),
                ],
                vec![
                    RtGExpr::Seq { start: 0, len: 2 },
                    bin_item(Some(1), 3, RtEndian::Big),
                    mk_item(
                        Some(2),
                        5,
                        RtRepeatKind::ZeroOrMore,
                        RtEndian::Big,
                        Some(1),
                        None,
                        0,
                    ),
                    RtGExpr::Scalar(RtScalarType::U8),
                    RtGExpr::BytesLit(vec![]),
                    RtGExpr::RuleRef(1),
                ],
                vec![1, 2],
                vec![],
            ),
            &[3],
        ),
    ];
    for (prog, raw) in &err_cases {
        assert!(matches!(
            parse_bytes(prog, 0, raw),
            RtGrammarOutcome::SyntaxError(_)
        ));
    }

    let direct_sc = mk_prog(
        vec![mk_rule("DS", RtRuleKind::StructBinary, 0, &[])],
        vec![RtGExpr::Scalar(RtScalarType::U8)],
        vec![],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&direct_sc, 0, &[1]),
        RtGrammarOutcome::Ok(_)
    ));
    let direct_rr = mk_prog(
        vec![
            mk_rule("DR", RtRuleKind::StructBinary, 0, &[]),
            mk_rule("LF", RtRuleKind::StructBinary, 1, &[1]),
        ],
        vec![
            RtGExpr::RuleRef(1),
            bin_item(Some(1), 2, RtEndian::Big),
            RtGExpr::Scalar(RtScalarType::U8),
        ],
        vec![],
        vec![],
    );
    assert!(matches!(
        parse_bytes(&direct_rr, 0, &[7]),
        RtGrammarOutcome::Ok(_)
    ));

    let cyc_item = mk_prog(
        vec![mk_rule("CI", RtRuleKind::StructBinary, 0, &[1])],
        vec![bin_item(Some(1), 0, RtEndian::Big)],
        vec![],
        vec![],
    );
    assert_eq!(
        serialize_bytes(
            &cyc_item,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(&rep_prog, 0, &RtGrammarVal::Record(vec![])),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &rep_prog,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1)), (2, RtGrammarVal::Int(9))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &rep_prog,
            0,
            &RtGrammarVal::Record(vec![
                (1, RtGrammarVal::Int(2)),
                (2, RtGrammarVal::List(vec![]))
            ])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &tagged_prog,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(99)), (2, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &err_cases[2].0,
            0,
            &RtGrammarVal::Record(vec![(2, RtGrammarVal::Int(1))])
        ),
        RtGrammarOutcome::Invalid
    );
    assert_eq!(
        serialize_bytes(
            &err_cases[3].0,
            0,
            &RtGrammarVal::Record(vec![(1, RtGrammarVal::Int(1)), (2, RtGrammarVal::Int(2))])
        ),
        RtGrammarOutcome::Invalid
    );
    Ok(())
}

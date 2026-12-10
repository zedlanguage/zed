//! Live Rust `zed_syntax::user_grammar` oracle producing exact comparable outputs for every
//! entry in `zed/selfhost/syntax/tests/user_grammar_probe.zed` and `four_way_user_grammar.zed`.

use std::fmt::Write as _;

use zed_syntax::user_grammar::{
    CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, CompiledUserGrammar, GrammarExecError, GrammarMode,
    GrammarParseError, GrammarSyntaxError, GrammarVerifyError, RuleKind, ScalarValue,
    canonicalize_f32_bits, canonicalize_f64_bits, compile_corpus_json_grammar,
    compile_corpus_rpc_grammar, corpus_json_grammar_spec, corpus_rpc_grammar_spec, documents_equal,
    fmt_canon_f64, format_scalar_canonical, parse_user_grammar_spec, run_corpus_json_lines,
    verify_user_grammar,
};

fn mode_str(m: GrammarMode) -> &'static str {
    match m {
        GrammarMode::Text => "text",
        GrammarMode::Binary => "binary",
    }
}

fn kind_str(k: RuleKind) -> &'static str {
    match k {
        RuleKind::StructPhrase => "structPhrase",
        RuleKind::BinaryStruct => "binaryStruct",
        RuleKind::Token => "token",
        RuleKind::Union => "union",
    }
}

fn fmt_parse_err(e: &GrammarParseError) -> String {
    match e {
        GrammarParseError::Lex(_) => "lex".to_owned(),
        GrammarParseError::UnexpectedToken {
            offset,
            expected,
            found,
        } => format!("unexpected:{offset}:{expected}:{found}"),
        GrammarParseError::InvalidString { offset, message } => {
            format!("invalidString:{offset}:{message}")
        }
        GrammarParseError::InvalidFacet {
            facet,
            offset,
            reason,
        } => format!("invalidFacet:{facet}:{offset}:{reason}"),
        GrammarParseError::EmptySpec => "emptySpec".to_owned(),
    }
}

fn fmt_verify_err(e: &GrammarVerifyError) -> String {
    match e {
        GrammarVerifyError::DuplicateRule { name } => format!("duplicateRule:{name}"),
        GrammarVerifyError::UndefinedRule { rule, target } => {
            format!("undefinedRule:{rule}:{target}")
        }
        GrammarVerifyError::DuplicateCaptureField { rule, field } => {
            format!("duplicateCaptureField:{rule}:{field}")
        }
        GrammarVerifyError::InvalidSeparatedOptional { rule } => {
            format!("invalidSeparatedOptional:{rule}")
        }
        GrammarVerifyError::NullableRepetition { rule } => format!("nullableRepetition:{rule}"),
        GrammarVerifyError::NullableSeparatedList { rule } => {
            format!("nullableSeparatedList:{rule}")
        }
        GrammarVerifyError::UnguardedLeftRecursion { cycle } => {
            format!("unguardedLeftRecursion:{}", cycle.join(","))
        }
        GrammarVerifyError::MixedTextAndBinary { rule, detail } => {
            format!("mixedTextAndBinary:{rule}:{detail}")
        }
        GrammarVerifyError::MissingEndianness { rule, scalar } => {
            format!("missingEndianness:{rule}:{scalar}")
        }
        GrammarVerifyError::MissingBitOrder { rule, bits } => {
            format!("missingBitOrder:{rule}:{bits}")
        }
        GrammarVerifyError::UnalignedBitWidth { rule, total_bits } => {
            format!("unalignedBitWidth:{rule}:{total_bits}")
        }
        GrammarVerifyError::UnknownLengthField { rule, field } => {
            format!("unknownLengthField:{rule}:{field}")
        }
        GrammarVerifyError::NonIntegerLengthField { rule, field } => {
            format!("nonIntegerLengthField:{rule}:{field}")
        }
        GrammarVerifyError::VariableWidthLengthElement { rule, field } => {
            format!("variableWidthLengthElement:{rule}:{field}")
        }
        GrammarVerifyError::UnknownTagField { rule, field } => {
            format!("unknownTagField:{rule}:{field}")
        }
        GrammarVerifyError::DuplicateUnionTag { rule, tag } => {
            format!("duplicateUnionTag:{rule}:{tag}")
        }
        GrammarVerifyError::TagCountMismatch { rule, tags, alts } => {
            format!("tagCountMismatch:{rule}:{tags}:{alts}")
        }
        GrammarVerifyError::UncapturedVariableItem { rule, item } => {
            format!("uncapturedVariableItem:{rule}:{item}")
        }
        GrammarVerifyError::OverlappingChoice {
            rule,
            earlier_alt,
            later_alt,
        } => format!("overlappingChoice:{rule}:{earlier_alt}:{later_alt}"),
        GrammarVerifyError::InvalidFacet { rule, reason } => {
            format!("invalidFacet:{rule}:{reason}")
        }
    }
}

fn fmt_syntax_err(s: &GrammarSyntaxError) -> String {
    format!(
        "syntax:{}:{}:exp=[{}]:open=[{}]",
        s.pos,
        s.byte_pos,
        s.expected.join(","),
        s.open.join(",")
    )
}

fn fmt_exec_err(e: &GrammarExecError) -> String {
    let disp = format!("{e}");
    match e {
        GrammarExecError::Syntax(s) => format!("{}|disp={disp}", fmt_syntax_err(s)),
        _ => format!("exec|disp={disp}"),
    }
}

fn bytes_hex(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for b in bs {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub(super) fn oracle_parse_spec(src: &str) -> String {
    match parse_user_grammar_spec(src) {
        Err(e) => format!("ERR:{}", fmt_parse_err(&e)),
        Ok(spec) => {
            let rs: Vec<String> = spec
                .rules
                .iter()
                .map(|r| format!("{}/{}", spec.sym_str(r.name), kind_str(r.kind)))
                .collect();
            format!(
                "OK:{}:{}:{}:{}",
                spec.rules.len(),
                spec.exprs.len(),
                spec.facets.len(),
                rs.join(",")
            )
        }
    }
}

pub(super) fn oracle_verify(src: &str) -> String {
    let spec = match parse_user_grammar_spec(src) {
        Ok(s) => s,
        Err(e) => return format!("PARSE_ERR:{}", fmt_parse_err(&e)),
    };
    match verify_user_grammar(&spec) {
        Err(e) => format!("ERR:{}", fmt_verify_err(&e)),
        Ok(rep) => {
            let rs: Vec<String> = rep
                .rules
                .iter()
                .map(|ri| {
                    let w = ri.first_set.words;
                    let bw = ri
                        .fixed_bit_width
                        .map_or_else(|| "-".to_owned(), |v| v.to_string());
                    format!(
                        "{}/{}/{}/{}/{}/{}:{}:{}:{}/{}",
                        ri.name,
                        kind_str(ri.kind),
                        ri.nullable,
                        ri.left_recursive,
                        bw,
                        w[0],
                        w[1],
                        w[2],
                        w[3],
                        ri.first_set.non_ascii
                    )
                })
                .collect();
            format!(
                "OK:{}:sccs={}:cons={}:{}",
                mode_str(rep.mode),
                rep.left_recursive_sccs.len(),
                rep.constraints.len(),
                rs.join(",")
            )
        }
    }
}

pub(super) fn oracle_compile_info(src: &str) -> String {
    let spec = match parse_user_grammar_spec(src) {
        Ok(s) => s,
        Err(e) => return format!("ERR:PARSE:{}", fmt_parse_err(&e)),
    };
    let g = match CompiledUserGrammar::compile(&spec) {
        Ok(c) => c,
        Err(e) => return format!("ERR:{}", fmt_verify_err(&e)),
    };
    let n = g.rule_count();
    let rs: Vec<String> = g
        .rules()
        .iter()
        .enumerate()
        .map(|(i, r)| {
            let rname = g.sym_str(r.name);
            let id_ok = g.rule_id(rname).is_some_and(|id| id.0 as usize == i);
            let bw = r
                .fixed_bit_width
                .map_or_else(|| "-".to_owned(), |v| v.to_string());
            format!(
                "{rname}/{id_ok}/{}/{}/{bw}/{}",
                r.nullable, r.is_left_recursive, r.is_pure_unconstrained_bits
            )
        })
        .collect();
    format!(
        "OK:{}:n={n}:cons={}:{}",
        mode_str(g.mode()),
        g.constraints().len(),
        rs.join(",")
    )
}

fn compile_checked(src: &str) -> Result<CompiledUserGrammar, String> {
    let spec = parse_user_grammar_spec(src).map_err(|e| format!("PARSE:{}", fmt_parse_err(&e)))?;
    CompiledUserGrammar::compile(&spec).map_err(|e| fmt_verify_err(&e))
}

pub(super) fn oracle_text_roundtrip(src: &str, root: &str, input: &str) -> String {
    let g = match compile_checked(src) {
        Ok(c) => c,
        Err(m) => return format!("COMPILE_ERR|{m}"),
    };
    let (doc, st) = match g.parse_text_with_stats(root, input) {
        Ok(pair) => pair,
        Err(e) => return format!("ERR|{}", fmt_exec_err(&e)),
    };
    let printed = match g.serialize_text(&doc) {
        Ok(s) => s,
        Err(e) => return format!("PRINT_ERR|{}", fmt_exec_err(&e)),
    };
    let doc2 = match g.parse_text(root, &printed) {
        Ok(d) => d,
        Err(e) => return format!("REPARSE_ERR|{}", fmt_exec_err(&e)),
    };
    format!(
        "OK|{printed}|nodes={}|eq={}|hits={}|cyc={}|lr={}",
        doc.node_count(),
        documents_equal(&doc, &doc2),
        st.cache_hits,
        st.cycles_closed,
        st.lr_expansions
    )
}

pub(super) fn oracle_text_recover(src: &str, root: &str, input: &str, delim: u8) -> String {
    let g = match compile_checked(src) {
        Ok(c) => c,
        Err(m) => return format!("COMPILE_ERR|{m}"),
    };
    let batch = match g.parse_text_recovering(root, input, delim) {
        Ok(b) => b,
        Err(e) => return format!("ERR|{}", fmt_exec_err(&e)),
    };
    let recs: Vec<String> = batch
        .records
        .iter()
        .map(|rec| {
            let body = match &rec.outcome {
                Ok(doc) => match g.serialize_text(doc) {
                    Ok(s) => format!("OK:{s}"),
                    Err(e) => format!("PERR:{}", fmt_exec_err(&e)),
                },
                Err(se) => format!("ERR:{}", fmt_syntax_err(se)),
            };
            format!("{}@{}={body}", rec.index, rec.stream_byte_offset)
        })
        .collect();
    format!(
        "OK|{}|{}|{}",
        batch.ok_count,
        batch.error_count,
        recs.join("|")
    )
}

pub(super) fn oracle_corpus_suite(json_lines: &str, rpc_req: &str, rpc_resp: &str) -> String {
    let j_cnt = corpus_json_grammar_spec().map_or(-1isize, |s| s.rules.len() as isize);
    let r_cnt = corpus_rpc_grammar_spec().map_or(-1isize, |s| s.rules.len() as isize);
    let j_out = match compile_corpus_json_grammar() {
        Ok(g) => match run_corpus_json_lines(&g, json_lines) {
            Ok(s) => s,
            Err(e) => fmt_exec_err(&e),
        },
        Err(e) => format!("JSON_COMPILE_ERR:{}", fmt_verify_err(&e)),
    };
    let rpc_out = match compile_corpus_rpc_grammar() {
        Ok(g) => {
            let s1 = match g.parse_text("Request", rpc_req) {
                Ok(d) => g.serialize_text(&d).unwrap_or_else(|e| fmt_exec_err(&e)),
                Err(e) => fmt_exec_err(&e),
            };
            let s2 = match g.parse_text("Response", rpc_resp) {
                Ok(d) => g.serialize_text(&d).unwrap_or_else(|e| fmt_exec_err(&e)),
                Err(e) => fmt_exec_err(&e),
            };
            format!("{s1};{s2}")
        }
        Err(e) => format!("RPC_COMPILE_ERR:{}", fmt_verify_err(&e)),
    };
    format!("{j_cnt}:{r_cnt}:true|{rpc_out}|{j_out}")
}

pub(super) fn oracle_binary_roundtrip(src: &str, root: &str, wire: &[u8]) -> String {
    let g = match compile_checked(src) {
        Ok(c) => c,
        Err(m) => return format!("COMPILE_ERR|{m}"),
    };
    let vres = g.validate_bytes(root, wire);
    let pres = g.parse_bytes(root, wire);
    match vres {
        Err(ve) => {
            let ps = match pres {
                Ok(_) => "OK".to_owned(),
                Err(pe) => fmt_exec_err(&pe),
            };
            format!("ERR|val={}|parse={ps}", fmt_exec_err(&ve))
        }
        Ok(vlen) => match pres {
            Err(pe) => format!("MISMATCH|val={vlen}|parse={}", fmt_exec_err(&pe)),
            Ok(doc) => match g.serialize_bytes(&doc) {
                Err(se) => format!("SER_ERR|{}", fmt_exec_err(&se)),
                Ok(wire2) => match g.parse_bytes(root, &wire2) {
                    Err(re) => format!("REPARSE_ERR|{}", fmt_exec_err(&re)),
                    Ok(doc2) => format!(
                        "OK|val={vlen}|hex={}|nodes={}|eq={}",
                        bytes_hex(&wire2),
                        doc.node_count(),
                        documents_equal(&doc, &doc2)
                    ),
                },
            },
        },
    }
}

pub(super) fn oracle_binary_lookup_tag(src: &str, rule: &str, field: &str, tag: i64) -> i64 {
    let Ok(g) = compile_checked(src) else {
        return -2;
    };
    g.lookup_tagged_alt(rule, field, tag).map_or(-1, i64::from)
}

pub(super) fn oracle_scalars_and_helpers(f64_bits: &[u64], f32_bits: &[u32]) -> String {
    let s64: Vec<String> = f64_bits
        .iter()
        .map(|&b| {
            let c = canonicalize_f64_bits(f64::from_bits(b));
            let n32 = canonicalize_f32_bits(f64::from_bits(c) as f32);
            format!(
                "{}={}/{n32}",
                format_scalar_canonical(ScalarValue::F64Bits(c)),
                fmt_canon_f64(f64::from_bits(c))
            )
        })
        .collect();
    let s32: Vec<String> = f32_bits
        .iter()
        .map(|&b| {
            let c = canonicalize_f32_bits(f32::from_bits(b));
            let w64 = canonicalize_f64_bits(f64::from(f32::from_bits(c)));
            format!("{}/{w64}", format_scalar_canonical(ScalarValue::F32Bits(c)))
        })
        .collect();
    let base = format!(
        "{},{},{},{},{},{},true",
        format_scalar_canonical(ScalarValue::Int(-42)),
        format_scalar_canonical(ScalarValue::UInt(99)),
        format_scalar_canonical(ScalarValue::Bool(true)),
        format_scalar_canonical(ScalarValue::Bool(false)),
        CANON_F64_NAN_BITS,
        CANON_F32_NAN_BITS
    );
    format!("{base}|{}|{}", s64.join(","), s32.join(","))
}

fn fold(acc: i64, v: i64) -> i64 {
    (acc * 31 + v) % 1_000_000_007
}

fn fold_str(acc: i64, s: &str) -> i64 {
    let mut a = fold(acc, i64::try_from(s.len()).unwrap_or(0));
    for &b in s.as_bytes() {
        a = fold(a, i64::from(b));
    }
    a
}

fn kind_code(k: RuleKind) -> i64 {
    match k {
        RuleKind::StructPhrase => 1,
        RuleKind::BinaryStruct => 2,
        RuleKind::Token => 3,
        RuleKind::Union => 4,
    }
}

fn fold_parsed_spec(acc0: i64, src: &str) -> i64 {
    match parse_user_grammar_spec(src) {
        Err(GrammarParseError::Lex(_)) => fold(acc0, 101),
        Err(GrammarParseError::UnexpectedToken { .. }) => fold(acc0, 102),
        Err(GrammarParseError::InvalidString { .. }) => fold(acc0, 103),
        Err(GrammarParseError::InvalidFacet { .. }) => fold(acc0, 104),
        Err(GrammarParseError::EmptySpec) => fold(acc0, 105),
        Ok(spec) => {
            let mut a = fold(
                fold(
                    fold(acc0, i64::try_from(spec.rules.len()).unwrap_or(0)),
                    i64::try_from(spec.exprs.len()).unwrap_or(0),
                ),
                i64::try_from(spec.facets.len()).unwrap_or(0),
            );
            for r in &spec.rules {
                a = fold(fold(a, kind_code(r.kind)), i64::from(r.body.0));
            }
            a
        }
    }
}

pub(super) fn oracle_four_way_parse_checksum(text_src: &str, bin_src: &str) -> i64 {
    let a1 = fold_parsed_spec(7, text_src);
    fold_parsed_spec(a1, bin_src)
}

pub(super) fn oracle_four_way_text_lr_checksum(src: &str, root: &str, input: &str) -> i64 {
    let Ok(g) = compile_checked(src) else {
        return -1;
    };
    let Ok((doc, st)) = g.parse_text_with_stats(root, input) else {
        return -2;
    };
    let a0 = fold(
        fold(7, i64::try_from(input.len()).unwrap_or(0)),
        i64::try_from(doc.node_count()).unwrap_or(0),
    );
    let a1 = fold(
        fold(a0, i64::try_from(st.cache_hits).unwrap_or(0)),
        i64::try_from(st.cycles_closed).unwrap_or(0),
    );
    fold(a1, i64::try_from(st.lr_expansions).unwrap_or(0))
}

pub(super) fn oracle_four_way_print_checksum() -> i64 {
    let src = "type Word = Utf8String matching grammar { alpha+ };\n\
               struct Pair grammar { a: Word b: Word }";
    let Ok(g) = compile_checked(src) else {
        return -1;
    };
    let Ok(doc) = g.parse_text("Pair", "hello   world") else {
        return -2;
    };
    let printed = g.serialize_text(&doc).unwrap_or_default();
    let a0 = fold_str(13, &printed);
    let a1 = fold_str(
        a0,
        &format_scalar_canonical(ScalarValue::F64Bits(4_614_256_656_552_045_848)),
    );
    let a2 = fold_str(
        a1,
        &format_scalar_canonical(ScalarValue::F64Bits(0x8000_0000_0000_0000)),
    );
    let a3 = fold_str(
        a2,
        &format_scalar_canonical(ScalarValue::F64Bits(0x3E7A_D7F2_9ABC_AF48)),
    );
    fold_str(
        a3,
        &format_scalar_canonical(ScalarValue::F32Bits(0x3FC0_0000)),
    )
}

pub(super) fn oracle_four_way_text_checksum(
    src: &str,
    root: &str,
    input: &str,
    stream: &str,
) -> i64 {
    let Ok(g) = compile_checked(src) else {
        return 1;
    };
    let Ok((doc, st)) = g.parse_text_with_stats(root, input) else {
        return 2;
    };
    let Ok(printed) = g.serialize_text(&doc) else {
        return 3;
    };
    let Ok(doc2) = g.parse_text(root, &printed) else {
        return 4;
    };
    let a0 = fold(
        fold(7, i64::try_from(g.rule_count()).unwrap_or(0)),
        i64::try_from(doc.node_count()).unwrap_or(0),
    );
    let a1 = fold(
        fold(a0, i64::from(documents_equal(&doc, &doc2))),
        i64::try_from(st.cache_hits).unwrap_or(0),
    );
    let a2 = fold(
        fold(
            fold_str(a1, &printed),
            i64::try_from(st.cycles_closed).unwrap_or(0),
        ),
        i64::try_from(st.lr_expansions).unwrap_or(0),
    );
    let Ok(b) = g.parse_text_recovering(root, stream, b'\n') else {
        return 5;
    };
    fold(
        fold(
            fold(a2, i64::try_from(b.records.len()).unwrap_or(0)),
            i64::try_from(b.ok_count).unwrap_or(0),
        ),
        i64::try_from(b.error_count).unwrap_or(0),
    )
}

pub(super) fn oracle_four_way_binary_checksum(
    src: &str,
    root: &str,
    wire: &[u8],
    tag_field: &str,
    tag_val: i64,
) -> i64 {
    let Ok(g) = compile_checked(src) else {
        return 11;
    };
    let Ok(vlen) = g.validate_bytes(root, wire) else {
        return 12;
    };
    let Ok(doc) = g.parse_bytes(root, wire) else {
        return 13;
    };
    let Ok(wire2) = g.serialize_bytes(&doc) else {
        return 14;
    };
    let Ok(doc2) = g.parse_bytes(root, &wire2) else {
        return 15;
    };
    let a0 = fold(
        fold(17, i64::try_from(vlen).unwrap_or(0)),
        i64::try_from(doc.node_count()).unwrap_or(0),
    );
    let a1 = fold(a0, i64::from(documents_equal(&doc, &doc2)));
    let alt = g
        .lookup_tagged_alt(root, tag_field, tag_val)
        .map_or(999, i64::from);
    let mut a = fold(fold(a1, alt), i64::try_from(wire2.len()).unwrap_or(0));
    for &b in &wire2 {
        a = fold(a, i64::from(b));
    }
    a
}

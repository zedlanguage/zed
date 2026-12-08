//! Functional, `ZirModule` validation, BTA integration, BLAKE3 digest
//! invariance, `StageLimits(W, M)` metering, and cache tests for
//! `zed_stage::grammar_mix` (`R7-03b/user-grammar`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_stage::grammar_mix::{
    DOM_USER_GRAMMAR_PLAN, GrammarMixCache, GrammarMixError, compute_combined_plan_digest,
    compute_spec_digest, stage_user_grammar, stage_user_grammar_cached, stage_user_grammar_source,
};
use zed_stage::{BtaConfig, BtaSeeds, StageLimits, analyze_bta};
use zed_syntax::user_grammar::{
    CORPUS_JSON_GRAMMAR_SOURCE, CORPUS_RPC_GRAMMAR_SOURCE, GrammarMode, GrammarParseError,
    GrammarVerifyError, RelationalConstraint, RuleKind, corpus_json_grammar_spec, documents_equal,
    parse_user_grammar_spec,
};
use zed_zir::{ConstVal, NodeKind, ZirModule, ZirType, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn stages_corpus_07_json_grammar_into_validated_parser_and_printer_zir() -> TestRes {
    let plan = stage_user_grammar_source(CORPUS_JSON_GRAMMAR_SOURCE, StageLimits::default())?;
    assert_eq!(plan.mode, GrammarMode::Text);
    assert_eq!(plan.rule_plans.len(), 7);
    assert_eq!(plan.summary.rule_count, 7);
    assert!(plan.summary.parser_node_count > 0);
    assert!(plan.summary.printer_node_count > 0);
    assert!(plan.summary.budget.work_used > 0);
    assert!(plan.summary.budget.mem_used_bytes > 0);

    // Both specialized ZIR modules must validate cleanly and pass R7 BTA analysis.
    validate_module(&plan.parser_zir)?;
    validate_module(&plan.printer_zir)?;
    assert_eq!(plan.parser_zir.funcs.len(), 14);
    assert_eq!(plan.printer_zir.funcs.len(), 7);

    let bta_p = analyze_bta(
        &plan.parser_zir,
        &BtaSeeds::default(),
        &plan.zir_interner,
        BtaConfig::default(),
    )?;
    let bta_s = analyze_bta(
        &plan.printer_zir,
        &BtaSeeds::default(),
        &plan.zir_interner,
        BtaConfig::default(),
    )?;
    assert_eq!(bta_p.funcs.len(), 14);
    assert_eq!(bta_s.funcs.len(), 7);

    // Compiled grammar embedded in the staged plan round-trips Corpus #7 JSON.
    let doc = plan.compiled.parse_text(
        "Json",
        r#"{"a": 1, "b": [true, false, null], "c": {"d": "x y"}}"#,
    )?;
    let printed = plan.compiled.serialize_text(&doc)?;
    assert_eq!(printed, r#"{"a":1,"b":[true,false,null],"c":{"d":"x y"}}"#);
    let doc2 = plan.compiled.parse_text("Json", &printed)?;
    assert!(documents_equal(&doc, &doc2));
    Ok(())
}

#[test]
fn digests_are_declaration_order_invariant_and_content_sensitive() -> TestRes {
    let orig = stage_user_grammar_source(CORPUS_JSON_GRAMMAR_SOURCE, StageLimits::default())?;

    // Reverse declaration order of top-level rules: digests MUST remain identical!
    let permuted_src = r#"
        type Json    = JsonObj | JsonArr | JsonStr | JsonNum | JsonLit;
        type JsonLit = Utf8String matching grammar { "true" | "false" | "null" };
        type JsonNum = Utf8String matching grammar { "-"? digit+ ("." digit+)? };
        type JsonStr = Utf8String matching grammar { "\"" (alpha | digit | " ")* "\"" };
        struct JsonArr grammar { "[" items: Json* sep "," "]" }
        struct JsonObj grammar { "{" entries: KeyVal* sep "," "}" }
        struct KeyVal  grammar { key: JsonStr ":" value: Json }
    "#;
    let perm = stage_user_grammar_source(permuted_src, StageLimits::default())?;
    assert_eq!(orig.summary.spec_digest, perm.summary.spec_digest);
    assert_eq!(
        orig.summary.parser_zir_digest,
        perm.summary.parser_zir_digest
    );
    assert_eq!(
        orig.summary.printer_zir_digest,
        perm.summary.printer_zir_digest
    );
    assert_eq!(orig.summary.combined_digest, perm.summary.combined_digest);

    // Mutating any literal or ordered-choice order MUST change the digest!
    let altered_src = CORPUS_JSON_GRAMMAR_SOURCE.replace(
        r#""true" | "false" | "null""#,
        r#""false" | "true" | "null""#,
    );
    let altered = stage_user_grammar_source(&altered_src, StageLimits::default())?;
    assert_ne!(orig.summary.spec_digest, altered.summary.spec_digest);
    assert_ne!(
        orig.summary.combined_digest,
        altered.summary.combined_digest
    );

    // Verify manual combined digest helper matches stored summary digest.
    let recomputed = compute_combined_plan_digest(
        orig.mode,
        orig.summary.spec_digest,
        orig.summary.parser_zir_digest,
        orig.summary.printer_zir_digest,
    );
    assert_eq!(recomputed, orig.summary.combined_digest);
    assert_eq!(DOM_USER_GRAMMAR_PLAN, 0x7A);
    Ok(())
}

#[test]
fn stages_corpus_30_rpc_left_recursive_and_binary_wire_grammars() -> TestRes {
    // 1. Corpus #30 RPC grammar
    let rpc_plan = stage_user_grammar_source(CORPUS_RPC_GRAMMAR_SOURCE, StageLimits::default())?;
    assert_eq!(rpc_plan.mode, GrammarMode::Text);
    assert_eq!(rpc_plan.rule_plans.len(), 8);
    validate_module(&rpc_plan.parser_zir)?;
    validate_module(&rpc_plan.printer_zir)?;

    // 2. Guarded left-recursive expression grammar
    let lr_src = r#"
        type Num = Utf8String matching grammar { digit+ };
        struct AddExpr grammar { lhs: Expr "+" rhs: Atom }
        struct Atom    grammar { n: Num }
        type Expr = AddExpr | Atom;
    "#;
    let lr_plan = stage_user_grammar_source(lr_src, StageLimits::default())?;
    assert!(
        lr_plan
            .rule_plans
            .iter()
            .any(|p| p.rule_name == "Expr" && p.is_left_recursive)
    );
    validate_module(&lr_plan.parser_zir)?;
    validate_module(&lr_plan.printer_zir)?;

    // 3. Binary wire grammar with endian, bitorder, length(f), tagged(f, ...), terminated(0)
    let bin_src = r#"
        struct Elem grammar { v: u16 with endian(#little) }
        struct Frame grammar {
            bytes(0xCA, 0xFE)
            hi: int with bits(4) with bitorder(#msb)
            lo: int with bits(4) with bitorder(#msb)
            n: u8
            xs: Elem* with length(n)
            tag: u8
            body: (u16 with endian(#big) | u32 with endian(#little)) with tagged(tag, 1, 2)
            name: u8 with terminated(0)
        }
    "#;
    let bin_plan = stage_user_grammar_source(bin_src, StageLimits::default())?;
    assert_eq!(bin_plan.mode, GrammarMode::Binary);
    assert_eq!(bin_plan.rule_plans.len(), 2);
    assert!(
        bin_plan
            .rule_plans
            .iter()
            .any(|p| p.rule_name == "Elem" && p.fixed_bit_width == Some(16))
    );
    assert!(
        bin_plan
            .rule_plans
            .iter()
            .all(|p| p.kind == RuleKind::BinaryStruct)
    );
    assert!(
        bin_plan
            .constraints
            .iter()
            .any(|c| matches!(c, RelationalConstraint::FieldCount { .. }))
    );
    assert!(
        bin_plan
            .constraints
            .iter()
            .any(|c| matches!(c, RelationalConstraint::TaggedUnion { .. }))
    );
    validate_module(&bin_plan.parser_zir)?;
    validate_module(&bin_plan.printer_zir)?;
    Ok(())
}

#[test]
fn enforces_stage_limits_w_and_m_and_propagates_parse_and_verify_errors() -> TestRes {
    let spec = corpus_json_grammar_spec()?;

    // Tight work limit W refuses deterministically.
    let tight_w = StageLimits {
        work_limit: 5,
        ..StageLimits::default()
    };
    assert!(matches!(
        stage_user_grammar(&spec, tight_w),
        Err(GrammarMixError::WorkLimitExceeded { limit: 5, .. })
    ));

    // Tight memory limit M refuses deterministically.
    let tight_m = StageLimits {
        mem_limit_bytes: 128,
        ..StageLimits::default()
    };
    assert!(matches!(
        stage_user_grammar(&spec, tight_m),
        Err(GrammarMixError::MemoryLimitExceeded { limit: 128, .. })
    ));

    // Parse error propagation.
    assert!(matches!(
        stage_user_grammar_source("", StageLimits::default()),
        Err(GrammarMixError::Parse(GrammarParseError::EmptySpec))
    ));

    // Verification error propagation (mixed text & binary).
    assert!(matches!(
        stage_user_grammar_source(
            r#"struct Mix grammar { "a" x: u16 with endian(#big) }"#,
            StageLimits::default()
        ),
        Err(GrammarMixError::Verify(
            GrammarVerifyError::MixedTextAndBinary { .. }
        ))
    ));
    Ok(())
}

#[test]
fn content_addressed_grammar_mix_cache_hits_on_permuted_equivalent_specs() -> TestRes {
    let mut cache = GrammarMixCache::new();
    assert!(cache.is_empty());

    let spec1 = corpus_json_grammar_spec()?;
    let s1 = stage_user_grammar_cached(&spec1, StageLimits::default(), &mut cache)?;
    assert_eq!(cache.misses(), 1);
    assert_eq!(cache.hits(), 0);
    assert_eq!(cache.len(), 1);

    let permuted = parse_user_grammar_spec(
        r#"
            type Json    = JsonObj | JsonArr | JsonStr | JsonNum | JsonLit;
            struct KeyVal  grammar { key: JsonStr ":" value: Json }
            type JsonLit = Utf8String matching grammar { "true" | "false" | "null" };
            type JsonNum = Utf8String matching grammar { "-"? digit+ ("." digit+)? };
            type JsonStr = Utf8String matching grammar { "\"" (alpha | digit | " ")* "\"" };
            struct JsonArr grammar { "[" items: Json* sep "," "]" }
            struct JsonObj grammar { "{" entries: KeyVal* sep "," "}" }
        "#,
    )?;
    let s2 = stage_user_grammar_cached(&permuted, StageLimits::default(), &mut cache)?;
    assert_eq!(cache.misses(), 1);
    assert_eq!(cache.hits(), 1);
    assert_eq!(s1, s2);

    let digest = compute_spec_digest(&permuted, GrammarMode::Text);
    assert_eq!(cache.get(&digest), Some(&s1));
    cache.insert(s2);
    assert_eq!(cache.len(), 1);
    Ok(())
}

#[test]
fn stages_all_char_classes_scalars_facets_and_progressive_budget_limits() -> TestRes {
    // Rich text grammar covering `alnum`, `space`, `any`, `bool`, `f64`, `f32`, and `with alt(w)`.
    let rich_text = r#"
        type W = Utf8String matching grammar { alnum+ };
        type Sp = Utf8String matching grammar { "[" space+ "]" };
        type Ch = Utf8String matching grammar { "'" any "'" };
        struct AllText grammar {
            ("a" x: int b: bool d: f64 f: f32) | ("ab" y: W s: Sp? ":" c: Ch with alt(w))
        }
    "#;
    let plan_t = stage_user_grammar_source(rich_text, StageLimits::default())?;
    validate_module(&plan_t.parser_zir)?;
    validate_module(&plan_t.printer_zir)?;
    assert_const_types_match(&plan_t.parser_zir, true)?;
    assert_const_types_match(&plan_t.printer_zir, false)?;

    // Rich binary grammar covering `u64`, `i8`, `i16`, `i32`, `i64`, `f64`, `f32`,
    // `bitorder(#lsb)`, `at(offset)`, `bytes(...)` capture, `terminated`, and `tagged`.
    let rich_bin = r#"
        struct AllBin grammar {
            tag_bytes: bytes(0xAA, 0xBB)
            lo: u8 with bits(4) with bitorder(#lsb)
            hi: u8 with bits(4) with bitorder(#msb)
            a: i8
            b: i16 with endian(#big)
            c: i32 with endian(#little)
            d: i64 with endian(#big)
            e: u64 with endian(#little)
            f: f32 with endian(#big)
            g: f64 with endian(#little)
            h: u8 with at(35)
            t: u8
            u: (u8 | u16 with endian(#big)) with tagged(t, 1, 2)
            tail: u8* with terminated(0)
        }
    "#;
    let plan_b = stage_user_grammar_source(rich_bin, StageLimits::default())?;
    validate_module(&plan_b.parser_zir)?;
    validate_module(&plan_b.printer_zir)?;
    assert_const_types_match(&plan_b.parser_zir, true)?;
    assert_const_types_match(&plan_b.printer_zir, false)?;

    // Progressive StageLimits(W, M) sweep hits budget checks inside `stage_user_grammar`,
    // `lower_grammar_zir_plans`, `emit_parser_func`, and `emit_printer_func`.
    let spec_t = parse_user_grammar_spec(rich_text)?;
    let spec_b = parse_user_grammar_spec(rich_bin)?;
    for spec in [&spec_t, &spec_b] {
        let mut saw_work_err = false;
        for w in 1..60u64 {
            let lim = StageLimits {
                work_limit: w,
                ..StageLimits::default()
            };
            if matches!(
                stage_user_grammar(spec, lim),
                Err(GrammarMixError::WorkLimitExceeded { .. })
            ) {
                saw_work_err = true;
            }
        }
        assert!(saw_work_err);

        let mut saw_mem_err = false;
        for step in 1..40usize {
            let lim = StageLimits {
                mem_limit_bytes: step * 128,
                ..StageLimits::default()
            };
            if matches!(
                stage_user_grammar(spec, lim),
                Err(GrammarMixError::MemoryLimitExceeded { .. })
            ) {
                saw_mem_err = true;
            }
        }
        assert!(saw_mem_err);
    }

    // `stage_user_grammar_cached` error propagation (verify error + tight StageLimits).
    let mut cache = GrammarMixCache::new();
    let bad_spec = parse_user_grammar_spec(r#"struct Bad grammar { "a" x: u8 }"#)?;
    assert!(matches!(
        stage_user_grammar_cached(&bad_spec, StageLimits::default(), &mut cache),
        Err(GrammarMixError::Verify(_))
    ));
    let tiny = StageLimits {
        work_limit: 1,
        ..StageLimits::default()
    };
    assert!(matches!(
        stage_user_grammar_cached(&spec_t, tiny, &mut cache),
        Err(GrammarMixError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

fn assert_const_types_match(module: &ZirModule, expect_float_consts: bool) -> TestRes {
    let mut saw_f64 = false;
    let mut saw_f32 = false;
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Const(cid) = node.kind else {
            continue;
        };
        let cv = module.consts.get(cid).ok_or("missing const value")?;
        let outs = module.node_outputs(nid).ok_or("missing const outputs")?;
        let fact = outs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .ok_or("missing const edge fact")?;
        match (&fact.ty, cv) {
            (ZirType::F64, ConstVal::F64(_)) => saw_f64 = true,
            (ZirType::F32, ConstVal::F32(_)) => saw_f32 = true,
            (ZirType::Int, ConstVal::Int(_))
            | (ZirType::Bool, ConstVal::Bool(_))
            | (ZirType::Unit, ConstVal::Unit)
            | (ZirType::Str, ConstVal::Str(_))
            | (ZirType::Bytes, ConstVal::Bytes(_))
            | (ZirType::Atom(_), ConstVal::Atom(_))
            | (ZirType::Unknown, ConstVal::Str(_) | ConstVal::Bytes(_)) => {}
            (ty, other) => {
                return Err(format!("const type mismatch: edge {ty:?} vs const {other:?}").into());
            }
        }
    }
    if expect_float_consts {
        assert!(saw_f64, "expected ConstVal::F64 on ZirType::F64 edge");
        assert!(saw_f32, "expected ConstVal::F32 on ZirType::F32 edge");
    }
    Ok(())
}

#[test]
fn u4_r6_binary_signed_endian_at_offset_and_bitfield_lowering() -> TestRes {
    let src = r#"
        struct BinCov grammar {
            t8: i8 with at(0)
            p1: (u8 | u16 with endian(#big)) with tagged(t8, 1, 2)
            n16: i16 with endian(#little)
            arr1: u8* with length(n16)
            n32: u32 with endian(#big)
            arr2: u8* with length(n32)
            ti32: i32 with endian(#little)
            p2: (u8 | u16 with endian(#big)) with tagged(ti32, 1, 2)
            n64: u64 with endian(#big)
            arr3: u8* with length(n64)
            hi: u8 with bits(4) with bitorder(#msb)
            lo: u8 with bits(4) with bitorder(#msb)
        }
    "#;
    let plan = stage_user_grammar_source(src, StageLimits::default())?;
    assert_eq!(plan.mode, GrammarMode::Binary);
    validate_module(&plan.parser_zir)?;
    validate_module(&plan.printer_zir)?;
    Ok(())
}

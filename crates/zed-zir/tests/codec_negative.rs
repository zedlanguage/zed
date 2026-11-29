//! Malformed, truncated, adversarial anti-OOM binary and text codec negative tests.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    BINARY_FLAGS_FULL, BINARY_MAGIC, BINARY_VERSION, CodecError, ConstVal, EdgeFact, ModuleBuilder,
    ParamSpec, PrimOp, ZirModule, ZirType, decode_binary, decode_text, encode_binary, encode_text,
};

type TestRes = Result<(), Box<dyn Error>>;

fn valid_sample(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let f = interner.intern("sample");
    let x = interner.intern("x");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f, &[ParamSpec::named(x, int_f.clone())], true, span)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(r0, ConstVal::Int(Int::from(5)), int_f.clone(), span)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c], int_f, span)?;
    b.set_region_results(r0, &[sum])?;
    Ok(b.finish())
}

fn bin_header() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&BINARY_MAGIC);
    out.extend_from_slice(&BINARY_VERSION.to_le_bytes());
    out.extend_from_slice(&BINARY_FLAGS_FULL.to_le_bytes());
    out
}

#[test]
fn binary_rejects_every_truncated_prefix_and_trailing_bytes() -> TestRes {
    let mut interner = Interner::new();
    let module = valid_sample(&mut interner)?;
    let encoded = encode_binary(&module, &interner)?;

    for cut in 0..encoded.len() {
        let mut scratch = Interner::new();
        let res = decode_binary(&encoded[..cut], &mut scratch);
        assert!(res.is_err(), "truncated prefix len {cut} must fail");
    }

    let mut trailing = encoded.clone();
    trailing.push(0x99);
    assert!(matches!(
        decode_binary(&trailing, &mut Interner::new()),
        Err(CodecError::TrailingBytes { remaining: 1 })
    ));

    // Deterministic single-byte mutation sweep must never panic.
    for pos in 0..encoded.len() {
        for delta in [0x01u8, 0x80, 0xff] {
            let mut mutated = encoded.clone();
            mutated[pos] ^= delta;
            let _ = decode_binary(&mutated, &mut Interner::new());
        }
    }
    Ok(())
}

#[test]
fn binary_rejects_bad_headers_huge_oom_counts_and_invalid_tags() -> TestRes {
    let mut interner = Interner::new();

    assert!(matches!(
        decode_binary(b"NOPE\x01\x00\x00\x00", &mut interner),
        Err(CodecError::InvalidMagic)
    ));
    assert!(matches!(
        decode_binary(b"ZIR\0\x09\x00\x00\x00", &mut interner),
        Err(CodecError::UnsupportedVersion { version: 9 })
    ));
    assert!(matches!(
        decode_binary(b"ZIR\0\x01\x00\x01\x00", &mut interner),
        Err(CodecError::UnsupportedFlags { flags: 1 })
    ));

    let mut huge_syms = bin_header();
    huge_syms.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(
        decode_binary(&huge_syms, &mut interner),
        Err(CodecError::Truncated { .. })
    ));

    let mut bad_utf8 = bin_header();
    bad_utf8.extend_from_slice(&1u32.to_le_bytes());
    bad_utf8.extend_from_slice(&2u32.to_le_bytes());
    bad_utf8.extend_from_slice(&[0xff, 0xfe]);
    assert!(matches!(
        decode_binary(&bad_utf8, &mut interner),
        Err(CodecError::InvalidUtf8 { .. })
    ));

    let mut bad_opt = bin_header();
    bad_opt.extend_from_slice(&0u32.to_le_bytes());
    bad_opt.push(7);
    assert!(matches!(
        decode_binary(&bad_opt, &mut interner),
        Err(CodecError::UnknownTag {
            what: "option",
            tag: 7,
            ..
        })
    ));

    let mut bad_const = bin_header();
    bad_const.extend_from_slice(&0u32.to_le_bytes());
    bad_const.push(0);
    bad_const.extend_from_slice(&1u32.to_le_bytes());
    bad_const.push(99);
    assert!(matches!(
        decode_binary(&bad_const, &mut interner),
        Err(CodecError::UnknownTag {
            what: "const",
            tag: 99,
            ..
        })
    ));

    let mut bad_bool = bin_header();
    bad_bool.extend_from_slice(&0u32.to_le_bytes());
    bad_bool.push(0);
    bad_bool.extend_from_slice(&1u32.to_le_bytes());
    bad_bool.push(1);
    bad_bool.push(2);
    assert!(matches!(
        decode_binary(&bad_bool, &mut interner),
        Err(CodecError::InvalidBool { byte: 2, .. })
    ));

    let mut bad_rat = bin_header();
    bad_rat.extend_from_slice(&0u32.to_le_bytes());
    bad_rat.push(0);
    bad_rat.extend_from_slice(&1u32.to_le_bytes());
    bad_rat.push(3);
    bad_rat.push(0);
    bad_rat.extend_from_slice(&5i64.to_le_bytes());
    bad_rat.push(0);
    bad_rat.extend_from_slice(&0i64.to_le_bytes());
    assert!(matches!(
        decode_binary(&bad_rat, &mut interner),
        Err(CodecError::InvalidRatDenominator { .. })
    ));

    let mut bad_int = bin_header();
    bad_int.extend_from_slice(&0u32.to_le_bytes());
    bad_int.push(0);
    bad_int.extend_from_slice(&1u32.to_le_bytes());
    bad_int.push(2);
    bad_int.push(9);
    assert!(matches!(
        decode_binary(&bad_int, &mut interner),
        Err(CodecError::UnknownTag { what: "int", .. })
    ));

    let mut bad_sym = bin_header();
    bad_sym.extend_from_slice(&0u32.to_le_bytes());
    bad_sym.push(0);
    bad_sym.extend_from_slice(&1u32.to_le_bytes());
    bad_sym.push(8);
    bad_sym.extend_from_slice(&3u32.to_le_bytes());
    assert!(matches!(
        decode_binary(&bad_sym, &mut interner),
        Err(CodecError::SymbolOutOfBounds { index: 3, .. })
    ));

    let mut broken = valid_sample(&mut interner)?;
    broken.edge_facts.pop();
    assert!(matches!(
        encode_binary(&broken, &interner),
        Err(CodecError::Validation(_))
    ));
    assert!(matches!(
        encode_text(&broken, &interner),
        Err(CodecError::Validation(_))
    ));
    let mut broken_spans = valid_sample(&mut interner)?;
    broken_spans.node_spans.pop();
    assert!(matches!(
        encode_binary(&broken_spans, &interner),
        Err(CodecError::Validation(_))
    ));
    assert!(matches!(
        encode_text(&broken_spans, &interner),
        Err(CodecError::Validation(_))
    ));
    Ok(())
}

#[test]
fn text_codec_rejects_syntax_escape_literal_and_schema_errors() -> TestRes {
    let mut interner = Interner::new();
    let sample = valid_sample(&mut interner)?;
    let good = encode_text(&sample, &interner)?;

    let with_comments = format!("; header comment\n  {good} ; trailing comment\n");
    assert_eq!(decode_text(&with_comments, &mut interner)?, sample);

    let bad_cases = [
        "",
        "not-an-sexpr",
        "(zir-module (version 99) (entry none) (consts) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry bad) (consts) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c1 unit)) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (bool maybe))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (int 12abc))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (rat 1/0))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (f64 nope))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (f32 nope))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (bytes #x0))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (bytes #xzz))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (bytes deadbeef))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"unterminated))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\q\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\u{}\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\u{d800}\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\u{1234567}\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\u1234\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (bogus 1))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts) (values) (nodes) (regions) (funcs)) trailing",
    ];
    for (idx, bad) in bad_cases.iter().enumerate() {
        let res = decode_text(bad, &mut interner);
        assert!(
            matches!(res, Err(CodecError::Text { .. })),
            "bad case #{idx} should return CodecError::Text, got {res:?}"
        );
    }

    let replacements = [
        ("(origin param", "(origin bogus"),
        ("(ty int)", "(ty bogus_ty)"),
        ("(alias unknown)", "(alias bogus_alias)"),
        ("(purity pure)", "(purity bogus_purity)"),
        ("(cost unknown)", "(cost bogus_cost)"),
        ("(prim add)", "(prim bogus_op)"),
        ("(kind function)", "(kind bogus_kind)"),
        ("(span synthetic)", "(span bad 0 1)"),
        ("(v0 ", "(v9 "),
        ("(n0 ", "(n9 "),
        ("(r0 ", "(r9 "),
        ("(f0 ", "(f9 "),
    ];
    for (from, to) in replacements {
        let corrupted = good.replacen(from, to, 1);
        assert_ne!(corrupted, good, "replacement `{from}` did not match sample");
        assert!(
            decode_text(&corrupted, &mut interner).is_err(),
            "corrupted `{from}` -> `{to}` must fail"
        );
    }
    Ok(())
}

//! Targeted binary and text decoder negative-branch coverage tests.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    BINARY_FLAGS_FULL, BINARY_MAGIC, BINARY_VERSION, CodecError, ConstVal, EdgeFact, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, decode_binary, decode_text, encode_text,
};

type TestRes = Result<(), Box<dyn Error>>;

fn hdr() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&BINARY_MAGIC);
    out.extend_from_slice(&BINARY_VERSION.to_le_bytes());
    out.extend_from_slice(&BINARY_FLAGS_FULL.to_le_bytes());
    out
}

/// Builds a binary prefix with `sym_count` symbols, `entry = None`, `consts = []`, and 1 value header.
fn bin_with_one_value_prefix() -> Vec<u8> {
    let mut b = hdr();
    b.extend_from_slice(&0u32.to_le_bytes()); // 0 syms
    b.push(0); // entry = None
    b.extend_from_slice(&0u32.to_le_bytes()); // 0 consts
    b.extend_from_slice(&1u32.to_le_bytes()); // 1 value
    b.extend_from_slice(&0u32.to_le_bytes()); // region r0
    b.push(0); // origin = RegionParam
    b.extend_from_slice(&0u32.to_le_bytes()); // region r0
    b.extend_from_slice(&0u32.to_le_bytes()); // index 0
    b.push(0); // name = None
    b
}

#[test]
fn binary_decoder_exercises_all_tag_and_bounds_error_branches() {
    let mut int = Interner::new();

    // 1. Unknown type tag & truncated Array/Fn types & OOB Atom type symbol.
    let mut bad_ty = bin_with_one_value_prefix();
    bad_ty.push(99);
    bad_ty.extend_from_slice(&[0u8; 20]);
    assert!(matches!(
        decode_binary(&bad_ty, &mut int),
        Err(CodecError::UnknownTag { what: "type", .. })
    ));

    let mut bad_atom_ty = bin_with_one_value_prefix();
    bad_atom_ty.push(9); // Atom type
    bad_atom_ty.push(1); // Some
    bad_atom_ty.extend_from_slice(&7u32.to_le_bytes()); // OOB sym 7
    bad_atom_ty.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_atom_ty, &mut int),
        Err(CodecError::SymbolOutOfBounds { index: 7, .. })
    ));

    let mut trunc_arr = bin_with_one_value_prefix();
    trunc_arr.push(12); // Array with 0 remaining bytes
    assert!(matches!(
        decode_binary(&trunc_arr, &mut int),
        Err(CodecError::Truncated { .. })
    ));

    let mut trunc_fn = bin_with_one_value_prefix();
    trunc_fn.push(13); // Fn
    trunc_fn.extend_from_slice(&4u32.to_le_bytes()); // 4 params
    trunc_fn.extend_from_slice(&4u32.to_le_bytes()); // 4 results
    trunc_fn.extend_from_slice(&[0u8; 4]); // only 4 bytes left < 8
    assert!(matches!(
        decode_binary(&trunc_fn, &mut int),
        Err(CodecError::Truncated { .. })
    ));

    // 2. Domain sub-tags: opt_domain, opt_interval, opt_int, opt_congruence, opt_finite_set.
    let mut bad_dom = bin_with_one_value_prefix();
    bad_dom.push(3); // ty = Int
    bad_dom.push(9); // bad opt_domain tag
    bad_dom.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_dom, &mut int),
        Err(CodecError::UnknownTag {
            what: "opt_domain",
            ..
        })
    ));

    let mut bad_iv = bin_with_one_value_prefix();
    bad_iv.push(3); // ty = Int
    bad_iv.push(1); // Some domain
    bad_iv.push(0); // is_bottom = false
    bad_iv.push(9); // bad opt_interval tag
    bad_iv.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_iv, &mut int),
        Err(CodecError::UnknownTag {
            what: "opt_interval",
            ..
        })
    ));

    let mut bad_opt_int = bin_with_one_value_prefix();
    bad_opt_int.push(3);
    bad_opt_int.push(1);
    bad_opt_int.push(0);
    bad_opt_int.push(1); // Some interval
    bad_opt_int.push(9); // bad opt_int tag
    bad_opt_int.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_opt_int, &mut int),
        Err(CodecError::UnknownTag {
            what: "opt_int",
            ..
        })
    ));

    let mut bad_cong = bin_with_one_value_prefix();
    bad_cong.push(3);
    bad_cong.push(1);
    bad_cong.push(0);
    bad_cong.push(0); // None interval
    bad_cong.push(9); // bad opt_congruence
    bad_cong.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_cong, &mut int),
        Err(CodecError::UnknownTag {
            what: "opt_congruence",
            ..
        })
    ));

    let mut bad_set = bin_with_one_value_prefix();
    bad_set.push(3);
    bad_set.push(1);
    bad_set.push(0);
    bad_set.push(0); // None interval
    bad_set.push(0); // None congruence
    bad_set.push(9); // bad opt_finite_set
    bad_set.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_set, &mut int),
        Err(CodecError::UnknownTag {
            what: "opt_finite_set",
            ..
        })
    ));

    // 3. Alias / Purity / Cost / FactAddr / ValueOrigin bad tags.
    for (idx, what) in [
        (0usize, "alias"),
        (1, "purity"),
        (2, "cost"),
        (3, "fact_addr"),
    ] {
        let mut buf = bin_with_one_value_prefix();
        buf.push(3); // ty = Int
        buf.push(0); // domain = None
        let mut tags = [0u8, 0, 0, 0];
        tags[idx] = 9;
        buf.extend_from_slice(&tags);
        buf.extend_from_slice(&[0u8; 16]);
        assert!(matches!(
            decode_binary(&buf, &mut int),
            Err(CodecError::UnknownTag { what: w, .. }) if w == what
        ));
    }

    // 4. Node bad tags: span, node_kind, prim_op, port_op, region_kind.
    let node_prefix = |syms: &[&str]| {
        let mut b = hdr();
        b.extend_from_slice(&(syms.len() as u32).to_le_bytes());
        for s in syms {
            b.extend_from_slice(&(s.len() as u32).to_le_bytes());
            b.extend_from_slice(s.as_bytes());
        }
        b.push(0); // entry = None
        b.extend_from_slice(&0u32.to_le_bytes()); // 0 consts
        b.extend_from_slice(&0u32.to_le_bytes()); // 0 values
        b.extend_from_slice(&1u32.to_le_bytes()); // 1 node
        b.extend_from_slice(&0u32.to_le_bytes()); // region r0
        b
    };

    let mut bad_span = node_prefix(&[]);
    bad_span.push(9); // bad span tag
    bad_span.extend_from_slice(&[0u8; 20]);
    assert!(matches!(
        decode_binary(&bad_span, &mut int),
        Err(CodecError::UnknownTag { what: "span", .. })
    ));

    let mut bad_nk = node_prefix(&[]);
    bad_nk.push(0); // synthetic span
    bad_nk.extend_from_slice(&0u32.to_le_bytes()); // 0 inputs
    bad_nk.extend_from_slice(&0u32.to_le_bytes()); // 0 outputs
    bad_nk.push(99); // bad node_kind
    bad_nk.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_nk, &mut int),
        Err(CodecError::UnknownTag {
            what: "node_kind",
            ..
        })
    ));

    let mut bad_prim = node_prefix(&[]);
    bad_prim.push(0);
    bad_prim.extend_from_slice(&0u32.to_le_bytes());
    bad_prim.extend_from_slice(&0u32.to_le_bytes());
    bad_prim.push(1); // Prim
    bad_prim.push(250); // bad prim_op
    bad_prim.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_prim, &mut int),
        Err(CodecError::UnknownTag {
            what: "prim_op",
            ..
        })
    ));

    let mut bad_port = node_prefix(&["io"]);
    bad_port.push(0);
    bad_port.extend_from_slice(&0u32.to_le_bytes());
    bad_port.extend_from_slice(&0u32.to_le_bytes());
    bad_port.push(8); // PortCall
    bad_port.extend_from_slice(&0u32.to_le_bytes()); // sym 0
    bad_port.push(9); // bad port_op
    bad_port.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_port, &mut int),
        Err(CodecError::UnknownTag {
            what: "port_op",
            ..
        })
    ));

    let mut bad_rk = hdr();
    bad_rk.extend_from_slice(&0u32.to_le_bytes()); // 0 syms
    bad_rk.push(0); // entry = None
    bad_rk.extend_from_slice(&0u32.to_le_bytes()); // 0 consts
    bad_rk.extend_from_slice(&0u32.to_le_bytes()); // 0 values
    bad_rk.extend_from_slice(&0u32.to_le_bytes()); // 0 nodes
    bad_rk.extend_from_slice(&1u32.to_le_bytes()); // 1 region
    bad_rk.push(99); // bad region_kind
    bad_rk.extend_from_slice(&[0u8; 16]);
    assert!(matches!(
        decode_binary(&bad_rk, &mut int),
        Err(CodecError::UnknownTag {
            what: "region_kind",
            ..
        })
    ));
}

#[test]
fn text_decoder_exercises_lexer_and_compound_error_branches() -> TestRes {
    let mut int = Interner::new();
    let f = int.intern("f");
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f,
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, s) = b.emit_prim(
        r0,
        PrimOp::Add,
        &[p0[0], c],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(r0, &[s])?;
    let base = b.finish();
    let good = encode_text(&base, &int)?;

    // Also test integer-only rational syntax (`5r`), uppercase hex `\u{1F980}`, and multiline string.
    let valid_alt = "(zir-module (version 1) (entry none)\n\
      (consts (c0 (rat 5r)) (c1 (str \"line1\n\\u{1F980}\")))\n\
      (values) (nodes) (regions) (funcs))";
    let parsed_alt = decode_text(valid_alt, &mut int)?;
    assert_eq!(parsed_alt.consts.len(), 2);

    let bad_texts = [
        "(zir-module (version abc))",
        "(zir-module (wrong 1))",
        "(zir-module (version 1) (entry none) (consts (c0 (rat bad/2))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (rat 1/bad))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str not_quoted))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\u{zz}\"))) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 (str \"\\",
        "(zir-module (version 1) (entry none) (consts (x0 unit)) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (cabc unit)) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts ()) (values) (nodes) (regions) (funcs))",
        "(zir-module (version 1) (entry none) (consts (c0 unit extra)) (values) (nodes) (regions) (funcs))",
    ];
    for (i, t) in bad_texts.iter().enumerate() {
        assert!(
            matches!(decode_text(t, &mut int), Err(CodecError::Text { .. })),
            "bad text #{i} must fail with CodecError::Text"
        );
    }

    let mutations = [
        ("(ty int)", "(ty (bogus_ty))"),
        ("(ty int)", "(ty (array))"),
        ("(cost unknown)", "(cost (const bad_u64))"),
        ("(cost unknown)", "(cost (bogus_cost 1))"),
        ("(purity pure)", "(fact-bogus)"),
        ("(purity pure)", "(addr \"not_hex\")"),
        ("(purity pure)", "(domain (bogus_dom))"),
        ("(purity pure)", "(domain (interval bad 1))"),
        ("(prim add)", "(apply bogus)"),
        ("(prim add)", "(port-call bogus \"io\")"),
        ("(prim add)", "(bogus-node)"),
        ("(prim add)", "(else-handle r0 (arms) (default bad_def))"),
    ];
    for (from, to) in mutations {
        let mut_txt = good.replacen(from, to, 1);
        assert_ne!(mut_txt, good);
        assert!(
            decode_text(&mut_txt, &mut int).is_err(),
            "mutated `{from}` -> `{to}` must fail"
        );
    }

    let _ = (ZirModule::new(), RegionKind::Function);
    Ok(())
}

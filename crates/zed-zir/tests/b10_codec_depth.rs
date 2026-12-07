//! `#1077` regressions for `PB10 P0-1` / `P1-5`: iterative depth guards on binary
//! and text `ZirType`, `theta_codec_ty`, and `ZirInjectivityCert` decoding.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    CodecError, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, RemapMoveKind, ThetaError, ThetaGenVarSpec, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail, decode_binary,
    decode_text, decode_theta_plan, encode_binary, encode_text, encode_theta_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_nested_array_type(depth: usize) -> ZirType {
    let mut ty = ZirType::Int;
    for _ in 0..depth {
        ty = ZirType::Array(Box::new(ty));
    }
    ty
}

fn build_single_type_module(ty: ZirType) -> Result<(zed_zir::ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let f_name = interner.intern("depth_fn");
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) =
        b.begin_function(f_name, &[ParamSpec::new(EdgeFact::typed(ty))], true, syn)?;
    b.set_region_results(r0, &[p0[0]])?;
    Ok((b.finish(), interner))
}

#[test]
fn b10_p0_1_binary_and_text_codecs_reject_deep_types_without_overflow() -> TestRes {
    // 1. Positive control: depth 100 round-trips cleanly in both binary and text codecs.
    let (ok_mod, mut interner) = build_single_type_module(make_nested_array_type(100))?;
    let bin_ok = encode_binary(&ok_mod, &interner)?;
    let mut dec_interner = Interner::new();
    let round_bin = decode_binary(&bin_ok, &mut dec_interner)?;
    assert_eq!(round_bin.values.len(), ok_mod.values.len());

    let txt_ok = encode_text(&ok_mod, &interner)?;
    let mut txt_interner = Interner::new();
    let round_txt = decode_text(&txt_ok, &mut txt_interner)?;
    assert_eq!(round_txt.values.len(), ok_mod.values.len());

    // 2. Binary wire depth bomb: 2,500 nested `Array` tags (`tag = 12`, `Int = 3`).
    let (base_mod, base_int) = build_single_type_module(ZirType::Int)?;
    let (arr3_mod, arr3_int) = build_single_type_module(make_nested_array_type(3))?;
    let arr3_bytes = encode_binary(&arr3_mod, &arr3_int)?;
    let marker_pos = arr3_bytes
        .windows(4)
        .position(|w| w == [12, 12, 12, 3])
        .ok_or("locate EdgeFact Array^3(Int) bytes")?;
    let mut deep_bin = Vec::with_capacity(arr3_bytes.len() + 2500);
    deep_bin.extend_from_slice(&arr3_bytes[..marker_pos]);
    deep_bin.resize(deep_bin.len() + 2500, 12u8);
    deep_bin.extend_from_slice(&arr3_bytes[marker_pos + 3..]);
    let mut d_int = Interner::new();
    let bin_err = decode_binary(&deep_bin, &mut d_int)
        .err()
        .ok_or("expected TypeTooDeep on 2500-deep binary type")?;
    assert!(
        matches!(bin_err, CodecError::TypeTooDeep { max: 2048, .. }),
        "unexpected binary error: {bin_err:?}"
    );

    // 3. Text depth bomb: 2,500 nested `(array ...)` wrappers.
    let mut deep_ty = String::with_capacity(2500 * 8 + 16);
    for _ in 0..2500 {
        deep_ty.push_str("(array ");
    }
    deep_ty.push_str("int");
    for _ in 0..2500 {
        deep_ty.push(')');
    }
    let base_txt = encode_text(&base_mod, &base_int)?;
    let deep_txt = base_txt.replacen("(ty int)", &format!("(ty {deep_ty})"), 1);
    let txt_err = decode_text(&deep_txt, &mut interner)
        .err()
        .ok_or("expected TypeTooDeep on 2500-deep text type")?;
    assert!(
        matches!(txt_err, CodecError::TypeTooDeep { max: 2048, .. }),
        "unexpected text error: {txt_err:?}"
    );
    Ok(())
}

#[test]
fn b10_p0_1_binary_and_text_codecs_reject_deep_injectivity_cert_trees() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(interner.intern("cert_fn"), &[], true, syn)?;
    let (nid, v0) = b.emit_const(
        r0,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;
    b.set_region_results(r0, &[v0])?;
    let mut module = b.finish();

    let mut leaf = ZirInjectivityCert {
        catalog_version: 1,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    for _ in 0..2100 {
        leaf = ZirInjectivityCert {
            catalog_version: 1,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: vec![leaf],
        };
    }
    module.remaps.push(NodeRemapInfo {
        node: NodeId(nid.0),
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(leaf),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let bin = encode_binary(&module, &interner)?;
    let mut dec_bin_int = Interner::new();
    let bin_err = decode_binary(&bin, &mut dec_bin_int)
        .err()
        .ok_or("expected binary cert TypeTooDeep")?;
    assert!(
        matches!(bin_err, CodecError::TypeTooDeep { max: 2048, .. }),
        "unexpected binary cert error: {bin_err:?}"
    );

    let txt = encode_text(&module, &interner)?;
    let mut dec_txt_int = Interner::new();
    let txt_err = decode_text(&txt, &mut dec_txt_int)
        .err()
        .ok_or("expected text cert TypeTooDeep")?;
    assert!(
        matches!(txt_err, CodecError::TypeTooDeep { max: 2048, .. }),
        "unexpected text cert error: {txt_err:?}"
    );
    Ok(())
}

#[test]
fn b10_p0_1_theta_codec_and_text_parser_reject_deep_and_malformed_types() -> TestRes {
    // 1. Theta binary codec rejects 2,500-deep `ZirType::Array` (`tag = 13`, `Int = 3`).
    let mut interner = Interner::new();
    let plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: make_nested_array_type(3),
            local: false,
            carry_forward: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FixedRing(1),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("x")),
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(1),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &interner,
    );
    let base = encode_theta_plan(&plan, &interner);
    let pos = base
        .windows(4)
        .position(|w| w == [13, 13, 13, 3])
        .ok_or("locate theta Array^3(Int) bytes")?;
    let mut deep = Vec::with_capacity(base.len() + 2500);
    deep.extend_from_slice(&base[..pos]);
    deep.resize(deep.len() + 2500, 13u8);
    deep.extend_from_slice(&base[pos + 3..]);
    let mut ti = Interner::new();
    assert!(matches!(
        decode_theta_plan(&deep, &mut ti),
        Err(ThetaError::Codec {
            reason: "ZirType nesting exceeds max depth"
        })
    ));

    // 2. Text parser rejects malformed / truncated compound types cleanly.
    let (base_mod, base_int) = build_single_type_module(ZirType::Int)?;
    let base_txt = encode_text(&base_mod, &base_int)?;
    for bad_ty in [
        "(array )",
        "(map int )",
        "(record (\"a\" ))",
        "(record bad)",
        "(tuple int",
        "(union int",
        "(record (\"a\" int)",
        "(fn (params int) (results int)",
        "(fn (params int) (results int) bad)",
        "(fn (params int) bad)",
        "(fn bad)",
        "(set int extra)",
        "(unknown_comp int)",
        "unknown_prim",
    ] {
        let mutated = base_txt.replacen("(ty int)", &format!("(ty {bad_ty})"), 1);
        let mut bi = Interner::new();
        assert!(
            decode_text(&mutated, &mut bi).is_err(),
            "expected malformed type `{bad_ty}` to be rejected"
        );
    }
    // Positive control: `(state "s")` and `(atom any)` round-trip via text parser.
    for ok_ty in ["(state \"st\")", "(atom any)", "(range int)", "(set int)"] {
        let ok_txt = base_txt.replacen("(ty int)", &format!("(ty {ok_ty})"), 1);
        let mut oi = Interner::new();
        decode_text(&ok_txt, &mut oi)?;
    }
    Ok(())
}

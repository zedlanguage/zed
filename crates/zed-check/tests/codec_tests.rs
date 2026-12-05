//! Comprehensive `#1077` regressions for `R5-01b/codec-trait` in `zed-check`:
//! - Exhaustive `CodecClass` (`CanonicalCodec > Codec > LossyCodec`) and
//!   `InvertibilityTier` (`Bijective > Injective > FinitelyInvertible > Backlinked`)
//!   lattice meet laws and adversarial `LossyCodec` promotion refusal
//! - Bidirectional wire-type checking on `c1.then(c2)` and `compose_codec_chain`
//! - Exact base-byte offset composition across multi-layer stacked `then` codecs
//!   (`lengthPrefixed.then(utf8Text).then(lines).then(csv)`) including `#open` frames
//!   and `u64` overflow / non-monotone / empty segment fail-closed errors
//! - Directional `port via codec` checking (`InStream`, `OutStream`, `Pull`, `Store`),
//!   decode failure-atom propagation (`E_UNHANDLED_FAILURE` + repair), `PurityRegion`,
//!   `@nonblocking`, and `mustConsume` compatibility.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CheckInputs, CodecClass, CodecCountUnit, CodecDiagnosticPos, CodecErrorMask, CodecProofRoute,
    CodecSpec, Commutes, E_CODEC_CONTRACT, E_UNCONSUMED_RESOURCE, InvertibilityTier,
    LayerOffsetMap, MustConsumeDecl, OffsetMapError, OffsetSegment, OffsetStack, OpenRuleFrame,
    PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortOverflowPolicy, PortSpec,
    PureRegionKind, TypeEnv, ViaViewCheck, build_codec_failure_types,
    check_codec_class_requirement, check_module_source, check_port_via_codec,
    check_top_level_indexed_defs_unit, check_via_out_push, check_zir_must_consume,
    compose_codec_chain, compose_codec_then, is_standard_codec_failure_atom, run_unit_post_checks,
};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_types::{TypeArena, TypeId, is_subtype};
use zed_zir::validate::validate_module;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn u8_type(arena: &mut TypeArena) -> TypeId {
    arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(255)),
    ))
}

fn make_port(interner: &mut Interner, name: &str, dir: PortDirection) -> PortSpec {
    let (kind, overflow) = match dir {
        PortDirection::InStream => (
            PortKind::PausableInput,
            Some(PortOverflowPolicy::DropNewest),
        ),
        PortDirection::OutStream => (PortKind::Output, Some(PortOverflowPolicy::Full)),
        PortDirection::Pull | PortDirection::Store => {
            (PortKind::Call, Some(PortOverflowPolicy::Full))
        }
    };
    PortSpec {
        name: interner.intern(name),
        direction: dir,
        kind,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::All,
        overflow,
        bound: Some(64),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    }
}

#[test]
fn codec_class_and_invertibility_lattice_laws_and_promotion_rejection() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();

    // 1. Exhaustive 3x3 CodecClass lattice laws.
    let classes = [
        CodecClass::CanonicalCodec,
        CodecClass::Codec,
        CodecClass::LossyCodec,
    ];
    assert_eq!(CodecClass::CanonicalCodec.rank(), 2);
    assert_eq!(CodecClass::Codec.rank(), 1);
    assert_eq!(CodecClass::LossyCodec.rank(), 0);
    assert_eq!(
        CodecClass::CanonicalCodec.as_surface_name(),
        "CanonicalCodec"
    );
    assert_eq!(CodecClass::Codec.as_surface_name(), "Codec");
    assert_eq!(CodecClass::LossyCodec.as_surface_name(), "LossyCodec");
    assert!(CodecClass::CanonicalCodec.is_lossless());
    assert!(CodecClass::CanonicalCodec.is_canonical());
    assert!(CodecClass::Codec.is_lossless());
    assert!(!CodecClass::Codec.is_canonical());
    assert!(!CodecClass::LossyCodec.is_lossless());
    assert!(!CodecClass::LossyCodec.is_canonical());
    assert_eq!(
        CodecClass::CanonicalCodec.meet(CodecClass::Codec),
        CodecClass::Codec
    );
    assert_eq!(
        CodecClass::Codec.meet(CodecClass::LossyCodec),
        CodecClass::LossyCodec
    );
    assert_eq!(
        CodecClass::CanonicalCodec.meet(CodecClass::LossyCodec),
        CodecClass::LossyCodec
    );
    for &a in &classes {
        assert_eq!(a.meet(a), a);
        for &b in &classes {
            assert_eq!(a.meet(b), b.meet(a));
            assert_eq!(a.satisfies(b), a.rank() >= b.rank());
            for &c in &classes {
                assert_eq!(a.meet(b).meet(c), a.meet(b.meet(c)));
            }
        }
    }

    // 2. Exhaustive 4x4 InvertibilityTier lattice laws.
    let tiers = [
        InvertibilityTier::Bijective,
        InvertibilityTier::Injective,
        InvertibilityTier::FinitelyInvertible,
        InvertibilityTier::Backlinked,
    ];
    assert_eq!(InvertibilityTier::Bijective.as_atom(), "#bijective");
    assert_eq!(InvertibilityTier::Injective.as_atom(), "#injective");
    assert_eq!(
        InvertibilityTier::FinitelyInvertible.as_atom(),
        "#finitelyInvertible"
    );
    assert_eq!(InvertibilityTier::Backlinked.as_atom(), "#backlinked");
    for &a in &tiers {
        assert_eq!(a.meet(a), a);
        for &b in &tiers {
            assert_eq!(a.meet(b), b.meet(a));
            assert_eq!(a.satisfies(b), a.rank() >= b.rank());
            for &c in &tiers {
                assert_eq!(a.meet(b).meet(c), a.meet(b.meet(c)));
            }
        }
    }

    // 3. Proof route certification, count units, failure masks, and fixed failure atom types.
    for route in [
        CodecProofRoute::StructGrammarDisjoint,
        CodecProofRoute::StackInduction,
        CodecProofRoute::PreludeLibraryProof,
        CodecProofRoute::PointwiseMapInverse,
        CodecProofRoute::ExplicitProofBlock,
    ] {
        for &c in &classes {
            assert!(route.certifies(c));
        }
    }
    assert!(CodecProofRoute::UnprovedLossy.certifies(CodecClass::LossyCodec));
    assert!(!CodecProofRoute::UnprovedLossy.certifies(CodecClass::Codec));
    assert!(!CodecProofRoute::UnprovedLossy.certifies(CodecClass::CanonicalCodec));

    let u8_ty = u8_type(&mut arena);
    assert_eq!(
        CodecCountUnit::infer(&arena, arena.bytes_ty),
        CodecCountUnit::Bytes
    );
    assert_eq!(CodecCountUnit::infer(&arena, u8_ty), CodecCountUnit::Bytes);
    assert_eq!(
        CodecCountUnit::infer(&arena, arena.str_ty),
        CodecCountUnit::Items
    );

    let ftypes = build_codec_failure_types(&mut arena, &mut interner);
    assert!(is_subtype(&arena, ftypes.bad_encoding, ftypes.all)?);
    assert!(is_subtype(&arena, ftypes.syntax_error, ftypes.all)?);
    assert!(is_subtype(&arena, ftypes.parse_error, ftypes.all)?);
    assert!(!is_subtype(&arena, ftypes.open_rule, ftypes.all)?);

    assert!(CodecErrorMask::EMPTY.is_empty());
    assert!(!CodecErrorMask::BAD_ENCODING.is_empty());
    assert_eq!(
        CodecErrorMask::BAD_ENCODING
            .union(CodecErrorMask::SYNTAX_ERROR)
            .union(CodecErrorMask::PARSE_ERROR),
        CodecErrorMask::ALL
    );
    let bad_sym = interner.intern("badEncoding");
    let syn_sym = interner.intern("syntaxError");
    let par_sym = interner.intern("parseError");
    let other_sym = interner.intern("ioError");
    assert!(is_standard_codec_failure_atom(&interner, bad_sym));
    assert!(is_standard_codec_failure_atom(&interner, syn_sym));
    assert!(is_standard_codec_failure_atom(&interner, par_sym));
    assert!(!is_standard_codec_failure_atom(&interner, other_sym));

    // 4. Adversarial promotion rejection: lossy codec can NEVER masquerade as Codec or CanonicalCodec!
    let utf8_replace = CodecSpec::new(
        interner.intern("utf8Replace"),
        CodecClass::LossyCodec,
        CodecProofRoute::UnprovedLossy,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_count_unit(CodecCountUnit::Codepoint);
    assert!(
        check_codec_class_requirement(&utf8_replace, CodecClass::LossyCodec, sp, &interner).is_ok()
    );
    let promo_codec =
        check_codec_class_requirement(&utf8_replace, CodecClass::Codec, sp, &interner)
            .expect_err("LossyCodec must not promote to Codec");
    assert_eq!(promo_codec.code, E_CODEC_CONTRACT);
    assert!(promo_codec.headline.contains("cannot promote"));
    let promo_canon =
        check_codec_class_requirement(&utf8_replace, CodecClass::CanonicalCodec, sp, &interner)
            .expect_err("LossyCodec must not promote to CanonicalCodec");
    assert_eq!(promo_canon.code, E_CODEC_CONTRACT);

    // Unproved lossless claim rejected fail-closed.
    let forged_lossless = CodecSpec::new(
        interner.intern("forged"),
        CodecClass::Codec,
        CodecProofRoute::UnprovedLossy,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    );
    let forged_err =
        check_codec_class_requirement(&forged_lossless, CodecClass::Codec, sp, &interner)
            .expect_err("unproved lossless claim must fail closed");
    assert!(forged_err.headline.contains("UnprovedLossy"));

    // Incompatible invertibility tier rejected fail-closed.
    let bad_tier = CodecSpec::new(
        interner.intern("badTier"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_invertibility(InvertibilityTier::Injective);
    let tier_err =
        check_codec_class_requirement(&bad_tier, CodecClass::CanonicalCodec, sp, &interner)
            .expect_err("CanonicalCodec with non-Bijective tier must fail closed");
    assert!(
        tier_err
            .headline
            .contains("incompatible invertibility tier")
    );

    // Codec cannot promote to CanonicalCodec.
    let lossless_only = CodecSpec::new(
        interner.intern("csv"),
        CodecClass::Codec,
        CodecProofRoute::StructGrammarDisjoint,
        arena.str_ty,
        arena.int_ty,
        &arena,
        sp,
    );
    let up_err =
        check_codec_class_requirement(&lossless_only, CodecClass::CanonicalCodec, sp, &interner)
            .expect_err("Codec must not promote to CanonicalCodec");
    assert!(up_err.headline.contains("cannot promote"));
    Ok(())
}

#[test]
fn codec_then_composition_meet_class_wire_compat_and_chain_folding() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let u8_ty = u8_type(&mut arena);
    let ftypes = build_codec_failure_types(&mut arena, &mut interner);

    let framed = CodecSpec::new(
        interner.intern("lengthPrefixed"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        u8_ty,
        arena.bytes_ty,
        &arena,
        sp,
    )
    .with_errors(ftypes.bad_encoding, CodecErrorMask::BAD_ENCODING);

    let utf8 = CodecSpec::new(
        interner.intern("utf8Text"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        arena.bytes_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_errors(ftypes.bad_encoding, CodecErrorMask::BAD_ENCODING)
    .with_count_unit(CodecCountUnit::Codepoint);

    let csv_custom_atom = interner.intern("csvArity");
    let extra_a = interner.intern("alphaErr");
    let csv = CodecSpec::new(
        interner.intern("csvRow"),
        CodecClass::Codec,
        CodecProofRoute::StructGrammarDisjoint,
        arena.str_ty,
        arena.int_ty,
        &arena,
        sp,
    )
    .with_errors(ftypes.parse_error, CodecErrorMask::PARSE_ERROR)
    .with_extra_error_atom(csv_custom_atom)
    .with_extra_error_atom(csv_custom_atom); // idempotent dedup

    // 1. Canonical ⊓ Canonical = Canonical, Canonical ⊓ Codec = Codec.
    let framed_utf8 =
        compose_codec_then(&framed, &utf8, &mut arena, &interner, sp).map_err(|d| d.headline)?;
    assert_eq!(framed_utf8.class, CodecClass::CanonicalCodec);
    assert_eq!(framed_utf8.invertibility, InvertibilityTier::Bijective);
    assert_eq!(framed_utf8.proof_route, CodecProofRoute::StackInduction);
    assert_eq!(framed_utf8.wire_ty, u8_ty);
    assert_eq!(framed_utf8.value_ty, arena.str_ty);
    assert_eq!(framed_utf8.layer_count, 2);

    let full = compose_codec_then(&framed_utf8, &csv, &mut arena, &interner, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(full.class, CodecClass::Codec);
    assert_eq!(full.invertibility, InvertibilityTier::Injective);
    assert_eq!(full.wire_ty, u8_ty);
    assert_eq!(full.value_ty, arena.int_ty);
    assert_eq!(full.layer_count, 3);
    assert!(full.error_mask.contains(CodecErrorMask::BAD_ENCODING));
    assert!(full.error_mask.contains(CodecErrorMask::PARSE_ERROR));
    assert!(is_subtype(&arena, ftypes.bad_encoding, full.error_ty)?);
    assert!(is_subtype(&arena, ftypes.parse_error, full.error_ty)?);
    let atoms = full.all_error_atoms(&mut interner);
    assert!(atoms.contains(&interner.intern("badEncoding")));
    assert!(atoms.contains(&interner.intern("parseError")));
    assert!(atoms.contains(&csv_custom_atom));

    // 2. Lossy stage degrades entire composed stack to LossyCodec (cannot promote back!).
    let utf8_replace = CodecSpec::new(
        interner.intern("utf8Replace"),
        CodecClass::LossyCodec,
        CodecProofRoute::UnprovedLossy,
        arena.bytes_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_extra_error_atom(extra_a);
    let lossy_stack = compose_codec_then(&utf8_replace, &csv, &mut arena, &interner, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(lossy_stack.class, CodecClass::LossyCodec);
    assert_eq!(lossy_stack.invertibility, InvertibilityTier::Backlinked);
    assert_eq!(lossy_stack.proof_route, CodecProofRoute::UnprovedLossy);
    assert_eq!(lossy_stack.extra_error_atoms.len(), 2);
    assert!(check_codec_class_requirement(&lossy_stack, CodecClass::Codec, sp, &interner).is_err());

    // Merge when both sides share an extra error atom and when left is infallible (`never`).
    let inf_first = CodecSpec::new(
        interner.intern("idBytes"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PointwiseMapInverse,
        arena.bytes_ty,
        arena.bytes_ty,
        &arena,
        sp,
    )
    .with_extra_error_atom(csv_custom_atom);
    let inf_left =
        compose_codec_then(&inf_first, &utf8, &mut arena, &interner, sp).map_err(|d| d.headline)?;
    assert_eq!(inf_left.error_ty, ftypes.bad_encoding);
    let inf_right_layer = CodecSpec::new(
        interner.intern("idStr"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::ExplicitProofBlock,
        arena.str_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_extra_error_atom(csv_custom_atom);
    let inf_right = compose_codec_then(&inf_left, &inf_right_layer, &mut arena, &interner, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(inf_right.extra_error_atoms, vec![csv_custom_atom]);

    // 3. Bidirectional wire-type mismatch rejections (both decode and one-way encode).
    let bad_decode = compose_codec_then(&framed, &csv, &mut arena, &interner, sp)
        .expect_err("Bytes -> Utf8String mismatch must fail closed");
    assert_eq!(bad_decode.code, E_CODEC_CONTRACT);
    assert!(bad_decode.headline.contains("decode wire mismatch"));

    let narrow_out = CodecSpec::new(
        interner.intern("toByte"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        arena.bytes_ty,
        u8_ty,
        &arena,
        sp,
    );
    let wide_in = CodecSpec::new(
        interner.intern("fromInt"),
        CodecClass::Codec,
        CodecProofRoute::PreludeLibraryProof,
        arena.int_ty,
        arena.str_ty,
        &arena,
        sp,
    );
    // Decode `u8 <: int` passes, but encode `int </: u8` MUST fail closed!
    let bad_encode = compose_codec_then(&narrow_out, &wide_in, &mut arena, &interner, sp)
        .expect_err("one-way encode wire widening must fail closed");
    assert_eq!(bad_encode.code, E_CODEC_CONTRACT);
    assert!(bad_encode.headline.contains("encode wire mismatch"));

    // 4. `compose_codec_chain`: empty, single, multi-layer lossless & lossy.
    assert!(compose_codec_chain(&[], &mut arena, &interner, sp).is_err());
    let single = compose_codec_chain(std::slice::from_ref(&framed), &mut arena, &interner, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(single, framed);

    let chain_lossless = compose_codec_chain(
        &[framed.clone(), utf8, csv.clone()],
        &mut arena,
        &interner,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(chain_lossless.class, CodecClass::Codec);
    assert_eq!(chain_lossless.layer_count, 3);
    assert_eq!(chain_lossless.wire_ty, u8_ty);
    assert_eq!(chain_lossless.value_ty, arena.int_ty);

    let chain_lossy = compose_codec_chain(&[framed, utf8_replace, csv], &mut arena, &interner, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(chain_lossy.class, CodecClass::LossyCodec);
    assert_eq!(chain_lossy.extra_error_atoms.len(), 2);
    Ok(())
}

#[test]
fn stacked_then_base_byte_offset_composition_and_error_bounds() -> TestRes {
    let mut interner = Interner::new();
    // Simulate base byte stream `B`:
    // - Layer 0 (`lengthPrefixed`): 4-byte length header -> payload starts at base byte 4 (`Affine(4, 1)`)
    // - Layer 1 (`utf8Text`):
    //     chars 0..4  -> ASCII "a,b\r"   (payload bytes 0..4, stride 1)
    //     char  4     -> '\n'            (payload byte  4,    stride 1)
    //     char  5     -> '€' (3 bytes!)  (payload bytes 5..8, stride 3)
    //     chars 6..12 -> ",bad,x"        (payload bytes 8..14, stride 1)
    // - Layer 2 (`lines` stripping `\r\n`):
    //     line0 local 0..3 -> char 0..3 ("a,b")
    //     line1 local 3..10 -> char 5..12 ("€,bad,x") (skips chars 3..5 = "\r\n")
    // - Layer 3 (`csv` field 1 inside line1): starts at line-stream local offset 5 (",bad" -> 'b' at 5)
    let seg = |local_start, base_start, byte_stride| OffsetSegment {
        local_start,
        base_start,
        byte_stride,
    };
    let lp_map = LayerOffsetMap::affine(4, 1);
    let utf8_map = LayerOffsetMap::piecewise(vec![seg(0, 0, 1), seg(5, 5, 3), seg(6, 8, 1)])?;
    let lines_map = LayerOffsetMap::piecewise(vec![seg(0, 0, 1), seg(3, 5, 1)])?;
    let csv_field_map = LayerOffsetMap::affine(5, 1);

    let mut bottom = OffsetStack::single(lp_map);
    bottom.push_layer(utf8_map);
    let mut top = OffsetStack::new();
    assert!(top.is_empty());
    top.push_layer(lines_map);
    top.push_layer(csv_field_map);
    let stack = bottom.compose(&top);
    assert_eq!(stack.depth(), 4);
    assert!(!stack.is_empty());

    // Verify exact base-byte mapping:
    // csv local 0 -> lines local 5 -> char 7 -> utf8 payload byte 8 + (7-6)*1 = 9 -> base byte 4 + 9 = 13!
    assert_eq!(stack.map_to_base_byte(0)?, 13);
    // csv local 2 ('d' in "bad") -> lines local 7 -> char 9 -> payload byte 11 -> base byte 15!
    assert_eq!(stack.map_to_base_byte(2)?, 15);
    // Identity map check.
    assert_eq!(LayerOffsetMap::identity().map_to_parent(77)?, 77);

    // Remap all 3 fixed codec failure payloads including `#open(rule:, pos:)` frames!
    let layer_sym = interner.intern("csv");
    let why_sym = interner.intern("expected integer");
    let row_sym = interner.intern("row");
    let field_sym = interner.intern("field");

    let bad = CodecDiagnosticPos::BadEncoding {
        at: 2,
        layer: layer_sym,
        why: why_sym,
    };
    let bad_base = stack.remap_diagnostic_to_base(&bad)?;
    assert_eq!(bad_base.offset(), 15);

    let syn = CodecDiagnosticPos::SyntaxError {
        pos: 2,
        open: vec![
            OpenRuleFrame {
                rule: row_sym,
                pos: 0,
            },
            OpenRuleFrame {
                rule: field_sym,
                pos: 1,
            },
        ],
    };
    let syn_base = stack.remap_diagnostic_to_base(&syn)?;
    assert_eq!(syn_base.offset(), 15);
    if let CodecDiagnosticPos::SyntaxError { open, .. } = syn_base {
        assert_eq!(open[0].pos, 13);
        assert_eq!(open[1].pos, 14);
    } else {
        return Err("expected SyntaxError".into());
    }

    let parse = CodecDiagnosticPos::ParseError {
        pos: 2,
        open: vec![OpenRuleFrame {
            rule: row_sym,
            pos: 0,
        }],
    };
    let parse_base = stack.remap_diagnostic_to_base(&parse)?;
    assert_eq!(parse_base.offset(), 15);
    if let CodecDiagnosticPos::ParseError { open, .. } = parse_base {
        assert_eq!(open[0].pos, 13);
    } else {
        return Err("expected ParseError".into());
    }

    // Verify all 4 fail-closed `OffsetMapError` paths + Display formatting.
    let e_empty = LayerOffsetMap::piecewise(Vec::new()).expect_err("empty must fail");
    assert_eq!(e_empty, OffsetMapError::EmptySegments);
    assert!(e_empty.to_string().contains("must not be empty"));

    let e_nonmono_local = LayerOffsetMap::piecewise(vec![seg(5, 5, 1), seg(5, 10, 1)])
        .expect_err("duplicate local_start must fail");
    assert_eq!(
        e_nonmono_local,
        OffsetMapError::NonMonotoneSegments { index: 1 }
    );
    assert!(e_nonmono_local.to_string().contains("monotonicity"));

    let e_nonmono_base = LayerOffsetMap::piecewise(vec![seg(0, 10, 1), seg(1, 9, 1)])
        .expect_err("decreasing base_start must fail");
    assert_eq!(
        e_nonmono_base,
        OffsetMapError::NonMonotoneSegments { index: 1 }
    );

    let e_stride_jump = LayerOffsetMap::piecewise(vec![seg(16, 24, 2), seg(32, 48, 1)])
        .expect_err("backward-jumping stride segment must fail closed");
    assert_eq!(
        e_stride_jump,
        OffsetMapError::NonMonotoneSegments { index: 1 }
    );

    let e_stride_ovf = LayerOffsetMap::piecewise(vec![seg(0, 10, u64::MAX), seg(2, u64::MAX, 1)])
        .expect_err("bounded segment stride overflow must fail closed");
    assert_eq!(e_stride_ovf, OffsetMapError::OffsetOverflow);

    let shifted = LayerOffsetMap::piecewise(vec![seg(10, 100, 2)])?;
    let e_before = shifted
        .map_to_parent(4)
        .expect_err("local before first_start must fail");
    assert_eq!(
        e_before,
        OffsetMapError::LocalBeforeStart {
            local: 4,
            first_start: 10
        }
    );
    assert!(e_before.to_string().contains("precedes"));

    let e_ovf_aff = LayerOffsetMap::affine(u64::MAX, 1)
        .map_to_parent(1)
        .expect_err("affine overflow must fail closed");
    assert_eq!(e_ovf_aff, OffsetMapError::OffsetOverflow);
    assert!(e_ovf_aff.to_string().contains("overflow"));

    let e_ovf_pw = LayerOffsetMap::piecewise(vec![OffsetSegment {
        local_start: 0,
        base_start: u64::MAX - 1,
        byte_stride: 2,
    }])?
    .map_to_parent(2)
    .expect_err("piecewise overflow must fail closed");
    assert_eq!(e_ovf_pw, OffsetMapError::OffsetOverflow);

    // Overflow propagation across `OffsetStack::remap_diagnostic_to_base` for all 3 atom payloads.
    let ovf_stack = OffsetStack::single(LayerOffsetMap::affine(u64::MAX - 2, 1));
    let f1 = |p| {
        vec![OpenRuleFrame {
            rule: row_sym,
            pos: p,
        }]
    };
    for d in [
        CodecDiagnosticPos::BadEncoding {
            at: 10,
            layer: layer_sym,
            why: why_sym,
        },
        CodecDiagnosticPos::SyntaxError {
            pos: 1,
            open: f1(10),
        },
        CodecDiagnosticPos::SyntaxError {
            pos: 10,
            open: f1(1),
        },
        CodecDiagnosticPos::ParseError {
            pos: 1,
            open: f1(10),
        },
        CodecDiagnosticPos::ParseError {
            pos: 10,
            open: f1(1),
        },
    ] {
        assert_eq!(
            ovf_stack.remap_diagnostic_to_base(&d),
            Err(OffsetMapError::OffsetOverflow)
        );
    }
    Ok(())
}

#[test]
fn directional_port_via_codec_purity_nonblocking_store_and_must_consume() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let u8_ty = u8_type(&mut arena);
    let ftypes = build_codec_failure_types(&mut arena, &mut interner);

    let utf8_codec = CodecSpec::new(
        interner.intern("utf8Text"),
        CodecClass::CanonicalCodec,
        CodecProofRoute::PreludeLibraryProof,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_errors(ftypes.bad_encoding, CodecErrorMask::BAD_ENCODING);

    let lossy_codec = CodecSpec::new(
        interner.intern("utf8Replace"),
        CodecClass::LossyCodec,
        CodecProofRoute::UnprovedLossy,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    );

    let bad_sym = interner.intern("badEncoding");

    // 1. InStream(u8) via Codec(u8, Utf8String, #badEncoding) -> InStream(Utf8String | #badEncoding).
    let in_port = make_port(&mut interner, "stdin_bytes", PortDirection::InStream);
    let in_view = in_port
        .via_codec(
            u8_ty,
            &utf8_codec,
            Some(CodecClass::Codec),
            &mut arena,
            &mut interner,
            sp,
        )
        .map_err(|d| format!("expected valid InStream via: {d:?}"))?;
    assert_eq!(in_view.direction, PortDirection::InStream);
    assert_eq!(in_view.encode_input_ty, None);
    assert_eq!(in_view.decode_error_ty, ftypes.bad_encoding);
    assert_eq!(in_view.exposed_error_atoms, vec![bad_sym]);
    assert!(is_subtype(&arena, arena.str_ty, in_view.element_ty)?);
    assert!(is_subtype(&arena, ftypes.bad_encoding, in_view.element_ty)?);
    // Cannot push to read-only InStream via view.
    let ro_err = check_via_out_push(&in_view, arena.str_ty, sp, &arena, &interner)
        .expect_err("push to InStream via must fail closed");
    assert!(ro_err.headline.contains("read-only"));

    // 2. Unhandled decode failure atom on InStream fails with `E_UNHANDLED_FAILURE` + repair!
    let unhandled_check = ViaViewCheck {
        port_stream: in_port.with_wire_type(u8_ty),
        codec: &utf8_codec,
        required_class: None,
        enclosing_pure_regions: &[],
        in_nonblocking_fn: true,
        handled_decode_atoms: &[],
        must_handle_decode_errors: true,
        via_span: sp,
    };
    let unhandled_errs = check_port_via_codec(&unhandled_check, &mut arena, &mut interner)
        .expect_err("unhandled #badEncoding must fail with E_UNHANDLED_FAILURE");
    assert_eq!(unhandled_errs[0].code, "E_UNHANDLED_FAILURE");
    assert!(!unhandled_errs[0].repairs.is_empty());

    // Handled `#badEncoding` passes cleanly!
    let handled_check = ViaViewCheck {
        handled_decode_atoms: &[bad_sym],
        ..unhandled_check
    };
    assert!(check_port_via_codec(&handled_check, &mut arena, &mut interner).is_ok());

    // 3. Infallible input view (`LossyCodec` with `error_ty == never`) yields exact `V`.
    let inf_view = in_port
        .via_codec(u8_ty, &lossy_codec, None, &mut arena, &mut interner, sp)
        .map_err(|d| format!("expected infallible lossy InStream via: {d:?}"))?;
    assert_eq!(inf_view.element_ty, arena.str_ty);
    assert!(inf_view.exposed_error_atoms.is_empty());

    // 4. OutStream(u8) via Codec(u8, Utf8String, #badEncoding) -> OutStream(Utf8String).
    let out_port = make_port(&mut interner, "stdout_bytes", PortDirection::OutStream);
    let out_view = out_port
        .via_codec(
            u8_ty,
            &utf8_codec,
            Some(CodecClass::Codec),
            &mut arena,
            &mut interner,
            sp,
        )
        .map_err(|d| format!("expected valid OutStream via: {d:?}"))?;
    assert_eq!(out_view.element_ty, arena.str_ty);
    assert_eq!(out_view.encode_input_ty, Some(arena.str_ty));
    assert_eq!(out_view.decode_error_ty, arena.never);
    assert!(out_view.exposed_error_atoms.is_empty());
    assert!(check_via_out_push(&out_view, arena.str_ty, sp, &arena, &interner).is_ok());
    let bad_push = check_via_out_push(&out_view, arena.int_ty, sp, &arena, &interner)
        .expect_err("pushing int into Utf8String output via must fail closed");
    assert_eq!(bad_push.code, E_CODEC_CONTRACT);
    assert!(bad_push.headline.contains("cannot encode"));

    // 5. Wire mismatch on InStream and OutStream fail closed.
    let in_wire_err = in_port
        .via_codec(
            arena.int_ty,
            &utf8_codec,
            None,
            &mut arena,
            &mut interner,
            sp,
        )
        .expect_err("InStream(int) via Codec(u8, ..) must fail");
    assert!(in_wire_err[0].headline.contains("input"));
    let str_wire_codec = CodecSpec::new(
        interner.intern("strToInt"),
        CodecClass::Codec,
        CodecProofRoute::PreludeLibraryProof,
        arena.str_ty,
        arena.int_ty,
        &arena,
        sp,
    );
    let out_wire_err = out_port
        .via_codec(u8_ty, &str_wire_codec, None, &mut arena, &mut interner, sp)
        .expect_err("OutStream(u8) via Codec(Utf8String, int) must fail");
    assert!(out_wire_err[0].headline.contains("output"));

    // 6. Pull and Store directionality: Store requires lossless Codec and bidirectional wire match!
    let pull_port = make_port(&mut interner, "kv_pull", PortDirection::Pull);
    let pull_view = pull_port
        .via_codec(u8_ty, &utf8_codec, None, &mut arena, &mut interner, sp)
        .map_err(|d| format!("expected Pull via: {d:?}"))?;
    assert_eq!(pull_view.encode_input_ty, None);

    let store_port = make_port(&mut interner, "kv_store", PortDirection::Store);
    let store_ok = store_port
        .via_codec(u8_ty, &utf8_codec, None, &mut arena, &mut interner, sp)
        .map_err(|d| format!("expected lossless Store via: {d:?}"))?;
    assert_eq!(store_ok.encode_input_ty, Some(arena.str_ty));
    assert!(is_subtype(
        &arena,
        ftypes.bad_encoding,
        store_ok.element_ty
    )?);
    let store_lossy_err = store_port
        .via_codec(u8_ty, &lossy_codec, None, &mut arena, &mut interner, sp)
        .expect_err("Store via LossyCodec must fail closed");
    assert!(store_lossy_err[0].headline.contains("cannot promote"));

    // 7. PurityRegion (`T-Port`) and `@nonblocking` invariants respected on `via`.
    let non_commuting_blocking = PortSpec {
        commutes: Commutes::None,
        overflow: Some(PortOverflowPolicy::Block),
        nonblocking: false,
        ..out_port
    };
    let impure_nb = ViaViewCheck {
        port_stream: non_commuting_blocking.with_wire_type(u8_ty),
        codec: &utf8_codec,
        required_class: None,
        enclosing_pure_regions: &[PureRegionKind::Fold],
        in_nonblocking_fn: true,
        handled_decode_atoms: &[],
        must_handle_decode_errors: false,
        via_span: sp,
    };
    let port_errs = check_port_via_codec(&impure_nb, &mut arena, &mut interner)
        .expect_err("impure blocking port via must fail");
    assert!(
        port_errs
            .iter()
            .any(|d| d.headline.contains("@nonblocking"))
    );
    assert!(port_errs.iter().any(|d| d.headline.contains("Fold")));

    // 7b. Store bidirectional purity inside pure Fold/Fix (`#1077`): Keypath/DistinctKeys fail closed, All passes!
    for commutes in [Commutes::Keypath, Commutes::DistinctKeys] {
        let kp_store = PortSpec {
            commutes,
            ..store_port
        };
        for reg in [PureRegionKind::Fold, PureRegionKind::Fix] {
            let chk = ViaViewCheck {
                port_stream: kp_store.with_wire_type(u8_ty),
                codec: &utf8_codec,
                required_class: None,
                enclosing_pure_regions: &[reg],
                in_nonblocking_fn: true,
                handled_decode_atoms: &[],
                must_handle_decode_errors: false,
                via_span: sp,
            };
            let errs = check_port_via_codec(&chk, &mut arena, &mut interner)
                .expect_err("bidirectional Store with non-All commutes must fail inside Fold/Fix");
            assert_eq!(errs[0].code, E_CODEC_CONTRACT);
        }
    }
    let all_store_chk = ViaViewCheck {
        port_stream: store_port.with_wire_type(u8_ty),
        codec: &utf8_codec,
        required_class: None,
        enclosing_pure_regions: &[PureRegionKind::Fold, PureRegionKind::Fix],
        in_nonblocking_fn: true,
        handled_decode_atoms: &[],
        must_handle_decode_errors: false,
        via_span: sp,
    };
    assert!(check_port_via_codec(&all_store_chk, &mut arena, &mut interner).is_ok());

    // 7c. Decode atoms present only in `error_ty` (concrete or `#_` wildcard) must not bypass `E_UNHANDLED_FAILURE`!
    let custom_sym = interner.intern("customDecodeErr");
    let custom_ty = arena.atom(custom_sym);
    let custom_only_codec = CodecSpec::new(
        interner.intern("customErrCodec"),
        CodecClass::Codec,
        CodecProofRoute::PreludeLibraryProof,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_errors(custom_ty, CodecErrorMask::EMPTY);
    let mut custom_chk = ViaViewCheck {
        port_stream: in_port.with_wire_type(u8_ty),
        codec: &custom_only_codec,
        required_class: None,
        enclosing_pure_regions: &[],
        in_nonblocking_fn: true,
        handled_decode_atoms: &[],
        must_handle_decode_errors: true,
        via_span: sp,
    };
    let custom_errs = check_port_via_codec(&custom_chk, &mut arena, &mut interner)
        .expect_err("error_ty atom with empty mask must emit E_UNHANDLED_FAILURE");
    assert_eq!(custom_errs[0].code, "E_UNHANDLED_FAILURE");
    assert!(custom_errs[0].headline.contains("#customDecodeErr"));
    let handled_custom = [custom_sym];
    custom_chk.handled_decode_atoms = &handled_custom;
    let custom_ok = check_port_via_codec(&custom_chk, &mut arena, &mut interner)
        .map_err(|d| format!("expected handled custom atom ok: {d:?}"))?;
    assert_eq!(custom_ok.exposed_error_atoms, vec![custom_sym]);

    let wild_codec = CodecSpec::new(
        interner.intern("wildErrCodec"),
        CodecClass::Codec,
        CodecProofRoute::PreludeLibraryProof,
        u8_ty,
        arena.str_ty,
        &arena,
        sp,
    )
    .with_errors(arena.any_atom, CodecErrorMask::EMPTY);
    let wild_chk = ViaViewCheck {
        codec: &wild_codec,
        handled_decode_atoms: &handled_custom,
        ..custom_chk
    };
    let wild_errs = check_port_via_codec(&wild_chk, &mut arena, &mut interner)
        .expect_err("wildcard #_ in error_ty must emit E_UNHANDLED_FAILURE");
    assert_eq!(wild_errs[0].code, "E_UNHANDLED_FAILURE");
    assert!(wild_errs[0].headline.contains("#_"));

    // 8. `mustConsume` integration: a Store/Port handle used via codec still enforces consumption!
    let tag = interner.intern("CodecPortHandle");
    let close_sym = interner.intern("close");
    let mut b = ModuleBuilder::new();
    let state_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (f_open, r_open, _) = b.begin_function(interner.intern("openVia"), &[], false, sp)?;
    let (_, u0) = b.emit_const(r_open, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, h0) = b.emit_port_call(
        r_open,
        tag,
        PortOp::Sync,
        &[u0],
        std::slice::from_ref(&state_f),
        sp,
    )?;
    b.set_region_results(r_open, &[h0[0]])?;
    let (f_main, r_main, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(f_main);
    let (_, _leaked) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_open),
        &[],
        std::slice::from_ref(&state_f),
        sp,
    )?;
    let (_, c0) = b.emit_const(r_main, ConstVal::Int(Int::zero()), int_f, sp)?;
    b.set_region_results(r_main, &[c0])?;
    let module = b.finish();
    validate_module(&module)?;
    let decl = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![close_sym],
        else_msg: "close codec port handle".to_owned(),
        on_abort: Some(close_sym),
        decl_span: sp,
    };
    let mc_diags = check_zir_must_consume(&module, &[decl], &interner, None, |_| Some("h"));
    assert_eq!(mc_diags.len(), 1);
    assert_eq!(mc_diags[0].code, E_UNCONSUMED_RESOURCE);

    // 9. Surface unit checking + post-check pipeline on a codec module (`zed-check::lib` entry points).
    let src = "f(x: int) -> int = x + 1;\nmain() -> int = f(41);\n";
    let mut chk_interner = Interner::new();
    let (parsed, resolved, mut typed) = check_module_source(FileId(0), src, &mut chk_interner);
    assert!(!typed.has_errors());
    check_top_level_indexed_defs_unit(
        &mut typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut chk_interner,
        Some(src),
    );
    assert!(!typed.has_errors());
    let fuel_sym = chk_interner.intern("fuelExhausted");
    let mut env = TypeEnv::new(&resolved, &mut chk_interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &chk_interner,
        source: Some(src),
    };
    run_unit_post_checks(&mut env, &inputs, &parsed.top_decls, fuel_sym);
    assert!(env.diags.is_empty());
    Ok(())
}

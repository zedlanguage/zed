//! R3-02a lossless binary/text codec round-trips and negative validation/codec tests for ZIR keypaths.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    BINARY_FLAGS_KEYPATHS, CodecError, ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, ValueId, ValueKeyPath, ZirError, ZirType,
    alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn lossless_binary_and_text_codec_roundtrip_all_variants() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("codec_kp");
    let lbl = interner.intern("my\"label\n1");
    let fld = interner.intern("field_a");
    let atom = interner.intern("tag");

    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (fid, r0, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(int_f.clone())],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let p0 = params[0];
    let (_, v1) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(10)),
        int_f.clone(),
        Span::synthetic(),
    )?;
    let (_, v2) = b.emit_prim(r0, PrimOp::Add, &[p0, v1], int_f.clone(), Span::synthetic())?;
    let (_, v3) = b.emit_prim(r0, PrimOp::Neg, &[v2], int_f.clone(), Span::synthetic())?;
    let (_, v4) = b.emit_prim(r0, PrimOp::Abs, &[v3], int_f.clone(), Span::synthetic())?;
    let (_, v5) = b.emit_prim(r0, PrimOp::Add, &[v4, v1], int_f, Span::synthetic())?;
    b.set_region_results(r0, &[v5])?;

    let all_const_steps = vec![
        KeyStep::ConstKey(ConstVal::Unit),
        KeyStep::ConstKey(ConstVal::Bool(false)),
        KeyStep::ConstKey(ConstVal::Int(Int::from(-42))),
        KeyStep::ConstKey(ConstVal::Rat(Rat::new(Int::from(5), Int::from(7))?)),
        KeyStep::ConstKey(ConstVal::F64(CanonF64::new(-0.0))),
        KeyStep::ConstKey(ConstVal::F32(CanonF32::new(f32::INFINITY))),
        KeyStep::ConstKey(ConstVal::Str("hello\n\"z\"".into())),
        KeyStep::ConstKey(ConstVal::Bytes(vec![0x00, 0xab, 0xff])),
        KeyStep::ConstKey(ConstVal::Atom(atom)),
    ];

    b.attach_keypath(ValueKeyPath::root(
        p0,
        KeyPath::from_steps(all_const_steps),
        OriginDescriptor::new(Some(lbl), Span::new(FileId(4), BytePos(1), BytePos(99))),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        v1,
        p0,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(7), KeyStep::Gen(i64::MIN)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        v2,
        v1,
        LineageTransform::Widen,
        KeyPath::from_steps(vec![
            KeyStep::DynamicKey(v1),
            KeyStep::Wave {
                epoch: 9,
                coords: vec![1, 2, 3],
            },
        ]),
        OriginDescriptor::with_span(Span::new(FileId(1), BytePos(2), BytePos(3))),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        v3,
        v2,
        LineageTransform::Repack(vec![1, 0]),
        KeyPath::from_steps(vec![KeyStep::Field(fld), KeyStep::SiteRank(3)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        v4,
        v3,
        LineageTransform::Truncate { kept_levels: 1 },
        KeyPath::from_steps(vec![KeyStep::SeqKey(42)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        v5,
        v4,
        LineageTransform::GenStep,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ))?;

    let module = b.finish();
    validate_module(&module)?;

    let bin = encode_binary(&module, &interner)?;
    assert_eq!(u16::from_le_bytes([bin[6], bin[7]]), BINARY_FLAGS_KEYPATHS);
    let mut i_bin = Interner::new();
    let dec_bin = decode_binary(&bin, &mut i_bin)?;
    assert_eq!(encode_binary(&dec_bin, &i_bin)?, bin);
    assert_eq!(
        alpha_hash_module(&dec_bin, &i_bin)?,
        alpha_hash_module(&module, &interner)?
    );

    let txt = encode_text(&module, &interner)?;
    assert!(txt.contains("(keypaths"));
    let mut i_txt = Interner::new();
    let dec_txt = decode_text(&txt, &mut i_txt)?;
    assert_eq!(encode_text(&dec_txt, &i_txt)?, txt);
    assert_eq!(
        alpha_hash_module(&dec_txt, &i_txt)?,
        alpha_hash_module(&module, &interner)?
    );

    // Exhaustive truncation over the text `(keypaths ...)` section covers every parser error branch.
    if let Some(kp_start) = txt.find("(keypaths") {
        let trimmed_len = txt.trim_end().len();
        let mut pos = kp_start;
        while pos < trimmed_len {
            if txt.is_char_boundary(pos) {
                let mut tmp = Interner::new();
                assert!(decode_text(&txt[..pos], &mut tmp).is_err());
            }
            pos += 1;
        }
    }

    let tail_start = bin.len().saturating_sub(140);
    for cut in tail_start..bin.len() {
        let mut tmp = Interner::new();
        assert!(decode_binary(&bin[..cut], &mut tmp).is_err());
    }
    Ok(())
}

#[test]
fn validation_and_codec_negative_cases() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("neg_fn");
    let lbl = interner.intern("lbl");
    let fld = interner.intern("x");
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(int_f.clone())],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let p0 = params[0];
    let (_, c1) = b.emit_const(
        r0,
        ConstVal::Int(Int::from(1)),
        int_f.clone(),
        Span::synthetic(),
    )?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[p0, c1], int_f.clone(), Span::synthetic())?;
    let (_, prod) = b.emit_prim(
        r0,
        PrimOp::Mul,
        &[sum, c1],
        int_f.clone(),
        Span::synthetic(),
    )?;
    b.set_region_results(r0, &[prod])?;

    b.attach_keypath(ValueKeyPath::root(
        p0,
        KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        OriginDescriptor::new(Some(lbl), Span::synthetic()),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        sum,
        p0,
        LineageTransform::Widen,
        KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::DynamicKey(c1)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        prod,
        sum,
        LineageTransform::Repack(vec![1, 0]),
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    // Duplicate attach rejected immediately by builder.
    assert!(matches!(
        b.attach_keypath(ValueKeyPath::root(
            p0,
            KeyPath::root(),
            OriginDescriptor::synthetic()
        )),
        Err(ZirError::InvalidKeyPath { .. })
    ));
    let base = b.finish();

    // Structural validator negative cases.
    let mut m = base.clone();
    m.keypaths.push(ValueKeyPath::root(
        ValueId(99),
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m = base.clone();
    m.keypaths[1].source = Some(ValueId(99));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m = base.clone();
    m.keypaths[1].source = Some(sum);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    let mut m = base.clone();
    m.keypaths[1].keypath = KeyPath::from_steps(vec![KeyStep::DynamicKey(ValueId(99))]);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m = base.clone();
    m.keypaths[1].keypath = KeyPath::from_steps(vec![KeyStep::DynamicKey(sum)]);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    let mut m = base.clone();
    m.keypaths[0].source = Some(sum);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    let mut m = base.clone();
    m.keypaths[2].transform = LineageTransform::Repack(vec![0, 0]);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    let mut m = base.clone();
    m.keypaths.push(m.keypaths[0].clone());
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    // Keypath cycle -> ValueCycle.
    let mut m = base.clone();
    m.keypaths[1].source = Some(prod);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueCycle { .. })
    ));

    // RegionParam referencing node output inside its own region -> ScopeViolation.
    let mut m = base.clone();
    m.keypaths[0].transform = LineageTransform::Preserve;
    m.keypaths[0].source = Some(sum);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ScopeViolation { .. })
    ));

    // Binary negative cases: flags, trailing bytes, OOM count, bad tags, bad symbol index.
    let mut bin = encode_binary(&base, &interner)?;
    let mut bad_flags = bin.clone();
    bad_flags[6] = 0x04;
    bad_flags[7] = 0x00;
    assert!(matches!(
        decode_binary(&bad_flags, &mut Interner::new()),
        Err(CodecError::UnsupportedFlags { flags: 4 })
    ));
    bin.push(0xaa);
    assert!(matches!(
        decode_binary(&bin, &mut Interner::new()),
        Err(CodecError::TrailingBytes { remaining: 1 })
    ));

    let mut base_plain = base.clone();
    base_plain.keypaths.clear();
    let plain_bytes = encode_binary(&base_plain, &interner)?;
    let with_kp_flag = |payload: &[u8]| {
        let mut buf = plain_bytes.clone();
        buf[6] = (BINARY_FLAGS_KEYPATHS & 0xff) as u8;
        buf[7] = (BINARY_FLAGS_KEYPATHS >> 8) as u8;
        buf.extend_from_slice(payload);
        buf
    };
    assert!(matches!(
        decode_binary(&with_kp_flag(&u32::MAX.to_le_bytes()), &mut Interner::new()),
        Err(CodecError::Truncated { .. })
    ));

    let mut bad_tr = Vec::new();
    bad_tr.extend_from_slice(&1u32.to_le_bytes());
    bad_tr.extend_from_slice(&p0.0.to_le_bytes());
    bad_tr.push(0);
    bad_tr.push(99);
    bad_tr.extend_from_slice(&[0; 16]);
    assert!(matches!(
        decode_binary(&with_kp_flag(&bad_tr), &mut Interner::new()),
        Err(CodecError::UnknownTag {
            what: "lineage_transform",
            tag: 99,
            ..
        })
    ));

    let mut bad_st = Vec::new();
    bad_st.extend_from_slice(&1u32.to_le_bytes());
    bad_st.extend_from_slice(&p0.0.to_le_bytes());
    bad_st.push(0);
    bad_st.push(0);
    bad_st.extend_from_slice(&1u32.to_le_bytes());
    bad_st.push(88);
    bad_st.extend_from_slice(&[0; 16]);
    assert!(matches!(
        decode_binary(&with_kp_flag(&bad_st), &mut Interner::new()),
        Err(CodecError::UnknownTag {
            what: "key_step",
            tag: 88,
            ..
        })
    ));

    let mut bad_sym = Vec::new();
    bad_sym.extend_from_slice(&1u32.to_le_bytes());
    bad_sym.extend_from_slice(&p0.0.to_le_bytes());
    bad_sym.push(0);
    bad_sym.push(0);
    bad_sym.extend_from_slice(&0u32.to_le_bytes());
    bad_sym.push(1);
    bad_sym.extend_from_slice(&999u32.to_le_bytes());
    bad_sym.push(0);
    assert!(matches!(
        decode_binary(&with_kp_flag(&bad_sym), &mut Interner::new()),
        Err(CodecError::SymbolOutOfBounds { index: 999, .. })
    ));

    // Text codec negative cases.
    let txt = encode_text(&base, &interner)?;
    for (from, to) in [
        ("(source none)", "(source bad_val)"),
        ("(transform root)", "(transform bogus)"),
        ("(transform (repack 1 0))", "(transform (bogus 1 0))"),
        ("(rank 0)", "(bogus-step 0)"),
    ] {
        let mutated = txt.replacen(from, to, 1);
        assert!(matches!(
            decode_text(&mutated, &mut Interner::new()),
            Err(CodecError::Text { .. })
        ));
    }
    Ok(())
}

//! Exhaustive lossless text and binary round-trip tests for all constants, types, and facts.

use std::error::Error;

use num_bigint::BigInt;
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    AliasClass, Congruence, ConstVal, CostHint, DomainSummary, EdgeFact, FactAddress, IntInterval,
    ModuleBuilder, ParamSpec, PrimOp, Purity, ZirModule, ZirType, alpha_hash_module, decode_binary,
    decode_text, encode_binary, encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_literals_and_prims_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let f_main = interner.intern("literals_main");
    let a_div = interner.intern("divByZero");
    let a_oob = interner.intern("outOfBounds");
    let v_x = interner.intern("x_param");
    let span = Span::new(FileId(1), BytePos(10), BytePos(42));
    let syn = Span::synthetic();

    let complex_ty = ZirType::Union(vec![
        ZirType::Tuple(vec![
            ZirType::Unit,
            ZirType::Bool,
            ZirType::Int,
            ZirType::Rat,
            ZirType::F64,
            ZirType::F32,
            ZirType::Str,
            ZirType::Bytes,
        ]),
        ZirType::Array(Box::new(ZirType::Atom(None))),
        ZirType::Atom(Some(a_div)),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        },
        ZirType::Tuple(vec![]),
        ZirType::Union(vec![]),
        ZirType::Function {
            params: vec![],
            results: vec![],
        },
    ]);
    let fact_addr = FactAddress(Hasher::hash_str(Domain::Cert, "literals_fact"));
    let rich_fact = EdgeFact::typed(complex_ty)
        .with_domain(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(-500), Int::from(500))),
            congruence: Congruence::new(Int::from(3), Int::from(10)),
            finite_set: Some(vec![Int::from(-7), Int::from(3), Int::from(13)]),
            is_bottom: false,
        })
        .with_alias(AliasClass::Unique)
        .with_purity(Purity::Pure)
        .with_cost(CostHint::Bounded {
            work: 128,
            alloc_bytes: 64,
        })
        .with_fact_addr(fact_addr);

    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(f_main, &[ParamSpec::named(v_x, rich_fact)], true, span)?;
    b.set_entry(fid);

    let big_pos = Int::from_bigint((BigInt::from(1u8) << 300) + 123_456_789u64);
    let big_neg = Int::from_bigint(-(BigInt::from(1u8) << 256) - 987_654_321u64);
    let wide_rat = Rat::new(
        Int::from_bigint((BigInt::from(3u8) << 200) + 1u8),
        Int::from_bigint((BigInt::from(5u8) << 180) + 2u8),
    )?;
    let neg_rat = Rat::new(Int::from(-7), Int::from(11))?;

    let consts_and_facts: Vec<(ConstVal, EdgeFact)> = vec![
        (
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit).with_alias(AliasClass::Shared),
        ),
        (
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool).with_alias(AliasClass::Borrowed),
        ),
        (
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool).with_alias(AliasClass::Region(r0)),
        ),
        (
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int)
                .with_domain(DomainSummary::from_interval(IntInterval::at_least(
                    Int::from(0),
                )))
                .with_cost(CostHint::Constant(1)),
        ),
        (
            ConstVal::Int(Int::from(i64::MIN)),
            EdgeFact::typed(ZirType::Int)
                .with_domain(DomainSummary::from_interval(IntInterval::at_most(
                    Int::from(0),
                )))
                .with_cost(CostHint::Linear),
        ),
        (
            ConstVal::Int(Int::from(i64::MAX)),
            EdgeFact::typed(ZirType::Int)
                .with_domain(DomainSummary::bottom())
                .with_cost(CostHint::LinearLog),
        ),
        (
            ConstVal::Int(big_pos),
            EdgeFact::typed(ZirType::Int).with_purity(Purity::ReadOnly),
        ),
        (ConstVal::Int(big_neg), EdgeFact::typed(ZirType::Int)),
        (ConstVal::Rat(wide_rat), EdgeFact::typed(ZirType::Rat)),
        (ConstVal::Rat(neg_rat), EdgeFact::typed(ZirType::Rat)),
        (
            ConstVal::F64(CanonF64::new(f64::NAN)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::new(f64::INFINITY)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::new(f64::NEG_INFINITY)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::new(-0.0)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::new(std::f64::consts::PI)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::from_bits(1)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F64(CanonF64::new(42.0)),
            EdgeFact::typed(ZirType::F64),
        ),
        (
            ConstVal::F32(CanonF32::new(f32::NAN)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::new(f32::INFINITY)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::new(f32::NEG_INFINITY)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::new(-0.0)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::new(std::f32::consts::E)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::from_bits(1)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::F32(CanonF32::new(7.0)),
            EdgeFact::typed(ZirType::F32),
        ),
        (
            ConstVal::Str("hi \"q\" \\ \n\r\t\0 café \u{1f980} \u{0007}".to_owned()),
            EdgeFact::typed(ZirType::Str),
        ),
        (ConstVal::Str(String::new()), EdgeFact::typed(ZirType::Str)),
        (
            ConstVal::Bytes(vec![0x00, 0x0a, 0x7f, 0x80, 0xff]),
            EdgeFact::typed(ZirType::Bytes),
        ),
        (ConstVal::Bytes(vec![]), EdgeFact::typed(ZirType::Bytes)),
        (
            ConstVal::Atom(a_div),
            EdgeFact::typed(ZirType::Atom(Some(a_div))),
        ),
    ];
    let mut cv = Vec::with_capacity(consts_and_facts.len());
    for (c, f) in consts_and_facts {
        cv.push(b.emit_const(r0, c, f, span)?.1);
    }

    let (i0, i1, b0) = (cv[3], cv[4], cv[1]);
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::Pow,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::And,
        PrimOp::Or,
        PrimOp::Xor,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
        PrimOp::ArrayGet,
    ] {
        let _ = b.emit_prim(r0, op, &[i0, i1], EdgeFact::unknown(), syn)?;
    }
    for op in [
        PrimOp::Neg,
        PrimOp::Abs,
        PrimOp::Not,
        PrimOp::BitNot,
        PrimOp::TupleGet(0),
        PrimOp::ArrayLen,
        PrimOp::AtomTag,
        PrimOp::AtomPayload,
        PrimOp::AtomIs(a_div),
        PrimOp::IsAnyAtom,
    ] {
        let _ = b.emit_prim(r0, op, &[i0], EdgeFact::unknown(), syn)?;
    }
    let (_, tup) = b.emit_prim(r0, PrimOp::TupleMake, &[i0, b0], EdgeFact::unknown(), syn)?;
    let (_, arr) = b.emit_prim(r0, PrimOp::ArrayMake, &[i0, i1], EdgeFact::unknown(), syn)?;
    let (_, sl) = b.emit_prim(
        r0,
        PrimOp::ArraySlice,
        &[arr, i0, i1],
        EdgeFact::unknown(),
        syn,
    )?;
    let (_, wrapped) = b.emit_prim(
        r0,
        PrimOp::AtomWrap(a_oob),
        &[tup, sl],
        EdgeFact::unknown(),
        syn,
    )?;
    b.set_region_results(r0, &[wrapped])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn roundtrips_all_literals_prims_types_and_edge_facts() -> TestRes {
    let mut interner = Interner::new();
    let module = build_literals_and_prims_module(&mut interner)?;
    let orig_hash = alpha_hash_module(&module, &interner)?;

    let text = encode_text(&module, &interner)?;
    for marker in [
        "nanf64",
        "inff64",
        "-inff64",
        "nanf32",
        "inff32",
        "-inff32",
        "\\u{1f980}",
    ] {
        assert!(text.contains(marker), "missing expected token `{marker}`");
    }
    let from_text = decode_text(&text, &mut interner)?;
    assert_eq!(from_text, module);
    assert_eq!(encode_text(&from_text, &interner)?, text);
    assert_eq!(alpha_hash_module(&from_text, &interner)?, orig_hash);

    let mut fresh_int = Interner::new();
    let _ = fresh_int.intern("decoy_sym");
    let from_text_fresh = decode_text(&text, &mut fresh_int)?;
    assert_eq!(alpha_hash_module(&from_text_fresh, &fresh_int)?, orig_hash);

    let bin = encode_binary(&module, &interner)?;
    let from_bin = decode_binary(&bin, &mut interner)?;
    assert_eq!(from_bin, module);
    assert_eq!(encode_binary(&from_bin, &interner)?, bin);
    assert_eq!(alpha_hash_module(&from_bin, &interner)?, orig_hash);

    let mut fresh_bin = Interner::new();
    let _ = fresh_bin.intern("decoy_bin");
    let from_bin_fresh = decode_binary(&bin, &mut fresh_bin)?;
    assert_eq!(alpha_hash_module(&from_bin_fresh, &fresh_bin)?, orig_hash);

    // Exhaustive truncation safety sweep on the rich literals/facts/types module.
    for cut in 0..bin.len() {
        assert!(decode_binary(&bin[..cut], &mut Interner::new()).is_err());
    }
    let trimmed = text.trim_end();
    let bytes = trimmed.as_bytes();
    for pos in 0..bytes.len() {
        let on_boundary = pos == 0
            || matches!(bytes[pos], b'(' | b')' | b' ' | b'\n')
            || matches!(bytes[pos - 1], b'(' | b' ');
        if on_boundary {
            assert!(decode_text(&trimmed[..pos], &mut Interner::new()).is_err());
        }
    }
    Ok(())
}

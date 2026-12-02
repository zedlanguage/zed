//! Binary and canonical S-expression codec roundtrip tests for all 12 `R3-02b2`
//! sequence, prefix-scan, and relational join [`PrimOp`] variants.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, PrimOp, ZirType, decode_binary, decode_text, encode_binary,
    encode_text,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn r3_join_and_seq_prim_ops_binary_and_text_roundtrip() -> TestRes {
    let mut interner = Interner::new();
    let fname = interner.intern("r3_prims");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, root, _) = b.begin_function(fname, &[], true, sp)?;
    b.set_entry(fid);
    let any = EdgeFact::typed(ZirType::Unknown);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), any.clone(), sp)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), any.clone(), sp)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), any.clone(), sp)?;

    let ops: &[(PrimOp, &[zed_zir::ValueId])] = &[
        (PrimOp::SeqMake, &[c0, c1]),
        (PrimOp::SeqConcat, &[c0, c1]),
        (PrimOp::SeqSlice, &[c0, c1, c2]),
        (PrimOp::SeqSliceByKey, &[c0, c1, c2]),
        (PrimOp::SeqSort, &[c0, c1]),
        (PrimOp::SeqChunkBy, &[c0, c1]),
        (PrimOp::SeqRangeSummary, &[c0, c1, c2]),
        (PrimOp::SeqOrderedValues, &[c0]),
        (PrimOp::PrefixScan, &[c0, c1, c2]),
        (PrimOp::Join3, &[c0, c1, c2]),
        (PrimOp::JoinDiff, &[c0, c1, c2]),
        (PrimOp::JoinNWay, &[c0, c1, c2]),
    ];

    let mut last = c0;
    for &(op, args) in ops {
        let (_, v) = b.emit_prim(root, op, args, any.clone(), sp)?;
        last = v;
    }
    b.set_region_results(root, &[last])?;
    let module = b.finish();

    let txt = encode_text(&module, &interner)?;
    let bin = encode_binary(&module, &interner)?;
    let from_bin = decode_binary(&bin, &mut interner)?;
    assert_eq!(encode_text(&from_bin, &interner)?, txt);

    let from_txt = decode_text(&txt, &mut interner)?;
    assert_eq!(encode_text(&from_txt, &interner)?, txt);
    Ok(())
}

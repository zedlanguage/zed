//! Consolidated coverage tests for `wasm/prim.rs` primitive lowering via `lower_wat`.

use std::error::Error;

use zed_codegen::AtomTable;
use zed_codegen::wasm::{WasmHost, lower_wat};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn ep(
    mb: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_prim(r, op, ins, EdgeFact::typed(ty), Span::synthetic())?
        .1)
}

#[test]
fn cov_wasm_prim_all_ops_via_zir() -> Res {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let tag_sym = interner.intern("myErr");
    let field_sym = interner.intern("x");
    let main_sym = interner.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let f32_arr_ty = ZirType::Array(Box::new(ZirType::F32));
    let (r, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Str),
            ParamSpec::typed(None, f32_arr_ty),
        ],
    )?;
    let (i0, i1, f64v, f32v, bv, sv, f32a) = (ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6]);
    let unk = ZirType::Unknown;
    let it = ZirType::Int;
    let bt = ZirType::Bool;
    let st_ty = ZirType::Str;

    let c1 = mb
        .emit_const(
            r,
            ConstVal::Int(Int::from(1i64)),
            EdgeFact::typed(it.clone()),
            sp,
        )?
        .1;
    let c2 = mb
        .emit_const(
            r,
            ConstVal::Int(Int::from(2i64)),
            EdgeFact::typed(it.clone()),
            sp,
        )?
        .1;
    let lut = ep(&mut mb, r, PrimOp::ArrayMake, &[c1, c2], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::ArrayGet, &[lut, i0], it.clone())?;
    let arr = ep(&mut mb, r, PrimOp::ArrayMake, &[i0, i1], unk.clone())?;
    for (op, ins, ty) in [
        (PrimOp::ArrayGet, &[arr, i0][..], it.clone()),
        (PrimOp::ArraySlice, &[arr, i0, i1][..], unk.clone()),
        (PrimOp::ArrayConcat, &[arr, arr][..], unk.clone()),
        (PrimOp::ArraySet, &[arr, i0, i1][..], unk.clone()),
        (PrimOp::ArrayPush, &[arr, i0][..], unk.clone()),
        (PrimOp::ArrayPop, &[arr][..], unk.clone()),
        (PrimOp::ArrayLen, &[arr][..], it.clone()),
        (PrimOp::SeqConcat, &[arr, arr][..], unk.clone()),
        (PrimOp::Add, &[arr, arr][..], unk.clone()),
    ] {
        let _ = ep(&mut mb, r, op, ins, ty)?;
    }
    let tup = ep(&mut mb, r, PrimOp::TupleMake, &[i0, i1], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::TupleGet(0), &[tup], it.clone())?;
    let bs = ep(&mut mb, r, PrimOp::BytesMake, &[i0, i1], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::BytesGet, &[bs, i0], it.clone())?;
    let _ = ep(&mut mb, r, PrimOp::BytesSlice, &[bs, i0, i1], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::BytesConcat, &[bs, bs], unk.clone())?;
    let fk = mb
        .emit_const(
            r,
            ConstVal::Atom(field_sym),
            EdgeFact::typed(unk.clone()),
            sp,
        )?
        .1;
    let rec = ep(&mut mb, r, PrimOp::RecordMake, &[fk, i0], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::RecordGet(field_sym), &[rec], it.clone())?;
    let _ = ep(
        &mut mb,
        r,
        PrimOp::RecordWith(field_sym),
        &[rec, i1],
        unk.clone(),
    )?;

    let w1 = ep(&mut mb, r, PrimOp::AtomWrap(tag_sym), &[i0], unk.clone())?;
    let w2 = ep(
        &mut mb,
        r,
        PrimOp::AtomWrap(tag_sym),
        &[i0, i1],
        unk.clone(),
    )?;
    for (op, ins, ty) in [
        (PrimOp::AtomPayload, &[w1][..], unk.clone()),
        (PrimOp::AtomIs(tag_sym), &[w1][..], bt.clone()),
        (PrimOp::IsAnyAtom, &[w2][..], bt.clone()),
        (PrimOp::AtomTag, &[w2][..], unk.clone()),
        (PrimOp::Eq, &[f32a, f32a][..], bt.clone()),
        (PrimOp::Ne, &[i0, i1][..], bt.clone()),
        (PrimOp::CastToF64, &[i0][..], ZirType::F64),
        (PrimOp::CastToF32, &[i0][..], ZirType::F32),
        (PrimOp::CastToInt, &[f64v][..], it.clone()),
        (PrimOp::CastToInt, &[i0][..], it.clone()),
        (PrimOp::Not, &[bv][..], bt.clone()),
        (PrimOp::StrFromCodepoint, &[i0][..], st_ty.clone()),
        (PrimOp::StrLen, &[sv][..], it.clone()),
        (PrimOp::StrSlice, &[sv, i0, i1][..], st_ty.clone()),
        (PrimOp::StrCharAt, &[sv, i0][..], st_ty.clone()),
        (PrimOp::StrByteAt, &[sv, i0][..], it.clone()),
        (PrimOp::StrByteLen, &[sv][..], it.clone()),
        (PrimOp::StrBytes, &[sv][..], unk.clone()),
        (PrimOp::StrFromBytes, &[bs][..], st_ty.clone()),
        (PrimOp::StrTrim, &[sv][..], st_ty.clone()),
        (PrimOp::StrSplit, &[sv, sv][..], unk.clone()),
        (PrimOp::CastToStr, &[i0][..], st_ty.clone()),
        (PrimOp::Add, &[sv, sv][..], st_ty),
    ] {
        let _ = ep(&mut mb, r, op, ins, ty)?;
    }
    for op in [PrimOp::And, PrimOp::Or, PrimOp::Xor] {
        let _ = ep(&mut mb, r, op, &[bv, bv], bt.clone())?;
    }

    let mp = ep(&mut mb, r, PrimOp::MapMake, &[i0, i1], unk.clone())?;
    for (op, ins, ty) in [
        (PrimOp::MapGet, &[mp, i0][..], it.clone()),
        (PrimOp::MapSet, &[mp, i0, i1][..], unk.clone()),
        (PrimOp::MapRemove, &[mp, i0][..], unk.clone()),
        (PrimOp::MapLen, &[mp][..], it.clone()),
        (PrimOp::MapContains, &[mp, i0][..], bt.clone()),
        (PrimOp::MapKeys, &[mp][..], unk.clone()),
        (PrimOp::MapValues, &[mp][..], unk.clone()),
    ] {
        let _ = ep(&mut mb, r, op, ins, ty)?;
    }
    let st = ep(&mut mb, r, PrimOp::SetMake, &[i0], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::SetInsert, &[st, i1], unk.clone())?;
    let _ = ep(&mut mb, r, PrimOp::SetRemove, &[st, i0], unk)?;
    let _ = ep(&mut mb, r, PrimOp::SetContains, &[st, i0], bt.clone())?;
    let _ = ep(&mut mb, r, PrimOp::SetLen, &[st], it.clone())?;

    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::Pow,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        let _ = ep(&mut mb, r, op, &[i0, i1], it.clone())?;
    }
    for op in [PrimOp::Lt, PrimOp::Le, PrimOp::Gt, PrimOp::Ge] {
        let _ = ep(&mut mb, r, op, &[i0, i1], bt.clone())?;
        let _ = ep(&mut mb, r, op, &[f64v, f64v], bt.clone())?;
    }
    for op in [PrimOp::Neg, PrimOp::BitNot, PrimOp::Abs] {
        let _ = ep(&mut mb, r, op, &[i0], it.clone())?;
    }
    for op in [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::Div] {
        let _ = ep(&mut mb, r, op, &[f64v, f64v], ZirType::F64)?;
        let _ = ep(&mut mb, r, op, &[f32v, f32v], ZirType::F32)?;
    }
    for op in [PrimOp::Neg, PrimOp::Abs] {
        let _ = ep(&mut mb, r, op, &[f64v], ZirType::F64)?;
    }

    mb.set_region_results(r, &[i0])?;
    let _hfid = mb.add_function(interner.intern("helper"), r, false, sp)?;
    let (mr, _) = mb.create_region(RegionKind::Function, &[])?;
    let z = mb
        .emit_const(mr, ConstVal::Int(Int::from(0i64)), EdgeFact::typed(it), sp)?
        .1;
    mb.set_region_results(mr, &[z])?;
    let fid = mb.add_function(main_sym, mr, true, sp)?;
    mb.set_entry(fid);
    let module = mb.finish();

    let wat = lower_wat(&module, &interner, atoms, WasmHost::Standalone)?;
    assert!(wat.contains("call $str_trim") && wat.contains("call $map_set"));
    assert!(wat.contains("call $set_insert") && wat.contains("call $eq_f32vec"));
    assert!(wat.contains("call $add_dyn") && wat.contains("i8x16.swizzle"));
    Ok(())
}

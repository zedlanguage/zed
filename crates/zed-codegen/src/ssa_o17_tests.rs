//! Targeted unit tests for Wave O17 (`ssa_prim_f64`, `str_ops`, `ssa_prim`)
//! covering every lowering path, operand combination, and fallback branch.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp,
    ZirType, plan_module_rc,
};

use crate::{
    AtomTable, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel, inspect_module_codegen,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn i64_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(100));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f32_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn str_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn box_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::F64, ZirType::Int]))
}
fn box_bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::Bool, ZirType::Int]))
}

fn pack_tuple(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    outs: &[zed_zir::ValueId],
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    let ty = ZirType::Tuple(vec![ZirType::Int; outs.len()]);
    Ok(
        b.emit_prim(r, PrimOp::TupleMake, outs, EdgeFact::typed(ty), sp())?
            .1,
    )
}

fn lower_both(b: ModuleBuilder, proof_opts: bool) -> Result<String, Box<dyn Error>> {
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: proof_opts,
        emit: EmitKind::Clif,
    };
    let out = inspect_module_codegen(&zir, &rc, AtomTable::default(), None, cfg)?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: proof_opts,
        ..JitConfig::default()
    };
    let _ = JitModule::compile(&zir, &rc, jcfg)?;
    Ok(out
        .into_iter()
        .map(|f| f.clif)
        .collect::<Vec<_>>()
        .join("\n"))
}

#[test]
fn boxed_f64_fast_paths_cover_all_arith_cmp_unary_and_mixed_operands() -> TestRes {
    let mut intr = Interner::new();
    for proof_opts in [true, false] {
        let mut b = ModuleBuilder::new();
        let params = [
            p(box_f64_f()),
            p(box_f64_f()),
            p(f64_f()),
            p(EdgeFact::typed(ZirType::Int)),
        ];
        let (fid, r, pv) = b.begin_function(intr.intern("f64_ops"), &params, true, sp())?;
        b.set_entry(fid);
        let (w1, w2, u1, wi) = (pv[0], pv[1], pv[2], pv[3]);
        let mut outs = Vec::new();
        for op in [PrimOp::Add, PrimOp::Sub, PrimOp::Mul, PrimOp::Div] {
            outs.push(b.emit_prim(r, op, &[w1, w2], f64_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[w1, u1], f64_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[u1, w2], f64_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[w1, u1], box_f64_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[u1, w2], box_f64_f(), sp())?.1);
        }
        for op in [
            PrimOp::Eq,
            PrimOp::Ne,
            PrimOp::Lt,
            PrimOp::Le,
            PrimOp::Gt,
            PrimOp::Ge,
        ] {
            outs.push(b.emit_prim(r, op, &[w1, u1], bool_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[u1, w2], box_bool_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[w1, w2], bool_f(), sp())?.1);
        }
        outs.push(b.emit_prim(r, PrimOp::Neg, &[w1], f64_f(), sp())?.1);
        outs.push(b.emit_prim(r, PrimOp::Abs, &[w1], box_f64_f(), sp())?.1);
        outs.push(b.emit_prim(r, PrimOp::Neg, &[u1], f64_f(), sp())?.1);
        outs.push(b.emit_prim(r, PrimOp::Abs, &[u1], f64_f(), sp())?.1);
        outs.push(
            b.emit_prim(r, PrimOp::Neg, &[wi], EdgeFact::typed(ZirType::Int), sp())?
                .1,
        );
        let tup = pack_tuple(&mut b, r, &outs)?;
        b.set_region_results(r, &[tup])?;
        let clif = lower_both(b, proof_opts)?;
        assert!(clif.contains("fadd") && clif.contains("fsub") && clif.contains("fcmp"));
    }
    Ok(())
}

#[test]
fn str_ops_and_casts_cover_all_lowering_arms() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(str_f()),
        p(i64_f()),
        p(f64_f()),
        p(f32_f()),
        p(box_f64_f()),
        p(bool_f()),
    ];
    let (fid, r, pv) = b.begin_function(intr.intern("str_casts"), &params, true, sp())?;
    b.set_entry(fid);
    let (s, i, f64v, f32v, wf, bv) = (pv[0], pv[1], pv[2], pv[3], pv[4], pv[5]);
    let arr_int = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let outs = vec![
        b.emit_prim(r, PrimOp::CodecApply, &[s, s, s], str_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::CastToInt, &[i], i64_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::CastToInt,
            &[wf],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::CastToF64, &[i], f64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF64, &[f64v], f64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF64, &[f32v], f64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF64, &[wf], f64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF64, &[wf], box_f64_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::CastToF64, &[bv], f64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF32, &[f32v], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF32, &[f64v], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF32, &[i], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF32, &[wf], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastToF32, &[bv], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastFloatFormat, &[f64v, i], f32_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::CastToStr, &[f64v], str_f(), sp())?.1,
        b.emit_prim(r, PrimOp::CastF32ToStr, &[f32v], str_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::StrCodepoints, &[s], arr_int, sp())?
            .1,
        b.emit_prim(r, PrimOp::StrSplit, &[s, s], arr_str, sp())?.1,
        b.emit_prim(r, PrimOp::StrLower, &[s], str_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrUpper, &[s], str_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrTrim, &[s], str_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrFromCodepoint, &[i], str_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::StrCharAt, &[s, i], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrSlice, &[s, i, i], str_f(), sp())?
            .1,
        b.emit_prim(r, PrimOp::StrByteAt, &[s, i], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrLen, &[s], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::StrByteLen, &[s], i64_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::StrBytes,
            &[s],
            EdgeFact::typed(ZirType::Bytes),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::StrFromBytes, &[s], str_f(), sp())?.1,
    ];
    let tup = pack_tuple(&mut b, r, &outs)?;
    b.set_region_results(r, &[tup])?;
    let clif = lower_both(b, true)?;
    assert!(!clif.is_empty());
    Ok(())
}

#[test]
fn ssa_prim_covers_remaining_consts_bool_f32_and_misc_ops() -> TestRes {
    assert!(crate::ssa_prim::prim_opcode(PrimOp::JoinNWay).is_err());
    assert!(crate::ssa_prim::prim_opcode(PrimOp::StoreOp).is_err());
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        p(i64_f()),
        p(i64_f()),
        p(f32_f()),
        p(f64_f()),
        p(bool_f()),
        p(bool_f()),
        p(EdgeFact::typed(ZirType::Int)),
    ];
    let (fid, r, pv) = b.begin_function(intr.intern("prim_misc"), &params, true, sp())?;
    b.set_entry(fid);
    let (i, j, f32v, f64v, ba, bb, wi) = (pv[0], pv[1], pv[2], pv[3], pv[4], pv[5], pv[6]);
    let (_, cf32) = b.emit_const(r, ConstVal::F32(CanonF32::new(1.5)), f32_f(), sp())?;
    let (_, cf64) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.5)), f64_f(), sp())?;
    let mut outs = vec![
        b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?
            .1,
        b.emit_prim(r, PrimOp::Add, &[cf32, cf32], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Add, &[cf64, cf64], f64_f(), sp())?.1,
        b.emit_const(
            r,
            ConstVal::Bytes(vec![1, 2, 3]),
            EdgeFact::typed(ZirType::Bytes),
            sp(),
        )?
        .1,
        b.emit_const(
            r,
            ConstVal::Bytes(vec![7u8; 48]),
            EdgeFact::typed(ZirType::Bytes),
            sp(),
        )?
        .1,
        b.emit_const(r, ConstVal::Str("hi".into()), str_f(), sp())?
            .1,
        b.emit_const(r, ConstVal::Str("x".repeat(48)), str_f(), sp())?
            .1,
        b.emit_const(
            r,
            ConstVal::Atom(intr.intern("ok")),
            EdgeFact::typed(ZirType::Atom(Some(intr.intern("ok")))),
            sp(),
        )?
        .1,
        b.emit_const(
            r,
            ConstVal::Int(Int::from(1u128 << 100)),
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_const(
            r,
            ConstVal::Rat(Rat::new(Int::from(-3), Int::from(2)).unwrap()),
            EdgeFact::typed(ZirType::Rat),
            sp(),
        )?
        .1,
        b.emit_const(
            r,
            ConstVal::Rat(Rat::new(Int::from(0), Int::from(1)).unwrap()),
            EdgeFact::typed(ZirType::Rat),
            sp(),
        )?
        .1,
        b.emit_prim(
            r,
            PrimOp::AtomTag,
            &[wi],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::BitNot, &[i], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::BitOr, &[i, j], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::BitXor, &[i, j], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Not, &[i], bool_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Not, &[f32v], bool_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Not, &[f64v], bool_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Pow, &[i, j], EdgeFact::typed(ZirType::Int), sp())?
            .1,
        b.emit_prim(
            r,
            PrimOp::BitAnd,
            &[f64v, f64v],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(
            r,
            PrimOp::Add,
            &[ba, bb],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::Neg, &[f32v], f32_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Abs, &[f32v], f32_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
            &[],
            bool_f(),
            sp(),
        )?
        .1,
    ];
    for op in [
        PrimOp::And,
        PrimOp::Or,
        PrimOp::Xor,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
    ] {
        outs.push(b.emit_prim(r, op, &[ba, bb], bool_f(), sp())?.1);
    }
    let tup = pack_tuple(&mut b, r, &outs)?;
    b.set_region_results(r, &[tup])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    for proof_opts in [true, false] {
        let cfg = InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: proof_opts,
            emit: EmitKind::Clif,
        };
        let out = inspect_module_codegen(&zir, &rc, AtomTable::default(), None, cfg)?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: proof_opts,
            ..JitConfig::default()
        };
        let _ = JitModule::compile(&zir, &rc, jcfg)?;
        assert!(!out.is_empty());
    }
    Ok(())
}

#[test]
fn ssa_prim_covers_aggregates_and_remaining_scalars() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sym = intr.intern("f");
    let rec_ty = ZirType::Record(vec![(sym, ZirType::Int)]);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let params = [
        p(i64_f()),
        p(f32_f()),
        p(bool_f()),
        p(EdgeFact::typed(ZirType::Int)),
        p(EdgeFact::typed(arr_ty.clone())),
        p(EdgeFact::typed(rec_ty.clone())),
    ];
    let (fid, r, pv) = b.begin_function(intr.intern("prim_agg"), &params, true, sp())?;
    b.set_entry(fid);
    let (i, f32v, bv, wi, arr, rec) = (pv[0], pv[1], pv[2], pv[3], pv[4], pv[5]);
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), i64_f(), sp())?;
    let (_, c2) = b.emit_const(
        r,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), i64_f(), sp())?;
    let atom_sym_f = EdgeFact::typed(ZirType::Atom(Some(sym)));
    let (_, k_sym) = b.emit_const(r, ConstVal::Atom(sym), atom_sym_f.clone(), sp())?;
    let outs = vec![
        b.emit_prim(
            r,
            PrimOp::ArrayMake,
            &[i, c1],
            EdgeFact::typed(arr_ty.clone()),
            sp(),
        )?
        .1,
        b.emit_prim(
            r,
            PrimOp::ArrayGet,
            &[arr, c0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::ArrayLen, &[arr], i64_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::ArraySlice,
            &[arr, c0, c1],
            EdgeFact::typed(arr_ty),
            sp(),
        )?
        .1,
        b.emit_prim(
            r,
            PrimOp::AtomWrap(sym),
            &[i],
            EdgeFact::typed(ZirType::Atom(Some(sym))),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::IsAnyAtom, &[wi], bool_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::RecordMake,
            &[k_sym, i],
            EdgeFact::typed(rec_ty.clone()),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::RecordGet(sym), &[rec], i64_f(), sp())?
            .1,
        b.emit_prim(
            r,
            PrimOp::RecordWith(sym),
            &[rec, i],
            EdgeFact::typed(rec_ty),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::Neg, &[i], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Abs, &[i], i64_f(), sp())?.1,
        b.emit_prim(r, PrimOp::Not, &[bv], bool_f(), sp())?.1,
        b.emit_prim(
            r,
            PrimOp::Add,
            &[i, c2],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?
        .1,
        b.emit_prim(r, PrimOp::Add, &[f32v, f32v], f32_f(), sp())?.1,
    ];
    let tup = pack_tuple(&mut b, r, &outs)?;
    b.set_region_results(r, &[tup])?;
    let clif = lower_both(b, true)?;
    assert!(!clif.is_empty());
    Ok(())
}

#[test]
fn ssa_prim_covers_invalid_arity_and_boxed_opcodes() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let wi = EdgeFact::typed(ZirType::Int);
    let wb = EdgeFact::typed(ZirType::Bool);
    let (fid, r, pv) = b.begin_function(
        intr.intern("prim_box_ops"),
        &[p(wi.clone()), p(wi.clone()), p(wb.clone()), p(wb.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (a, c, ba, bb) = (pv[0], pv[1], pv[2], pv[3]);
    let big_neg = Int::from(-1_000_000_000_000_000_000_000_000_i128);
    let outs = vec![
        b.emit_const(r, ConstVal::Int(big_neg), wi.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::Abs, &[a], wi.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::Pow, &[a, c], wi.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::BitXor, &[a, c], wi.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::BitNot, &[a], wi.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::And, &[ba, bb], wb.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::Or, &[ba, bb], wb.clone(), sp())?.1,
        b.emit_prim(r, PrimOp::Xor, &[ba, bb], wb, sp())?.1,
    ];
    let tup = pack_tuple(&mut b, r, &outs)?;
    b.set_region_results(r, &[tup])?;
    assert!(!lower_both(b, true)?.is_empty());
    for bad in [
        PrimOp::CastToStr,
        PrimOp::DbspApply,
        PrimOp::KeypathOriginShow,
        PrimOp::GrammarSerialize,
    ] {
        assert!(crate::ssa_prim::prim_opcode(bad).is_err());
    }
    Ok(())
}

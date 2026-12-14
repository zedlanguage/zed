//! Supplementary Wave O17 unit tests covering remaining `ssa_prim` opcode arms,
//! boxed/mixed scalar guards, float/bool comparisons, and invalid-arity errors.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp, ZirType,
    plan_module_rc,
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
fn f32_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn box_f32_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::F32, ZirType::Int]))
}

#[test]
fn prim_opcode_covers_every_scalar_and_non_scalar_arm() {
    use PrimOp as P;
    let scalars = [
        (P::Add, 1),
        (P::Sub, 2),
        (P::Mul, 3),
        (P::Div, 4),
        (P::Mod, 5),
        (P::Neg, 6),
        (P::Abs, 7),
        (P::Pow, 8),
        (P::Eq, 9),
        (P::Ne, 10),
        (P::Lt, 11),
        (P::Le, 12),
        (P::Gt, 13),
        (P::Ge, 14),
        (P::And, 15),
        (P::Or, 16),
        (P::Not, 17),
        (P::Xor, 18),
        (P::BitAnd, 19),
        (P::BitOr, 20),
        (P::BitXor, 21),
        (P::BitNot, 22),
        (P::Shl, 23),
        (P::Shr, 24),
    ];
    for (op, expected) in scalars {
        assert_eq!(crate::ssa_prim::prim_opcode(op).unwrap(), expected);
    }
    let sym = zed_intern::SymId(0);
    let non_scalars = [
        P::TupleMake,
        P::ArraySlice,
        P::IsAnyAtom,
        P::ArrayPush,
        P::MapMake,
        P::MapContains,
        P::SetRemove,
        P::SetDiff,
        P::BytesConcat,
        P::RangeGet,
        P::Discard,
        P::SeqConcat,
        P::SeqRangeSummary,
        P::JoinNWay,
        P::StrFromCodepoint,
        P::StrByteLen,
        P::StrLower,
        P::CastFloatFormat,
        P::DbspApply,
        P::KeypathOriginShow,
        P::GrammarSerialize,
        P::TupleGet(0),
        P::AtomIs(sym),
        P::TargetHasIntrinsic(IntrinsicId::BitPopcount),
    ];
    for op in non_scalars {
        assert!(crate::ssa_prim::prim_opcode(op).is_err(), "{op:?}");
    }
}

#[test]
fn ssa_prim_covers_f32_flag_mixed_operands_and_cmp_fallbacks() -> TestRes {
    let mut intr = Interner::new();
    let sym = intr.intern("tag");
    for proof_opts in [true, false] {
        let mut b = ModuleBuilder::new();
        let wi = EdgeFact::typed(ZirType::Int);
        let params = [
            p(i64_f()),
            p(i64_f()),
            p(f32_f()),
            p(f64_f()),
            p(bool_f()),
            p(bool_f()),
            p(wi.clone()),
            p(box_f32_f()),
        ];
        let (fid, r, pv) = b.begin_function(intr.intern("prim_edges"), &params, true, sp())?;
        b.set_entry(fid);
        let (i, j, f32v, f64v, ba, bb, w_int, wf32) =
            (pv[0], pv[1], pv[2], pv[3], pv[4], pv[5], pv[6], pv[7]);
        let mut outs = vec![
            b.emit_prim(r, PrimOp::Add, &[f32v, f32v], box_f32_f(), sp())?
                .1,
            b.emit_prim(r, PrimOp::Neg, &[wf32], f32_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Add, &[f64v, wf32], f32_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Neg, &[i], i64_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Add, &[i, j], i64_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Neg, &[ba], wi.clone(), sp())?.1,
            b.emit_prim(r, PrimOp::Add, &[i, ba], wi.clone(), sp())?.1,
            b.emit_prim(r, PrimOp::Add, &[w_int, i], wi.clone(), sp())?
                .1,
            b.emit_prim(r, PrimOp::Mod, &[f64v, f64v], f64_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Mod, &[f32v, f32v], f32_f(), sp())?.1,
            b.emit_prim(r, PrimOp::Eq, &[ba, bb], bool_f(), sp())?.1,
            b.emit_prim(r, PrimOp::AtomPayload, &[w_int], wi.clone(), sp())?
                .1,
            b.emit_prim(r, PrimOp::AtomIs(sym), &[w_int], bool_f(), sp())?
                .1,
        ];
        for op in [
            PrimOp::Eq,
            PrimOp::Ne,
            PrimOp::Lt,
            PrimOp::Le,
            PrimOp::Gt,
            PrimOp::Ge,
        ] {
            outs.push(b.emit_prim(r, op, &[i, j], bool_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[f32v, f32v], bool_f(), sp())?.1);
            outs.push(b.emit_prim(r, op, &[f64v, f64v], bool_f(), sp())?.1);
        }
        let ty = ZirType::Tuple(vec![ZirType::Int; outs.len()]);
        let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &outs, EdgeFact::typed(ty), sp())?;
        b.set_region_results(r, &[tup])?;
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
        assert!(!out.is_empty());
    }
    Ok(())
}

#[test]
fn ssa_prim_rejects_invalid_arity() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let wi = EdgeFact::typed(ZirType::Int);
    let (fid, r, pv) = b.begin_function(intr.intern("bad_arity"), &[p(wi.clone())], true, sp())?;
    b.set_entry(fid);
    let (_, bad) = b.emit_prim(r, PrimOp::Add, &[pv[0], pv[0], pv[0]], wi, sp())?;
    b.set_region_results(r, &[bad])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let cfg = InspectConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: false,
        emit: EmitKind::Clif,
    };
    let err = inspect_module_codegen(&zir, &rc, AtomTable::default(), None, cfg).unwrap_err();
    assert!(err.to_string().contains("invalid arity"));
    Ok(())
}

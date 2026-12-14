//! Pass 4 `ssa_prim` edge-case & unboxed fallback regression tests (zero heap leaks).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn emit_prim_edge_consts_and_f64(
    b: &mut ModuleBuilder,
    rid: RegionId,
    p_f64: ValueId,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_bytes = EdgeFact::typed(ZirType::Bytes);
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (_, _ls) = b.emit_const(
        rid,
        ConstVal::Str("0123456789abcdef_long".into()),
        f_str,
        sp,
    )?;
    let (_, _lb) = b.emit_const(
        rid,
        ConstVal::Bytes(b"0123456789abcdef_bytes".to_vec()),
        f_bytes,
        sp,
    )?;
    let (_, _big) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(1i128 << 100)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _rat) = b.emit_const(
        rid,
        ConstVal::Rat(Rat::from_f64(0.5)?),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, c15) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.5)), f_f64.clone(), sp)?;
    let (_, c25) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.5)), f_f64.clone(), sp)?;
    let (_, c15n) = b.emit_prim(rid, PrimOp::Neg, &[c15], f_f64.clone(), sp)?;
    let (_, c15p) = b.emit_prim(rid, PrimOp::Abs, &[c15n], f_f64.clone(), sp)?;
    let (_, fadd) = b.emit_prim(rid, PrimOp::Add, &[c15p, c25], f_f64.clone(), sp)?;
    let (_, fneg) = b.emit_prim(rid, PrimOp::Neg, &[p_f64], f_f64.clone(), sp)?;
    let (_, fabs) = b.emit_prim(rid, PrimOp::Abs, &[p_f64], f_f64.clone(), sp)?;
    let (_, fsum) = b.emit_prim(rid, PrimOp::Add, &[fneg, fabs], f_f64.clone(), sp)?;
    let (_, fout) = b.emit_prim(rid, PrimOp::Add, &[fadd, fsum], f_f64.clone(), sp)?;
    let (_, c4) = b.emit_const(rid, ConstVal::F64(CanonF64::new(4.0)), f_f64, sp)?;
    let (_, fok) = b.emit_prim(rid, PrimOp::Eq, &[fout, c4], f_bool, sp)?;
    Ok(fok)
}

fn build_prim_edges_module() -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let edge_name = interner.intern("prim_edges");
    let atom_sym = interner.intern("tag_ok");
    let mut b = ModuleBuilder::new();
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_f32 = EdgeFact::typed(ZirType::F32);
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let i64_iv = Some(IntInterval::closed(Int::from(-1000i64), Int::from(1000i64)));
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        is_bottom: false,
        interval: i64_iv,
        congruence: None,
        finite_set: None,
    });
    let (fid, rid, ps) = b.begin_function(
        edge_name,
        &[
            ParamSpec::new(f_i64.clone()),
            ParamSpec::new(f_f64),
            ParamSpec::new(f_f32.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let fok = emit_prim_edge_consts_and_f64(&mut b, rid, ps[1], sp)?;
    let (_, iabs) = b.emit_prim(rid, PrimOp::Abs, &[ps[0]], f_i64.clone(), sp)?;
    let (_, inot) = b.emit_prim(rid, PrimOp::BitNot, &[ps[0]], f_i64.clone(), sp)?;
    let (_, isum) = b.emit_prim(rid, PrimOp::Add, &[iabs, inot], f_i64.clone(), sp)?;
    let (_, c13) = b.emit_const(rid, ConstVal::Int(Int::from(13i64)), f_i64, sp)?;
    let (_, iok) = b.emit_prim(rid, PrimOp::Eq, &[isum, c13], f_bool.clone(), sp)?;
    let (_, f32_v) = b.emit_prim(rid, PrimOp::CastToF32, &[ps[1]], f_f32.clone(), sp)?;
    let (_, f32_n) = b.emit_prim(rid, PrimOp::Neg, &[f32_v], f_f32.clone(), sp)?;
    let (_, f32_ab) = b.emit_prim(rid, PrimOp::Abs, &[f32_n], f_f32, sp)?;
    let (_, f32_ok) = b.emit_prim(rid, PrimOp::Eq, &[f32_ab, f32_v], f_bool.clone(), sp)?;
    let (_, both_ok) = b.emit_prim(rid, PrimOp::And, &[fok, iok], f_bool.clone(), sp)?;
    let (_, all_ok) = b.emit_prim(rid, PrimOp::And, &[both_ok, f32_ok], f_bool.clone(), sp)?;
    let (_, n1) = b.emit_prim(rid, PrimOp::Not, &[all_ok], f_bool.clone(), sp)?;
    let (_, n2) = b.emit_prim(rid, PrimOp::Not, &[n1], f_bool.clone(), sp)?;
    let (_, ctrue) = b.emit_const(rid, ConstVal::Bool(true), f_bool, sp)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u0) = b.emit_const(br0, ConstVal::Unit, f_unit.clone(), sp)?;
    b.set_region_results(br0, &[u0])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u1) = b.emit_const(br1, ConstVal::Unit, f_unit.clone(), sp)?;
    b.set_region_results(br1, &[u1])?;
    let (_, g_u) = b.emit_gamma(rid, ctrue, &[], &[br0, br1], &[f_unit], sp)?;
    let (_, aw) = b.emit_prim(
        rid,
        PrimOp::AtomWrap(atom_sym),
        &[g_u[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, _tag) = b.emit_prim(rid, PrimOp::AtomTag, &[aw], f_str, sp)?;
    b.set_region_results(rid, &[n2])?;
    Ok((b.finish(), fid))
}

#[test]
fn ssa_prim_const_and_unary_edge_paths_zero_leaks() -> TestRes {
    let (m, fid) = build_prim_edges_module()?;
    let rc = plan_module_rc(&m)?;
    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let res = jit.call_func_owned(
            fid,
            &mut ctx,
            &[
                &OwnedWord::int(-7),
                &OwnedWord::f64(2.5),
                &OwnedWord::f64(3.0),
            ],
        )?;
        assert_eq!(res.as_bool(), Some(true));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn ssa_prim_unboxed_fallback_paths_compile_cleanly() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let name = interner.intern("prim_fallbacks");
    let mut b = ModuleBuilder::new();
    let f_f32 = EdgeFact::typed(ZirType::F32);
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_unk = EdgeFact::typed(ZirType::Unknown);
    let (fid, rid, ps) = b.begin_function(name, &[ParamSpec::new(f_bool.clone())], true, sp)?;
    b.set_entry(fid);
    let (br_false, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(
        br_false,
        ConstVal::F32(zed_num::CanonF32::new(1.5)),
        f_f32.clone(),
        sp,
    )?;
    let (_, c2) = b.emit_const(
        br_false,
        ConstVal::F32(zed_num::CanonF32::new(2.5)),
        f_f32.clone(),
        sp,
    )?;
    let (_, csum) = b.emit_prim(br_false, PrimOp::Add, &[c1, c2], f_f32.clone(), sp)?;
    let (_, c4) = b.emit_const(
        br_false,
        ConstVal::F32(zed_num::CanonF32::new(4.0)),
        f_f32.clone(),
        sp,
    )?;
    let (_, ok_v) = b.emit_prim(br_false, PrimOp::Eq, &[csum, c4], f_bool.clone(), sp)?;
    b.set_region_results(br_false, &[ok_v])?;
    let (br_true, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, d64) = b.emit_const(br_true, ConstVal::F64(CanonF64::new(2.0)), f_f64, sp)?;
    let (_, d32) = b.emit_const(
        br_true,
        ConstVal::F32(zed_num::CanonF32::new(2.0)),
        f_f32,
        sp,
    )?;
    let (_, db) = b.emit_const(br_true, ConstVal::Bool(true), f_bool.clone(), sp)?;
    let (_, u32v) = b.emit_prim(br_true, PrimOp::BitNot, &[d32], f_unk.clone(), sp)?;
    let (_, u64v) = b.emit_prim(br_true, PrimOp::BitNot, &[d64], f_unk.clone(), sp)?;
    let (_, fbit) = b.emit_prim(br_true, PrimOp::BitAnd, &[d64, d64], f_unk.clone(), sp)?;
    let f_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        is_bottom: false,
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(100i64))),
        congruence: None,
        finite_set: None,
    });
    let (_, di64) = b.emit_const(br_true, ConstVal::Int(Int::from(7i64)), f_i64, sp)?;
    let (_, w_f32) = b.emit_prim(
        br_true,
        PrimOp::Add,
        &[di64, fbit],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, fbit32) = b.emit_prim(br_true, PrimOp::BitAnd, &[d32, d32], f_unk.clone(), sp)?;
    let (_, ww_f32) = b.emit_prim(
        br_true,
        PrimOp::Add,
        &[fbit, fbit32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, w_use) = b.emit_prim(br_true, PrimOp::Eq, &[w_f32, ww_f32], f_bool.clone(), sp)?;
    let (_, badd) = b.emit_prim(br_true, PrimOp::Add, &[db, db], f_unk, sp)?;
    let (_, eq1) = b.emit_prim(br_true, PrimOp::Eq, &[u32v, u64v], f_bool.clone(), sp)?;
    let (_, eq2) = b.emit_prim(br_true, PrimOp::Eq, &[fbit, badd], f_bool.clone(), sp)?;
    let (_, eq12) = b.emit_prim(br_true, PrimOp::And, &[eq1, eq2], f_bool.clone(), sp)?;
    let (_, dead_v) = b.emit_prim(br_true, PrimOp::And, &[eq12, w_use], f_bool.clone(), sp)?;
    b.set_region_results(br_true, &[dead_v])?;
    let (_, out) = b.emit_gamma(rid, ps[0], &[], &[br_false, br_true], &[f_bool], sp)?;
    b.set_region_results(rid, &out)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                enable_proof_opts,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let res = jit.call_func_owned(fid, &mut ctx, &[&OwnedWord::bool(false)])?;
        assert_eq!(res.as_bool(), Some(true));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn ssa_prim_write_hole_slot_non_const_index_returns_err() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let name = interner.intern("bad_hole_slot");
    let mut b = ModuleBuilder::new();
    let f_unk = EdgeFact::typed(ZirType::Unknown);
    let (fid, rid, ps) = b.begin_function(
        name,
        &[
            ParamSpec::new(f_unk.clone()),
            ParamSpec::new(f_unk.clone()),
            ParamSpec::new(f_unk.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, bad) = b.emit_prim(
        rid,
        PrimOp::WriteHoleSlot,
        &[ps[0], ps[1], ps[2]],
        f_unk,
        sp,
    )?;
    b.set_region_results(rid, &[bad])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert!(JitModule::compile(&m, &rc, JitConfig::default()).is_err());
    Ok(())
}

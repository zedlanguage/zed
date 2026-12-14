//! Unit tests covering `F32` `fpromote`, `@cryptosafe` skip, non-float fallback,
//! and malformed-IR guard paths in [`super`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, RegionId, ZirModule,
    ZirType, plan_module_rc,
};

use super::*;
use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};

struct SynExpMod {
    zir: ZirModule,
    h_fid: FuncId,
    e_fid: FuncId,
    u_fid: FuncId,
    c_fid: FuncId,
    h_reg: RegionId,
}

fn add_syn_exp_callees(
    b: &mut ModuleBuilder,
    intern: &mut Interner,
    f64_f: &EdgeFact,
    f32_f: &EdgeFact,
    sp: Span,
) -> Result<(FuncId, FuncId, RegionId), Box<dyn std::error::Error>> {
    let (h_fid, h_reg, h_p) = b.begin_function(
        intern.intern("exp_helper"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    for c in [11.090_354_888_959_125, 0.346_573_590_279_972_64] {
        let _ = b.emit_const(h_reg, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
    }
    b.set_region_results(h_reg, &[h_p[0]])?;

    let (e_fid, e_reg, _) = b.begin_function(
        intern.intern("syn_exp"),
        &[ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(
        e_reg,
        ConstVal::F64(CanonF64::new(709.782_712_893_384)),
        f64_f.clone(),
        sp,
    )?;
    let _ = b.emit_const(
        e_reg,
        ConstVal::F64(CanonF64::new(-745.133_219_101_941_2)),
        f64_f.clone(),
        sp,
    )?;
    let (_, call_h) = b.emit_apply(
        e_reg,
        ApplyTarget::Direct(h_fid),
        &[c0],
        std::slice::from_ref(f64_f),
        sp,
    )?;
    b.set_region_results(e_reg, &[call_h[0]])?;
    Ok((h_fid, e_fid, h_reg))
}

fn build_syn_exp_module() -> Result<SynExpMod, Box<dyn std::error::Error>> {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let (f64_f, f32_f, u_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::Unit),
    );
    let mut b = ModuleBuilder::new();
    let (h_fid, e_fid, h_reg) = add_syn_exp_callees(&mut b, &mut intern, &f64_f, &f32_f, sp)?;

    let (u_fid, u_reg, u_p) = b.begin_function(
        intern.intern("non_float"),
        &[ParamSpec::new(u_f.clone())],
        true,
        sp,
    )?;
    b.set_region_results(u_reg, &[u_p[0]])?;

    let (c_fid, c_reg, c_p) = b.begin_function(
        intern.intern("caller"),
        &[
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(u_f),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(EdgeFact::unknown()),
        ],
        true,
        sp,
    )?;
    let (_, f32_c) = b.emit_const(c_reg, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, r_f32) = b.emit_apply(
        c_reg,
        ApplyTarget::Direct(e_fid),
        &[f32_c],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let _ = b.emit_apply(
        c_reg,
        ApplyTarget::Direct(e_fid),
        &[c_p[1]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let _ = b.emit_apply(
        c_reg,
        ApplyTarget::Direct(e_fid),
        &[c_p[2]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let _ = b.emit_apply(
        c_reg,
        ApplyTarget::Direct(e_fid),
        &[c_p[3]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(c_reg, &[r_f32[0]])?;

    let (cs_fid, cs_reg, cs_p) = b.begin_function(
        intern.intern("cs_caller"),
        &[ParamSpec::new(f32_f)],
        true,
        sp,
    )?;
    let (_, cs_r) = b.emit_apply(
        cs_reg,
        ApplyTarget::Direct(e_fid),
        &[cs_p[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let _ = b.emit_apply(
        cs_reg,
        ApplyTarget::Direct(c_fid),
        &[cs_p[0], cs_p[0], cs_p[0], cs_p[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(cs_reg, &[cs_r[0]])?;

    let mut zir = b.finish();
    zir.cryptosafe_funcs.push(cs_fid);
    Ok(SynExpMod {
        zir,
        h_fid,
        e_fid,
        u_fid,
        c_fid,
        h_reg,
    })
}

#[test]
fn math_fast_covers_f32_promote_nonfloat_fallback_and_malformed_ir()
-> Result<(), Box<dyn std::error::Error>> {
    let mut s = build_syn_exp_module()?;
    let (h_fid, e_fid, u_fid, c_fid, h_reg) = (s.h_fid, s.e_fid, s.u_fid, s.c_fid, s.h_reg);
    let zir = &mut s.zir;
    assert_eq!(
        classify_prelude_math_func(zir, e_fid),
        Some(FastMathOp::Exp)
    );
    assert_eq!(classify_prelude_math_func(zir, c_fid), None);
    assert_eq!(classify_prelude_math_func(zir, u_fid), None);
    assert_eq!(classify_prelude_math_func(zir, FuncId(999)), None);
    let saved_body = zir.funcs.get(u_fid).map(|f| f.body);
    if let Some(fd) = zir.funcs.get_mut(u_fid) {
        fd.body = RegionId(999);
    }
    assert_eq!(classify_prelude_math_func(zir, u_fid), None);
    if let (Some(fd), Some(b)) = (zir.funcs.get_mut(u_fid), saved_body) {
        fd.body = b;
    }

    let rc = plan_module_rc(zir)?;
    let clifs = inspect_module_codegen(
        zir,
        &rc,
        AtomTable::default(),
        None,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert!(clifs.iter().any(|c| c.clif.contains("fpromote")));
    // Also exercise the `JITModule` instantiation of `try_emit_fast_math_apply<M>` for F32/2-arg/@cryptosafe.
    let _ = crate::JitModule::compile(zir, &rc, crate::JitConfig::default())?;

    if let Some(reg) = zir.regions.get_mut(h_reg) {
        reg.nodes.push(NodeId(999_999));
    }
    assert!(!scan_func_shape(zir, h_reg).consts.is_empty());
    if let Some(fd) = zir.funcs.get_mut(h_fid) {
        fd.body = RegionId(999_999);
    }
    assert!(scan_func_shape(zir, RegionId(999_999)).consts.is_empty());
    assert_eq!(classify_prelude_math_func(zir, h_fid), None);
    Ok(())
}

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

#[test]
fn math_fast_classifies_trig_by_self_call_count_and_rejects_pe_ln_spec()
-> Result<(), Box<dyn std::error::Error>> {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut b = ModuleBuilder::new();

    // Helper with TAU for trig recognition.
    let (tau_fid, tau_reg, tau_p) = b.begin_function(
        intern.intern("wrap_tau"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let _ = b.emit_const(
        tau_reg,
        ConstVal::F64(CanonF64::new(core::f64::consts::TAU)),
        f64_f.clone(),
        sp,
    )?;
    b.set_region_results(tau_reg, &[tau_p[0]])?;

    let mut make_trig =
        |name: &str, self_calls: usize| -> Result<FuncId, Box<dyn std::error::Error>> {
            let (fid, reg, p) = b.begin_function(
                intern.intern(name),
                &[ParamSpec::new(f64_f.clone())],
                true,
                sp,
            )?;
            for c in [
                core::f64::consts::FRAC_PI_2,
                core::f64::consts::PI,
                core::f64::consts::FRAC_PI_4,
            ] {
                let _ = b.emit_const(reg, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
            }
            let (_, w) = b.emit_apply(
                reg,
                ApplyTarget::Direct(tau_fid),
                &[p[0]],
                std::slice::from_ref(&f64_f),
                sp,
            )?;
            let mut last = w[0];
            for _ in 0..self_calls {
                let (_, r) = b.emit_apply(
                    reg,
                    ApplyTarget::Direct(fid),
                    &[last],
                    std::slice::from_ref(&f64_f),
                    sp,
                )?;
                last = r[0];
            }
            b.set_region_results(reg, &[last])?;
            Ok(fid)
        };
    let cos_fid = make_trig("syn_cos_no_fabs_intr", 1)?;
    let sin_fid = make_trig("syn_sin", 2)?;
    let bad_trig_fid = make_trig("syn_trig_3", 3)?;

    // Helper with alg_ln_r constants.
    let (ln_h, ln_h_reg, ln_h_p) = b.begin_function(
        intern.intern("alg_ln_r"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    for c in [
        16_777_216.0,
        core::f64::consts::SQRT_2,
        core::f64::consts::FRAC_1_SQRT_2,
        core::f64::consts::LN_2,
    ] {
        let _ = b.emit_const(ln_h_reg, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
    }
    b.set_region_results(ln_h_reg, &[ln_h_p[0]])?;

    // True prelude `log(x)`: has 0.0, no LN_2, single callee `alg_ln_r`.
    let (ln_fid, ln_reg, ln_p) = b.begin_function(
        intern.intern("syn_log"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let _ = b.emit_const(ln_reg, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let (_, lr) = b.emit_apply(
        ln_reg,
        ApplyTarget::Direct(ln_h),
        &[ln_p[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(ln_reg, &[lr[0]])?;

    // PE-specialized `alg_ln_r(2.0, acc)`: contains LN_2, must NOT be hijacked as FastMathOp::Ln.
    let (pe_fid, pe_reg, pe_p) = b.begin_function(
        intern.intern("alg_ln_r_spec"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let _ = b.emit_const(pe_reg, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let _ = b.emit_const(
        pe_reg,
        ConstVal::F64(CanonF64::new(core::f64::consts::LN_2)),
        f64_f.clone(),
        sp,
    )?;
    let (_, pr) = b.emit_apply(
        pe_reg,
        ApplyTarget::Direct(ln_h),
        &[pe_p[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(pe_reg, &[pr[0]])?;

    let zir = b.finish();
    assert_eq!(
        classify_prelude_math_func(&zir, cos_fid),
        Some(FastMathOp::Cos)
    );
    assert_eq!(
        classify_prelude_math_func(&zir, sin_fid),
        Some(FastMathOp::Sin)
    );
    assert_eq!(classify_prelude_math_func(&zir, bad_trig_fid), None);
    assert_eq!(
        classify_prelude_math_func(&zir, ln_fid),
        Some(FastMathOp::Ln)
    );
    assert_eq!(classify_prelude_math_func(&zir, pe_fid), None);
    Ok(())
}

#[test]
fn math_fast_classifies_cody_waite_trig_and_lowers_all_arg_reprs()
-> Result<(), Box<dyn std::error::Error>> {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let (f64_f, f32_f, u_f) = (
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::Unit),
    );
    let mut b = ModuleBuilder::new();
    let (cw_h, cw_reg, cw_p) = b.begin_function(
        intern.intern("alg_trig_cw"),
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    for c in [
        1.570_796_310_901_641_8,
        1.589_325_471_229_585_7e-8,
        6.123_233_932_053_594e-17,
    ] {
        let _ = b.emit_const(cw_reg, ConstVal::F64(CanonF64::new(c)), f64_f.clone(), sp)?;
    }
    let (_, rec) = b.emit_apply(
        cw_reg,
        ApplyTarget::Direct(cw_h),
        &[cw_p[0], cw_p[1]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(cw_reg, &[rec[0]])?;

    let (sin_fid, sin_reg, sin_p) = b.begin_function(
        intern.intern("cw_sin"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(
        sin_reg,
        ConstVal::F64(CanonF64::new(0.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, sr) = b.emit_apply(
        sin_reg,
        ApplyTarget::Direct(cw_h),
        &[sin_p[0], z0],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(sin_reg, &[sr[0]])?;

    let (cos_fid, cos_reg, cos_p) = b.begin_function(
        intern.intern("cw_cos"),
        &[ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, z1) = b.emit_const(
        cos_reg,
        ConstVal::F64(CanonF64::new(1.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, cr) = b.emit_apply(
        cos_reg,
        ApplyTarget::Direct(cw_h),
        &[cos_p[0], z1],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(cos_reg, &[cr[0]])?;

    let (caller_fid, caller_reg, caller_p) = b.begin_function(
        intern.intern("cw_caller"),
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(u_f),
            ParamSpec::new(EdgeFact::unknown()),
        ],
        true,
        sp,
    )?;
    let (_, f32_c) = b.emit_const(caller_reg, ConstVal::F32(CanonF32::new(1.5)), f32_f, sp)?;
    let (_, z2) = b.emit_const(
        caller_reg,
        ConstVal::F64(CanonF64::new(2.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, r1) = b.emit_apply(
        caller_reg,
        ApplyTarget::Direct(sin_fid),
        &[caller_p[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, r2) = b.emit_apply(
        caller_reg,
        ApplyTarget::Direct(cos_fid),
        &[f32_c],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, r3) = b.emit_apply(
        caller_reg,
        ApplyTarget::Direct(sin_fid),
        &[caller_p[2]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, r4) = b.emit_apply(
        caller_reg,
        ApplyTarget::Direct(cos_fid),
        &[caller_p[3]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(caller_reg, &[r1[0], r2[0], r3[0], r4[0]])?;

    let zir = b.finish();
    assert_eq!(
        classify_prelude_math_func(&zir, sin_fid),
        Some(FastMathOp::Sin)
    );
    assert_eq!(
        classify_prelude_math_func(&zir, cos_fid),
        Some(FastMathOp::Cos)
    );
    assert_eq!(classify_prelude_math_func(&zir, caller_fid), None);
    assert_eq!(
        classify_prelude_trig_cw_call(&zir, cw_h, z0),
        Some(FastMathOp::Sin)
    );
    assert_eq!(
        classify_prelude_trig_cw_call(&zir, cw_h, z1),
        Some(FastMathOp::Cos)
    );
    assert_eq!(classify_prelude_trig_cw_call(&zir, cw_h, f32_c), None);
    assert_eq!(classify_prelude_trig_cw_call(&zir, cw_h, caller_p[0]), None);
    assert_eq!(classify_prelude_trig_cw_call(&zir, cw_h, r1[0]), None);
    assert_eq!(classify_prelude_trig_cw_call(&zir, cw_h, z2), None);
    assert_eq!(classify_prelude_trig_cw_call(&zir, sin_fid, z0), None);
    assert_eq!(classify_prelude_trig_cw_call(&zir, FuncId(999), z0), None);

    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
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
    let _ = crate::JitModule::compile(&zir, &rc, crate::JitConfig::default())?;
    Ok(())
}

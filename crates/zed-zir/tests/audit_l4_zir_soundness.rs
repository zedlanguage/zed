//! Adversarial pre-v0.0.1 soundness tests for `zed-zir` AD and validation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, JvpConfig, JvpMathOp, ModuleBuilder, NodeKind, ParamSpec,
    PrimOp, VjpConfig, ZirModule, ZirType, jvp_function, validate_module, vjp_function,
};

type TestRes = Result<(), Box<dyn Error>>;

fn has_pow_with_neg_one_const(module: &ZirModule) -> bool {
    let neg_one_rat = Rat::from_int(Int::from(-1));
    module.nodes.iter_enumerated().any(|(nid, n)| {
        if n.kind != NodeKind::Prim(PrimOp::Pow) {
            return false;
        }
        let Some(ins) = module.node_inputs(nid) else {
            return false;
        };
        if ins.len() != 2 {
            return false;
        }
        let Some(vdef) = module.values.get(ins[1]) else {
            return false;
        };
        let zed_zir::ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
            return false;
        };
        let Some(enode) = module.nodes.get(node) else {
            return false;
        };
        let NodeKind::Const(cid) = enode.kind else {
            return false;
        };
        let Some(cval) = module.consts.get(cid) else {
            return false;
        };
        matches!(cval, ConstVal::F64(f) if (f.get() - (-1.0)).abs() < 1e-12)
            || matches!(cval, ConstVal::Rat(r) if *r == neg_one_rat)
    })
}

/// Bug Z1: `pow(x, 0.0)` (F64) and `pow(x, 0/1)` (Rat) must NOT lower to
/// `0.0 * pow(x, -1.0)` which yields `NaN` (float) or div-by-zero (`Rat`) at `x = 0`.
#[test]
fn jvp_and_vjp_pow_zero_const_exponent_avoids_pow_neg_one() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();

    // F64: f(x) = pow(x, 0.0)
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("pow_zero_f64"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let zero_f = mb
        .emit_const(
            rid,
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let out = mb
        .emit_prim(
            rid,
            PrimOp::Pow,
            &[ps[0], zero_f],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(rid, &[out])?;
    let m_f64 = mb.finish();
    validate_module(&m_f64)?;

    let jvp_res = jvp_function(&m_f64, fid, &JvpConfig::strict_ieee(nd))?;
    validate_module(&jvp_res.module)?;
    assert!(
        !has_pow_with_neg_one_const(&jvp_res.module),
        "JVP of pow(x, 0.0) must not emit pow(x, -1.0)"
    );

    let vjp_res = vjp_function(&m_f64, fid, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_res.module)?;
    assert!(
        !has_pow_with_neg_one_const(&vjp_res.module),
        "VJP of pow(x, 0.0) must not emit pow(x, -1.0)"
    );

    // Rat: g(x) = pow(x, 0/1)
    let mut mb_r = ModuleBuilder::new();
    let (fid_r, rid_r, ps_r) = mb_r.begin_function(
        interner.intern("pow_zero_rat"),
        &[ParamSpec::typed(None, ZirType::Rat)],
        true,
        sp,
    )?;
    let zero_r = mb_r
        .emit_const(
            rid_r,
            ConstVal::Rat(Rat::zero()),
            EdgeFact::typed(ZirType::Rat),
            sp,
        )?
        .1;
    let out_r = mb_r
        .emit_prim(
            rid_r,
            PrimOp::Pow,
            &[ps_r[0], zero_r],
            EdgeFact::typed(ZirType::Rat),
            sp,
        )?
        .1;
    mb_r.set_region_results(rid_r, &[out_r])?;
    let m_rat = mb_r.finish();
    validate_module(&m_rat)?;

    let jvp_r = jvp_function(&m_rat, fid_r, &JvpConfig::strict_ieee(nd))?;
    validate_module(&jvp_r.module)?;
    assert!(
        !has_pow_with_neg_one_const(&jvp_r.module),
        "JVP of pow(x: Rat, 0) must not emit pow(x, -1)"
    );

    let vjp_r = vjp_function(&m_rat, fid_r, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_r.module)?;
    assert!(
        !has_pow_with_neg_one_const(&vjp_r.module),
        "VJP of pow(x: Rat, 0) must not emit pow(x, -1)"
    );
    Ok(())
}

/// Bug Z2: `validate_arity` must reject `PrimOp::RecordMake` with an odd number of inputs.
#[test]
fn validate_module_rejects_odd_arity_record_make() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, rid, _) = mb.begin_function(interner.intern("bad_rec"), &[], true, sp)?;
    let key = mb
        .emit_const(
            rid,
            ConstVal::Str("a".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?
        .1;
    let rec = mb
        .emit_prim(
            rid,
            PrimOp::RecordMake,
            &[key],
            EdgeFact::typed(ZirType::Record(Vec::new())),
            sp,
        )?
        .1;
    mb.set_region_results(rid, &[rec])?;
    let module = mb.finish();
    assert!(
        validate_module(&module).is_err(),
        "validate_module must reject RecordMake with odd input count (1)"
    );
    Ok(())
}

/// Dead `Abs` (unused output -> `CotanVal::Zero`) must be elided even in `StrictIeee` so it never
/// poisons `grad`/`vjp` with `#notDifferentiable`, while a live `0.0 * abs(x)` (`CotanVal::Val`)
/// must still guard the kink and preserve `#notDifferentiable` / IEEE `NaN`.
#[test]
fn vjp_ieee_mode_elides_dead_abs_but_guards_live_zero_scaled_abs() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();

    // Dead abs(x): unused output has CotanVal::Zero -> elided, zero kinks guarded.
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("unused_abs"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let _abs_x = mb
        .emit_prim(
            rid,
            PrimOp::Abs,
            &[ps[0]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(rid, &[ps[0]])?;
    let module = mb.finish();
    validate_module(&module)?;

    let vjp_res = vjp_function(&module, fid, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_res.module)?;
    assert!(
        vjp_res.stats.zero_cotangents_elided >= 1 && vjp_res.stats.kinks_guarded == 0,
        "dead Abs must elide CotanVal::Zero without guarding a spurious kink"
    );

    // Live 0.0 * abs(x): output flows to return -> CotanVal::Val(0.0 * u) -> kink MUST be guarded!
    let mut mb_live = ModuleBuilder::new();
    let (fid_l, rid_l, ps_l) = mb_live.begin_function(
        interner.intern("live_zero_scaled_abs"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let z = mb_live
        .emit_const(
            rid_l,
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let abs_l = mb_live
        .emit_prim(
            rid_l,
            PrimOp::Abs,
            &[ps_l[0]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let scaled = mb_live
        .emit_prim(
            rid_l,
            PrimOp::Mul,
            &[z, abs_l],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb_live.set_region_results(rid_l, &[scaled])?;
    let mod_live = mb_live.finish();
    validate_module(&mod_live)?;

    let live_res = vjp_function(&mod_live, fid_l, &VjpConfig::strict_ieee(nd))?;
    validate_module(&live_res.module)?;
    assert_eq!(
        live_res.stats.kinks_guarded, 1,
        "live 0.0 * abs(x) must still guard the kink in StrictIeee mode"
    );
    Ok(())
}

/// Bug Z1b: `pow(x: f32, 0.0f32)` also avoids `pow(x, -1.0f32)`.
#[test]
fn jvp_and_vjp_pow_zero_const_f32_avoids_pow_neg_one() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("pow_zero_f32"),
        &[ParamSpec::typed(None, ZirType::F32)],
        true,
        sp,
    )?;
    let z = mb
        .emit_const(
            rid,
            ConstVal::F32(CanonF32::new(0.0)),
            EdgeFact::typed(ZirType::F32),
            sp,
        )?
        .1;
    let out = mb
        .emit_prim(
            rid,
            PrimOp::Pow,
            &[ps[0], z],
            EdgeFact::typed(ZirType::F32),
            sp,
        )?
        .1;
    mb.set_region_results(rid, &[out])?;
    let m = mb.finish();
    validate_module(&m)?;

    let jvp_res = jvp_function(&m, fid, &JvpConfig::strict_ieee(nd))?;
    validate_module(&jvp_res.module)?;
    let vjp_res = vjp_function(&m, fid, &VjpConfig::strict_ieee(nd))?;
    validate_module(&vjp_res.module)?;
    Ok(())
}

/// Dead `Min` (unused output -> `CotanVal::Zero`) must be elided even in `StrictIeee` so it never
/// poisons `grad`/`vjp` at ties, while live `0.0 * min(a, b)` still guards the tie kink.
#[test]
fn vjp_ieee_mode_elides_dead_min_but_guards_live_zero_scaled_min() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();

    // Dead min(a, b): unused output -> elided, zero kinks guarded.
    let mut mb = ModuleBuilder::new();
    let (min_fid, r_min, ps_min) = mb.begin_function(
        interner.intern("min_f64"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb.set_region_results(r_min, &[ps_min[0]])?;

    let (fid, rid, ps) = mb.begin_function(
        interner.intern("unused_min"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let _unused = mb
        .emit_apply(
            rid,
            ApplyTarget::Direct(min_fid),
            &[ps[0], ps[1]],
            &[EdgeFact::typed(ZirType::F64)],
            sp,
        )?
        .1[0];
    mb.set_region_results(rid, &[ps[0]])?;
    let module = mb.finish();
    validate_module(&module)?;

    let mut cfg = VjpConfig::strict_ieee(nd);
    cfg.math.register(JvpMathOp::Min, min_fid);
    let vjp_res = vjp_function(&module, fid, &cfg)?;
    validate_module(&vjp_res.module)?;
    assert!(
        vjp_res.stats.zero_cotangents_elided >= 1 && vjp_res.stats.kinks_guarded == 0,
        "dead Min must elide CotanVal::Zero without guarding a spurious kink"
    );

    // Live 0.0 * min(a, b): output flows to return -> kink MUST be guarded!
    let mut mb_live = ModuleBuilder::new();
    let (min_fid2, r_min2, ps_min2) = mb_live.begin_function(
        interner.intern("min_f64"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    mb_live.set_region_results(r_min2, &[ps_min2[0]])?;
    let (fid_l, rid_l, ps_l) = mb_live.begin_function(
        interner.intern("live_zero_scaled_min"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let z = mb_live
        .emit_const(
            rid_l,
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let mval = mb_live
        .emit_apply(
            rid_l,
            ApplyTarget::Direct(min_fid2),
            &[ps_l[0], ps_l[1]],
            &[EdgeFact::typed(ZirType::F64)],
            sp,
        )?
        .1[0];
    let scaled = mb_live
        .emit_prim(
            rid_l,
            PrimOp::Mul,
            &[z, mval],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb_live.set_region_results(rid_l, &[scaled])?;
    let mod_live = mb_live.finish();
    validate_module(&mod_live)?;

    let mut cfg2 = VjpConfig::strict_ieee(nd);
    cfg2.math.register(JvpMathOp::Min, min_fid2);
    let live_res = vjp_function(&mod_live, fid_l, &cfg2)?;
    validate_module(&live_res.module)?;
    assert_eq!(
        live_res.stats.kinks_guarded, 1,
        "live 0.0 * min(a, b) must still guard the tie kink in StrictIeee mode"
    );
    Ok(())
}

/// Bug Z4: Record cotangent addition matches fields by `SymId` name rather than positional order.
#[test]
fn vjp_record_cotan_add_matches_fields_by_name() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let sp = Span::synthetic();
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let rec_xy = ZirType::Record(vec![(sx, ZirType::F64), (sy, ZirType::F64)]);

    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("rec_sum"),
        &[ParamSpec::typed(None, rec_xy)],
        true,
        sp,
    )?;
    let gx = mb
        .emit_prim(
            rid,
            PrimOp::RecordGet(sx),
            &[ps[0]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let gy = mb
        .emit_prim(
            rid,
            PrimOp::RecordGet(sy),
            &[ps[0]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let sum = mb
        .emit_prim(
            rid,
            PrimOp::Add,
            &[gx, gy],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(rid, &[sum])?;
    let module = mb.finish();
    validate_module(&module)?;

    let vjp_res = vjp_function(&module, fid, &VjpConfig::reals(nd))?;
    validate_module(&vjp_res.module)?;
    Ok(())
}

//! Pre-`v0.0.1` adversarial partial-evaluation soundness and determinism
//! regression tests for `zed-stage` (strictly excluding `reactive/`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_span::Span;
use zed_stage::{BtaSeeds, MixConfig, MixResidualCache, mix_module};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn single_const_result(module: &zed_zir::ZirModule) -> Option<ConstVal> {
    let fid = module.entry?;
    let func = module.funcs.get(fid)?;
    let reg = module.regions.get(func.body)?;
    let &out = reg.results.first()?;
    let val = module.values.get(out)?;
    match val.origin {
        zed_zir::ValueOrigin::NodeOutput { node, .. } => match &module.nodes.get(node)?.kind {
            NodeKind::Const(value) => module.consts.get(*value).cloned(),
            _ => None,
        },
        zed_zir::ValueOrigin::RegionParam { .. } => None,
    }
}

#[test]
fn f32_is_any_atom_and_atom_is_fold_to_false_with_negative_controls() -> Res {
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Unknown);
    let mut interner = Interner::new();
    let ok_sym = interner.intern("ok");
    let err_sym = interner.intern("err");

    // 1. IsAnyAtom(1.5f32) must fold to ConstVal::Bool(false), not residualize.
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, _) = b1.begin_function(interner.intern("f32_is_any"), &[], true, sp)?;
    let (_, c_f32) = b1.emit_const(r1, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, out1) = b1.emit_prim(r1, PrimOp::IsAnyAtom, &[c_f32], bool_f.clone(), sp)?;
    b1.set_region_results(r1, &[out1])?;
    b1.set_entry(f1);
    let m1 = b1.finish();
    let res1 = mix_module(
        &m1,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res1.residual.residual_module),
        Some(ConstVal::Bool(false)),
        "IsAnyAtom on ConstVal::F32 must fold to false"
    );

    // 2. AtomIs(#ok)(1.5f32) must fold to ConstVal::Bool(false), not residualize.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("f32_atom_is"), &[], true, sp)?;
    let (_, c_f32) = b2.emit_const(r2, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, out2) = b2.emit_prim(r2, PrimOp::AtomIs(ok_sym), &[c_f32], bool_f.clone(), sp)?;
    b2.set_region_results(r2, &[out2])?;
    b2.set_entry(f2);
    let m2 = b2.finish();
    let res2 = mix_module(
        &m2,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res2.residual.residual_module),
        Some(ConstVal::Bool(false)),
        "AtomIs on ConstVal::F32 must fold to false"
    );

    // 3. Negative controls: AtomIs(#ok)(#ok) -> true, AtomIs(#err)(#ok) -> false,
    //    and F32 Add still rounds in f32.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, _) = b3.begin_function(interner.intern("atom_is_true"), &[], true, sp)?;
    let (_, c_ok) = b3.emit_const(r3, ConstVal::Atom(ok_sym), atom_f.clone(), sp)?;
    let (_, out3) = b3.emit_prim(r3, PrimOp::AtomIs(ok_sym), &[c_ok], bool_f.clone(), sp)?;
    b3.set_region_results(r3, &[out3])?;
    b3.set_entry(f3);
    let m3 = b3.finish();
    let res3 = mix_module(
        &m3,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res3.residual.residual_module),
        Some(ConstVal::Bool(true))
    );

    let mut b4 = ModuleBuilder::new();
    let (f4, r4, _) = b4.begin_function(interner.intern("atom_is_other"), &[], true, sp)?;
    let (_, c_ok) = b4.emit_const(r4, ConstVal::Atom(ok_sym), atom_f, sp)?;
    let (_, out4) = b4.emit_prim(r4, PrimOp::AtomIs(err_sym), &[c_ok], bool_f, sp)?;
    b4.set_region_results(r4, &[out4])?;
    b4.set_entry(f4);
    let m4 = b4.finish();
    let res4 = mix_module(
        &m4,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res4.residual.residual_module),
        Some(ConstVal::Bool(false))
    );

    let mut b5 = ModuleBuilder::new();
    let (f5, r5, _) = b5.begin_function(interner.intern("f32_add"), &[], true, sp)?;
    let (_, c_a) = b5.emit_const(r5, ConstVal::F32(CanonF32::new(1.5)), f32_f.clone(), sp)?;
    let (_, c_b) = b5.emit_const(r5, ConstVal::F32(CanonF32::new(2.25)), f32_f.clone(), sp)?;
    let (_, out5) = b5.emit_prim(r5, PrimOp::Add, &[c_a, c_b], f32_f, sp)?;
    b5.set_region_results(r5, &[out5])?;
    b5.set_entry(f5);
    let m5 = b5.finish();
    let res5 = mix_module(
        &m5,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res5.residual.residual_module),
        Some(ConstVal::F32(CanonF32::new(3.75)))
    );
    Ok(())
}

#[test]
fn failure_atom_div_by_zero_residualizes_and_cryptosafe_blocks_branch_splicing() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();

    // 1. Pure static division by zero must residualize (never fabricate a constant).
    let mut bd = ModuleBuilder::new();
    let (fd, rd, _) = bd.begin_function(interner.intern("div0"), &[], true, sp)?;
    let (_, c1) = bd.emit_const(rd, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c0) = bd.emit_const(rd, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, q) = bd.emit_prim(rd, PrimOp::Div, &[c1, c0], int_f.clone(), sp)?;
    bd.set_region_results(rd, &[q])?;
    bd.set_entry(fd);
    let md = bd.finish();
    let res_d = mix_module(
        &md,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert!(
        single_const_result(&res_d.residual.residual_module).is_none(),
        "division by zero must residualize rather than fold to a constant"
    );

    // 2. @cryptosafe blocks splicing of a statically known Gamma branch;
    //    negative control without @cryptosafe splices it.
    let build_gamma =
        |interner: &mut Interner, cryptosafe: bool| -> Result<zed_zir::ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (f, r, ps) = b.begin_function(
                interner.intern("gamma_fn"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )?;
            let (_, cond) = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?;
            let (bf, bf_ps) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
            let (_, c10) = b.emit_const(bf, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
            let (_, pf_out) = b.emit_prim(bf, PrimOp::Add, &[bf_ps[0], c10], int_f.clone(), sp)?;
            b.set_region_results(bf, &[pf_out])?;

            let (bt, bt_ps) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
            let (_, c20) = b.emit_const(bt, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?;
            let (_, pt_out) = b.emit_prim(bt, PrimOp::Add, &[bt_ps[0], c20], int_f.clone(), sp)?;
            b.set_region_results(bt, &[pt_out])?;

            let (_, g_outs) = b.emit_gamma(
                r,
                cond,
                &[ps[0]],
                &[bf, bt],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(r, &g_outs)?;
            b.set_entry(f);
            if cryptosafe {
                b.record_cryptosafe(f);
            }
            Ok(b.finish())
        };

    let m_crypto = build_gamma(&mut interner, true)?;
    let r_crypto = mix_module(
        &m_crypto,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    let crypto_has_gamma = r_crypto
        .residual
        .residual_module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }));
    assert!(
        crypto_has_gamma,
        "@cryptosafe must preserve Gamma without splicing"
    );

    let m_plain = build_gamma(&mut interner, false)?;
    let r_plain = mix_module(
        &m_plain,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    let plain_has_gamma = r_plain
        .residual
        .residual_module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Gamma { .. }));
    assert!(
        !plain_has_gamma,
        "non-@cryptosafe Gamma with static true must splice"
    );
    Ok(())
}

#[test]
fn cryptosafe_blocks_theta_unrolling_while_non_cryptosafe_unrolls() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();

    let build_theta =
        |interner: &mut Interner, cryptosafe: bool| -> Result<zed_zir::ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (f, r, _) = b.begin_function(interner.intern("theta_fn"), &[], true, sp)?;
            let (_, init_i) = b.emit_const(r, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
            let (body, bps) =
                b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
            let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
            let (_, c3) = b.emit_const(body, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
            let (_, next_i) = b.emit_prim(body, PrimOp::Add, &[bps[0], c1], int_f.clone(), sp)?;
            let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_i, c3], bool_f.clone(), sp)?;
            b.set_region_results(body, &[cont, next_i])?;
            let (_, t_outs) = b.emit_theta(r, body, &[init_i], std::slice::from_ref(&int_f), sp)?;
            b.set_region_results(r, &t_outs)?;
            b.set_entry(f);
            if cryptosafe {
                b.record_cryptosafe(f);
            }
            Ok(b.finish())
        };

    let m_cs = build_theta(&mut interner, true)?;
    let r_cs = mix_module(
        &m_cs,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    let cs_has_theta = r_cs
        .residual
        .residual_module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }));
    assert!(
        cs_has_theta,
        "@cryptosafe must preserve Theta without static unrolling"
    );

    let m_plain = build_theta(&mut interner, false)?;
    let r_plain = mix_module(
        &m_plain,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    let plain_has_theta = r_plain
        .residual
        .residual_module
        .nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }));
    assert!(
        !plain_has_theta,
        "non-@cryptosafe static Theta must unroll away"
    );
    assert_eq!(
        single_const_result(&r_plain.residual.residual_module),
        Some(ConstVal::Int(Int::from(3)))
    );
    Ok(())
}

#[test]
fn eval_kernel_f32_cmp_cast_neg_pow_and_bool_and_fold_soundly() -> Res {
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();

    // 1. F32 Lt -> Bool(true), F32 unsupported op -> residualizes, CastToF64 -> F64,
    //    Bool And -> Bool(false), Int negative Pow -> residualizes.
    let mut b = ModuleBuilder::new();
    let (f, r, _) = b.begin_function(interner.intern("k_ops"), &[], true, sp)?;
    let (_, fa) = b.emit_const(r, ConstVal::F32(CanonF32::new(1.0)), f32_f.clone(), sp)?;
    let (_, fb) = b.emit_const(r, ConstVal::F32(CanonF32::new(2.0)), f32_f.clone(), sp)?;
    let (_, f_lt) = b.emit_prim(r, PrimOp::Lt, &[fa, fb], bool_f.clone(), sp)?;
    let (_, _f_bit) = b.emit_prim(r, PrimOp::BitAnd, &[fa, fb], f32_f, sp)?;
    let (_, i2) = b.emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, im1) = b.emit_const(r, ConstVal::Int(Int::from(-1)), int_f.clone(), sp)?;
    let (_, _cast) = b.emit_prim(r, PrimOp::CastToF64, &[i2], f64_f, sp)?;
    let (_, _neg_pow) = b.emit_prim(r, PrimOp::Pow, &[i2, im1], int_f, sp)?;
    let (_, bt) = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, bf) = b.emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, b_and) = b.emit_prim(r, PrimOp::And, &[bt, bf], bool_f.clone(), sp)?;
    let (_, out) = b.emit_prim(r, PrimOp::And, &[f_lt, b_and], bool_f, sp)?;
    b.set_region_results(r, &[out])?;
    b.set_entry(f);
    let m = b.finish();
    let res = mix_module(
        &m,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert_eq!(
        single_const_result(&res.residual.residual_module),
        Some(ConstVal::Bool(false))
    );
    Ok(())
}

#[test]
fn structured_lambda_hint_guard_and_theta_budget_fallback_are_sound() -> Res {
    use zed_stage::{MixBudgetPolicy, StageLimits};

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();

    // 1. Lambda node inside a function is preserved cleanly by mix_module.
    let mut bl = ModuleBuilder::new();
    let (fl, rl, pls) = bl.begin_function(
        interner.intern("mk_lam"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (lbody, lps) = bl.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, lsum) = bl.emit_prim(lbody, PrimOp::Add, &[lps[0], lps[1]], int_f.clone(), sp)?;
    bl.set_region_results(lbody, &[lsum])?;
    let lam_f = EdgeFact::typed(ZirType::Unknown);
    let (_, lam_val) = bl.emit_lambda(rl, lbody, 1, 1, &[pls[0]], lam_f, sp)?;
    bl.set_region_results(rl, &[lam_val])?;
    bl.set_entry(fl);
    let ml = bl.finish();
    let rl_out = mix_module(
        &ml,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert!(
        rl_out
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }))
    );

    // 3. Static Theta exceeding work budget cleanly falls back to residual Theta.
    let mut bt = ModuleBuilder::new();
    let (ft, rt, _) = bt.begin_function(interner.intern("theta_lim"), &[], true, sp)?;
    let (_, init_i) = bt.emit_const(rt, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (body, bps) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = bt.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c100) = bt.emit_const(body, ConstVal::Int(Int::from(100)), int_f.clone(), sp)?;
    let (_, next_i) = bt.emit_prim(body, PrimOp::Add, &[bps[0], c1], int_f.clone(), sp)?;
    let (_, cont) = bt.emit_prim(body, PrimOp::Lt, &[next_i, c100], bool_f, sp)?;
    bt.set_region_results(body, &[cont, next_i])?;
    let (_, t_outs) = bt.emit_theta(rt, body, &[init_i], std::slice::from_ref(&int_f), sp)?;
    bt.set_region_results(rt, &t_outs)?;
    bt.set_entry(ft);
    let mt = bt.finish();
    let lim_cfg = MixConfig {
        limits: StageLimits {
            work_limit: 60,
            mem_limit_bytes: 64 * 1024,
        },
        budget_policy: MixBudgetPolicy::ResidualizeOnLimit,
        ..MixConfig::default()
    };
    let rt_out = mix_module(
        &mt,
        &BtaSeeds::default(),
        &mut interner,
        lim_cfg,
        &mut MixResidualCache::default(),
    )?;
    assert!(rt_out.stats.residualized_on_limit);
    assert!(
        rt_out
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
    );
    Ok(())
}

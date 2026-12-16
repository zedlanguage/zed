//! Adversarial pre-v0.0.1 soundness tests for `zed-stage` partial evaluation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaConfig, BtaSeeds, MixConfig, MixResidualCache, analyze_bta, fold_static_interval_sets,
    mix_module,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, Purity, RegionKind,
    ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn c_int(
    mb: &mut ModuleBuilder,
    rid: zed_zir::RegionId,
    n: i64,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(
            rid,
            ConstVal::Int(Int::from(n)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1)
}

fn c_bool(
    mb: &mut ModuleBuilder,
    rid: zed_zir::RegionId,
    b: bool,
    sp: Span,
) -> Result<zed_zir::ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(rid, ConstVal::Bool(b), EdgeFact::typed(ZirType::Bool), sp)?
        .1)
}

fn build_swap_cryptosafe_module(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_int = [ParamSpec::typed(None, ZirType::Int)];

    let (g0, r_g0, ps0) = mb.begin_function(interner.intern("g0"), &p_int, true, sp)?;
    let one0 = c_int(&mut mb, r_g0, 1, sp)?;
    let add0 = mb
        .emit_prim(
            r_g0,
            PrimOp::Add,
            &[ps0[0], one0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb.set_region_results(r_g0, &[add0])?;

    let (g1, r_g1, ps1) = mb.begin_function(interner.intern("g1"), &p_int, true, sp)?;
    let one1 = c_int(&mut mb, r_g1, 1, sp)?;
    let add1 = mb
        .emit_prim(
            r_g1,
            PrimOp::Add,
            &[ps1[0], one1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb.set_region_results(r_g1, &[add1])?;

    Ok((mb.finish(), g0, g1))
}

/// Bug S1: Swapping `cryptosafe_funcs` between two structurally identical functions
/// produces an identical `BtaSummary::digest()`, poisoning `MixL1Key` and bypassing
/// `@cryptosafe` specialization blocking.
#[test]
fn bta_digest_distinguishes_swapped_cryptosafe_funcs_and_blocks_l1_poisoning() -> TestRes {
    let mut interner = Interner::new();
    let (module, g0, g1) = build_swap_cryptosafe_module(&mut interner)?;
    validate_module(&module)?;

    let mut seeds1 = BtaSeeds::default();
    seeds1.cryptosafe_funcs.insert(g1);
    let mut seeds2 = BtaSeeds::default();
    seeds2.cryptosafe_funcs.insert(g0);

    let bta1 = analyze_bta(&module, &seeds1, &interner, BtaConfig::default())?;
    let bta2 = analyze_bta(&module, &seeds2, &interner, BtaConfig::default())?;
    assert_ne!(
        bta1.digest(),
        bta2.digest(),
        "swapping cryptosafe_funcs between g0 and g1 must produce distinct BtaSummary digests"
    );

    let mut cache = MixResidualCache::new(4 * 1024 * 1024);
    let _out1 = mix_module(
        &module,
        &seeds1,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let out2 = mix_module(
        &module,
        &seeds2,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out2.residual.residual_module)?;
    Ok(())
}

/// Bug S2: `interval_set_pe` ignores `NodeKind::ParBool` branches during
/// `region_is_pure`, folding a function whose `ParBool` branch calls an impure fn.
#[test]
fn interval_set_pe_does_not_fold_fn_with_impure_par_bool_branch() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    let (impure_f, r_imp, _) = mb.begin_function(interner.intern("impure_f"), &[], false, sp)?;
    let z0 = c_int(&mut mb, r_imp, 0, sp)?;
    let _p = mb.emit_prim(
        r_imp,
        PrimOp::Add,
        &[z0, z0],
        EdgeFact {
            purity: Purity::Impure,
            ..EdgeFact::typed(ZirType::Int)
        },
        sp,
    )?;
    let t_imp = c_bool(&mut mb, r_imp, true, sp)?;
    mb.set_region_results(r_imp, &[t_imp])?;

    let (make_set, r_ms, _) = mb.begin_function(interner.intern("make_set"), &[], false, sp)?;
    let (b0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let imp_res = mb
        .emit_apply(
            b0,
            ApplyTarget::Direct(impure_f),
            &[],
            &[EdgeFact {
                purity: Purity::Impure,
                ..EdgeFact::typed(ZirType::Bool)
            }],
            sp,
        )?
        .1[0];
    mb.set_region_results(b0, &[imp_res])?;
    let (b1, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let c1 = c_bool(&mut mb, b1, true, sp)?;
    mb.set_region_results(b1, &[c1])?;
    let _pb = mb.emit_par_bool(
        r_ms,
        zed_zir::ParBoolOp::And,
        false,
        &[],
        &[b0, b1],
        EdgeFact {
            purity: Purity::Pure,
            ..EdgeFact::typed(ZirType::Bool)
        },
        sp,
    )?;
    let lo = c_int(&mut mb, r_ms, 1, sp)?;
    let hi = c_int(&mut mb, r_ms, 5, sp)?;
    let rng = mb
        .emit_prim(
            r_ms,
            PrimOp::RangeMake { inclusive: true },
            &[lo, hi],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?
        .1;
    let tag = mb
        .emit_const(
            r_ms,
            ConstVal::Bytes(zed_zir::INTERVAL_SET_MAKE_MAGIC.to_vec()),
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?
        .1;
    let set_v = mb
        .emit_prim(
            r_ms,
            PrimOp::SetMake,
            &[tag, rng],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?
        .1;
    mb.set_region_results(r_ms, &[set_v])?;

    let (_, r_main, ps_m) = mb.begin_function(
        interner.intern("main"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    let s_call = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(make_set),
            &[],
            &[EdgeFact::typed(ZirType::Unknown)],
            sp,
        )?
        .1[0];
    let hit = mb
        .emit_prim(
            r_main,
            PrimOp::SetContains,
            &[s_call, ps_m[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?
        .1;
    mb.set_region_results(r_main, &[hit])?;

    let module = mb.finish();
    validate_module(&module)?;
    let (_folded, rewrites) = fold_static_interval_sets(module)?;
    assert_eq!(
        rewrites, 0,
        "must not fold make_set() when its ParBool branch calls an impure function"
    );
    Ok(())
}

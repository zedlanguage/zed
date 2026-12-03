//! Real Cranelift JIT before-vs-after execution equivalence tests
//! (`live_objects() == 0` under both `enable_proof_opts: false` and `true`)
//! and soundness negative controls for forged intervals and Laws 7, 8, 10, 24, 25.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{FuseConfig, LawConfig, apply_law, fuse_module};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{AlgebraLawId, LawReplayContext, replay_law_cert, validate_verify_cert};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    plan_module_rc, validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_atom() -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(None))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_unknown() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn eval_jit(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

#[expect(
    clippy::too_many_arguments,
    reason = "JIT parity helper checks law, replay cert, and before/after execution"
)]
fn assert_law_jit_parity(
    before: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    law: AlgebraLawId,
    cfg: &LawConfig,
    ctx: &LawReplayContext,
    expect_fire: bool,
    arg_sets: &[Vec<OwnedWord>],
) -> Result<String, Box<dyn Error>> {
    validate_module(before)?;
    let res = apply_law(before, interner, law, cfg)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    replay_law_cert(before, &res.module, &res.cert, interner, ctx)?;
    if expect_fire {
        assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    } else {
        assert!(res.cert.steps.is_empty(), "expected {law:?} to refuse");
    }
    let mut last = String::new();
    for args in arg_sets {
        for proof_opts in [false, true] {
            let b_out = eval_jit(before, atoms, proof_opts, args)?;
            let a_out = eval_jit(&res.module, atoms, proof_opts, args)?;
            assert_eq!(
                b_out, a_out,
                "JIT parity mismatch for {law:?} (proof_opts={proof_opts})"
            );
            last = a_out;
        }
    }
    Ok(last)
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let detail = if slope == 1 && offset == 0 {
        ZirWitnessDetail::Identity
    } else {
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        }
    };
    let entry = if slope == 1 && offset == 0 {
        ZirCatalogEntry::Identity
    } else {
        ZirCatalogEntry::StrictMonotone
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f)])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?;
    Ok(lam)
}

fn emit_bin_prim_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, out) = b.emit_prim(lr, op, &[lp[0], lp[1]], f, sp())?;
    b.set_region_results(lr, &[out])?;
    let (_, lam) = b.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?;
    Ok(lam)
}

fn forged_pos_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::one()),
            hi: Some(Int::one()),
        }),
        ..DomainSummary::default()
    });
    f
}

// ============================================================================
// 1. Forged Interval Rejection on Literal Constants & Collections
// ============================================================================

#[test]
fn forged_interval_refused_for_literal_zero_and_empty_array() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) DeadPruning must NOT eliminate dead Div(x, Const(0)) even with forged [1, 1].
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), forged_pos_int(), sp())?;
        let _ = b.emit_prim(rid, PrimOp::Div, &[ps[0], z], f_int(), sp())?;
        b.set_region_results(rid, &[ps[0]])?;
        let m = b.finish();
        let res = apply_law(
            &m,
            &interner,
            AlgebraLawId::DeadPruning,
            &LawConfig::release(),
        )?;
        assert!(
            res.cert.steps.is_empty(),
            "forged [1,1] on Const(0) must NOT allow DeadPruning"
        );
    }

    // (b) Positive control: literal Const(1) allows DeadPruning and passes replay.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, one) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let _ = b.emit_prim(rid, PrimOp::Div, &[ps[0], one], f_int(), sp())?;
        b.set_region_results(rid, &[ps[0]])?;
        let m = b.finish();
        let res = apply_law(
            &m,
            &interner,
            AlgebraLawId::DeadPruning,
            &LawConfig::release(),
        )?;
        assert_eq!(res.cert.steps.len(), 1);
        replay_law_cert(
            &m,
            &res.module,
            &res.cert,
            &interner,
            &LawReplayContext::strict(),
        )?;
    }

    // (c) Fusion refuses vertical map->sum when a dead Div(_, ArrayLen(ArrayMake([]))) carries forged [1, 1].
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init_a) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb1, &[init_a])?;
        let (lb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb1, tp1) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], tp1[0]], f_int(), sp())?;
        let (_, empty_arr) = b.emit_prim(tb1, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, empty_len) =
            b.emit_prim(tb1, PrimOp::ArrayLen, &[empty_arr], forged_pos_int(), sp())?;
        let (_, y) = b.emit_prim(tb1, PrimOp::Div, &[x, empty_len], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb1, PrimOp::ArrayPush, &[tp1[1], y], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb1, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb1, &[cont, ni, pu])?;
        let (_, t1) = b.emit_theta(lb1, tb1, &[z, init_a], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb1, &[t1[1]])?;
        let (_, g1) = b.emit_gamma(rid, has, &[], &[eb1, lb1], &[f_arr_int()], sp())?;

        // Second loop sums g1[0].
        let (_, len2) = b.emit_prim(rid, PrimOp::ArrayLen, &[g1[0]], f_int(), sp())?;
        let (_, has2) = b.emit_prim(rid, PrimOp::Lt, &[z, len2], f_bool(), sp())?;
        let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb2, &[z])?;
        let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[g1[0], tp2[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], x2], f_int(), sp())?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, cont2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len2], f_bool(), sp())?;
        b.set_region_results(tb2, &[cont2, ni2, na])?;
        let (_, t2) = b.emit_theta(lb2, tb2, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(lb2, &[t2[1]])?;
        let (_, g2) = b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_int()], sp())?;
        b.set_region_results(rid, &[g2[0]])?;
        let m = b.finish();
        let fused = fuse_module(&m, &interner, &FuseConfig::default())?;
        assert!(
            fused.cert.steps.is_empty(),
            "forged [1,1] on ArrayLen(ArrayMake([])) must NOT bypass fusion purity"
        );
    }
    Ok(())
}

// ============================================================================
// 2. Laws 7, 8 & 10: Singleton Scan JIT Parity, Negative Controls & Strategy Clear
// ============================================================================

#[test]
fn laws_7_8_10_scan_jit_parity_and_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // (a) Law 8 JIT parity: [2].scan(3, (+)) with fast_op=1 (IntAdd) -> [int:5].
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c2], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, sent, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let got = assert_law_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::SingletonFold,
            &cfg,
            &ctx,
            true,
            &[vec![]],
        )?;
        assert_eq!(got, "array:[int:5]");
    }

    // (b) Law 8 JIT parity: [1.0].scan(0.0, (+)) and [-0.0].scan(0.0, (+)) with fast_op=11 (F64Add).
    for (elem, init, expected) in [
        (1.0_f64, 0.0_f64, "array:[f64:0x3ff0000000000000]"),
        (-0.0_f64, 0.0_f64, "array:[f64:0x0000000000000000]"),
        (-0.0_f64, -0.0_f64, "array:[f64:0x8000000000000000]"),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, e) = b.emit_const(rid, ConstVal::F64(CanonF64::new(elem)), f_f64(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[e], f_arr_f64(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (11 << 5))), f_int(), sp())?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, iv) = b.emit_const(rid, ConstVal::F64(CanonF64::new(init)), f_f64(), sp())?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, sent, iv],
            f_arr_f64(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let got = assert_law_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::SingletonFold,
            &cfg,
            &ctx,
            true,
            &[vec![]],
        )?;
        assert_eq!(got, expected);
    }

    // (c) Law 8 negative controls: scanExclusive on [1 div 0], unsupported fast_op=3, Unit w/ fast_op=0, carrier mismatch.
    {
        // scanExclusive on [1 div 0] -> MUST refuse (never drop trap!).
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, bad) = b.emit_prim(rid, PrimOp::Div, &[c1, c0], f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[bad], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(1 | 16 | (1 << 5))),
            f_int(),
            sp(),
        )?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, sent, c10],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 8 must refuse scanExclusive with trapping elem"
        );
    }
    for (flags, elem_is_f64) in [(16 | (3 << 5), false), (16, false), (16 | (1 << 5), true)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (arr, out_f, init) = if elem_is_f64 {
            let (_, e) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
            let (_, a) = b.emit_prim(rid, PrimOp::ArrayMake, &[e], f_arr_f64(), sp())?;
            let (_, i) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
            (a, f_arr_f64(), i)
        } else {
            let (_, e) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, a) = b.emit_prim(rid, PrimOp::ArrayMake, &[e], f_arr_int(), sp())?;
            let (_, i) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
            (a, f_arr_int(), i)
        };
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::PrefixScan, &[arr, fl, sent, init], out_f, sp())?;
        b.set_region_results(rid, &[out])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 8 must refuse invalid fast_op/carrier ({flags}, {elem_is_f64})"
        );
    }

    // (d) Law 7 & Law 8 refuse atom init / atom step_fn.
    {
        let err_sym = interner.intern("myErr");
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let step = emit_bin_prim_lambda(&mut b, rid, PrimOp::Add, ZirType::Int)?;
        let (_, atom_init) = b.emit_const(rid, ConstVal::Atom(err_sym), f_atom(), sp())?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl, step, atom_init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert!(res.cert.steps.is_empty(), "Law 7 must refuse atom init");
    }

    // (e) Law 10 JIT parity: non-identity val_fn with non-zero SCAN_STRATEGY_MASK REFUSES
    //     (preserving exact canonical balanced-tree float grouping), while strategy == 0 fuses
    //     and clears SCAN_FAST_OP_MASK with bit-exact JIT parity.
    for strategy_bits in [2 << 2, 0] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c2) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
        let (_, c3) = b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f_f64(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c2, c3], f_arr_f64(), sp())?;
        let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
        let (sq_r, sq_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_f64())])?;
        let (_, sq_v) = b.emit_prim(sq_r, PrimOp::Mul, &[sq_p[0], sq_p[0]], f_f64(), sp())?;
        b.set_region_results(sq_r, &[sq_v])?;
        let (_, sq_lam) = b.emit_lambda(
            rid,
            sq_r,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64],
                results: vec![ZirType::F64],
            }),
            sp(),
        )?;
        let (rn, reidx) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[arr, id_k, sq_lam],
            f_arr_f64(),
            sp(),
        )?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(16 | strategy_bits | (11 << 5))),
            f_int(),
            sp(),
        )?;
        let add_lam = emit_bin_prim_lambda(&mut b, rid, PrimOp::Add, ZirType::F64)?;
        let (_, init) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[reidx, fl, add_lam, init],
            f_arr_f64(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(affine_cert(&interner, 1, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::MapReduceFusion, &cfg)?;
        if strategy_bits != 0 {
            assert!(
                res.cert.steps.is_empty(),
                "Law 10 must refuse stripping non-zero strategy bits on non-identity val_fn"
            );
            continue;
        }
        assert_eq!(res.cert.steps.len(), 1);
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        let ps_node = res
            .module
            .nodes
            .iter_enumerated()
            .find(|(_, n)| matches!(n.kind, zed_zir::NodeKind::Prim(PrimOp::PrefixScan)))
            .map(|(nid, _)| nid)
            .ok_or("missing rewritten PrefixScan")?;
        let fl_v = res.module.node_inputs(ps_node).ok_or("missing inputs")?[1];
        let zed_zir::ValueOrigin::NodeOutput { node: fl_n, .. } =
            res.module.values.get(fl_v).ok_or("bad val")?.origin
        else {
            return Err("flags not const".into());
        };
        let zed_zir::NodeKind::Const(cid) = res.module.nodes.get(fl_n).ok_or("bad node")?.kind
        else {
            return Err("flags not Const".into());
        };
        let Some(ConstVal::Int(new_fl)) = res.module.const_val(cid) else {
            return Err("flags not Int".into());
        };
        assert_eq!(
            new_fl.to_i64(),
            Some(16),
            "Law 10 must clear fast-op bits while preserving HAS_INIT"
        );
        for proof_opts in [false, true] {
            let got = eval_jit(&res.module, atoms, proof_opts, &[])?;
            assert_eq!(got, "array:[f64:0x4010000000000000,f64:0x402a000000000000]");
        }
    }
    Ok(())
}

// ============================================================================
// 3. Law 24 (Range Positional Indexing & Reindex-Val Missing Key) + Law 25 Group
// ============================================================================

#[test]
fn laws_24_25_range_reindex_val_and_group_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(zed_intern::SymId(atoms.not_found));
    let ctx = LawReplayContext::strict().with_not_found_atom(zed_intern::SymId(atoms.not_found));

    // (a) Law 24 range positional indexing: (2..<8)[3] == 5 and (2..=8)[6] == 8.
    for (inclusive, lo, hi, idx, expected) in [(false, 2, 8, 3, "int:5"), (true, 2, 8, 6, "int:8")]
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a) = b.emit_const(rid, ConstVal::Int(Int::from(lo)), f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::from(hi)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive },
            &[a, z],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(idx)), f_int(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, iv], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let got = assert_law_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::LookupThroughFam,
            &cfg,
            &ctx,
            true,
            &[vec![]],
        )?;
        assert_eq!(got, expected);
    }

    // (b) Law 24 negative controls: out-of-bounds (10..<12)[10] and empty (8..<2)[0].
    for (lo, hi, idx) in [(10, 12, 10), (8, 2, 0)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, a) = b.emit_const(rid, ConstVal::Int(Int::from(lo)), f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::from(hi)), f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[a, z],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(idx)), f_int(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, iv], f_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let res = apply_law(&b.finish(), &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 24 must refuse OOB/empty range ({lo}..<{hi})[{idx}]"
        );
    }

    // (c) Law 24 lookup_reindex_val JIT parity: present key invokes vf, missing key returns #notFound.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1], f_map_int(), sp())?;
        let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
        let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c100) = b.emit_const(vr, ConstVal::Int(Int::from(100)), f_int(), sp())?;
        let (_, v_add) = b.emit_prim(vr, PrimOp::Add, &[vp[0], c100], f_int(), sp())?;
        b.set_region_results(vr, &[v_add])?;
        let (_, vf) = b.emit_lambda(
            rid,
            vr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[map, id_k, vf], f_map_int(), sp())?;
        let (_, got_v) = b.emit_prim(rid, PrimOp::MapGet, &[reidx, ps[0]], f_unknown(), sp())?;
        b.set_region_results(rid, &[got_v])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(affine_cert(&interner, 1, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        let pruned = apply_law(&res.module, &interner, AlgebraLawId::DeadPruning, &cfg)?;
        replay_law_cert(&res.module, &pruned.module, &pruned.cert, &interner, &ctx)?;
        for proof_opts in [false, true] {
            let hit = eval_jit(&pruned.module, atoms, proof_opts, &[OwnedWord::int(7)])?;
            assert_eq!(hit, "int:105");
            let miss = eval_jit(&pruned.module, atoms, proof_opts, &[OwnedWord::int(99)])?;
            assert_eq!(miss, format!("atom:{}", atoms.not_found));
        }
    }

    // (d) Law 25 LookupThroughGroup JIT parity (both Unknown and concrete AliasClass::Unique
    //     Map(Int, Int) outputs -> emitted Discard downgrades Unique -> Shared; present & #notFound).
    for uniq_out in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(11)), f_int(), sp())?;
        let (_, map) = b.emit_prim(rid, PrimOp::MapMake, &[k1, v1, k2, v2], f_map_int(), sp())?;
        let (gr, gp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c2) = b.emit_const(gr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, rem) = b.emit_prim(gr, PrimOp::Mod, &[gp[0], c2], f_int(), sp())?;
        b.set_region_results(gr, &[rem])?;
        let (_, gfn) = b.emit_lambda(
            rid,
            gr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let grp_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        );
        let (grp_n, grp) = b.emit_prim(
            rid,
            PrimOp::Group,
            &[map, gfn],
            EdgeFact::typed(grp_ty),
            sp(),
        )?;
        let out_ef = if uniq_out {
            let mut u = f_map_int();
            u.alias = AliasClass::Unique;
            u
        } else {
            f_unknown()
        };
        let (_, got_v) = b.emit_prim(rid, PrimOp::MapGet, &[grp, ps[0]], out_ef, sp())?;
        b.set_region_results(rid, &[got_v])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: grp_n,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        if !uniq_out {
            let refused = apply_law(
                &m,
                &interner,
                AlgebraLawId::LookupThroughGroup,
                &LawConfig::release(),
            )?;
            assert!(
                refused.cert.steps.is_empty(),
                "Law 25 must refuse without not_found_atom"
            );
        }
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughGroup, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        if uniq_out {
            let disc_out = res
                .module
                .nodes
                .iter_enumerated()
                .find_map(|(nid, n)| {
                    matches!(n.kind, NodeKind::Prim(PrimOp::Discard))
                        .then(|| {
                            res.module
                                .node_outputs(nid)
                                .and_then(|o| o.first().copied())
                        })
                        .flatten()
                })
                .ok_or("expected emitted Discard node")?;
            assert_eq!(
                res.module.edge_fact(disc_out).map(|ef| ef.alias),
                Some(AliasClass::Shared)
            );
        }
        validate_module(&res.module)?;
        validate_verify_cert(&res.cert)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        for proof_opts in [false, true] {
            let hit = eval_jit(&res.module, atoms, proof_opts, &[OwnedWord::int(0)])?;
            assert_eq!(hit, "map:{int:1=>int:10}");
            let miss = eval_jit(&res.module, atoms, proof_opts, &[OwnedWord::int(5)])?;
            assert_eq!(miss, format!("atom:{}", atoms.not_found));
        }
    }
    Ok(())
}

// ============================================================================
// 4. Round-2 Soundness & JIT-Parity Regressions (Laws 8, 24, 25)
// ============================================================================

#[test]
fn r3_r2_law8_law24_law25_soundness_jit_parity() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f = interner.intern("main");
    let boom = interner.intern("boom");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(zed_intern::SymId(atoms.not_found));
    let ctx = LawReplayContext::strict().with_not_found_atom(zed_intern::SymId(atoms.not_found));

    // (a) Law 8 exclusive closure scan returning #boom (Const(Atom) and AtomWrap) MUST refuse,
    //     and JIT execution of unrewritten exclusive scan MUST bubble #boom (not drop it to [0]).
    for use_wrap in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[v1], f_arr_int(), sp())?;
        let (_, flags) = b.emit_const(rid, ConstVal::Int(Int::from(1 | 16)), f_int(), sp())?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (lr, _) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let ret_v = if use_wrap {
            let (_, p) = b.emit_const(lr, ConstVal::Int(Int::from(7)), f_int(), sp())?;
            b.emit_prim(lr, PrimOp::AtomWrap(boom), &[p], f_atom(), sp())?
                .1
        } else {
            b.emit_const(lr, ConstVal::Atom(boom), f_atom(), sp())?.1
        };
        b.set_region_results(lr, &[ret_v])?;
        let (_, step_fn) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Atom(None)],
            }),
            sp(),
        )?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, flags, step_fn, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::SingletonFold, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 8 must refuse exclusive closure scan returning failure atom (use_wrap={use_wrap})"
        );
        for proof_opts in [false, true] {
            let out = eval_jit(&m, atoms, proof_opts, &[])?;
            assert!(
                out.starts_with("atom:"),
                "exclusive scan must bubble #boom, got {out}"
            );
        }
    }

    // Positive control: Law 8 exclusive closure scan with pure non-failing Int lambda still fires & matches JIT.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[v1], f_arr_int(), sp())?;
        let (_, flags) = b.emit_const(rid, ConstVal::Int(Int::from(1 | 16)), f_int(), sp())?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[sum])?;
        let (_, step_fn) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, flags, step_fn, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let got = assert_law_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            AlgebraLawId::SingletonFold,
            &cfg,
            &ctx,
            true,
            &[vec![]],
        )?;
        assert_eq!(got, "array:[int:42]");
    }

    // (b) Law 24 lookup_reindex_val MUST refuse Array, Range, Map(_, Unknown), and Map(_, Union([Int, Atom]))!
    let bad_src_facts = [
        f_arr_int(),
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Unknown),
        )),
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(boom)),
            ])),
        )),
    ];
    for src_fact in bad_src_facts {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(src_fact), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let id_k = emit_id_lambda(&mut b, rid, ZirType::Int)?;
        let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c1) = b.emit_const(vr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, va) = b.emit_prim(vr, PrimOp::Add, &[vp[0], c1], f_int(), sp())?;
        b.set_region_results(vr, &[va])?;
        let (_, vf) = b.emit_lambda(
            rid,
            vr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, reidx) =
            b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_k, vf], f_map_int(), sp())?;
        let (_, got_v) = b.emit_prim(rid, PrimOp::MapGet, &[reidx, ps[1]], f_unknown(), sp())?;
        b.set_region_results(rid, &[got_v])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(affine_cert(&interner, 1, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "Law 24 lookup_reindex_val must refuse non-Map or atom-admitting Map source"
        );
    }
    Ok(())
}

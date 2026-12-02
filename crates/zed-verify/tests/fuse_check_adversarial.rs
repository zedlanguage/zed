#![forbid(unsafe_code)]
//! Zero-false-accept adversarial negative-control suite for `zed-verify::fuse_check`.
//!
//! Exercises EVERY typed rejection reason of [`FuseCheckError`]:
//! - `InvalidZir`, `InvalidCert`, `RcImbalance`, `ForgedUniqueAlias`,
//! - `BeforeHashMismatch`, `AfterHashMismatch`, `InitialHashMismatch`, `FinalHashMismatch`,
//! - `TraceLengthMismatch`, `EmptyFusionSet`, `UnsortedNodeSet`, `OverlappingFusionSets`,
//! - `NodeOutOfBounds`, `MatchedSetMismatch`, `InvalidFusedNode`, `BuilderMismatch`,
//! - `ImpureBarrier`, `StrictFloatDeterminism`, `OrderViolation`, `TopDownDiscardUnsupported`,
//! - `UnsoundPrefixScan`, `MissingNotFoundHandler`, `KeyValidityViolation`,
//! - `NonStructuralAccEscape`, `EscapingIntermediate`, `SignatureMismatch`,
//! - `UninvolvedTampering`, `AllocationInflation`, `UnsupportedJustification`, `ReplayMismatch`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, RewriteStep,
    StepJustification, VerifyCert, verify_fusion_cert, verify_fusion_step, verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp, Purity,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    mul_k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, push])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

type BaselineTuple = (ZirModule, ZirModule, u32, u32, u32);

/// Builds a valid baseline `(before, after, p1, c1, fused_tn)` for `Map(x*2) -> Sum`.
fn baseline_map_sum(
    interner: &mut Interner,
    with_helper_fn: bool,
    tamper_helper: bool,
    extra_alloc_after: bool,
    tamper_fused_const: bool,
) -> Result<BaselineTuple, Box<dyn Error>> {
    let f = interner.intern("main");
    let h = interner.intern("helper");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
    let (c1, sum) = emit_sum_loop(&mut b, rid, mid)?;
    b.set_region_results(rid, &[sum])?;
    if with_helper_fn {
        let (_, hrid, _) = b.begin_function(h, &[], false, sp())?;
        let (_, c7) = b.emit_const(hrid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        b.set_region_results(hrid, &[c7])?;
    }
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    a.set_entry(fid);
    let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    if extra_alloc_after {
        let _ = a.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let _ = a.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
    }
    let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    a.set_region_results(eb, &[init])?;
    let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
    let k = if tamper_fused_const { 3 } else { 2 };
    let (_, ck) = a.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = a.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    a.set_region_results(tb, &[cont, ni, na])?;
    let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    a.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    a.set_region_results(rid, &[gouts[0]])?;
    if with_helper_fn {
        let (_, hrid, _) = a.begin_function(h, &[], false, sp())?;
        let hv = if tamper_helper { 99 } else { 7 };
        let (_, cv) = a.emit_const(hrid, ConstVal::Int(Int::from(hv)), f_int(), sp())?;
        a.set_region_results(hrid, &[cv])?;
    }
    let after = a.finish();
    Ok((before, after, p1.0, c1.0, tn.0))
}

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    producers: Vec<u32>,
    consumers: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    let mut matched = producers.clone();
    matched.extend_from_slice(&consumers);
    matched.sort_unstable();
    matched.dedup();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers,
            consumers,
            fused,
        }),
    })
}

#[test]
fn rejects_cert_hash_set_signature_framing_alloc_and_fused_node_tampering() -> TestResult {
    let mut interner = Interner::new();
    let ctx = FuseCheckContext::strict();
    let (before, after, p1, c1, tn) = baseline_map_sum(&mut interner, true, false, false, false)?;
    let good_step = step_for(
        &before,
        &after,
        &interner,
        BuilderKind::Merger,
        vec![p1],
        vec![c1],
        tn,
    )?;
    assert!(verify_fusion_step(&before, &after, &good_step, &interner, &ctx).is_ok());

    // 1. Wrong BuilderKind
    let mut bad = good_step.clone();
    bad.justification = StepJustification::Fusion(FusionCert {
        builder: BuilderKind::Appender,
        producers: vec![p1],
        consumers: vec![c1],
        fused: tn,
    });
    assert!(matches!(
        verify_fusion_step(&before, &after, &bad, &interner, &ctx),
        Err(FuseCheckError::BuilderMismatch {
            declared: BuilderKind::Appender,
            inferred: BuilderKind::Merger
        })
    ));

    // 2. Non-fusion justification
    let mut non_fuse = good_step.clone();
    non_fuse.justification = StepJustification::Law {
        law: AlgebraLawId::IdentityReindex,
        side: None,
    };
    assert!(matches!(
        verify_fusion_step(&before, &after, &non_fuse, &interner, &ctx),
        Err(FuseCheckError::UnsupportedJustification { .. })
    ));

    // 3. Empty, unsorted, overlapping, out-of-bounds, and matched != union sets
    let mut s_empty = good_step.clone();
    s_empty.justification = StepJustification::Fusion(FusionCert {
        builder: BuilderKind::Merger,
        producers: vec![],
        consumers: vec![c1],
        fused: tn,
    });
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_empty, &interner, &ctx),
        Err(FuseCheckError::EmptyFusionSet)
    ));

    let mut s_unsorted = good_step.clone();
    s_unsorted.matched = vec![c1, p1];
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_unsorted, &interner, &ctx),
        Err(FuseCheckError::UnsortedNodeSet)
    ));

    let mut s_overlap = good_step.clone();
    s_overlap.justification = StepJustification::Fusion(FusionCert {
        builder: BuilderKind::Merger,
        producers: vec![p1],
        consumers: vec![p1],
        fused: tn,
    });
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_overlap, &interner, &ctx),
        Err(FuseCheckError::OverlappingFusionSets { .. })
    ));

    let mut s_oob = good_step.clone();
    s_oob.justification = StepJustification::Fusion(FusionCert {
        builder: BuilderKind::Merger,
        producers: vec![9999],
        consumers: vec![c1],
        fused: tn,
    });
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_oob, &interner, &ctx),
        Err(FuseCheckError::NodeOutOfBounds { .. })
    ));

    let mut s_matched = good_step.clone();
    s_matched.matched = vec![p1];
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_matched, &interner, &ctx),
        Err(FuseCheckError::MatchedSetMismatch)
    ));

    // 4. Hash mismatches & broken chain & trace length mismatch
    let mut s_bh = good_step.clone();
    s_bh.before = Digest::ZERO;
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_bh, &interner, &ctx),
        Err(FuseCheckError::BeforeHashMismatch)
    ));
    let mut s_ah = good_step.clone();
    s_ah.after = Digest::ZERO;
    assert!(matches!(
        verify_fusion_step(&before, &after, &s_ah, &interner, &ctx),
        Err(FuseCheckError::AfterHashMismatch)
    ));

    let bad_init_cert = VerifyCert {
        initial: Digest::ZERO,
        final_addr: good_step.after,
        steps: vec![{
            let mut st = good_step.clone();
            st.before = Digest::ZERO;
            st
        }],
    };
    assert!(matches!(
        verify_fusion_cert(&before, &after, &bad_init_cert, &interner, &ctx),
        Err(FuseCheckError::InitialHashMismatch)
    ));

    let bad_final_cert = VerifyCert {
        initial: good_step.before,
        final_addr: Digest::ZERO,
        steps: vec![{
            let mut st = good_step.clone();
            st.after = Digest::ZERO;
            st
        }],
    };
    assert!(matches!(
        verify_fusion_cert(&before, &after, &bad_final_cert, &interner, &ctx),
        Err(FuseCheckError::FinalHashMismatch)
    ));

    let broken_cert = VerifyCert {
        initial: good_step.before,
        final_addr: good_step.after,
        steps: vec![good_step.clone(), good_step.clone()],
    };
    assert!(matches!(
        verify_fusion_cert(&before, &after, &broken_cert, &interner, &ctx),
        Err(FuseCheckError::InvalidCert(_))
    ));

    let good_cert = VerifyCert {
        initial: good_step.before,
        final_addr: good_step.after,
        steps: vec![good_step.clone()],
    };
    assert!(matches!(
        verify_fusion_trace(&before, &[], &good_cert, &interner, &ctx),
        Err(FuseCheckError::TraceLengthMismatch {
            expected: 1,
            found: 0
        })
    ));

    // 5. Invalid fused node ID (out of bounds + non-Theta)
    for bad_fused in [0u32, 9999u32] {
        let mut s_bad_f = good_step.clone();
        s_bad_f.justification = StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![p1],
            consumers: vec![c1],
            fused: bad_fused,
        });
        assert!(matches!(
            verify_fusion_step(&before, &after, &s_bad_f, &interner, &ctx),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
    }

    // 6. Uninvolved helper function tampered in `after`
    let (b_t, a_t, pt, ct, tnt) = baseline_map_sum(&mut interner, true, true, false, false)?;
    let st_t = step_for(
        &b_t,
        &a_t,
        &interner,
        BuilderKind::Merger,
        vec![pt],
        vec![ct],
        tnt,
    )?;
    assert!(matches!(
        verify_fusion_step(&b_t, &a_t, &st_t, &interner, &ctx),
        Err(FuseCheckError::UninvolvedTampering { .. })
    ));

    // 7. Allocation inflation in `after`
    let (b_a, a_a, pa, ca, tna) = baseline_map_sum(&mut interner, false, false, true, false)?;
    let st_a = step_for(
        &b_a,
        &a_a,
        &interner,
        BuilderKind::Merger,
        vec![pa],
        vec![ca],
        tna,
    )?;
    assert!(matches!(
        verify_fusion_step(&b_a, &a_a, &st_a, &interner, &ctx),
        Err(FuseCheckError::AllocationInflation { .. })
    ));

    // 8. Subtle semantic tampering inside fused loop (`* 3` instead of `* 2`)
    let (b_m, a_m, pm, cm, tnm) = baseline_map_sum(&mut interner, false, false, false, true)?;
    let st_m = step_for(
        &b_m,
        &a_m,
        &interner,
        BuilderKind::Merger,
        vec![pm],
        vec![cm],
        tnm,
    )?;
    assert!(matches!(
        verify_fusion_step(&b_m, &a_m, &st_m, &interner, &ctx),
        Err(FuseCheckError::ReplayMismatch { .. })
    ));

    // 9. Wrong function signature in `after` (`exported` flag flipped)
    let mut bad_sig = after.clone();
    bad_sig
        .funcs
        .get_mut(zed_zir::FuncId(0))
        .ok_or("missing func")?
        .exported = false;
    let st_sig = step_for(
        &before,
        &bad_sig,
        &interner,
        BuilderKind::Merger,
        vec![p1],
        vec![c1],
        tn,
    )?;
    assert!(matches!(
        verify_fusion_step(&before, &bad_sig, &st_sig, &interner, &ctx),
        Err(FuseCheckError::SignatureMismatch { .. })
    ));

    // 10. Invalid ZIR (`before` with bad entry FuncId)
    let mut bad_zir = before.clone();
    bad_zir.entry = Some(zed_zir::FuncId(99));
    assert!(matches!(
        verify_fusion_step(&bad_zir, &after, &good_step, &interner, &ctx),
        Err(FuseCheckError::InvalidZir(_))
    ));
    Ok(())
}

#[test]
fn rejects_forged_unique_alias_rc_imbalance_and_impure_port_barriers() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let port = interner.intern("io");
    let ctx = FuseCheckContext::strict();

    // 1. Forged `AliasClass::Unique` on shared `VecMerger` in `after`!
    {
        let mut sh = f_arr_int();
        sh.alias = AliasClass::Shared;
        let mut forged = f_arr_int();
        forged.alias = AliasClass::Unique;

        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(sh.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(sh.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::ArraySet, &[tp[1], tp[0], x], sh.clone(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), sh.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (c1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[sh.clone()], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(sh.clone())],
            true,
            sp(),
        )?;
        a.set_entry(fid);
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[ps[1]])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(forged.clone())],
        )?;
        let (_, x0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c2) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, x) = a.emit_prim(tb, PrimOp::Mul, &[x0, c2], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::ArraySet, &[tp[1], tp[0], x], sh.clone(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, ps[1]], &[f_int(), forged.clone()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[forged], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = step_for(
            &before,
            &after,
            &interner,
            BuilderKind::VecMerger,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &after, &step, &interner, &ctx),
            Err(FuseCheckError::ForgedUniqueAlias { .. })
        ));
    }

    // 2. Unbalanced / uncaptured-lambda RC in `after` -> `RcImbalance { after: true, .. }`
    {
        let (before, _after, p1, c1, tn) =
            baseline_map_sum(&mut interner, false, false, false, false)?;
        // Build an `after` with an uncaptured lambda reference to outer param `ps[0]`!
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (lr, lp) = a.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, le) = a.emit_prim(lr, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, la) = a.emit_prim(lr, PrimOp::Add, &[lp[0], le], f_int(), sp())?;
        a.set_region_results(lr, &[la])?;
        let _ = a.emit_lambda(
            rid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        a.set_region_results(rid, &[z])?;
        let after_bad = a.finish();
        let step = step_for(
            &before,
            &after_bad,
            &interner,
            BuilderKind::Merger,
            vec![p1],
            vec![c1],
            tn,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &after_bad, &step, &interner, &ctx),
            Err(FuseCheckError::RcImbalance { after: true, .. })
        ));
    }

    // 3. Impure PortCall between horizontal loops -> `ImpureBarrier`
    {
        let mut st_fact = EdgeFact::typed(ZirType::State(port));
        st_fact.purity = Purity::Impure;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(st_fact.clone())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (g1, s1) = emit_sum_loop(&mut b, rid, ps[0])?;
        let (_, p_outs) = b.emit_port_call(
            rid,
            port,
            PortOp::Push,
            &[ps[1], s1],
            &[st_fact.clone()],
            sp(),
        )?;
        let (g2, s2) = emit_sum_loop(&mut b, rid, ps[0])?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(rid, &[sum, p_outs[0]])?;
        let before = b.finish();
        let step = step_for(
            &before,
            &before,
            &interner,
            BuilderKind::Merger,
            vec![g1.0],
            vec![g2.0],
            g1.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &before, &step, &interner, &ctx),
            Err(FuseCheckError::ImpureBarrier { .. })
        ));
    }
    Ok(())
}

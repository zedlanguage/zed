#![forbid(unsafe_code)]
//! Extended adversarial negative-control suite for `zed-verify::fuse_check`:
//! IEEE float reassociation, ordering, top-down discard, PrefixScan soundness,
//! `#notFound` handler, key validity, `acc_param` escape, escaping intermediate,
//! signature mismatches, certificate/trace endpoints, and `FuseCheckError` display.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, RewriteStep, StepJustification,
    VerifyCert, verify_fusion_cert, verify_fusion_step, verify_fusion_trace,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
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

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut producers: Vec<u32>,
    mut consumers: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    producers.sort_unstable();
    consumers.sort_unstable();
    let mut matched = producers.clone();
    matched.extend_from_slice(&consumers);
    matched.sort_unstable();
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
fn rejects_float_reassoc_order_top_down_scan_notfound_key_and_escapes() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let other_err = interner.intern("otherErr");
    let strict = FuseCheckContext::default();
    assert_eq!(strict, FuseCheckContext::strict());

    // 1. Strict IEEE f64 `#canonicalTree` PrefixScan rejected under `strict()`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_f64())], true, sp())?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], klam], f_arr_f64(), sp())?;
        let (_, flags) =
            b.emit_const(rid, ConstVal::Int(Int::from((1 << 2) | 16)), f_int(), sp())?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, sa) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_f64(), sp())?;
        b.set_region_results(sr, &[sa])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64, ZirType::F64],
                results: vec![ZirType::F64],
            }),
            sp(),
        )?;
        let (_, zf) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[reidx, flags, slam, zf],
            f_arr_f64(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![rn.0],
            vec![sn.0],
            0,
        )?;
        let err = verify_fusion_step(&m, &m, &step, &interner, &strict)
            .expect_err("must reject strict float PrefixScan");
        assert!(matches!(err, FuseCheckError::StrictFloatDeterminism { .. }));
        assert!(!err.to_string().is_empty());
    }

    // 2. Reordering Reindex (negative slope) into order-sensitive Appender
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, neg) = b.emit_prim(kr, PrimOp::Neg, &[kp[0]], f_int(), sp())?;
        b.set_region_results(kr, &[neg])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], klam], f_arr_int(), sp())?;
        let (c1, mapped) = emit_map_loop(&mut b, rid, reidx, 2)?;
        b.set_region_results(rid, &[mapped])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::StrictMonotone,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::from(-1),
                    offset: Int::zero(),
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![rn.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::OrderViolation { .. })
        ));
    }

    // 3. `Discard { top_down: true }` -> `TopDownDiscardUnsupported`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (pr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, tr) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pr, &[tr])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[mid, plam], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: true },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![dn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::TopDownDiscardUnsupported { .. })
        ));
    }

    // 4. Unsound PrefixScan (non-Array output) -> `UnsoundPrefixScan`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (_, flags) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, sa) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
        b.set_region_results(sr, &[sa])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, flags, slam, z],
            f_map_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let m = b.finish();
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![sn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::UnsoundPrefixScan { .. })
        ));
    }

    // 5. Missing `#notFound` handler in `ElseHandle` -> `MissingNotFoundHandler`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (el_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = b.emit_prim(el_b, PrimOp::MapGet, &[tp[1], x], EdgeFact::default(), sp())?;
        b.set_region_results(el_b, &[got])?;
        let (h_oth, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, d0) = b.emit_const(h_oth, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(h_oth, &[d0])?;
        let (_, cv) = b.emit_else_handle(
            tb,
            el_b,
            &[ElseArm {
                atom: other_err,
                handler: h_oth,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let (_, nv) = b.emit_prim(tb, PrimOp::Add, &[cv[0], x], f_int(), sp())?;
        let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, nv], f_map_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nm])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_map_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (c1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let m = b.finish();
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::DictMerger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::MissingNotFoundHandler { .. })
        ));
    }

    // 6. Non-structural `acc_param` escape (`ArrayLen(acc_param)` inside Map) -> `NonStructuralAccEscape`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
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
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, alen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, alen], f_int(), sp())?;
        let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, push])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (p1, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (c1, sum) = emit_sum_loop(&mut b, rid, mid[0])?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::NonStructuralAccEscape { .. })
        ));
    }

    // 7. Escaping intermediate (`mid` also returned in tuple) -> `EscapingIntermediate`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 2)?;
        let (c1, sum) = emit_sum_loop(&mut b, rid, mid)?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[mid, sum],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Int,
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let m = b.finish();
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::EscapingIntermediate { .. })
        ));
    }

    // 8. `FilterMap -> HighDiscard(2-arg)` -> `KeyValidityViolation`
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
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
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, pred) = b.emit_prim(tb, PrimOp::Gt, &[x, z], f_bool(), sp())?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pu) = b.emit_prim(kb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        b.set_region_results(kb, &[pu])?;
        let (_, na) = b.emit_gamma(tb, pred, &[], &[sb, kb], &[f_arr_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (p1, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[1], pp[0]], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[mid[0], plam], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let step = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![dn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &step, &interner, &strict),
            Err(FuseCheckError::KeyValidityViolation { .. })
        ));
    }
    Ok(())
}

#[test]
fn rejects_cert_trace_endpoints_and_all_signature_mismatches() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let g = interner.intern("helper");
    let ctx = FuseCheckContext::strict();

    let build_simple = |entry: Option<zed_zir::FuncId>,
                        extra_fn: bool,
                        params: &[EdgeFact],
                        res_f: EdgeFact|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let specs: Vec<ParamSpec> = params.iter().cloned().map(ParamSpec::new).collect();
        let (fid, rid, ps) = b.begin_function(f, &specs, true, sp())?;
        let (_, z) = match res_f.ty {
            ZirType::Bool => b.emit_const(rid, ConstVal::Bool(false), f_bool(), sp())?,
            _ => b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?,
        };
        let _ = ps;
        b.set_region_results(rid, &[z])?;
        if extra_fn {
            let (_, r2, p2) = b.begin_function(g, &[ParamSpec::new(f_int())], false, sp())?;
            b.set_region_results(r2, &[p2[0]])?;
        }
        if let Some(e) = entry {
            b.set_entry(e);
        } else {
            let _ = fid;
        }
        Ok(b.finish())
    };

    let m0 = build_simple(Some(zed_zir::FuncId(0)), false, &[f_int()], f_int())?;
    let h0 = alpha_hash_module(&m0, &interner)?;
    let empty_cert = VerifyCert {
        initial: h0,
        final_addr: h0,
        steps: Vec::new(),
    };
    assert!(verify_fusion_trace(&m0, &[], &empty_cert, &interner, &ctx)?.is_empty());

    // InitialHashMismatch on cert & trace, FinalHashMismatch on cert
    let m_diff = build_simple(Some(zed_zir::FuncId(0)), true, &[f_int()], f_int())?;
    let h_diff = alpha_hash_module(&m_diff, &interner)?;
    assert!(matches!(
        verify_fusion_cert(&m_diff, &m0, &empty_cert, &interner, &ctx),
        Err(FuseCheckError::InitialHashMismatch)
    ));
    assert!(matches!(
        verify_fusion_trace(&m_diff, &[], &empty_cert, &interner, &ctx),
        Err(FuseCheckError::InitialHashMismatch)
    ));
    assert!(matches!(
        verify_fusion_cert(&m0, &m_diff, &empty_cert, &interner, &ctx),
        Err(FuseCheckError::FinalHashMismatch)
    ));
    // Signature mismatches via 0-step cert? No, 0-step requires equal hashes, so use 1-step with matching hashes!
    let mut b_base = ModuleBuilder::new();
    let (fid, rid, ps) = b_base.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b_base.set_entry(fid);
    let (p1, mid) = emit_map_loop(&mut b_base, rid, ps[0], 2)?;
    let (c1, sum) = emit_sum_loop(&mut b_base, rid, mid)?;
    b_base.set_region_results(rid, &[sum])?;
    let before = b_base.finish();

    let sig_variants = [
        build_simple(None, false, &[f_arr_int()], f_int())?, // entry changed
        build_simple(Some(zed_zir::FuncId(0)), true, &[f_arr_int()], f_int())?, // func count
        build_simple(
            Some(zed_zir::FuncId(0)),
            false,
            &[f_arr_int(), f_int()],
            f_int(),
        )?, // param arity
        build_simple(Some(zed_zir::FuncId(0)), false, &[f_int()], f_int())?, // param type
        build_simple(Some(zed_zir::FuncId(0)), false, &[f_arr_int()], f_bool())?, // result type
    ];
    for after_bad in &sig_variants {
        let st = step_for(
            &before,
            after_bad,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, after_bad, &st, &interner, &ctx),
            Err(FuseCheckError::SignatureMismatch { .. })
        ));
    }
    let _ = h_diff;
    Ok(())
}

#![forbid(unsafe_code)]
//! Positive High-ZIR (`Reindex`, `Discard`, `Group`, `PrefixScan`), Entry-10
//! GF(2) XOR bit-swizzle, `Map` source, `LoadParam`, and multi-step compaction
//! verification tests for `zed-verify::fuse_check`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, Grade, RewriteStep,
    StepJustification, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, IdSpan, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_int_u() -> EdgeFact {
    let mut f = f_arr_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_int_u() -> EdgeFact {
    let mut f = f_map_int();
    f.alias = AliasClass::Unique;
    f
}
fn f_map_grp() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
    ))
}
fn f_map_grp_u() -> EdgeFact {
    let mut f = f_map_grp();
    f.alias = AliasClass::Unique;
    f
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

fn make_step(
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

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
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
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, ck], f_int(), sp())?;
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

#[test]
fn verifies_entry10_xor_swizzle_and_rejects_linear_stride_tampering() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // Entry-10 GF(2) XOR bit-swizzle `k -> k ^ 3` (`is_affine == false`) -> `Merger` (exact sum)
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c3) = b.emit_const(kr, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, xk) = b.emit_prim(kr, PrimOp::BitXor, &[kp[0], c3], f_int(), sp())?;
    b.set_region_results(kr, &[xk])?;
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
    let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c2) = b.emit_const(vr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, mv) = b.emit_prim(vr, PrimOp::Mul, &[vp[0], c2], f_int(), sp())?;
    b.set_region_results(vr, &[mv])?;
    let (_, vlam) = b.emit_lambda(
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
    let (rn, reidx) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[ps[0], klam, vlam],
        f_arr_int(),
        sp(),
    )?;

    // Order-independent exact integer sum consumer
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[reidx], f_int(), sp())?;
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
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[reidx, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (c1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    b.set_region_results(rid, &[gouts[0]])?;
    let mut before = b.finish();
    let xor_cert = make_cert(
        &interner,
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 8,
            basis_masks: vec![2, 1, 4, 8, 16, 32, 64, 128],
            inverse_masks: vec![2, 1, 4, 8, 16, 32, 64, 128],
            outer_affine: None,
        },
    );
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(xor_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    // Canonical `after`: preserves exact `BitXor(idx, 3)` AND `Mul(el, 2)` (NO affine stride!)
    let build_after = |replace_xor_with_mul: bool| -> Result<(ZirModule, NodeId), Box<dyn Error>> {
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, el0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c3) = a.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let _key = if replace_xor_with_mul {
            a.emit_prim(tb, PrimOp::Mul, &[tp[0], c3], f_int(), sp())?.1
        } else {
            a.emit_prim(tb, PrimOp::BitXor, &[tp[0], c3], f_int(), sp())?
                .1
        };
        let (_, c2) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, el) = a.emit_prim(tb, PrimOp::Mul, &[el0, c2], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        Ok((a.finish(), tn))
    };

    let (good_after, good_tn) = build_after(false)?;
    let step = make_step(
        &before,
        &good_after,
        &interner,
        BuilderKind::Merger,
        vec![rn.0],
        vec![c1.0],
        good_tn.0,
    )?;
    let rep = verify_fusion_step(&before, &good_after, &step, &interner, &ctx)?;
    assert!(
        !rep.is_affine_layout,
        "Entry-10 XOR must report is_affine_layout == false"
    );
    assert_eq!(rep.grade, Grade::Proved);

    // Tampered `after` replacing `BitXor` with linear affine `Mul` MUST be rejected!
    let (bad_after, bad_tn) = build_after(true)?;
    let bad_step = make_step(
        &before,
        &bad_after,
        &interner,
        BuilderKind::Merger,
        vec![rn.0],
        vec![c1.0],
        bad_tn.0,
    )?;
    let err = verify_fusion_step(&before, &bad_after, &bad_step, &interner, &ctx);
    assert!(
        matches!(err, Err(FuseCheckError::NonAffineLayoutViolation { .. })),
        "expected NonAffineLayoutViolation, got {err:?}"
    );
    Ok(())
}

#[test]
fn verifies_high_zir_reindex_discard_group_and_prefix_scan() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let ctx = FuseCheckContext::strict();

    // 1. High-ZIR `Map` source -> `Reindex(MonotoneIntAffine { slope: 2, offset: 1 })` -> `Discard(2-arg)` (`Map` out)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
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
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], klam], f_map_int(), sp())?;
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
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[reidx, plam], f_map_int(), sp())?;
        b.set_region_results(rid, &[disc])?;
        let mut before = b.finish();
        let aff_cert = make_cert(
            &interner,
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::one(),
            },
        );
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(aff_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        before.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init_m) = a.emit_prim(rid, PrimOp::MapMake, &[], f_map_int_u(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_m])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int_u())],
        )?;
        let (_, elem) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, cs) = a.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, sc) = a.emit_prim(tb, PrimOp::Mul, &[tp[0], cs], f_int(), sp())?;
        let (_, co) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, rk) = a.emit_prim(tb, PrimOp::Add, &[sc, co], f_int(), sp())?;
        let (_, cond) = a.emit_prim(tb, PrimOp::Gt, &[elem, rk], f_bool(), sp())?;
        let (skip_b, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(skip_b, &[tp[1]])?;
        let (keep_b, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ms) = a.emit_prim(
            keep_b,
            PrimOp::MapSet,
            &[tp[1], rk, elem],
            f_map_int_u(),
            sp(),
        )?;
        a.set_region_results(keep_b, &[ms])?;
        let (_, g_m) = a.emit_gamma(tb, cond, &[], &[skip_b, keep_b], &[f_map_int_u()], sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, g_m[0]])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init_m], &[f_int(), f_map_int_u()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int_u()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::Appender,
            vec![rn.0],
            vec![dn.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert!(rep.is_affine_layout && rep.unique_alias_preserved);
    }

    // 2. High-ZIR `Map` -> `Group(2-arg)` (`GroupMerger`)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 1)?;
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, gk) = b.emit_prim(kr, PrimOp::Add, &[kp[0], kp[1]], f_int(), sp())?;
        b.set_region_results(kr, &[gk])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (gn, grp) = b.emit_prim(rid, PrimOp::Group, &[mid, klam], f_map_grp(), sp())?;
        b.set_region_results(rid, &[grp])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init_m) = a.emit_prim(rid, PrimOp::MapMake, &[], f_map_grp_u(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_m])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_grp_u())],
        )?;
        let (_, x0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c1) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, el) = a.emit_prim(tb, PrimOp::Add, &[x0, c1], f_int(), sp())?;
        let (_, gk) = a.emit_prim(tb, PrimOp::Add, &[tp[0], el], f_int(), sp())?;
        let (el_b, _) = a.create_region(RegionKind::ElseBody, &[])?;
        let (_, got) = a.emit_prim(
            el_b,
            PrimOp::MapGet,
            &[tp[1], gk],
            EdgeFact::default(),
            sp(),
        )?;
        a.set_region_results(el_b, &[got])?;
        let (def_h, _) = a.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, eb_map) = a.emit_prim(def_h, PrimOp::MapMake, &[], f_map_int(), sp())?;
        a.set_region_results(def_h, &[eb_map])?;
        let (_, bkt) = a.emit_else_handle(tb, el_b, &[], Some(def_h), &[], &[f_map_int()], sp())?;
        let (_, nbkt) = a.emit_prim(tb, PrimOp::MapSet, &[bkt[0], tp[0], el], f_map_int(), sp())?;
        let (_, nm) = a.emit_prim(tb, PrimOp::MapSet, &[tp[1], gk, nbkt], f_map_grp_u(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, nm])?;
        let (tn, touts) = a.emit_theta(lb, tb, &[z, init_m], &[f_int(), f_map_grp_u()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_grp_u()], sp())?;
        a.set_region_results(rid, &[gouts[0]])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::GroupMerger,
            vec![p1.0],
            vec![gn.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.builder, BuilderKind::GroupMerger);
        assert!(rep.unique_alias_preserved);
    }

    // 3. High-ZIR `Map` -> `PrefixScan` (both inclusive and exclusive, exact associative `#canonicalTree` strategy=1)
    for exclusive in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_loop(&mut b, rid, ps[0], 1)?;
        let flags_val = (if exclusive { 1 } else { 0 }) | (1 << 2) | 16; // dir | strategy=1 | has_init
        let (_, flags) = b.emit_const(rid, ConstVal::Int(Int::from(flags_val)), f_int(), sp())?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, sadd) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
        b.set_region_results(sr, &[sadd])?;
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
        let (_, init_v) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[mid, flags, slam, init_v],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();

        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(fid);
        let (_, init_v) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, empty_a) = a.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int_u(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[init_v, empty_a])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_int_u()),
            ],
        )?;
        let (_, x0) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, c1) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, el) = a.emit_prim(tb, PrimOp::Add, &[x0, c1], f_int(), sp())?;
        let (na, narr) = if exclusive {
            let (_, narr) =
                a.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], tp[1]], f_arr_int_u(), sp())?;
            let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
            (na, narr)
        } else {
            let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
            let (_, narr) =
                a.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], na], f_arr_int_u(), sp())?;
            (na, narr)
        };
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na, narr])?;
        let (tn, touts) = a.emit_theta(
            lb,
            tb,
            &[z, init_v, empty_a],
            &[f_int(), f_int(), f_arr_int_u()],
            sp(),
        )?;
        a.set_region_results(lb, &[touts[1], touts[2]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int(), f_arr_int_u()], sp())?;
        a.set_region_results(rid, &[gouts[1]])?;
        let after = a.finish();

        let step = make_step(
            &before,
            &after,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![sn.0],
            tn.0,
        )?;
        let rep = verify_fusion_step(&before, &after, &step, &interner, &ctx)?;
        assert_eq!(rep.builder, BuilderKind::Merger);
        assert!(rep.unique_alias_preserved);
        let _ = IdSpan::new(0, 0);
    }
    Ok(())
}

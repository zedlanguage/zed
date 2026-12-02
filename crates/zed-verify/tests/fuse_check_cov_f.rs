#![forbid(unsafe_code)]
//! Deep integration coverage suite (part F) closing remaining branches across
//! `analyze_loop.rs`, `replay.rs`, `replay_vert.rs`, `replay_horiz.rs`,
//! `prune.rs`, `compact.rs`, `audit.rs`, `audit_hash.rs`, and `fuse_check.rs`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, RewriteStep, StepJustification,
    verify_fusion_step,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    alpha_hash_module,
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
fn f_arr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_pos_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::at_least(Int::one())),
        ..DomainSummary::default()
    });
    f
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut prods: Vec<u32>,
    mut cons: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    prods.sort_unstable();
    cons.sort_unstable();
    let mut matched = prods.clone();
    matched.extend_from_slice(&cons);
    matched.sort_unstable();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers: prods,
            consumers: cons,
            fused,
        }),
    })
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    filter: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let na = if filter {
        let (_, pr) = b.emit_prim(tb, PrimOp::Gt, &[x, z], f_bool(), sp())?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pu) = b.emit_prim(
            kb,
            PrimOp::ArrayPush,
            &[tp[1], x],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(kb, &[pu])?;
        b.emit_gamma(tb, pr, &[], &[sb, kb], &[f_arr(ZirType::Int)], sp())?
            .1[0]
    } else {
        b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], x],
            f_arr(ZirType::Int),
            sp(),
        )?
        .1
    };
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    init_v: ValueId,
    use_idx: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init_v])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let v = if use_idx {
        // Nested Gamma returning `tp[0]` -> hits `analyze_loop.rs:228`!
        let (_, tr) = b.emit_const(tb, ConstVal::Bool(true), f_bool(), sp())?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[tp[0]])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[tp[0]])?;
        let (_, iv) = b.emit_gamma(tb, tr, &[], &[g0, g1], &[f_int()], sp())?;
        b.emit_prim(tb, PrimOp::Add, &[x, iv[0]], f_int(), sp())?.1
    } else {
        x
    };
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], v], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

#[test]
fn covers_analyze_loop_replay_vert_and_horiz_gaps() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    let strict = FuseCheckContext::strict();

    // 1. `analyze_loop.rs` rejections: 2 Thetas in loop_br (`36`), Const in loop_br (`40`),
    //    Not guard (`54`), Sub step (`83`), Le cont (`105`), loop-variant len (`119`),
    //    Add len (`129`), LoadParam{1} in acc_used_only_structurally (`168-170`),
    //    escaping len_val (`253-255`) & guard_val (`258-260`).
    for case in 0..9u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_bool()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, one_r) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (p1, mv) = emit_map(&mut b, rid, ps[0], false)?;
        let (_, len) = if case == 6 {
            b.emit_prim(rid, PrimOp::Add, &[z, one_r], f_int(), sp())?
        } else {
            b.emit_prim(rid, PrimOp::ArrayLen, &[mv], f_int(), sp())?
        };
        let (_, has) = if case == 2 {
            b.emit_prim(rid, PrimOp::Not, &[ps[1]], f_bool(), sp())?
        } else {
            b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?
        };
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[z])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if case == 1 {
            let _ = b.emit_const(lb, ConstVal::Int(Int::one()), f_int(), sp())?;
        }
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mv, tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(
            tb,
            if case == 3 { PrimOp::Sub } else { PrimOp::Add },
            &[tp[0], one],
            f_int(),
            sp(),
        )?;
        let inner_len = if case == 5 {
            b.emit_prim(tb, PrimOp::ArrayLen, &[mv], f_int(), sp())?.1
        } else {
            len
        };
        let (_, cont) = b.emit_prim(
            tb,
            if case == 4 { PrimOp::Le } else { PrimOp::Lt },
            &[ni, inner_len],
            f_bool(),
            sp(),
        )?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, t1) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
        if case == 0 {
            let (tb2, tp2) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, f_c) = b.emit_const(tb2, ConstVal::Bool(false), f_bool(), sp())?;
            b.set_region_results(tb2, &[f_c, tp2[0], tp2[1]])?;
            let _ = b.emit_theta(lb, tb2, &[z, z], &[f_int(), f_int()], sp())?;
        }
        b.set_region_results(lb, &[t1[1]])?;
        let (cn, cv) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        match case {
            7 => b.set_region_results(rid, &[cv[0], len])?,
            8 => b.set_region_results(rid, &[cv[0], has])?,
            _ => b.set_region_results(rid, &[cv[0]])?,
        }
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![cn.0],
            0,
        )?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        match case {
            1 => assert!(matches!(res, Err(FuseCheckError::InvalidFusedNode { .. }))),
            7 | 8 => assert!(matches!(
                res,
                Err(FuseCheckError::EscapingIntermediate { .. })
            )),
            _ => assert!(
                matches!(res, Err(FuseCheckError::ReplayMismatch { .. })),
                "cov_f case={case} got {res:?}"
            ),
        }
    }

    // 2. `replay.rs:151-154, 177-180, 185, 195-198` & `replay_vert.rs:130-133, 193-196, 229-232,
    //    240, 256-259, 320-324, 337-342`
    for case in 0..11u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_map_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, tr) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (ir, ip) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ir, &[ip[0]])?;
        let (_, id_lam) = b.emit_lambda(
            rid,
            ir,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (p2r, _) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, tr2) = b.emit_const(p2r, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(p2r, &[tr2])?;
        let (_, pred2) = b.emit_lambda(
            rid,
            p2r,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (p1r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, tr1) = b.emit_const(p1r, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(p1r, &[tr1])?;
        let (_, pred1) = b.emit_lambda(
            rid,
            p1r,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let mut remaps = Vec::new();
        let (prods, cons, bk, out_vals): (Vec<u32>, Vec<u32>, BuilderKind, Vec<ValueId>) =
            match case {
                0 => {
                    // `FilterMap -> unguarded Theta(Map) -> Sum` (`replay.rs:151-154`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], true)?;
                    let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[m1], f_pos_int(), sp())?;
                    let (_, ia) =
                        b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
                    let (tb, tp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
                    )?;
                    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[m1, tp[0]], f_int(), sp())?;
                    let (_, pu) = b.emit_prim(
                        tb,
                        PrimOp::ArrayPush,
                        &[tp[1], x],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                    let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, l1], f_bool(), sp())?;
                    b.set_region_results(tb, &[co, ni, pu])?;
                    let (p2, t2) =
                        b.emit_theta(rid, tb, &[z, ia], &[f_int(), f_arr(ZirType::Int)], sp())?;
                    let (c1, sv) = emit_sum(&mut b, rid, t2[1], z, false)?;
                    (vec![p1.0, p2.0], vec![c1.0], BuilderKind::Merger, vec![sv])
                }
                1 => {
                    // `FilterMap -> 2-arg HighDiscard -> Sum` (`replay.rs:177-180`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], true)?;
                    let (d1, dv) = b.emit_prim(
                        rid,
                        PrimOp::Discard,
                        &[m1, pred2],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    remaps.push(NodeRemapInfo {
                        node: d1,
                        op: ZirRemapOp::Discard { top_down: false },
                        cert: None,
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    let (c1, sv) = emit_sum(&mut b, rid, dv, z, false)?;
                    (vec![p1.0, d1.0], vec![c1.0], BuilderKind::Merger, vec![sv])
                }
                2 => {
                    // `Map -> HighDiscard(Array out) -> HighReindex -> Sum` (`replay.rs:185, 195-198`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
                    let (d1, dv) = b.emit_prim(
                        rid,
                        PrimOp::Discard,
                        &[m1, pred1],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    let (r1, rv) = b.emit_prim(
                        rid,
                        PrimOp::Reindex,
                        &[dv, id_lam],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    remaps.push(NodeRemapInfo {
                        node: d1,
                        op: ZirRemapOp::Discard { top_down: false },
                        cert: None,
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    remaps.push(NodeRemapInfo {
                        node: r1,
                        op: ZirRemapOp::Reindex {
                            move_kind: RemapMoveKind::Repack,
                            has_val_fn: false,
                        },
                        cert: Some(make_cert(
                            &interner,
                            ZirCatalogEntry::Identity,
                            ZirEdgeInvertibility::Bijective,
                            ZirWitnessDetail::Identity,
                        )),
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    let (c1, sv) = emit_sum(&mut b, rid, rv, z, false)?;
                    (
                        vec![p1.0, d1.0, r1.0],
                        vec![c1.0],
                        BuilderKind::Merger,
                        vec![sv],
                    )
                }
                3 => {
                    // `FilterMap -> unguarded Theta consumer` (`replay_vert.rs:320-324`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], true)?;
                    let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[m1], f_pos_int(), sp())?;
                    let (tb, tp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                    )?;
                    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[m1, tp[0]], f_int(), sp())?;
                    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
                    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                    let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, l1], f_bool(), sp())?;
                    b.set_region_results(tb, &[co, ni, na])?;
                    let (c1, touts) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
                    (vec![p1.0], vec![c1.0], BuilderKind::Merger, vec![touts[1]])
                }
                4 => {
                    // `Map` root -> `HighReindex` -> `Sum(uses_idx via nested Gamma)` (`replay_vert.rs:337-342` & `analyze_loop.rs:228`)
                    let (r1, rv) = b.emit_prim(
                        rid,
                        PrimOp::Reindex,
                        &[ps[1], id_lam],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    remaps.push(NodeRemapInfo {
                        node: r1,
                        op: ZirRemapOp::Reindex {
                            move_kind: RemapMoveKind::Repack,
                            has_val_fn: false,
                        },
                        cert: Some(make_cert(
                            &interner,
                            ZirCatalogEntry::Identity,
                            ZirEdgeInvertibility::Bijective,
                            ZirWitnessDetail::Identity,
                        )),
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    let (c1, sv) = emit_sum(&mut b, rid, rv, z, true)?;
                    (vec![r1.0], vec![c1.0], BuilderKind::Merger, vec![sv])
                }
                5 => {
                    // `BuilderMismatch` on High-ZIR consumer (`replay_vert.rs:130-133`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
                    let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                    let (sr, sp2) = b.create_region(
                        RegionKind::Lambda,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                    )?;
                    let (_, sa) = b.emit_prim(sr, PrimOp::Add, &[sp2[0], sp2[1]], f_int(), sp())?;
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
                    let (sn, sv) = b.emit_prim(
                        rid,
                        PrimOp::PrefixScan,
                        &[m1, fl, slam, z],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    (vec![p1.0], vec![sn.0], BuilderKind::Appender, vec![sv])
                }
                6 => {
                    // Consumer with no matching producer (`replay_vert.rs:193-196`)
                    let (r1, rv) = b.emit_prim(
                        rid,
                        PrimOp::Reindex,
                        &[ps[0], id_lam],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    remaps.push(NodeRemapInfo {
                        node: r1,
                        op: ZirRemapOp::Reindex {
                            move_kind: RemapMoveKind::Repack,
                            has_val_fn: false,
                        },
                        cert: Some(make_cert(
                            &interner,
                            ZirCatalogEntry::Identity,
                            ZirEdgeInvertibility::Bijective,
                            ZirWitnessDetail::Identity,
                        )),
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    let (c1, sv) = emit_sum(&mut b, rid, ps[0], z, false)?;
                    (vec![r1.0], vec![c1.0], BuilderKind::Merger, vec![rv, sv])
                }
                7 => {
                    // Non-Appender `VecMerger` as intermediate producer (`replay_vert.rs:229-232`)
                    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
                    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
                    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    b.set_region_results(eb, &[ps[0]])?;
                    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    let (tb, tp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
                    )?;
                    let (_, x) =
                        b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
                    let (_, na) = b.emit_prim(
                        tb,
                        PrimOp::ArraySet,
                        &[tp[1], tp[0], x],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                    let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
                    b.set_region_results(tb, &[co, ni, na])?;
                    let (_, t1) =
                        b.emit_theta(lb, tb, &[z, ps[0]], &[f_int(), f_arr(ZirType::Int)], sp())?;
                    b.set_region_results(lb, &[t1[1]])?;
                    let (p1, pv) =
                        b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
                    let (c1, sv) = emit_sum(&mut b, rid, pv[0], z, false)?;
                    (vec![p1.0], vec![c1.0], BuilderKind::Merger, vec![sv])
                }
                8 => {
                    // High-ZIR producer in outer region, consumer inside inner Gamma (`replay_vert.rs:256-259`)
                    let (r1, rv) = b.emit_prim(
                        rid,
                        PrimOp::Reindex,
                        &[ps[0], id_lam],
                        f_arr(ZirType::Int),
                        sp(),
                    )?;
                    remaps.push(NodeRemapInfo {
                        node: r1,
                        op: ZirRemapOp::Reindex {
                            move_kind: RemapMoveKind::Repack,
                            has_val_fn: false,
                        },
                        cert: Some(make_cert(
                            &interner,
                            ZirCatalogEntry::Identity,
                            ZirEdgeInvertibility::Bijective,
                            ZirWitnessDetail::Identity,
                        )),
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    b.set_region_results(g0, &[z])?;
                    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    let (c1, sv) = emit_sum(&mut b, g1, rv, z, false)?;
                    b.set_region_results(g1, &[sv])?;
                    let (_, gv) = b.emit_gamma(rid, tr, &[], &[g0, g1], &[f_int()], sp())?;
                    (vec![r1.0], vec![c1.0], BuilderKind::Merger, vec![gv[0]])
                }
                9 => {
                    // 2-stage `Map -> Map(with LoadParam{1} & escaping len) -> Sum` (`replay_vert.rs:240`, `analyze_loop.rs:168-170`)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
                    let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[m1], f_int(), sp())?;
                    let (_, h2) = b.emit_prim(rid, PrimOp::Lt, &[z, l2], f_bool(), sp())?;
                    let (_, i2) =
                        b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
                    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    b.set_region_results(eb, &[i2])?;
                    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    let (tb, tp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
                    )?;
                    let (_, lp1) = b.emit_load_param(tb, 1, f_arr(ZirType::Int), sp())?;
                    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[m1, tp[0]], f_int(), sp())?;
                    let (_, pu) =
                        b.emit_prim(tb, PrimOp::ArrayPush, &[lp1, x], f_arr(ZirType::Int), sp())?;
                    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                    let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, l2], f_bool(), sp())?;
                    b.set_region_results(tb, &[co, ni, pu])?;
                    let (_, t2) =
                        b.emit_theta(lb, tb, &[z, i2], &[f_int(), f_arr(ZirType::Int)], sp())?;
                    b.set_region_results(lb, &[t2[1]])?;
                    let (p2, m2) =
                        b.emit_gamma(rid, h2, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
                    let (c1, sv) = emit_sum(&mut b, rid, m2[0], z, false)?;
                    (
                        vec![p1.0, p2.0],
                        vec![c1.0],
                        BuilderKind::Merger,
                        vec![sv, l2],
                    )
                }
                _ => {
                    // `replay_vert.rs:83` (High consumer with no matching producer)
                    let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
                    let (d1, dv) =
                        b.emit_prim(rid, PrimOp::Discard, &[ps[0], pred1], f_map_int(), sp())?;
                    remaps.push(NodeRemapInfo {
                        node: d1,
                        op: ZirRemapOp::Discard { top_down: false },
                        cert: None,
                        lineage: LineageTransform::Preserve,
                        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                        may_collide: false,
                    });
                    (vec![p1.0], vec![d1.0], BuilderKind::Appender, vec![m1, dv])
                }
            };
        b.set_region_results(rid, &out_vals)?;
        let mut m = b.finish();
        m.remaps.extend(remaps);
        let st = step_for(&m, &m, &interner, bk, prods, cons, 0)?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        match case {
            1 | 2 | 4 => assert!(matches!(
                res,
                Err(FuseCheckError::KeyValidityViolation { .. })
            )),
            5 => assert!(matches!(res, Err(FuseCheckError::BuilderMismatch { .. }))),
            9 => assert!(matches!(
                res,
                Err(FuseCheckError::EscapingIntermediate { .. })
            )),
            _ => assert!(
                matches!(res, Err(FuseCheckError::ReplayMismatch { .. })),
                "cov_f case={case} got {res:?}"
            ),
        }
    }

    // 3. `replay_horiz.rs`: 2 disjoint clusters in 1 step (`189`), 2 producers w/o consumer (`183-188`),
    //    consumer precedes producer (`194-197`), horizontal DictMerger/GroupMerger/VecMerger (`250-262`)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (l1, v1) = emit_sum(&mut b, rid, ps[0], z, false)?;
        let (l2, v2) = emit_sum(&mut b, rid, ps[0], z, false)?;
        let (l3, v3) = emit_sum(&mut b, rid, ps[0], z, false)?;
        let (l4, v4) = emit_sum(&mut b, rid, ps[0], z, false)?;
        // DictMerger, GroupMerger, VecMerger horizontal candidates
        let emit_map_m = |b: &mut ModuleBuilder,
                          is_group: bool|
         -> Result<(NodeId, ValueId), Box<dyn Error>> {
            let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
            let mty = if is_group {
                EdgeFact::typed(ZirType::Map(
                    Box::new(ZirType::Int),
                    Box::new(ZirType::Array(Box::new(ZirType::Int))),
                ))
            } else {
                f_map_int()
            };
            let (_, init) = b.emit_prim(rid, PrimOp::MapMake, &[], mty.clone(), sp())?;
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[init])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(mty.clone())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let val_f = if is_group {
                f_arr(ZirType::Int)
            } else {
                f_int()
            };
            let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let (_, mg) = b.emit_prim(eh_b, PrimOp::MapGet, &[tp[1], x], val_f.clone(), sp())?;
            b.set_region_results(eh_b, &[mg])?;
            let (eh_h, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_int())])?;
            let def_v = if is_group {
                b.emit_prim(eh_h, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?
                    .1
            } else {
                z
            };
            b.set_region_results(eh_h, &[def_v])?;
            let (_, cur) = b.emit_else_handle(
                tb,
                eh_b,
                &[ElseArm {
                    atom: nf,
                    handler: eh_h,
                }],
                None,
                &[],
                std::slice::from_ref(&val_f),
                sp(),
            )?;
            let upd = if is_group {
                b.emit_prim(tb, PrimOp::ArrayPush, &[cur[0], x], val_f, sp())?
                    .1
            } else {
                b.emit_prim(tb, PrimOp::Add, &[cur[0], x], f_int(), sp())?.1
            };
            let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, upd], mty.clone(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[co, ni, nm])?;
            let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), mty.clone()], sp())?;
            b.set_region_results(lb, &[to[1]])?;
            let (gn, go) = b.emit_gamma(rid, has, &[], &[eb, lb], &[mty], sp())?;
            Ok((gn, go[0]))
        };
        let (dm, dmv) = emit_map_m(&mut b, false)?;
        let (gm, gmv) = emit_map_m(&mut b, true)?;
        let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, has_v) = b.emit_prim(rid, PrimOp::Lt, &[z, len_v], f_bool(), sp())?;
        let (eb_v, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb_v, &[ps[0]])?;
        let (lb_v, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb_v, tp_v) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, xv) = b.emit_prim(tb_v, PrimOp::ArrayGet, &[ps[0], tp_v[0]], f_int(), sp())?;
        let (_, av) = b.emit_prim(
            tb_v,
            PrimOp::ArraySet,
            &[tp_v[1], tp_v[0], xv],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, one_v) = b.emit_const(tb_v, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni_v) = b.emit_prim(tb_v, PrimOp::Add, &[tp_v[0], one_v], f_int(), sp())?;
        let (_, co_v) = b.emit_prim(tb_v, PrimOp::Lt, &[ni_v, len_v], f_bool(), sp())?;
        b.set_region_results(tb_v, &[co_v, ni_v, av])?;
        let (_, to_v) = b.emit_theta(
            lb_v,
            tb_v,
            &[z, ps[0]],
            &[f_int(), f_arr(ZirType::Int)],
            sp(),
        )?;
        b.set_region_results(lb_v, &[to_v[1]])?;
        let (vm, vmv) =
            b.emit_gamma(rid, has_v, &[], &[eb_v, lb_v], &[f_arr(ZirType::Int)], sp())?;
        b.set_region_results(rid, &[v1, v2, v3, v4, dmv, gmv, vmv[0]])?;
        let m = b.finish();

        // 2 clusters in 1 step (`l1+l2` and `l3+l4`) -> replays 2 Thetas, then fails InvalidFusedNode(0)
        let st_2c = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![l1.0, l3.0],
            vec![l2.0, l4.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_2c, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // 2 adjacent producers (`l1, l2`) before consumer `l3` -> `183-188`
        let st_2p = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![l1.0, l2.0],
            vec![l3.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_2p, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
        // Consumer `l1` precedes producer `l2` -> `194-197`
        let st_rev = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![l2.0],
            vec![l1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_rev, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
        // Horizontal DictMerger, GroupMerger, VecMerger (`pick_horizontal_builder` 250-262)
        for (bk, cn) in [
            (BuilderKind::DictMerger, dm),
            (BuilderKind::GroupMerger, gm),
            (BuilderKind::VecMerger, vm),
        ] {
            let st_b = step_for(&m, &m, &interner, bk, vec![l1.0], vec![cn.0], 0)?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st_b, &interner, &strict),
                Err(FuseCheckError::InvalidFusedNode { .. })
            ));
        }
    }
    Ok(())
}

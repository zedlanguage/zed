#![forbid(unsafe_code)]
//! Deep integration coverage suite (part E) closing remaining branches across
//! `analyze_high.rs`, `roles_ext.rs`, `roles.rs`, and `guards.rs`.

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
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn f_arr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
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

fn mk_remap(
    node: NodeId,
    op: ZirRemapOp,
    cert: Option<ZirInjectivityCert>,
    may_collide: bool,
) -> NodeRemapInfo {
    NodeRemapInfo {
        node,
        op,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide,
    }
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
    let (_, pu) = b.emit_prim(
        tb,
        PrimOp::ArrayPush,
        &[tp[1], x],
        f_arr(ZirType::Int),
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, pu])?;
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
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_id_lam(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    Ok(b.emit_lambda(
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
    )?
    .1)
}

fn emit_lam3(
    b: &mut ModuleBuilder,
    rid: RegionId,
    ret_bool: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, _) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (rv, rty) = if ret_bool {
        (
            b.emit_const(lr, ConstVal::Bool(true), f_bool(), sp())?.1,
            ZirType::Bool,
        )
    } else {
        (
            b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?
                .1,
            ZirType::Int,
        )
    };
    b.set_region_results(lr, &[rv])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        3,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int, ZirType::Int],
            results: vec![rty],
        }),
        sp(),
    )?
    .1)
}

#[test]
fn covers_analyze_high_rejections_and_guards_purity_paths() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let h = interner.intern("helper");
    let io_port = interner.intern("io");
    let strict = FuseCheckContext::strict();

    // 1. `analyze_high.rs`: Reindex may_collide/bad val_fn/non-lambda key_fn;
    //    Discard may_collide/3-arg pred; Group may_collide/3-arg key_fn;
    //    PrefixScan (strategy=0) bad 1-arg step_fn.
    for case in 0..8u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let id_lam = emit_id_lam(&mut b, rid)?;
        let lam3_i = emit_lam3(&mut b, rid, false)?;
        let lam3_b = emit_lam3(&mut b, rid, true)?;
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
        let (pn, mv) = emit_map(&mut b, rid, ps[0])?;
        let id_c = || {
            Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::Identity,
            ))
        };
        let rx_op = |has_val_fn| ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn,
        };
        let (cn, out_v, remap) = match case {
            0 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Reindex, &[mv, id_lam], f_map_int(), sp())?;
                (n, v, Some(mk_remap(n, rx_op(false), id_c(), true)))
            }
            1 => {
                let (n, v) = b.emit_prim(
                    rid,
                    PrimOp::Reindex,
                    &[mv, id_lam, lam3_i],
                    f_map_int(),
                    sp(),
                )?;
                (n, v, Some(mk_remap(n, rx_op(true), id_c(), false)))
            }
            2 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Reindex, &[mv, z], f_map_int(), sp())?;
                (n, v, Some(mk_remap(n, rx_op(false), id_c(), false)))
            }
            3 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Discard, &[mv, plam], f_map_int(), sp())?;
                (
                    n,
                    v,
                    Some(mk_remap(
                        n,
                        ZirRemapOp::Discard { top_down: false },
                        None,
                        true,
                    )),
                )
            }
            4 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Discard, &[mv, lam3_b], f_map_int(), sp())?;
                (
                    n,
                    v,
                    Some(mk_remap(
                        n,
                        ZirRemapOp::Discard { top_down: false },
                        None,
                        false,
                    )),
                )
            }
            5 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Group, &[mv, id_lam], f_map_int(), sp())?;
                (n, v, Some(mk_remap(n, ZirRemapOp::Group, None, true)))
            }
            6 => {
                let (n, v) = b.emit_prim(rid, PrimOp::Group, &[mv, lam3_i], f_map_int(), sp())?;
                (n, v, Some(mk_remap(n, ZirRemapOp::Group, None, false)))
            }
            _ => {
                let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
                let (n, v) = b.emit_prim(
                    rid,
                    PrimOp::PrefixScan,
                    &[mv, fl, id_lam, z],
                    f_arr(ZirType::Int),
                    sp(),
                )?;
                (n, v, None)
            }
        };
        b.set_region_results(rid, &[out_v])?;
        let mut m = b.finish();
        if let Some(info) = remap {
            m.remaps.push(info);
        }
        let bk = match case {
            5 | 6 => BuilderKind::GroupMerger,
            7 => BuilderKind::Merger,
            _ => BuilderKind::DictMerger,
        };
        let st = step_for(&m, &m, &interner, bk, vec![pn.0], vec![cn.0], 0)?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        if case == 7 {
            assert!(matches!(res, Err(FuseCheckError::UnsoundPrefixScan { .. })));
        } else {
            assert!(matches!(res, Err(FuseCheckError::ReplayMismatch { .. })));
        }
    }

    // 2. `guards.rs`: `check_node_purity` on nested Lambda/Gamma/ElseHandle (accepted by analyze!)
    //    vs Apply/Effectful/ArrayGet (rejected!), plus `ZirType::Unknown` and unwhitelisted `ElseHandle`.
    for case in 0..6u8 {
        let mut b = ModuleBuilder::new();
        let (hfid, hrid, hps) = b.begin_function(h, &[ParamSpec::new(f_int())], false, sp())?;
        b.set_region_results(hrid, &[hps[0]])?;
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let lres = match case {
            0 => {
                // Pure nested Lambda + Gamma + ElseHandle (`guards.rs:148-157`)
                let (nlr, nlp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                b.set_region_results(nlr, &[nlp[0]])?;
                let _ = b.emit_lambda(
                    lr,
                    nlr,
                    1,
                    1,
                    &[],
                    EdgeFact::typed(ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    }),
                    sp(),
                )?;
                let (_, tr) = b.emit_const(lr, ConstVal::Bool(true), f_bool(), sp())?;
                let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(gb0, &[lp[0]])?;
                let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(gb1, &[lp[0]])?;
                let (_, gv) = b.emit_gamma(lr, tr, &[], &[gb0, gb1], &[f_int()], sp())?;
                let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                b.set_region_results(eb, &[gv[0]])?;
                let (dh, _) =
                    b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_int())])?;
                b.set_region_results(dh, &[lp[0]])?;
                b.emit_else_handle(lr, eb, &[], Some(dh), &[], &[f_int()], sp())?
                    .1[0]
            }
            1 => {
                // Direct Apply inside Reindex key_fn (`guards.rs:120, 160`)
                b.emit_apply(lr, ApplyTarget::Direct(hfid), &[lp[0]], &[f_int()], sp())?
                    .1[0]
            }
            2 => {
                // Unsupported prim `ArrayGet` inside Reindex key_fn (`guards.rs:258`)
                let (_, la) = b.emit_prim(lr, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
                b.emit_prim(lr, PrimOp::ArrayGet, &[la, lp[0]], f_int(), sp())?
                    .1
            }
            3 => {
                // Non-Pure edge fact inside Reindex key_fn (`guards.rs:143`)
                let mut ef = f_int();
                ef.purity = Purity::Impure;
                b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[0]], ef, sp())?.1
            }
            4 => {
                // `ZirType::Unknown` result inside lambda (`guards.rs:17`)
                b.emit_prim(
                    lr,
                    PrimOp::Add,
                    &[lp[0], lp[0]],
                    EdgeFact::typed(ZirType::Unknown),
                    sp(),
                )?
                .1
            }
            _ => lp[0],
        };
        b.set_region_results(lr, &[lres])?;
        let l_ret_ty = if case == 4 {
            ZirType::Unknown
        } else {
            ZirType::Int
        };
        let (_, klam) = b.emit_lambda(
            rid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![l_ret_ty],
            }),
            sp(),
        )?;
        let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], klam], f_map_int(), sp())?;
        let (pn, mv) = emit_map(&mut b, rid, ps[0])?;
        let (cn, sv) = emit_sum(&mut b, rid, mv, z)?;
        let _ = (pn, cn);
        let (_, tot) = if case == 5 {
            // Unwhitelisted ElseHandle inside a loop body (`guards.rs:388`)
            let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[z])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
            b.set_region_results(eh_b, &[x])?;
            let (eh_d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_int())])?;
            b.set_region_results(eh_d, &[z])?;
            let (_, ev) = b.emit_else_handle(tb, eh_b, &[], Some(eh_d), &[], &[f_int()], sp())?;
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], ev[0]], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[cont, ni, na])?;
            let (_, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
            b.set_region_results(lb, &[touts[1]])?;
            let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
            (gn, gouts[0])
        } else {
            (rn, sv)
        };
        b.set_region_results(rid, &[rv, tot])?;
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
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        if case == 5 {
            // Find the last Gamma in `main` (the loop with unwhitelisted ElseHandle)
            let body_rid = m.funcs.get(fid).ok_or("missing func")?.body;
            let last_g = m
                .regions
                .get(body_rid)
                .ok_or("missing body")?
                .nodes
                .iter()
                .rev()
                .copied()
                .find(|&n| {
                    matches!(
                        m.nodes.get(n).map(|nd| nd.kind),
                        Some(zed_zir::NodeKind::Gamma { .. })
                    )
                })
                .ok_or("missing gamma")?;
            let st = step_for(
                &m,
                &m,
                &interner,
                BuilderKind::Merger,
                vec![pn.0],
                vec![last_g.0],
                0,
            )?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::MissingNotFoundHandler { .. })
            ));
        } else {
            let st = step_for(
                &m,
                &m,
                &interner,
                BuilderKind::Merger,
                vec![rn.0],
                vec![cn.0],
                0,
            )?;
            let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
            assert!(
                matches!(res, Err(FuseCheckError::ReplayMismatch { .. })),
                "cov_e case={case} got {res:?}"
            );
        }
    }

    // 3. `guards.rs:269, 272, 291`: `first_impure_node` descending into Gamma child regions
    //    for both nested `PortCall` and nested `Purity::Impure` edge fact!
    for effectful_mode in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, tr) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, u) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
        let (s1, v1) = emit_sum(&mut b, rid, ps[0], z)?;
        let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb0, &[z])?;
        let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let bv = if effectful_mode {
            let mut ef = f_int();
            ef.purity = Purity::Impure;
            b.emit_prim(gb1, PrimOp::Add, &[z, z], ef, sp())?.1
        } else {
            b.emit_port_call(
                gb1,
                io_port,
                PortOp::Read,
                &[u],
                &[f_int(), EdgeFact::typed(ZirType::State(io_port))],
                sp(),
            )?
            .1[0]
        };
        b.set_region_results(gb1, &[bv])?;
        let (_, gv) = b.emit_gamma(rid, tr, &[], &[gb0, gb1], &[f_int()], sp())?;
        let (s2, v2) = emit_sum(&mut b, rid, ps[0], z)?;
        let (_, t1) = b.emit_prim(rid, PrimOp::Add, &[v1, v2], f_int(), sp())?;
        let (_, t2) = b.emit_prim(rid, PrimOp::Add, &[t1, gv[0]], f_int(), sp())?;
        b.set_region_results(rid, &[t2])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![s1.0],
            vec![s2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ImpureBarrier { .. })
        ));
    }
    Ok(())
}

#[test]
fn covers_roles_ext_flatmap_escapes_and_roles_fallback_matrix() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let strict = FuseCheckContext::strict();

    // 1. `roles_ext.rs`: FlatMap outer & inner `NonStructuralAccEscape` (`67`, `131`)
    //    + 8 malformed FlatMap-shaped Gamma cases (`33, 43, 57, 93, 101, 106, 115, 121`)
    for case in 0..10u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Array(Box::new(ZirType::Int)))),
                ParamSpec::new(f_bool()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, one_r) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (_, init_alt) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, sub) = b.emit_prim(
            tb,
            PrimOp::ArrayGet,
            &[ps[0], tp[0]],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
        let (_, shas) = b.emit_prim(tb, PrimOp::Lt, &[z, slen], f_bool(), sp())?;
        if case == 0 {
            // Outer acc_param non-structural escape (`roles_ext.rs:67`)
            let _ = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        }
        let (ieb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ieb, &[if case == 3 { init_alt } else { tp[1] }])?;
        let (ilb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = if case == 5 {
            // 3 inner Theta params (`roles_ext.rs:93`)
            b.create_region(
                RegionKind::ThetaBody,
                &[
                    ParamSpec::new(f_int()),
                    ParamSpec::new(f_arr(ZirType::Int)),
                    ParamSpec::new(f_int()),
                ],
            )?
        } else {
            b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
            )?
        };
        if case == 1 {
            // Inner acc_param non-structural escape (`roles_ext.rs:131`)
            let _ = b.emit_prim(itb, PrimOp::ArrayLen, &[itp[1]], f_int(), sp())?;
        }
        let ix = if case == 7 {
            // No ArrayGet in inner body (`roles_ext.rs:106`)
            itp[0]
        } else {
            b.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?
                .1
        };
        let inew = match case {
            8 => {
                b.emit_prim(
                    itb,
                    PrimOp::ArrayConcat,
                    &[itp[1], sub],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            }
            9 => {
                b.emit_prim(
                    itb,
                    PrimOp::ArrayPush,
                    &[sub, ix],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            }
            _ => {
                b.emit_prim(
                    itb,
                    PrimOp::ArrayPush,
                    &[itp[1], ix],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            }
        };
        let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ini) = b.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
        let ibound = if case == 6 { len } else { slen };
        let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[ini, ibound], f_bool(), sp())?;
        if case == 5 {
            b.set_region_results(itb, &[icont, ini, inew, itp[2]])?;
            let (_, ito) = b.emit_theta(
                ilb,
                itb,
                &[z, tp[1], z],
                &[f_int(), f_arr(ZirType::Int), f_int()],
                sp(),
            )?;
            b.set_region_results(ilb, &[ito[1]])?;
        } else {
            b.set_region_results(itb, &[icont, ini, inew])?;
            let i_start = if case == 4 { one_r } else { z };
            let (_, ito) = b.emit_theta(
                ilb,
                itb,
                &[i_start, tp[1]],
                &[f_int(), f_arr(ZirType::Int)],
                sp(),
            )?;
            b.set_region_results(ilb, &[ito[1]])?;
        }
        let cond_v = if case == 2 { ps[1] } else { shas };
        let (_, na) = b.emit_gamma(tb, cond_v, &[], &[ieb, ilb], &[f_arr(ZirType::Int)], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (fm_g, fm_v) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
        let (sn, sv) = emit_sum(&mut b, rid, fm_v[0], z)?;
        b.set_region_results(rid, &[sv])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![fm_g.0],
            vec![sn.0],
            0,
        )?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        if case <= 1 {
            assert!(matches!(
                res,
                Err(FuseCheckError::NonStructuralAccEscape { .. })
            ));
        } else {
            assert!(matches!(res, Err(FuseCheckError::ReplayMismatch { .. })));
        }
    }

    // 2. `roles_ext.rs:187, 196, 199` (`classify_merger_order`) + `roles.rs` fallbacks
    //    (`152-153, 159, 176, 196, 238, 252, 273, 279, 283, 343, 388`)
    for case in 0..12u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_map_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, tr) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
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
        // Non-order-preserving Reindex -> forces `check_order_compatible` on Merger consumers!
        let (rn, rv) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[0], klam],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[rv], f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (init_v, acc_f) = match case {
            0 => (z, f_int()),                 // Add(tp[1], tp[1]) -> `187`
            1 => (ps[1], f_int()),             // non-const init -> `199`
            2 => (ps[0], f_arr(ZirType::Int)), // ArrayPush(tp[1], x) mismatched types -> `196`
            3..=8 => (
                b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?
                    .1,
                f_arr(ZirType::Int),
            ),
            _ => (
                b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?.1,
                f_map_int(),
            ),
        };
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_v])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(acc_f.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[rv, tp[0]], f_int(), sp())?;
        let na = match case {
            0 => {
                b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[1]], f_int(), sp())?
                    .1
            }
            1 => b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?.1,
            2 => {
                b.emit_prim(
                    tb,
                    PrimOp::ArrayPush,
                    &[tp[1], x],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            }
            3 => {
                b.emit_prim(
                    tb,
                    PrimOp::ArrayPush,
                    &[ps[0], x],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            } // `roles.rs:152-153`
            4 => {
                // 3-branch Gamma -> `roles.rs:159`
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[tp[1]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[tp[1]])?;
                let (g2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g2, &[tp[1]])?;
                b.emit_gamma(tb, x, &[], &[g0, g1, g2], &[f_arr(ZirType::Int)], sp())?
                    .1[0]
            }
            5 => {
                b.emit_prim(
                    tb,
                    PrimOp::ArrayConcat,
                    &[tp[1], ps[0]],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            } // `roles.rs:176`
            6 => {
                // 2-branch Gamma with Int selector -> `roles.rs:196`
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[tp[1]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[tp[1]])?;
                b.emit_gamma(tb, x, &[], &[g0, g1], &[f_arr(ZirType::Int)], sp())?
                    .1[0]
            }
            7 => {
                // 2-branch Bool Gamma where neither branch returns tp[1] -> `roles.rs:238`
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[ps[0]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[ps[0]])?;
                b.emit_gamma(tb, tr, &[], &[g0, g1], &[f_arr(ZirType::Int)], sp())?
                    .1[0]
            }
            8 => {
                // 2-branch Bool Gamma: br0=tp[1], br1=ArrayConcat -> `roles.rs:252`
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[tp[1]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, cc) = b.emit_prim(
                    g1,
                    PrimOp::ArrayConcat,
                    &[tp[1], ps[0]],
                    f_arr(ZirType::Int),
                    sp(),
                )?;
                b.set_region_results(g1, &[cc])?;
                b.emit_gamma(tb, tr, &[], &[g0, g1], &[f_arr(ZirType::Int)], sp())?
                    .1[0]
            }
            9 => {
                b.emit_prim(tb, PrimOp::MapRemove, &[tp[1], x], f_map_int(), sp())?
                    .1
            } // `roles.rs:273`
            10 => {
                b.emit_prim(tb, PrimOp::MapSet, &[ps[2], x, x], f_map_int(), sp())?
                    .1
            } // `roles.rs:279`
            _ => {
                b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, x], f_map_int(), sp())?
                    .1
            } // `roles.rs:283, 343, 388` (VecMerger!)
        };
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), acc_f.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (cn, cv) = b.emit_gamma(rid, has, &[], &[eb, lb], &[acc_f], sp())?;
        b.set_region_results(rid, &[cv[0]])?;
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
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::from(-1),
                    offset: Int::zero(),
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let bk = if case == 11 {
            BuilderKind::VecMerger
        } else {
            BuilderKind::Merger
        };
        let st = step_for(&m, &m, &interner, bk, vec![rn.0], vec![cn.0], 0)?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::OrderViolation { .. })
        ));
    }
    Ok(())
}

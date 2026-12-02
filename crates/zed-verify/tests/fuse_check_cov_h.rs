#![forbid(unsafe_code)]
//! Deep integration coverage suite (part H) sealing the final per-file `>= 95.0%`
//! R/F/L threshold across `fuse_check.rs`, `analyze_loop.rs`, `roles_ext.rs`,
//! `guards.rs`, `compact.rs`, `prune.rs`, `audit.rs`, and `audit_hash.rs`.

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
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec,
    PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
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

#[test]
fn seals_fuse_check_analyze_loop_roles_ext_guards_compact_and_prune() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let strict = FuseCheckContext::strict();

    // 1. `fuse_check.rs:260` (`verify_fusion_step` on RC-imbalanced `before`)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lr, &[z])?; // uncaptured outer ref -> RcImbalance(after: false)
        let _ = b.emit_lambda(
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
        let (p1, m1) = emit_map(&mut b, rid, ps[0])?;
        let (c1, s1) = emit_sum(&mut b, rid, m1, z)?;
        b.set_region_results(rid, &[s1])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::RcImbalance { after: false, .. })
        ));
    }

    // 2. `analyze_loop.rs:76, 97, 121, 182` + `guards.rs:18, 52, 61, 136`
    for case in 0..8u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_bool()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (p1, m1) = emit_map(&mut b, rid, ps[0])?;
        if case == 7 {
            // `guards.rs:61` (`lambda_arity` on function param `ps[1]`, no producer!)
            let (dn, dv) = b.emit_prim(
                rid,
                PrimOp::Discard,
                &[m1, ps[1]],
                f_arr(ZirType::Int),
                sp(),
            )?;
            b.set_region_results(rid, &[dv])?;
            let mut m = b.finish();
            m.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            let st = step_for(
                &m,
                &m,
                &interner,
                BuilderKind::Appender,
                vec![p1.0],
                vec![dn.0],
                0,
            )?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::ReplayMismatch { .. })
            ));
            continue;
        }
        if case == 6 {
            // `guards.rs:136` (`NodeKind::Return` inside Reindex key_fn lambda)
            let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let _ = b.emit_return(kr, &[kp[0]], sp())?;
            b.set_region_results(kr, &[kp[0]])?;
            let (_, kl) = b.emit_lambda(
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
            let (rn, rv) = b.emit_prim(
                rid,
                PrimOp::Reindex,
                &[ps[0], kl],
                f_arr(ZirType::Int),
                sp(),
            )?;
            let (c1, s1) = emit_sum(&mut b, rid, rv, z)?;
            b.set_region_results(rid, &[s1])?;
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
            let st = step_for(
                &m,
                &m,
                &interner,
                BuilderKind::Merger,
                vec![rn.0],
                vec![c1.0],
                0,
            )?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::InvalidFusedNode { .. })
            ));
            continue;
        }
        let len = if case == 2 {
            ps[1] // `analyze_loop.rs:121`: func param len -> idx.producer(len)? None
        } else {
            b.emit_prim(rid, PrimOp::ArrayLen, &[m1], f_int(), sp())?.1
        };
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (init_v, acc_f) = if case == 3 {
            (
                b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?
                    .1,
                f_arr(ZirType::Int),
            )
        } else {
            (z, f_int())
        };
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_v])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(acc_f.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[m1, tp[0]], f_int(), sp())?;
        let na = match case {
            3 => {
                // `analyze_loop.rs:182`: nested Gamma branch result returns `tp[1]` inside Map!
                let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g0, &[tp[1]])?;
                let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(g1, &[tp[1]])?;
                let _ = b.emit_gamma(tb, ps[2], &[], &[g0, g1], &[f_arr(ZirType::Int)], sp())?;
                b.emit_prim(
                    tb,
                    PrimOp::ArrayPush,
                    &[tp[1], x],
                    f_arr(ZirType::Int),
                    sp(),
                )?
                .1
            }
            4 => {
                // `guards.rs:18`: non-atom Union([Int, Bool]) fact inside loop body!
                let uf = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Bool]));
                let _ = b.emit_prim(tb, PrimOp::Add, &[x, x], uf, sp())?;
                b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?.1
            }
            5 => {
                // `guards.rs:52`: ApplyTarget::Indirect calling Const `z` -> lambda_body_of None!
                let (_, iv) = b.emit_apply(tb, ApplyTarget::Indirect, &[z, x], &[f_int()], sp())?;
                b.emit_prim(tb, PrimOp::Add, &[tp[1], iv[0]], f_int(), sp())?
                    .1
            }
            _ => b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?.1,
        };
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let ni = if case == 0 {
            tp[0] // `analyze_loop.rs:76`: region param next_i
        } else {
            b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?
                .1
        };
        let cont = if case == 1 {
            ps[2] // `analyze_loop.rs:97`: func param cont
        } else {
            b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?.1
        };
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), acc_f.clone()], sp())?;
        b.set_region_results(lb, &[to[1]])?;
        let (cn, cv) = b.emit_gamma(rid, has, &[], &[eb, lb], &[acc_f], sp())?;
        b.set_region_results(rid, &[cv[0]])?;
        let m = b.finish();
        let bk = if case == 3 {
            BuilderKind::Appender
        } else {
            BuilderKind::Merger
        };
        let st = step_for(&m, &m, &interner, bk, vec![p1.0], vec![cn.0], 0)?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        match case {
            3 => assert!(matches!(
                res,
                Err(FuseCheckError::NonStructuralAccEscape { .. })
            )),
            4 => assert!(matches!(res, Err(FuseCheckError::InvalidFusedNode { .. }))),
            _ => assert!(matches!(res, Err(FuseCheckError::ReplayMismatch { .. }))),
        }
    }

    // 3. `roles_ext.rs:98, 109, 168`: FlatMap inner Sub step / inner acc param result,
    //    and Merger with `acc_nexts[0] = tp[1]` (no producer!)
    for case in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr(ZirType::Array(Box::new(
                ZirType::Int,
            ))))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        if case == 2 {
            // Reversing Reindex -> Merger with `results[2] = tp[1]` (`roles_ext.rs:168`)
            let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let (_, neg) = b.emit_prim(kr, PrimOp::Neg, &[kp[0]], f_int(), sp())?;
            b.set_region_results(kr, &[neg])?;
            let (_, kl) = b.emit_lambda(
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
            let (rn, rv) = b.emit_prim(
                rid,
                PrimOp::Reindex,
                &[ps[0], kl],
                f_arr(ZirType::Array(Box::new(ZirType::Int))),
                sp(),
            )?;
            let (_, rlen) = b.emit_prim(rid, PrimOp::ArrayLen, &[rv], f_int(), sp())?;
            let (_, rhas) = b.emit_prim(rid, PrimOp::Lt, &[z, rlen], f_bool(), sp())?;
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[z])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let _ = b.emit_prim(
                tb,
                PrimOp::ArrayGet,
                &[rv, tp[0]],
                f_arr(ZirType::Int),
                sp(),
            )?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, rlen], f_bool(), sp())?;
            b.set_region_results(tb, &[co, ni, tp[1]])?;
            let (_, to) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
            b.set_region_results(lb, &[to[1]])?;
            let (cn, cv) = b.emit_gamma(rid, rhas, &[], &[eb, lb], &[f_int()], sp())?;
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
            let st = step_for(
                &m,
                &m,
                &interner,
                BuilderKind::Merger,
                vec![rn.0],
                vec![cn.0],
                0,
            )?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::OrderViolation { .. })
            ));
            continue;
        }
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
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
        let (ieb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ieb, &[tp[1]])?;
        let (ilb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (itb, itp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, ix) = b.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?;
        let inew = if case == 1 {
            itp[1] // `roles_ext.rs:109`: no producer for ireg.results[2]
        } else {
            b.emit_prim(
                itb,
                PrimOp::ArrayPush,
                &[itp[1], ix],
                f_arr(ZirType::Int),
                sp(),
            )?
            .1
        };
        let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ini) = b.emit_prim(
            itb,
            if case == 0 { PrimOp::Sub } else { PrimOp::Add }, // `roles_ext.rs:98`
            &[itp[0], ione],
            f_int(),
            sp(),
        )?;
        let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[ini, slen], f_bool(), sp())?;
        b.set_region_results(itb, &[icont, ini, inew])?;
        let (_, ito) =
            b.emit_theta(ilb, itb, &[z, tp[1]], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(ilb, &[ito[1]])?;
        let (_, na) = b.emit_gamma(tb, shas, &[], &[ieb, ilb], &[f_arr(ZirType::Int)], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[co, ni, na[0]])?;
        let (_, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(lb, &[to[1]])?;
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
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 4. `compact.rs:367, 369, 378-379` (dead kp.source & dead DynamicKey on live values via bare Theta horizontal!)
    //    + `prune.rs:216` (non-prunable `ArrayGet` orphaned when vertical producer dies!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_pos_int(), sp())?;
        let emit_bare =
            |b: &mut ModuleBuilder| -> Result<(NodeId, ValueId, ValueId), Box<dyn Error>> {
                let (tb, tp) = b.create_region(
                    RegionKind::ThetaBody,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?;
                let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
                let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
                let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                let (_, co) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
                b.set_region_results(tb, &[co, ni, na])?;
                let (tn, to) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
                Ok((tn, to[0], to[1]))
            };
        let (t1, t1_i, t1_s) = emit_bare(&mut b)?;
        let (t2, _, t2_s) = emit_bare(&mut b)?;
        let (_, live_a) = b.emit_const(rid, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        let (_, live_b) = b.emit_const(rid, ConstVal::Int(Int::from(11)), f_int(), sp())?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[t1_s, t2_s], f_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[s, live_a], f_int(), sp())?;
        let (_, s3) = b.emit_prim(rid, PrimOp::Add, &[s2, live_b], f_int(), sp())?;
        b.set_region_results(rid, &[s3])?;
        let mut m = b.finish();
        // `t1_i` is dead & unsubstituted -> hits `compact.rs:367` (dead source), `369` (source: None), `378-379` (dead DynamicKey)!
        m.keypaths.push(ValueKeyPath::derived(
            live_a,
            t1_i,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0)]),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath {
            value: live_b,
            source: None,
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(t1_i)]),
            origin: OriginDescriptor::synthetic(),
        });
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![t1.0],
            vec![t2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
    }
    {
        // `prune.rs:219`: non-prunable `Apply` captured ONLY by a dead Identity Reindex `key_fn`!
        let h_sym = interner.intern("id_helper");
        let mut b = ModuleBuilder::new();
        let (hfid, hrid, hps) = b.begin_function(h_sym, &[ParamSpec::new(f_int())], false, sp())?;
        b.set_region_results(hrid, &[hps[0]])?;
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cap) = b.emit_apply(rid, ApplyTarget::Direct(hfid), &[z], &[f_int()], sp())?;
        let (kr, kp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, ka) = b.emit_prim(kr, PrimOp::Add, &[kp[0], kp[1]], f_int(), sp())?;
        b.set_region_results(kr, &[ka])?;
        let (_, kl) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[cap[0]],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, rv) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[0], kl],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (c1, sv) = emit_sum(&mut b, rid, rv, z)?;
        b.set_region_results(rid, &[sv])?;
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
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![rn.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
    }
    Ok(())
}

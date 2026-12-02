#![forbid(unsafe_code)]
//! Deep integration coverage suite (part I) sealing the final per-file `>= 95.0%`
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
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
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
fn seals_audit_and_audit_hash_final_branches() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let u = interner.intern("uninvolved");
    let strict = FuseCheckContext::strict();

    // 1. `audit.rs:207` (nested fused loops inside Gamma branch -> `compute_touched_funcs` parent walk)
    //    + `audit.rs:247` (batched 2 fused Thetas where 2nd Theta has forged Unique!)
    //    + `audit_hash.rs:122` (!matched_any && replayed_hash != after_hash -> Ok(()), hits ReplayMismatch!)
    {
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
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[z])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (p1, m1) = emit_map(&mut b, g1, ps[0])?;
        let (c1, s1) = emit_sum(&mut b, g1, m1, z)?;
        let (p2, m2) = emit_map(&mut b, g1, ps[0])?;
        let (c2, s2) = emit_sum(&mut b, g1, m2, z)?;
        let (_, s12) = b.emit_prim(g1, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(g1, &[s12])?;
        let (_, gv) = b.emit_gamma(rid, ps[1], &[], &[g0, g1], &[f_int()], sp())?;
        b.set_region_results(rid, &[gv[0]])?;
        let before = b.finish();

        // Build `after` in exact BFS node order matching compacted `replayed.module`
        // so the 2nd batched fused Theta hits `audit.rs:247` (`ForgedUniqueAlias`)!
        let build_after = |forge_second: bool,
                           tamper_body: bool|
         -> Result<(ZirModule, NodeId), Box<dyn Error>> {
            let mut a = ModuleBuilder::new();
            let (fid, rid, ps) = a.begin_function(
                f,
                &[
                    ParamSpec::new(f_arr(ZirType::Int)),
                    ParamSpec::new(f_bool()),
                ],
                true,
                sp(),
            )?;
            a.set_entry(fid);
            let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (g0, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (g1, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (_, gv) = a.emit_gamma(rid, ps[1], &[], &[g0, g1], &[f_int()], sp())?;
            a.set_region_results(rid, &[gv[0]])?;
            a.set_region_results(g0, &[z])?;
            let (_, len1) = a.emit_prim(g1, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, z1) = a.emit_const(g1, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has1) = a.emit_prim(g1, PrimOp::Lt, &[z1, len1], f_bool(), sp())?;
            let (eb1, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (lb1, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (_, go1) = a.emit_gamma(g1, has1, &[], &[eb1, lb1], &[f_int()], sp())?;
            let (_, len2) = a.emit_prim(g1, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, z2) = a.emit_const(g1, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has2) = a.emit_prim(g1, PrimOp::Lt, &[z2, len2], f_bool(), sp())?;
            let (eb2, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (lb2, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (_, go2) = a.emit_gamma(g1, has2, &[], &[eb2, lb2], &[f_int()], sp())?;
            let (_, s12) = a.emit_prim(g1, PrimOp::Add, &[go1[0], go2[0]], f_int(), sp())?;
            a.set_region_results(g1, &[s12])?;
            a.set_region_results(eb1, &[z])?;
            let (tb1, tp1) = a.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (tn1, to1) = a.emit_theta(lb1, tb1, &[z1, z], &[f_int(), f_int()], sp())?;
            a.set_region_results(lb1, &[to1[1]])?;
            a.set_region_results(eb2, &[z])?;
            let mut acc2_f = f_int();
            if forge_second {
                acc2_f.alias = AliasClass::Unique;
            }
            let (tb2, tp2) = a.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(acc2_f)],
            )?;
            let (_, to2) = a.emit_theta(lb2, tb2, &[z2, z], &[f_int(), f_int()], sp())?;
            a.set_region_results(lb2, &[to2[1]])?;
            for (tb, tp, len, sub_op) in [(tb1, tp1, len1, tamper_body), (tb2, tp2, len2, false)] {
                let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
                let (_, na) = a.emit_prim(
                    tb,
                    if sub_op { PrimOp::Sub } else { PrimOp::Add },
                    &[tp[1], x],
                    f_int(),
                    sp(),
                )?;
                let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
                let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
                a.set_region_results(tb, &[co, ni, na])?;
            }
            Ok((a.finish(), tn1))
        };
        let (a_forge, tn1) = build_after(true, false)?;
        let st_f = step_for(
            &before,
            &a_forge,
            &interner,
            BuilderKind::Merger,
            vec![p1.0, p2.0],
            vec![c1.0, c2.0],
            tn1.0,
        )?;
        let res_f = verify_fusion_step(&before, &a_forge, &st_f, &interner, &strict);
        assert!(
            matches!(res_f, Err(FuseCheckError::ForgedUniqueAlias { .. })),
            "cov_i forge got {res_f:?}"
        );
        let (a_tamp, tn1_t) = build_after(false, true)?;
        let st_t = step_for(
            &before,
            &a_tamp,
            &interner,
            BuilderKind::Merger,
            vec![p1.0, p2.0],
            vec![c1.0, c2.0],
            tn1_t.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &a_tamp, &st_t, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 2. `audit.rs:361-362`: Entry-10 XOR swizzle where `after` keeps `BitXor` but tampers a constant
    //    -> `check_non_affine_tampering` returns `Ok(())` and hits `ReplayMismatch`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, mask) = b.emit_const(kr, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, xk) = b.emit_prim(kr, PrimOp::BitXor, &[kp[0], mask], f_int(), sp())?;
        b.set_region_results(kr, &[xk])?;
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
        let (cn, sv) = emit_sum(&mut b, rid, rv, z)?;
        b.set_region_results(rid, &[sv])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::BitSwizzleAffine,
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::BitSwizzle {
                    width_bits: 8,
                    basis_masks: vec![2, 1, 4, 8, 16, 32, 64, 128],
                    inverse_masks: vec![2, 1, 4, 8, 16, 32, 64, 128],
                    outer_affine: None,
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        // Build tampered `after` that STILL has `BitXor` inside its `Theta` body!
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) =
            a.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        a.set_entry(fid);
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[z])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, bad_m) = a.emit_const(tb, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        let (_, bx) = a.emit_prim(tb, PrimOp::BitXor, &[x, bad_m], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], bx], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[co, ni, na])?;
        let (tn, to) = a.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb, &[to[1]])?;
        let (_, go) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        a.set_region_results(rid, &[go[0]])?;
        let after = a.finish();
        let st = step_for(
            &before,
            &after,
            &interner,
            BuilderKind::Merger,
            vec![rn.0],
            vec![cn.0],
            tn.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &after, &st, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 3. `audit_hash.rs:268, 272, 297, 354, 377, 483`: uninvolved structural diff matrix
    for case in 0..5u8 {
        let build_u =
            |tampered: bool| -> Result<(ZirModule, NodeId, NodeId, NodeId), Box<dyn Error>> {
                let mut b = ModuleBuilder::new();
                let (fid, rid, ps) =
                    b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
                b.set_entry(fid);
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let (p1, m1) = emit_map(&mut b, rid, ps[0])?;
                let (c1, s1) = emit_sum(&mut b, rid, m1, z)?;
                b.set_region_results(rid, &[s1])?;
                let (_, ur, ups) = b.begin_function(
                    u,
                    &[
                        ParamSpec::new(f_int()),
                        ParamSpec::new(f_arr(ZirType::Int)),
                        ParamSpec::new(f_bool()),
                    ],
                    false,
                    sp(),
                )?;
                let (_, uz) = b.emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let mut u_remap = None;
                let u_res = match case {
                    0 => {
                        // `268` b_ins.len() != a_ins.len(): ArrayMake(&[]) vs ArrayMake(&[uz])
                        let arr = if tampered {
                            b.emit_prim(ur, PrimOp::ArrayMake, &[uz], f_arr(ZirType::Int), sp())?
                                .1
                        } else {
                            b.emit_prim(ur, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?
                                .1
                        };
                        b.emit_prim(ur, PrimOp::ArrayLen, &[arr], f_int(), sp())?.1
                    }
                    1 => {
                        // `272` b_outs.len() != a_outs.len(): Gamma 1-out vs 2-out
                        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                        if tampered {
                            b.set_region_results(g0, &[ups[0], uz])?;
                            b.set_region_results(g1, &[uz, ups[0]])?;
                            b.emit_gamma(ur, ups[2], &[], &[g0, g1], &[f_int(), f_int()], sp())?
                                .1[0]
                        } else {
                            b.set_region_results(g0, &[ups[0]])?;
                            b.set_region_results(g1, &[uz])?;
                            b.emit_gamma(ur, ups[2], &[], &[g0, g1], &[f_int()], sp())?
                                .1[0]
                        }
                    }
                    2 => {
                        // `354` br.nodes.len() != ar.nodes.len() + `377` Return + `483` AliasClass::Region(ur)
                        let mut rf = f_int();
                        rf.alias = AliasClass::Region(ur);
                        let (_, r1) =
                            b.emit_prim(ur, PrimOp::Add, &[ups[0], uz], rf.clone(), sp())?;
                        let out = if tampered {
                            b.emit_prim(ur, PrimOp::Add, &[r1, uz], rf, sp())?.1
                        } else {
                            r1
                        };
                        let _ = b.emit_return(ur, &[out], sp())?;
                        out
                    }
                    3 => {
                        // `297` `(Some(_), None)` remaps match: Discard (has remap) vs ArrayConcat (no remap)
                        let (pr, _) =
                            b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                        let (_, tr) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
                        b.set_region_results(pr, &[tr])?;
                        let (_, pl) = b.emit_lambda(
                            ur,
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
                        let arr = if tampered {
                            b.emit_prim(
                                ur,
                                PrimOp::ArrayConcat,
                                &[ups[1], ups[1]],
                                f_arr(ZirType::Int),
                                sp(),
                            )?
                            .1
                        } else {
                            let (dn, dv) = b.emit_prim(
                                ur,
                                PrimOp::Discard,
                                &[ups[1], pl],
                                f_arr(ZirType::Int),
                                sp(),
                            )?;
                            u_remap = Some(NodeRemapInfo {
                                node: dn,
                                op: ZirRemapOp::Discard { top_down: false },
                                cert: None,
                                lineage: LineageTransform::Preserve,
                                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                                may_collide: false,
                            });
                            dv
                        };
                        b.emit_prim(ur, PrimOp::ArrayLen, &[arr], f_int(), sp())?.1
                    }
                    _ => {
                        // `483` AliasClass::Region(ur) identical on untouched path, differing on return
                        let mut rf = f_int();
                        rf.alias = AliasClass::Region(ur);
                        let (_, r1) = b.emit_prim(ur, PrimOp::Add, &[ups[0], uz], rf, sp())?;
                        let (_, r2) = b.emit_prim(ur, PrimOp::Sub, &[ups[0], uz], f_int(), sp())?;
                        let out = if tampered { r2 } else { r1 };
                        let _ = b.emit_return(ur, &[out], sp())?;
                        out
                    }
                };
                b.set_region_results(ur, &[u_res])?;
                let mut m = b.finish();
                if let Some(info) = u_remap {
                    m.remaps.push(info);
                }
                let tn = m
                    .nodes
                    .iter_enumerated()
                    .find_map(|(n, nd)| matches!(nd.kind, NodeKind::Theta { .. }).then_some(n))
                    .ok_or("missing theta")?;
                Ok((m, p1, c1, tn))
            };
        let (bm, p1, c1, tn) = build_u(false)?;
        let (am, _, _, _) = build_u(true)?;
        let st = step_for(
            &bm,
            &am,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&bm, &am, &st, &interner, &strict),
            Err(FuseCheckError::UninvolvedTampering { .. })
        ));
    }
    Ok(())
}

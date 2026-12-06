//! Coverage tests exercising `NodeKind::ParBool` across `zed-verify` purity tables:
//! - `law_replay::purity_cache` (`DiscardIdentityFusion` replay with `ParBool` predicates)
//! - `fuse_check::purity_cache` (`verify_fusion_step` over a `Map` stage containing `ParBool`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, FuseCheckContext, FusionCert, LawReplayContext, LawReplayError,
    RewriteStep, StepJustification, replay_law_step, verify_fusion_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirRemapOp, ZirType,
    alpha_hash_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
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

fn emit_par_bool_pred_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: ParBoolOp,
    full_scan: bool,
    bound: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (br0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(bound)), f_int(), sp())?;
    let (_, cmp0) = b.emit_prim(br0, PrimOp::Gt, &[ps[0], c0], f_bool(), sp())?;
    b.set_region_results(br0, &[cmp0])?;

    let (br1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c1) = b.emit_const(br1, ConstVal::Int(Int::from(bound + 10)), f_int(), sp())?;
    let (_, cmp1) = b.emit_prim(br1, PrimOp::Lt, &[ps[0], c1], f_bool(), sp())?;
    b.set_region_results(br1, &[cmp1])?;

    let (_, pb) = b.emit_par_bool(body, op, full_scan, &[], &[br0, br1], f_bool(), sp())?;
    b.set_region_results(body, &[pb])?;
    let (_, lam) = b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    Ok(lam)
}

#[test]
fn law_replay_and_fuse_check_purity_caches_handle_par_bool() -> TestRes {
    let mut interner = Interner::new();

    // 1. `law_replay::purity_cache`: replay `DiscardIdentityFusion` on `ParBool` predicates.
    let mut b_law = ModuleBuilder::new();
    let (f_law, r_law, p_law) = b_law.begin_function(
        interner.intern("replay_pb"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b_law.set_entry(f_law);
    let pred1 = emit_par_bool_pred_lambda(&mut b_law, r_law, ParBoolOp::And, false, 0)?;
    let pred2 = emit_par_bool_pred_lambda(&mut b_law, r_law, ParBoolOp::Or, true, 5)?;
    let (d1_n, d1_v) = b_law.emit_prim(
        r_law,
        PrimOp::Discard,
        &[p_law[0], pred1],
        f_map_int(),
        sp(),
    )?;
    let (d2_n, d2_v) =
        b_law.emit_prim(r_law, PrimOp::Discard, &[d1_v, pred2], f_map_int(), sp())?;
    b_law.set_region_results(r_law, &[d2_v])?;
    let mut m_law = b_law.finish();
    for nid in [d1_n, d2_n] {
        m_law.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    validate_module(&m_law)?;
    let h_law = alpha_hash_module(&m_law, &interner)?;
    let mut matched = vec![d1_n.0, d2_n.0];
    matched.sort_unstable();
    let step = RewriteStep {
        before: h_law,
        after: h_law,
        matched,
        justification: StepJustification::Law {
            law: AlgebraLawId::DiscardIdentityFusion,
            side: None,
        },
    };
    let replay_res = replay_law_step(
        &m_law,
        &m_law,
        &step,
        &interner,
        &LawReplayContext::strict(),
    );
    assert_eq!(
        replay_res,
        Err(LawReplayError::ReplayHashMismatch {
            step: 0,
            law: AlgebraLawId::DiscardIdentityFusion,
        })
    );

    // 1b. Impure `ParBool` predicate containing `BoxAllocZeroed` hits `law_replay::purity_cache`
    //     non-pure prim and loop-dirty flag paths (`SideConditionFailed`).
    let mut b_imp = ModuleBuilder::new();
    let (f_imp, r_imp, p_imp) = b_imp.begin_function(
        interner.intern("replay_pb_impure"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b_imp.set_entry(f_imp);
    let imp_pred = {
        let (body, ps) = b_imp.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (br0, _) = b_imp.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, _alloc) =
            b_imp.emit_prim(br0, PrimOp::BoxAllocZeroed, &[ps[0], ps[0]], f_int(), sp())?;
        let (_, t0) = b_imp.emit_const(br0, ConstVal::Bool(true), f_bool(), sp())?;
        b_imp.set_region_results(br0, &[t0])?;
        let (br1, _) = b_imp.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, t1) = b_imp.emit_const(br1, ConstVal::Bool(true), f_bool(), sp())?;
        b_imp.set_region_results(br1, &[t1])?;
        let (_, pb) = b_imp.emit_par_bool(
            body,
            ParBoolOp::And,
            false,
            &[],
            &[br0, br1],
            f_bool(),
            sp(),
        )?;
        b_imp.set_region_results(body, &[pb])?;
        b_imp
            .emit_lambda(
                r_imp,
                body,
                1,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Bool],
                }),
                sp(),
            )?
            .1
    };
    let (di1, dv1) = b_imp.emit_prim(
        r_imp,
        PrimOp::Discard,
        &[p_imp[0], imp_pred],
        f_map_int(),
        sp(),
    )?;
    let (di2, dv2) =
        b_imp.emit_prim(r_imp, PrimOp::Discard, &[dv1, imp_pred], f_map_int(), sp())?;
    b_imp.set_region_results(r_imp, &[dv2])?;
    let mut m_imp = b_imp.finish();
    for nid in [di1, di2] {
        m_imp.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    validate_module(&m_imp)?;
    let h_imp = alpha_hash_module(&m_imp, &interner)?;
    let mut imp_matched = vec![di1.0, di2.0];
    imp_matched.sort_unstable();
    let imp_step = RewriteStep {
        before: h_imp,
        after: h_imp,
        matched: imp_matched,
        justification: StepJustification::Law {
            law: AlgebraLawId::DiscardIdentityFusion,
            side: None,
        },
    };
    let imp_res = replay_law_step(
        &m_imp,
        &m_imp,
        &imp_step,
        &interner,
        &LawReplayContext::strict(),
    );
    assert!(matches!(
        imp_res,
        Err(LawReplayError::SideConditionFailed { .. })
    ));

    // 2. `fuse_check::purity_cache`: build a valid `Map -> Sum` pipeline where the `Map` loop
    //    body evaluates a pure `NodeKind::ParBool` node and invoke `verify_fusion_step` with a
    //    distinct fused target module so both `node_pure_total_with_tables` and
    //    `node_plain_fuse_safe` traverse `ParBool` branches.
    let (m_fuse, map_gn, sum_gn) = build_par_bool_map_sum(&mut interner)?;
    let (m_after, fused_gn) = build_fused_dummy(&mut interner)?;
    validate_module(&m_fuse)?;
    validate_module(&m_after)?;
    let h_before = alpha_hash_module(&m_fuse, &interner)?;
    let h_after = alpha_hash_module(&m_after, &interner)?;
    let mut fuse_matched = vec![map_gn.0, sum_gn.0];
    fuse_matched.sort_unstable();
    let fuse_step = RewriteStep {
        before: h_before,
        after: h_after,
        matched: fuse_matched,
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![map_gn.0],
            consumers: vec![sum_gn.0],
            fused: fused_gn.0,
        }),
    };
    let fuse_res = verify_fusion_step(
        &m_fuse,
        &m_after,
        &fuse_step,
        &interner,
        &FuseCheckContext::strict(),
    );
    assert!(
        matches!(
            fuse_res,
            Err(zed_verify::FuseCheckError::ReplayMismatch { .. })
                | Err(zed_verify::FuseCheckError::InvalidFusedNode { .. })
        ),
        "unexpected fuse_res: {fuse_res:?}"
    );
    Ok(())
}

fn build_fused_dummy(
    interner: &mut Interner,
) -> Result<(zed_zir::ZirModule, NodeId), zed_zir::ZirError> {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("fuse_pb"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (tn, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    b.set_region_results(rid, &[gouts[0]])?;
    Ok((b.finish(), tn))
}

fn build_par_bool_map_sum(
    interner: &mut Interner,
) -> Result<(zed_zir::ZirModule, NodeId, NodeId), zed_zir::ZirError> {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("fuse_pb"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    // Emit pure `NodeKind::ParBool` directly in `rid` (before any fallible op) so
    // `VerifyPurityCache::build` traverses `ParBool` in both `node_pure_total_with_tables`
    // and `node_plain_fuse_safe`.
    let (pbr0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, g0) = b.emit_prim(pbr0, PrimOp::Gt, &[len, z], f_bool(), sp())?;
    b.set_region_results(pbr0, &[g0])?;
    let (pbr1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c1) = b.emit_const(pbr1, ConstVal::Int(Int::from(100)), f_int(), sp())?;
    let (_, l1) = b.emit_prim(pbr1, PrimOp::Lt, &[len, c1], f_bool(), sp())?;
    b.set_region_results(pbr1, &[l1])?;
    let (_, _pb) = b.emit_par_bool(
        rid,
        ParBoolOp::And,
        false,
        &[],
        &[pbr0, pbr1],
        f_bool(),
        sp(),
    )?;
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
    let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, pu])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (map_gn, map_outs) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;

    // Sum consumer over `map_outs[0]`.
    let (_, slen) = b.emit_prim(rid, PrimOp::ArrayLen, &[map_outs[0]], f_int(), sp())?;
    let (_, shas) = b.emit_prim(rid, PrimOp::Lt, &[z, slen], f_bool(), sp())?;
    let (seb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(seb, &[z])?;
    let (slb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (stb, stp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, sx) = b.emit_prim(stb, PrimOp::ArrayGet, &[map_outs[0], stp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(stb, PrimOp::Add, &[stp[1], sx], f_int(), sp())?;
    let (_, sone) = b.emit_const(stb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, sni) = b.emit_prim(stb, PrimOp::Add, &[stp[0], sone], f_int(), sp())?;
    let (_, scont) = b.emit_prim(stb, PrimOp::Lt, &[sni, slen], f_bool(), sp())?;
    b.set_region_results(stb, &[scont, sni, na])?;
    let (_, stouts) = b.emit_theta(slb, stb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(slb, &[stouts[1]])?;
    let (sum_gn, sum_outs) = b.emit_gamma(rid, shas, &[], &[seb, slb], &[f_int()], sp())?;
    b.set_region_results(rid, &[sum_outs[0]])?;
    Ok((b.finish(), map_gn, sum_gn))
}

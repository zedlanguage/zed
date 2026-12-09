//! Non-vacuous `zed-verify` regression tests for:
//! - `R3-21`: Laws 6 (`DisjointUnionDistribution`), 9 (`FoldDisjointUnion`),
//!   12 (`FixUnfolding`), and 22 (`PredicatePushdown`) `AliasClass::Unique -> Shared`
//!   downgrades (honest `Shared` after accepted; forged `Unique` after rejected),
//!   plus `VecMerger` `acc`-escape rejection (`NonStructuralAccEscape`).
//! - `R3-02`: Forged `[1, 1]` `EdgeFact` interval on `Const(0)` and
//!   `ArrayLen(ArrayMake([]))` rejected in `verify_fusion_cert` (bare unguarded
//!   `Theta` `ReplayMismatch` + impure `Div` `ImpureBarrier`) and `replay_law_cert`
//!   (`DeadPruning` `SideConditionFailed`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, LawReplayContext,
    RewriteStep, StepJustification, VerifyCert, replay_law_cert, verify_fusion_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
fn f_unique(mut fact: EdgeFact) -> EdgeFact {
    fact.alias = AliasClass::Unique;
    fact
}
fn f_shared(mut fact: EdgeFact) -> EdgeFact {
    fact.alias = AliasClass::Shared;
    fact
}
fn f_alias(fact: EdgeFact, unique: bool) -> EdgeFact {
    if unique {
        f_unique(fact)
    } else {
        f_shared(fact)
    }
}
fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn make_law_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    mut matched: Vec<u32>,
    law: AlgebraLawId,
) -> Result<VerifyCert, Box<dyn Error>> {
    matched.sort_unstable();
    let hb = alpha_hash_module(before, interner)?;
    let ha = alpha_hash_module(after, interner)?;
    assert_ne!(hb, ha, "test before/after hashes must be distinct");
    Ok(VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb,
            after: ha,
            matched,
            justification: StepJustification::Law { law, side: None },
        }],
    })
}

fn emit_affine_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    offset: i64,
    unique: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    Ok(
        b.emit_lambda(rid, lr, 1, 1, &[], f_alias(fact, unique), sp())?
            .1,
    )
}

/// Root of the Law 6 case: an affine `Reindex` shifts positions, so it does
/// not distribute over `ArrayConcat`; a value-only `Discard` predicate does.
#[derive(Clone, Copy)]
enum Law6Root {
    AffineReindex,
    PositiveDiscard,
}

/// Emits the root's function value: `x -> x + 1` or `x -> x > 0`.
fn emit_law6_fn(
    b: &mut ModuleBuilder,
    rid: RegionId,
    root: Law6Root,
    unique: bool,
) -> Result<ValueId, Box<dyn Error>> {
    if let Law6Root::AffineReindex = root {
        return emit_affine_lambda(b, rid, 1, unique);
    }
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, PrimOp::Gt, &[lp[0], c], f_bool(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Bool],
    });
    Ok(
        b.emit_lambda(rid, lr, 1, 1, &[], f_alias(fact, unique), sp())?
            .1,
    )
}

/// Emits `root(src, fn_val)` and records its remap.
fn emit_law6_root(
    m: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    fn_val: ValueId,
    root: Law6Root,
) -> Result<(zed_zir::NodeId, ValueId), Box<dyn Error>> {
    let op = match root {
        Law6Root::AffineReindex => PrimOp::Reindex,
        Law6Root::PositiveDiscard => PrimOp::Discard,
    };
    Ok(m.emit_prim(rid, op, &[src, fn_val], f_arr_int(), sp())?)
}

fn law6_remap(node: zed_zir::NodeId, root: Law6Root, interner: &Interner) -> NodeRemapInfo {
    let (op, cert) = match root {
        Law6Root::AffineReindex => (
            ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            Some(affine_cert(interner, 1, 1)),
        ),
        Law6Root::PositiveDiscard => (ZirRemapOp::Discard { top_down: false }, None),
    };
    NodeRemapInfo {
        node,
        op,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    }
}

/// Replays a Law 6 certificate from `concat(a, b)` with a shared extra use to
/// `concat(root(a), root(b))`, once with honest `Shared` after-facts and once
/// with forged `Unique` ones.
fn law6_replays(
    interner: &Interner,
    f: zed_intern::SymId,
    ctx: &LawReplayContext,
    root: Law6Root,
) -> Result<[Result<(), zed_verify::LawReplayError>; 2], Box<dyn Error>> {
    let mut bb = ModuleBuilder::new();
    let unique_arr = ParamSpec::new(f_unique(f_arr_int()));
    let (bf, br, bps) = bb.begin_function(f, &[unique_arr.clone(), unique_arr], true, sp())?;
    bb.set_entry(bf);
    let (un, u) = bb.emit_prim(
        br,
        PrimOp::ArrayConcat,
        &[bps[0], bps[1]],
        f_arr_int(),
        sp(),
    )?;
    let (_, el) = bb.emit_prim(br, PrimOp::ArrayLen, &[u], f_int(), sp())?;
    let lam = emit_law6_fn(&mut bb, br, root, true)?;
    let (rn, r) = emit_law6_root(&mut bb, br, u, lam, root)?;
    let (_, rl) = bb.emit_prim(br, PrimOp::ArrayLen, &[r], f_int(), sp())?;
    let (_, sum) = bb.emit_prim(br, PrimOp::Add, &[el, rl], f_int(), sp())?;
    bb.set_region_results(br, &[sum])?;
    let mut before = bb.finish();
    before.remaps.push(law6_remap(rn, root, interner));

    let build_after = |keep_unique: bool| -> Result<ZirModule, Box<dyn Error>> {
        let mut ab = ModuleBuilder::new();
        let arr = ParamSpec::new(f_alias(f_arr_int(), keep_unique));
        let (af, ar, aps) = ab.begin_function(f, &[arr.clone(), arr], true, sp())?;
        ab.set_entry(af);
        let (_, au) = ab.emit_prim(
            ar,
            PrimOp::ArrayConcat,
            &[aps[0], aps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, ael) = ab.emit_prim(ar, PrimOp::ArrayLen, &[au], f_int(), sp())?;
        let alam = emit_law6_fn(&mut ab, ar, root, keep_unique)?;
        let (ra_n, ra) = emit_law6_root(&mut ab, ar, aps[0], alam, root)?;
        let (rb_n, rb) = emit_law6_root(&mut ab, ar, aps[1], alam, root)?;
        let (_, merged) = ab.emit_prim(ar, PrimOp::ArrayConcat, &[ra, rb], f_arr_int(), sp())?;
        let (_, arl) = ab.emit_prim(ar, PrimOp::ArrayLen, &[merged], f_int(), sp())?;
        let (_, asum) = ab.emit_prim(ar, PrimOp::Add, &[ael, arl], f_int(), sp())?;
        ab.set_region_results(ar, &[asum])?;
        let mut am = ab.finish();
        for node in [ra_n, rb_n] {
            am.remaps.push(law6_remap(node, root, interner));
        }
        Ok(am)
    };
    let mut out = Vec::new();
    for keep_unique in [false, true] {
        let after = build_after(keep_unique)?;
        let law = AlgebraLawId::DisjointUnionDistribution;
        let cert = make_law_cert(&before, &after, interner, vec![un.0, rn.0], law)?;
        out.push(replay_law_cert(&before, &after, &cert, interner, ctx).map(|_| ()));
    }
    Ok(out.try_into().map_err(|_| "two replays")?)
}

#[test]
fn r3_21_verify_laws_6_9_12_22_unique_downgrade_honest_ok_and_forged_unique_err() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_r3_21");
    let ctx = LawReplayContext::strict();

    // (a) Law 6 (`DisjointUnionDistribution`): duplicated lambda & inputs downgraded to Shared.
    let [honest, forged] = law6_replays(&interner, f, &ctx, Law6Root::PositiveDiscard)?;
    honest?;
    assert!(
        forged.is_err(),
        "Law 6 forged Unique after must be rejected"
    );
    // An affine reindex over a concatenation is position-dependent: replay
    // rejects even the honest certificate.
    let [honest, _] = law6_replays(&interner, f, &ctx, Law6Root::AffineReindex)?;
    assert!(
        matches!(
            honest,
            Err(zed_verify::LawReplayError::SideConditionFailed { .. })
        ),
        "{honest:?}"
    );

    // (b) Law 9 (`FoldDisjointUnion`): canonical Gamma+Theta array fold downgrades Unique init/inputs to Shared.
    {
        let emit_gt = |b: &mut ModuleBuilder,
                       rid: RegionId,
                       arr: ValueId,
                       z_v: ValueId|
         -> Result<(zed_zir::NodeId, ValueId), Box<dyn Error>> {
            let (_, lv) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
            let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, lv], f_bool(), sp())?;
            let (be, pe) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            )?;
            b.set_region_results(be, &[pe[1]])?;
            let (bl, pl) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            )?;
            let (_, ll) = b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
            let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_int(), sp())?;
            let (_, ac) = b.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
            let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
            let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool(), sp())?;
            b.set_region_results(tb, &[tc, i1, ac])?;
            let (_, to) = b.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), f_int()], sp())?;
            b.set_region_results(bl, &[to[1]])?;
            let (gn, go) = b.emit_gamma(rid, cond, &[arr, z_v], &[be, bl], &[f_int()], sp())?;
            Ok((gn, go[0]))
        };
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(
            f,
            &[
                ParamSpec::new(f_unique(f_arr_int())),
                ParamSpec::new(f_unique(f_arr_int())),
            ],
            true,
            sp(),
        )?;
        bb.set_entry(bf);
        let (un, u) = bb.emit_prim(
            br,
            PrimOp::ArrayConcat,
            &[bps[0], bps[1]],
            f_arr_int(),
            sp(),
        )?;
        let (_, el) = bb.emit_prim(br, PrimOp::ArrayLen, &[u], f_int(), sp())?;
        let (_, c0) = bb.emit_const(br, ConstVal::Int(Int::zero()), f_unique(f_int()), sp())?;
        let (gn, folded) = emit_gt(&mut bb, br, u, c0)?;
        let (_, sum) = bb.emit_prim(br, PrimOp::Add, &[el, folded], f_int(), sp())?;
        bb.set_region_results(br, &[sum])?;
        let before = bb.finish();

        let build_after = |keep_unique: bool| -> Result<ZirModule, Box<dyn Error>> {
            let mut ab = ModuleBuilder::new();
            let (af, ar, aps) = ab.begin_function(
                f,
                &[
                    ParamSpec::new(f_alias(f_arr_int(), keep_unique)),
                    ParamSpec::new(f_alias(f_arr_int(), keep_unique)),
                ],
                true,
                sp(),
            )?;
            ab.set_entry(af);
            let (_, au) = ab.emit_prim(
                ar,
                PrimOp::ArrayConcat,
                &[aps[0], aps[1]],
                f_arr_int(),
                sp(),
            )?;
            let (_, ael) = ab.emit_prim(ar, PrimOp::ArrayLen, &[au], f_int(), sp())?;
            let (_, ac0) = ab.emit_const(
                ar,
                ConstVal::Int(Int::zero()),
                f_alias(f_int(), keep_unique),
                sp(),
            )?;
            let (_, _alv) = ab.emit_prim(ar, PrimOp::ArrayLen, &[au], f_int(), sp())?;
            let (_, _ac0b) = ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, _acond) = ab.emit_prim(ar, PrimOp::Lt, &[_ac0b, _alv], f_bool(), sp())?;
            let (_, fa) = emit_gt(&mut ab, ar, aps[0], ac0)?;
            let (_, fb) = emit_gt(&mut ab, ar, aps[1], ac0)?;
            let (_, comb) = ab.emit_prim(ar, PrimOp::Add, &[fa, fb], f_int(), sp())?;
            let (_, asum) = ab.emit_prim(ar, PrimOp::Add, &[ael, comb], f_int(), sp())?;
            ab.set_region_results(ar, &[asum])?;
            Ok(ab.finish())
        };
        let after_ok = build_after(false)?;
        let cert_ok = make_law_cert(
            &before,
            &after_ok,
            &interner,
            vec![un.0, gn.0],
            AlgebraLawId::FoldDisjointUnion,
        )?;
        replay_law_cert(&before, &after_ok, &cert_ok, &interner, &ctx)?;

        let after_forged = build_after(true)?;
        let cert_bad = make_law_cert(
            &before,
            &after_forged,
            &interner,
            vec![un.0, gn.0],
            AlgebraLawId::FoldDisjointUnion,
        )?;
        assert!(
            replay_law_cert(&before, &after_forged, &cert_bad, &interner, &ctx).is_err(),
            "Law 9 forged Unique after must be rejected"
        );
    }

    // (c) Law 12 (`FixUnfolding`): captured outer Unique value downgraded to Shared.
    {
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) =
            bb.begin_function(f, &[ParamSpec::new(f_unique(f_arr_int()))], true, sp())?;
        bb.set_entry(bf);
        let (_, z) = bb.emit_const(br, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = bb.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, len) = bb.emit_prim(tb, PrimOp::ArrayLen, &[bps[0]], f_int(), sp())?;
        let (_, one) = bb.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = bb.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, na) = bb.emit_prim(tb, PrimOp::Add, &[tp[1], len], f_int(), sp())?;
        let (_, cont) = bb.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        bb.set_region_results(tb, &[cont, ni, na])?;
        let (th_n, outs) = bb.emit_theta(br, tb, &[z, z], &[f_int(), f_int()], sp())?;
        bb.set_region_results(br, &[outs[1]])?;
        let before = bb.finish();

        let build_after = |keep_unique: bool| -> Result<ZirModule, Box<dyn Error>> {
            let mut ab = ModuleBuilder::new();
            let (af, ar, aps) = ab.begin_function(
                f,
                &[ParamSpec::new(f_alias(f_arr_int(), keep_unique))],
                true,
                sp(),
            )?;
            ab.set_entry(af);
            let (_, az) = ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, alen1) = ab.emit_prim(ar, PrimOp::ArrayLen, &[aps[0]], f_int(), sp())?;
            let (_, aone1) = ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ani1) = ab.emit_prim(ar, PrimOp::Add, &[az, aone1], f_int(), sp())?;
            let (_, ana1) = ab.emit_prim(ar, PrimOp::Add, &[az, alen1], f_int(), sp())?;
            let (_, acont1) = ab.emit_prim(ar, PrimOp::Lt, &[ani1, alen1], f_bool(), sp())?;
            let (br_done, dp) = ab.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            ab.set_region_results(br_done, &[dp[0], dp[1]])?;
            let (br_cont, cp) = ab.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (tb2, tp2) = ab.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, alen2) = ab.emit_prim(tb2, PrimOp::ArrayLen, &[aps[0]], f_int(), sp())?;
            let (_, aone2) = ab.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ani2) = ab.emit_prim(tb2, PrimOp::Add, &[tp2[0], aone2], f_int(), sp())?;
            let (_, ana2) = ab.emit_prim(tb2, PrimOp::Add, &[tp2[1], alen2], f_int(), sp())?;
            let (_, acont2) = ab.emit_prim(tb2, PrimOp::Lt, &[ani2, alen2], f_bool(), sp())?;
            ab.set_region_results(tb2, &[acont2, ani2, ana2])?;
            let (_, t2o) =
                ab.emit_theta(br_cont, tb2, &[cp[0], cp[1]], &[f_int(), f_int()], sp())?;
            ab.set_region_results(br_cont, &[t2o[0], t2o[1]])?;
            let (_, go) = ab.emit_gamma(
                ar,
                acont1,
                &[ani1, ana1],
                &[br_done, br_cont],
                &[f_int(), f_int()],
                sp(),
            )?;
            ab.set_region_results(ar, &[go[1]])?;
            Ok(ab.finish())
        };
        let after_ok = build_after(false)?;
        let cert_ok = make_law_cert(
            &before,
            &after_ok,
            &interner,
            vec![th_n.0],
            AlgebraLawId::FixUnfolding,
        )?;
        replay_law_cert(&before, &after_ok, &cert_ok, &interner, &ctx)?;

        let after_forged = build_after(true)?;
        let cert_bad = make_law_cert(
            &before,
            &after_forged,
            &interner,
            vec![th_n.0],
            AlgebraLawId::FixUnfolding,
        )?;
        assert!(
            replay_law_cert(&before, &after_forged, &cert_bad, &interner, &ctx).is_err(),
            "Law 12 forged Unique outer capture must be rejected"
        );
    }

    // (d) Law 22 (`PredicatePushdown`): Unique side outputs and captured Unique pred var downgraded to Shared.
    {
        let joined_ty = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
        ));
        let tup_ty = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(
            f,
            &[
                ParamSpec::new(f_unique(f_map_int())),
                ParamSpec::new(f_unique(f_map_int())),
                ParamSpec::new(f_unique(f_int())),
            ],
            true,
            sp(),
        )?;
        bb.set_entry(bf);
        let (_, fl) = bb.emit_const(br, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (jn, joined) = bb.emit_prim(
            br,
            PrimOp::Join3,
            &[bps[0], bps[1], fl],
            joined_ty.clone(),
            sp(),
        )?;
        let (lr, lp) = bb.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(tup_ty.clone()),
                ParamSpec::new(f_unique(f_int())),
            ],
        )?;
        let (_, cmp) = bb.emit_prim(lr, PrimOp::Gt, &[lp[0], lp[2]], f_bool(), sp())?;
        bb.set_region_results(lr, &[cmp])?;
        let (_, pred) = bb.emit_lambda(
            br,
            lr,
            2,
            1,
            &[bps[2]],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
                ],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = bb.emit_prim(
            br,
            PrimOp::Discard,
            &[joined, pred],
            joined_ty.clone(),
            sp(),
        )?;
        bb.set_region_results(br, &[disc])?;
        let mut before = bb.finish();
        before.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let build_after = |keep_unique: bool| -> Result<ZirModule, Box<dyn Error>> {
            let mut ab = ModuleBuilder::new();
            let (af, ar, aps) = ab.begin_function(
                f,
                &[
                    ParamSpec::new(f_unique(f_map_int())),
                    ParamSpec::new(f_unique(f_map_int())),
                    ParamSpec::new(f_alias(f_int(), keep_unique)),
                ],
                true,
                sp(),
            )?;
            ab.set_entry(af);
            let (_, afl) = ab.emit_const(ar, ConstVal::Int(Int::from(4)), f_int(), sp())?;
            // Original dead pred lambda stays alive in before-clone? No, single-use pred becomes dead on replay -> check!
            // Build the two synthesized side-typed key-only predicates + two Discards + rebuilt Join3.
            let emit_side_pred = |ab: &mut ModuleBuilder,
                                  ar: RegionId,
                                  cap: ValueId|
             -> Result<ValueId, Box<dyn Error>> {
                let (slr, slp) = ab.create_region(
                    RegionKind::Lambda,
                    &[
                        ParamSpec::new(f_int()),
                        ParamSpec::new(f_int()),
                        ParamSpec::new(f_alias(f_int(), keep_unique)),
                    ],
                )?;
                let (_, scmp) = ab.emit_prim(slr, PrimOp::Gt, &[slp[0], slp[2]], f_bool(), sp())?;
                ab.set_region_results(slr, &[scmp])?;
                Ok(ab
                    .emit_lambda(
                        ar,
                        slr,
                        2,
                        1,
                        &[cap],
                        EdgeFact::typed(ZirType::Function {
                            params: vec![ZirType::Int, ZirType::Int],
                            results: vec![ZirType::Bool],
                        }),
                        sp(),
                    )?
                    .1)
            };
            let (olr, olp) = ab.create_region(
                RegionKind::Lambda,
                &[
                    ParamSpec::new(f_int()),
                    ParamSpec::new(tup_ty.clone()),
                    ParamSpec::new(f_unique(f_int())),
                ],
            )?;
            let (_, ocmp) = ab.emit_prim(olr, PrimOp::Gt, &[olp[0], olp[2]], f_bool(), sp())?;
            ab.set_region_results(olr, &[ocmp])?;
            let _ = ab.emit_lambda(
                ar,
                olr,
                2,
                1,
                &[aps[2]],
                EdgeFact::typed(ZirType::Function {
                    params: vec![
                        ZirType::Int,
                        ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
                    ],
                    results: vec![ZirType::Bool],
                }),
                sp(),
            )?;
            let pl = emit_side_pred(&mut ab, ar, aps[2])?;
            let pr = emit_side_pred(&mut ab, ar, aps[2])?;
            let side_f = f_alias(f_map_int(), keep_unique);
            let (dl_n, dl) =
                ab.emit_prim(ar, PrimOp::Discard, &[aps[0], pl], side_f.clone(), sp())?;
            let (dr_n, dr) = ab.emit_prim(ar, PrimOp::Discard, &[aps[1], pr], side_f, sp())?;
            let (_, nj) =
                ab.emit_prim(ar, PrimOp::Join3, &[dl, dr, afl], joined_ty.clone(), sp())?;
            ab.set_region_results(ar, &[nj])?;
            let mut am = ab.finish();
            for node in [dl_n, dr_n] {
                am.remaps.push(NodeRemapInfo {
                    node,
                    op: ZirRemapOp::Discard { top_down: false },
                    cert: None,
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                });
            }
            Ok(am)
        };
        let after_ok = build_after(false)?;
        let cert_ok = make_law_cert(
            &before,
            &after_ok,
            &interner,
            vec![jn.0, dn.0],
            AlgebraLawId::PredicatePushdown,
        )?;
        replay_law_cert(&before, &after_ok, &cert_ok, &interner, &ctx)?;

        let after_forged = build_after(true)?;
        let cert_bad = make_law_cert(
            &before,
            &after_forged,
            &interner,
            vec![jn.0, dn.0],
            AlgebraLawId::PredicatePushdown,
        )?;
        assert!(
            replay_law_cert(&before, &after_forged, &cert_bad, &interner, &ctx).is_err(),
            "Law 22 forged Unique side outputs/captures must be rejected"
        );
    }
    Ok(())
}

#[test]
fn r3_21_verify_vec_merger_acc_escape_rejected_with_non_structural_escape() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_vec_merger_escape");

    // Build Appender -> VecMerger where VecMerger escapes `acc` via `ArrayLen(acc)`.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_unique(f_arr_int())),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, len1) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, z1) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has1) = b.emit_prim(rid, PrimOp::Lt, &[z1, len1], f_bool(), sp())?;
    let (_, emp1) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_unique(f_arr_int()), sp())?;
    let (eb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb1, &[emp1])?;
    let (lb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_unique(f_arr_int())),
        ],
    )?;
    let (_, x1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[0], tp1[0]], f_int(), sp())?;
    let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, y1) = b.emit_prim(tb1, PrimOp::Add, &[x1, one1], f_int(), sp())?;
    let (_, na1) = b.emit_prim(
        tb1,
        PrimOp::ArrayPush,
        &[tp1[1], y1],
        f_unique(f_arr_int()),
        sp(),
    )?;
    let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
    let (_, ct1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, len1], f_bool(), sp())?;
    b.set_region_results(tb1, &[ct1, ni1, na1])?;
    let (_, t1) = b.emit_theta(
        lb1,
        tb1,
        &[z1, emp1],
        &[f_int(), f_unique(f_arr_int())],
        sp(),
    )?;
    b.set_region_results(lb1, &[t1[1]])?;
    let (g1_n, prod_arr) =
        b.emit_gamma(rid, has1, &[], &[eb1, lb1], &[f_unique(f_arr_int())], sp())?;

    let (_, len2) = b.emit_prim(rid, PrimOp::ArrayLen, &[prod_arr[0]], f_int(), sp())?;
    let (_, z2) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has2) = b.emit_prim(rid, PrimOp::Lt, &[z2, len2], f_bool(), sp())?;
    let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb2, &[ps[1]])?;
    let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_unique(f_arr_int())),
        ],
    )?;
    let (_, elem) = b.emit_prim(tb2, PrimOp::ArrayGet, &[prod_arr[0], tp2[0]], f_int(), sp())?;
    let (_, cur) = b.emit_prim(tb2, PrimOp::ArrayGet, &[tp2[1], tp2[0]], f_int(), sp())?;
    let (_, leaked) = b.emit_prim(tb2, PrimOp::ArrayLen, &[tp2[1]], f_int(), sp())?;
    let (_, s1) = b.emit_prim(tb2, PrimOp::Add, &[cur, elem], f_int(), sp())?;
    let (_, val) = b.emit_prim(tb2, PrimOp::Add, &[s1, leaked], f_int(), sp())?;
    let (_, upd) = b.emit_prim(
        tb2,
        PrimOp::ArraySet,
        &[tp2[1], tp2[0], val],
        f_unique(f_arr_int()),
        sp(),
    )?;
    let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
    let (_, ct2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len2], f_bool(), sp())?;
    b.set_region_results(tb2, &[ct2, ni2, upd])?;
    let (_, t2) = b.emit_theta(
        lb2,
        tb2,
        &[z2, ps[1]],
        &[f_int(), f_unique(f_arr_int())],
        sp(),
    )?;
    b.set_region_results(lb2, &[t2[1]])?;
    let (g2_n, out) = b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_unique(f_arr_int())], sp())?;
    b.set_region_results(rid, &[out[0]])?;
    let before = b.finish();

    let hb = alpha_hash_module(&before, &interner)?;
    let mut matched = vec![g1_n.0, g2_n.0];
    matched.sort_unstable();
    let cert = VerifyCert {
        initial: hb,
        final_addr: hb,
        steps: vec![RewriteStep {
            before: hb,
            after: hb,
            matched,
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::VecMerger,
                producers: vec![g1_n.0],
                consumers: vec![g2_n.0],
                fused: 0,
            }),
        }],
    };
    let err = verify_fusion_cert(
        &before,
        &before,
        &cert,
        &interner,
        &FuseCheckContext::strict(),
    );
    assert!(
        matches!(err, Err(FuseCheckError::NonStructuralAccEscape { node }) if node == g2_n),
        "expected NonStructuralAccEscape({g2_n:?}), got {err:?}"
    );
    Ok(())
}

//! Targeted non-vacuous regression tests for `zed-opt` (`R3-21`, `R3-02`, and
//! `DeadPruning` replay-order parity).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{FuseConfig, LawConfig, apply_law, fuse_module};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, FuseCheckContext, LawReplayContext, StepJustification,
    replay_law_cert, verify_fusion_cert,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    validate_module,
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
fn f_forged_pos_one() -> EdgeFact {
    let mut fact = f_int();
    fact.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::one()),
            hi: Some(Int::one()),
        }),
        ..DomainSummary::default()
    });
    fact
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let (entry, detail) = if slope == 1 && offset == 0 {
        (ZirCatalogEntry::Identity, ZirWitnessDetail::Identity)
    } else {
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(slope),
                offset: Int::from(offset),
            },
        )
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
    let fact = if unique { f_unique(fact) } else { fact };
    Ok(b.emit_lambda(rid, lr, 1, 1, &[], fact, sp())?.1)
}

/// Root of the Law 6 case: an affine `Reindex` shifts positions, so it does
/// not distribute over `ArrayConcat`; a value-only `Discard` predicate does.
#[derive(Clone, Copy)]
enum Law6Root {
    AffineReindex,
    PositiveDiscard,
}

/// `f(a: Unique, b: Unique) = len(concat(a, b)) + len(root(concat(a, b)))`
/// with a `Unique` function value for `root`.
fn law6_module(interner: &Interner, f: SymId, root: Law6Root) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let arr = ParamSpec::new(f_unique(f_arr_int()));
    let (fid, rid, ps) = b.begin_function(f, &[arr.clone(), arr], true, sp())?;
    b.set_entry(fid);
    let (_, u) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
    let (_, extra_len) = b.emit_prim(rid, PrimOp::ArrayLen, &[u], f_int(), sp())?;
    let (op, remap, cert, lam) = match root {
        Law6Root::AffineReindex => (
            PrimOp::Reindex,
            ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            Some(affine_cert(interner, 1, 1)),
            emit_affine_lambda(&mut b, rid, 1, true)?,
        ),
        Law6Root::PositiveDiscard => {
            let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let (_, c) = b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, gt) = b.emit_prim(lr, PrimOp::Gt, &[lp[0], c], f_bool(), sp())?;
            b.set_region_results(lr, &[gt])?;
            let fact = f_unique(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }));
            let lam = b.emit_lambda(rid, lr, 1, 1, &[], fact, sp())?.1;
            (
                PrimOp::Discard,
                ZirRemapOp::Discard { top_down: false },
                None,
                lam,
            )
        }
    };
    let (rn, r) = b.emit_prim(rid, op, &[u, lam], f_arr_int(), sp())?;
    let (_, r_len) = b.emit_prim(rid, PrimOp::ArrayLen, &[r], f_int(), sp())?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[extra_len, r_len], f_int(), sp())?;
    b.set_region_results(rid, &[sum])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: remap,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    Ok(m)
}

#[test]
fn r3_21_laws_6_9_12_22_unique_downgrade_and_vec_merger_escape() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("r3_21_unique");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // (a) Law 6 (`DisjointUnionDistribution`): Unique lambda AND shared-concat Unique inputs downgraded to Shared.
    {
        // An affine reindex over a concatenation is position-dependent: no rewrite.
        let m = law6_module(&interner, f, Law6Root::AffineReindex)?;
        let res = apply_law(&m, &interner, AlgebraLawId::DisjointUnionDistribution, &cfg)?;
        assert!(res.cert.steps.is_empty(), "{:?}", res.cert.steps);
        let m = law6_module(&interner, f, Law6Root::PositiveDiscard)?;
        let res = apply_law(&m, &interner, AlgebraLawId::DisjointUnionDistribution, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        for (nid, node) in res.module.nodes.iter_enumerated() {
            if matches!(node.kind, NodeKind::Lambda { .. }) {
                let lv = res.module.node_outputs(nid).ok_or("lam out")?[0];
                assert_eq!(
                    res.module.edge_fact(lv).map(|ef| ef.alias),
                    Some(AliasClass::Shared),
                    "Law 6 must downgrade duplicated Unique lambda to Shared"
                );
            }
        }
        let body = res.module.funcs.get(zed_zir::FuncId(0)).ok_or("fn0")?.body;
        for &p in &res.module.regions.get(body).ok_or("body")?.params {
            assert_eq!(
                res.module.edge_fact(p).map(|ef| ef.alias),
                Some(AliasClass::Shared),
                "Law 6 with non-single-use concat must downgrade Unique inputs to Shared"
            );
        }
    }

    // (b) Law 9 (`FoldDisjointUnion`): Unique init AND shared-concat Unique inputs downgraded to Shared.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_unique(f_arr_int())),
                ParamSpec::new(f_unique(f_arr_int())),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, u) = b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?;
        let (_, extra_len) = b.emit_prim(rid, PrimOp::ArrayLen, &[u], f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_unique(f_int()), sp())?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, extra_len], f_bool(), sp())?;
        let (br_e, pe) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(br_e, &[pe[1]])?;
        let (br_l, pl) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        )?;
        let (_, ll) = b.emit_prim(br_l, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
        let (_, l0) = b.emit_const(br_l, ConstVal::Int(Int::zero()), f_int(), sp())?;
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
        let (_, to) = b.emit_theta(br_l, tb, &[l0, pl[1]], &[f_int(), f_int()], sp())?;
        b.set_region_results(br_l, &[to[1]])?;
        let (_, folded) = b.emit_gamma(rid, cond, &[u, c0], &[br_e, br_l], &[f_int()], sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[extra_len, folded[0]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::FoldDisjointUnion, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        for (vid, ef) in res.module.edge_facts.iter().enumerate() {
            assert_ne!(
                ef.alias,
                AliasClass::Unique,
                "Law 9 must downgrade duplicated Unique value v{vid} to Shared"
            );
        }
    }

    // (c) Law 12 (`FixUnfolding`): outer Unique value borrowed in ThetaBody downgraded to Shared.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_unique(f_arr_int()))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, len) = b.emit_prim(tb, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], len], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, outs) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(rid, &[outs[1]])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::FixUnfolding, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        let body = res.module.funcs.get(zed_zir::FuncId(0)).ok_or("fn0")?.body;
        let p0 = res.module.regions.get(body).ok_or("body")?.params[0];
        assert_eq!(
            res.module.edge_fact(p0).map(|ef| ef.alias),
            Some(AliasClass::Shared),
            "Law 12 FixUnfolding must downgrade captured outer Unique value to Shared"
        );
    }

    // (d) Law 22 (`PredicatePushdown`): Unique L/R sides & captured Unique pred var downgraded to Shared.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_unique(f_map_int())),
                ParamSpec::new(f_unique(f_map_int())),
                ParamSpec::new(f_unique(f_int())),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, inner_fl) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, joined) = b.emit_prim(
            rid,
            PrimOp::Join3,
            &[ps[0], ps[1], inner_fl],
            EdgeFact::typed(ZirType::Map(
                Box::new(ZirType::Int),
                Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            )),
            sp(),
        )?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Int,
                    ZirType::Int,
                ]))),
                ParamSpec::new(f_unique(f_int())),
            ],
        )?;
        let (_, cmp) = b.emit_prim(lr, PrimOp::Gt, &[lp[0], lp[2]], f_bool(), sp())?;
        b.set_region_results(lr, &[cmp])?;
        let (_, pred) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[ps[2]],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
                ],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[joined, pred],
            EdgeFact::typed(ZirType::Map(
                Box::new(ZirType::Int),
                Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
            )),
            sp(),
        )?;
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
        let res = apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        let body = res.module.funcs.get(zed_zir::FuncId(0)).ok_or("fn0")?.body;
        let cap_p = res.module.regions.get(body).ok_or("body")?.params[2];
        assert_eq!(
            res.module.edge_fact(cap_p).map(|ef| ef.alias),
            Some(AliasClass::Shared),
            "Law 22 must downgrade captured Unique variable to Shared"
        );
        let mut saw_discard = 0usize;
        for (nid, node) in res.module.nodes.iter_enumerated() {
            if matches!(node.kind, NodeKind::Prim(PrimOp::Discard)) {
                saw_discard += 1;
                let dv = res.module.node_outputs(nid).ok_or("disc out")?[0];
                assert_eq!(
                    res.module.edge_fact(dv).map(|ef| ef.alias),
                    Some(AliasClass::Shared),
                    "Law 22 pushed Discard side output must be Shared"
                );
            }
        }
        assert_eq!(saw_discard, 2);
    }

    // (e) `VecMerger` `acc`-escape refusal in `fuse_module` vs clean `VecMerger` control.
    for escape_acc in [true, false] {
        let m = build_appender_to_vec_merger_module(&interner, f, escape_acc)?;
        let res = fuse_module(&m, &interner, &FuseConfig::default())?;
        if escape_acc {
            assert!(
                res.cert.steps.is_empty(),
                "VecMerger with escaping ArrayLen(acc) must be refused by fuse_module"
            );
        } else {
            assert_eq!(res.cert.steps.len(), 1);
            assert!(matches!(
                res.cert.steps[0].justification,
                StepJustification::Fusion(ref fc) if fc.builder == BuilderKind::VecMerger
            ));
            verify_fusion_cert(
                &m,
                &res.module,
                &res.cert,
                &interner,
                &FuseCheckContext::strict(),
            )?;
        }
    }
    Ok(())
}

fn build_appender_to_vec_merger_module(
    _interner: &Interner,
    fn_sym: SymId,
    escape_acc: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        fn_sym,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_unique(f_arr_int())),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Producer: Appender map over ps[0] computing x + 1.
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
    let (_, prod_arr) =
        b.emit_gamma(rid, has1, &[], &[eb1, lb1], &[f_unique(f_arr_int())], sp())?;

    // Consumer: VecMerger over prod_arr[0] updating ps[1] via ArraySet.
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
    let (_, mut val) = b.emit_prim(tb2, PrimOp::Add, &[cur, elem], f_int(), sp())?;
    if escape_acc {
        let (_, leaked_len) = b.emit_prim(tb2, PrimOp::ArrayLen, &[tp2[1]], f_int(), sp())?;
        val = b
            .emit_prim(tb2, PrimOp::Add, &[val, leaked_len], f_int(), sp())?
            .1;
    }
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
    let (_, out) = b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_unique(f_arr_int())], sp())?;
    b.set_region_results(rid, &[out[0]])?;
    Ok(b.finish())
}

#[test]
fn r3_02_forged_pos_one_interval_on_zero_and_empty_array_refused_in_opt() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("r3_02_forged_opt");
    let cfg = LawConfig::release();

    // (a) Bare unguarded Theta pair over empty ArrayMake([]) with forged [1, 1] on ArrayLen -> fuse_module refuses.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, forged_len) =
            b.emit_prim(rid, PrimOp::ArrayLen, &[empty], f_forged_pos_one(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let mut outs = Vec::new();
        for k in [3i64, 5i64] {
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[empty, tp[0]], f_int(), sp())?;
            let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
            let (_, prod) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], prod], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, forged_len], f_bool(), sp())?;
            b.set_region_results(tb, &[ct, ni, na])?;
            let (_, t) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
            outs.push(t[1]);
        }
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[outs[0], outs[1]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let res = fuse_module(&m, &interner, &FuseConfig::default())?;
        assert!(
            res.cert.steps.is_empty(),
            "bare unguarded Theta on empty ArrayMake with forged [1,1] len must be refused"
        );
    }

    // (b) DeadPruning refuses Div(x, Const(0)) and Div(x, ArrayLen(ArrayMake([]))) despite forged [1, 1].
    for use_empty_len in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid);
        let denom = if use_empty_len {
            let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            b.emit_prim(rid, PrimOp::ArrayLen, &[emp], f_forged_pos_one(), sp())?
                .1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::zero()), f_forged_pos_one(), sp())?
                .1
        };
        let (div_nid, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], denom], f_int(), sp())?;
        b.set_region_results(rid, &[ps[0]])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::DeadPruning, &cfg)?;
        let pruned_div = res
            .cert
            .steps
            .iter()
            .any(|s| s.matched.contains(&div_nid.0));
        assert!(
            !pruned_div,
            "DeadPruning must not prune Div with forged [1,1] on zero (use_empty_len={use_empty_len})"
        );
    }

    // (c) Guarded loop fusion refuses Div(x, Const(0)) / Div(x, ArrayLen(ArrayMake([]))) with forged [1, 1].
    for use_empty_len in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let denom = if use_empty_len {
            let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            b.emit_prim(rid, PrimOp::ArrayLen, &[emp], f_forged_pos_one(), sp())?
                .1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::zero()), f_forged_pos_one(), sp())?
                .1
        };
        let mut outs = Vec::new();
        for k in [2i64, 4i64] {
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[z])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let (_, q) = b.emit_prim(tb, PrimOp::Div, &[x, denom], f_int(), sp())?;
            let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
            let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[q, ck], f_int(), sp())?;
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[ct, ni, na])?;
            let (_, t) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
            b.set_region_results(lb, &[t[1]])?;
            let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
            outs.push(g[0]);
        }
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[outs[0], outs[1]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let res = fuse_module(&m, &interner, &FuseConfig::default())?;
        assert!(
            res.cert.steps.is_empty(),
            "fuse_module must treat Div by forged-[1,1] zero as impure (use_empty_len={use_empty_len})"
        );
    }
    Ok(())
}

#[test]
fn item10_dead_pruning_consumer_lt_producer_across_regions_and_branches_agrees() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("dead_prune_order");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // Build a valid module where a dead consumer in a GammaBranch has a LOWER NodeId
    // than its dead producer in the enclosing function region (producer dominates Gamma
    // in execution order, yet `consumer_nid < producer_nid` in raw NodeId order!).
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    // Emit a placeholder dead consumer inside b0 FIRST so it gets NodeId(0).
    let (c_nid, _) = b.emit_prim(b0, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
    let (_, r0_val) = b.emit_const(b0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    b.set_region_results(b0, &[r0_val])?;
    let (_, r1_val) = b.emit_const(b1, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    b.set_region_results(b1, &[r1_val])?;
    // Emit the dead producer in `root` AFTER b0 so `p_nid > c_nid`, then emit Gamma.
    let (p_nid, p_val) = b.emit_prim(root, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
    let (_, g_out) = b.emit_gamma(root, ps[0], &[], &[b0, b1], &[f_int()], sp())?;
    b.set_region_results(root, &[g_out[0]])?;
    let mut m = b.finish();
    // Rewire `c_nid`'s first input to consume `p_val` (dominance holds: p_nid precedes Gamma in root!).
    let c_in_start = m.nodes.get(c_nid).ok_or("c_nid")?.inputs.start as usize;
    m.value_pool[c_in_start] = p_val;
    assert!(
        c_nid.0 < p_nid.0,
        "test must enforce consumer_nid ({}) < producer_nid ({})",
        c_nid.0,
        p_nid.0
    );
    validate_module(&m)?;

    let res = apply_law(&m, &interner, AlgebraLawId::DeadPruning, &cfg)?;
    assert_eq!(res.cert.steps.len(), 1);
    assert!(
        res.cert.steps[0].matched.contains(&c_nid.0)
            && res.cert.steps[0].matched.contains(&p_nid.0),
        "DeadPruning must prune both consumer and producer: {:?}",
        res.cert.steps[0].matched
    );
    validate_module(&res.module)?;
    let grade = replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
    assert_eq!(grade, zed_verify::Grade::Proved);
    Ok(())
}

//! Final targeted unit tests sealing `>= 95%` R/F/L on `fuse_check/{analyze_loop,
//! prune, guards}` and `law_replay/{guards, monoid, group_a2, group_b1, group_b2,
//! group_d1, group_d2, group_d3, group_d4}`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstId, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp,
    PrimOp, RegionKind, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};
use crate::fuse_check::analyze_loop::acc_used_only_at_sites;
use crate::fuse_check::prune::find_multi_use_unique_values;

use super::guards::{compose_certs, proved_nonzero_int, static_failure_atom};
use super::index::ReplayIndex;
use super::monoid::check_port_commutation;
use super::{LawReplayContext, PortCommutePolicy, replay_law_cert};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_verify_acc_used_only_at_sites_local_unique_prune_and_monoid_kp() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v4_fuse");
    let boom = interner.intern("boom");
    let port_sym = interner.intern("p");
    let fld_a = interner.intern("a");
    let fld_b = interner.intern("b");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. acc_used_only_at_sites with LoadParam(1) + ElseHandle forwarding + LoadParam(pos) + escape!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, lp_acc) = b.emit_load_param(tb, 1, f_arr_int(), sp())?;
        let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_arr_int())])?;
        let (_, lp_eb) = b.emit_load_param(eb, 0, f_arr_int(), sp())?;
        let (push_n, pv) =
            b.emit_prim(eb, PrimOp::ArrayPush, &[lp_eb, tp[0]], f_arr_int(), sp())?;
        b.set_region_results(eb, &[pv])?;
        let (ha, hp) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        b.set_region_results(ha, &[hp[1]])?;
        let (eh_n, eh_v) = b.emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: boom,
                handler: ha,
            }],
            None,
            &[lp_acc],
            &[f_arr_int()],
            sp(),
        )?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0], eh_v[0]])?;
        let (_, th) = b.emit_theta(rid, tb, &[c0, ps[0]], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(rid, &[th[1]])?;
        let m = b.finish();
        let _ = ep;
        // True when push_n and eh_n are allowed, false when push_n is NOT allowed (escape!)
        assert!(acc_used_only_at_sites(&m, tb, tp[1], &[push_n], Some(eh_n)));
        assert!(!acc_used_only_at_sites(&m, tb, tp[1], &[], Some(eh_n)));
        assert!(!acc_used_only_at_sites(
            &m,
            zed_zir::RegionId(99),
            tp[1],
            &[],
            None
        ));
    }

    // 2. Local Unique ArrayMakes (NOT func params!) exercising EVERY prune.rs conflict branch:
    //    borrowed-only (414), ValueKeyPath source/dynamic (347,353,433), ThetaBody (436), nested Gamma (442), 2 Gammas (446).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, u_bor) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::ArrayLen, &[u_bor], f_int(), sp())?;
        let (_, u_kp) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_th) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_2g) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_nest) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0]])?;
        let (_, _) = b.emit_theta(rid, tb, &[c0], &[f_int()], sp())?;
        // Two different Gammas both using u_2g (line 446) + nested Gamma using u_nest (line 442).
        for _ in 0..2 {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, p0) = b.emit_prim(b0, PrimOp::ArrayPush, &[u_2g, c0], f_arr_int(), sp())?;
            b.set_region_results(b0, &[p0])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (nb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, np0) = b.emit_prim(nb0, PrimOp::ArrayPush, &[u_nest, c0], f_arr_int(), sp())?;
            b.set_region_results(nb0, &[np0])?;
            let (nb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, np1) = b.emit_prim(nb1, PrimOp::ArrayPush, &[u_nest, c0], f_arr_int(), sp())?;
            b.set_region_results(nb1, &[np1])?;
            let (_, ng) = b.emit_gamma(b1, ps[0], &[], &[nb0, nb1], &[f_arr_int()], sp())?;
            b.set_region_results(b1, &[ng[0]])?;
            let (_, _) = b.emit_gamma(rid, ps[0], &[], &[b0, b1], &[f_arr_int()], sp())?;
        }
        b.set_region_results(rid, &[u_kp])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: u_bor,
            source: Some(u_kp),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(u_kp)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let bad = find_multi_use_unique_values(&m);
        assert!(bad.contains(&u_kp));
        assert!(bad.contains(&u_th));
        assert!(bad.contains(&u_2g));
        assert!(bad.contains(&u_nest));
        assert!(!bad.contains(&u_bor));
    }

    // 3. guards.rs (`ArrayLen` 0-input, OOB `ConstId`, `compose_certs(Some, None)`) & monoid.rs (`check_port_commutation` KeySteps).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
                ParamSpec::new(f_arr_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, c5b) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (bad_cn, bad_cv) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (al0_n, al0_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
        let (pc1, p1o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Sync,
            &[ps[0], c5],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        let (pc2, p2o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Sync,
            &[p1o[0], c5b],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        b.set_region_results(rid, &[p2o[0], p2o[1]])?;
        let mut m = b.finish();
        if let Some(n) = m.nodes.get_mut(bad_cn) {
            n.kind = NodeKind::Const(ConstId(999));
        }
        if let Some(n) = m.nodes.get_mut(al0_n) {
            n.inputs.len = 0;
        }
        m.keypaths.push(ValueKeyPath {
            value: c5,
            source: Some(ps[1]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![
                KeyStep::ConstKey(ConstVal::Int(Int::one())),
                KeyStep::Rank(0),
                KeyStep::DynamicKey(c5),
                KeyStep::DynamicKey(c5),
                KeyStep::Field(fld_a),
            ]),
            origin: OriginDescriptor::new(None, sp()),
        });
        m.keypaths.push(ValueKeyPath {
            value: c5b,
            source: Some(ps[1]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![
                KeyStep::ConstKey(ConstVal::Int(Int::one())),
                KeyStep::Rank(0),
                KeyStep::DynamicKey(c5),
                KeyStep::DynamicKey(c5b),
                KeyStep::Field(fld_b),
            ]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let idx = ReplayIndex::build(&m);
        let dummy_c = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        assert!(compose_certs(Some(&dummy_c), None, &interner).is_none());
        assert!(static_failure_atom(&m, &idx, bad_cv).is_none());
        assert!(proved_nonzero_int(&m, &idx, al0_v).is_none());
        let mut ctx = LawReplayContext::strict();
        ctx.port_commutativity
            .insert(port_sym, PortCommutePolicy::Keypath);
        assert!(
            check_port_commutation(&m, &idx, &ctx, (pc1, port_sym), (pc2, port_sym), false)
                .is_some()
        );
    }
    Ok(())
}

#[test]
fn cov_verify_law9_multi_use_law10_2node_law22_unique_and_law24_oob() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v4_laws");
    let ctx = LawReplayContext::strict();

    // 1. Law 9 with multi-use SetUnion (SetLen(u) second user -> group_b1.rs:244-245!).
    {
        let mut uset = f_set_int();
        uset.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from((1 << 5) | 16)), f_int(), sp())?;
        let (s1n, s1) = b.emit_prim(rid, PrimOp::SetMake, &[c1], uset.clone(), sp())?;
        let (s2n, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c2], uset, sp())?;
        let (un, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::SetLen, &[u], f_int(), sp())?;
        let (pn, p) = b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, sent, c0], f_int(), sp())?;
        b.set_region_results(rid, &[p])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, &interner)?;
        let mut matched = vec![un.0, pn.0];
        matched.sort_unstable();
        let _ = (s1n, s2n);
        let cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: vec![RewriteStep {
                before: h,
                after: h,
                matched,
                justification: StepJustification::Law {
                    law: AlgebraLawId::FoldDisjointUnion,
                    side: None,
                },
            }],
        };
        assert!(replay_law_cert(&m, &m, &cert, &interner, &ctx).is_err());
    }

    // 2. Law 22 with valid 2-arg key-only Lambda + Unique Map side & Unknown side (`group_d2.rs:124,153`)
    //    + Law 4 `Discard(Array, λ.true)` (`group_a2.rs:220`) + Law 24 `RangeGet(0..5, 10)` (`group_d3.rs:137`)
    //    + Law 10 2-node `[rn, ps]` (`group_b2.rs:61-70`).
    {
        let mut umap = f_map_int();
        umap.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
                ParamSpec::new(umap),
                ParamSpec::new(f_arr_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, fl_s) =
            b.emit_const(rid, ConstVal::Int(Int::from((1 << 5) | 16)), f_int(), sp())?;
        let j_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int])),
        );
        let (jn, jv) = b.emit_prim(
            rid,
            PrimOp::Join3,
            &[ps[0], ps[1], fl4],
            EdgeFact::typed(j_ty.clone()),
            sp(),
        )?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                    ZirType::Unknown,
                    ZirType::Int,
                ]))),
                ParamSpec::new(f_int()),
            ],
        )?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], pp[2]], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[c0],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int]),
                ],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[jv, pred],
            EdgeFact::typed(j_ty),
            sp(),
        )?;
        let (pr_t, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, ct) = b.emit_const(pr_t, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pr_t, &[ct])?;
        let (_, ptrue) = b.emit_lambda(
            rid,
            pr_t,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (da_n, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[2], ptrue], f_arr_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (rg_hi, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, c10], f_int(), sp())?;
        let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[2], ptrue], f_arr_int(), sp())?;
        let (ps_n, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rv, fl_s, sent, c0],
            f_int(),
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
        m.remaps.push(NodeRemapInfo {
            node: da_n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let mut id_cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        };
        id_cert.digest = zed_zir::alpha_hash_cert(&id_cert, &interner);
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: zed_zir::RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(id_cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert!(zed_zir::validate_module(&m).is_ok());
        let h = alpha_hash_module(&m, &interner)?;
        for (law, mut matched) in [
            (AlgebraLawId::PredicatePushdown, vec![jn.0, dn.0]),
            (AlgebraLawId::DiscardIdentityFusion, vec![da_n.0]),
            (AlgebraLawId::LookupThroughFam, vec![rg_hi.0]),
            (AlgebraLawId::MapReduceFusion, vec![rn.0, ps_n.0]),
        ] {
            matched.sort_unstable();
            let cert = VerifyCert {
                initial: h,
                final_addr: h,
                steps: vec![RewriteStep {
                    before: h,
                    after: h,
                    matched,
                    justification: StepJustification::Law { law, side: None },
                }],
            };
            assert!(replay_law_cert(&m, &m, &cert, &interner, &ctx).is_err());
        }
    }
    Ok(())
}

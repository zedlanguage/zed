//! Targeted unit tests sealing `>= 95%` R/F/L coverage on the remaining
//! `zed-verify` borderline modules: `fuse_check/{purity_cache, guards,
//! guards_algebra, prune, analyze_loop}` and `law_replay/{guards, monoid,
//! group_a2, group_b1, group_b2, group_d1, group_d2, group_d3, group_d4}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirRemapOp, ZirType,
    alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};
use crate::fuse_check::FuseCheckContext;
use crate::fuse_check::guards::{
    is_pure_total_node as fuse_pure, lambda_arity as fuse_lam_arity,
    lambda_body_of as fuse_lam_body, static_failure_atom as fuse_atom,
};
use crate::fuse_check::guards_algebra::{
    check_prefix_scan_sound, proved_nonzero_int as fuse_nonzero,
    proved_positive_int as fuse_positive,
};
use crate::fuse_check::index::VerifyIndex;
use crate::fuse_check::prune::find_multi_use_unique_values;
use crate::fuse_check::purity_cache::VerifyPurityCache;

use super::guards::{
    is_pure_total_node, lambda_arity, lambda_body_of, proved_nonzero_int, static_failure_atom,
};
use super::index::ReplayIndex;
use super::monoid::{
    classify_scan_monoid, nonzero_int_problem, port_const_int_key, static_empty_collection,
    static_singleton_collection,
};
use super::{LawReplayContext, replay_law_cert};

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
fn cov_verify_fuse_purity_indirect_guards_and_monoid_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v3_pure");
    let port_sym = interner.intern("p");
    let fld_a = interner.intern("a");
    let fld_b = interner.intern("b");
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    };

    // Clean function with ApplyTarget::Indirect FIRST so VerifyPurityCache::node_plain_fuse_safe hits 313-318!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, ladd) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[ladd])?;
        let (_, lam) = b.emit_lambda(rid, lr, 2, 1, &[], EdgeFact::typed(fn_ty.clone()), sp())?;
        let (_, call_v) =
            b.emit_apply(rid, ApplyTarget::Indirect, &[lam, c0, c1], &[f_int()], sp())?;
        b.set_region_results(rid, &[call_v[0]])?;
        let m = b.finish();
        let vidx = VerifyIndex::build(&m);
        let _ = VerifyPurityCache::build(&m, &vidx);
    }

    // Cover guards/guards_algebra/monoid `?` & `None` branches cleanly!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, add_v) = b.emit_prim(rid, PrimOp::Add, &[ps[1], c5], f_int(), sp())?;
    let (_, alen_p) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, alen_a) = b.emit_prim(rid, PrimOp::ArrayLen, &[add_v], f_int(), sp())?;
    let (_, tup_i) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[c5],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int])),
        sp(),
    )?;
    let (_, tup_b) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[cb],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Bool])),
        sp(),
    )?;
    let (pc1, p1_out) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Sync,
        &[ps[2], tup_i],
        &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
        sp(),
    )?;
    let (pc2, p2_out) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Sync,
        &[p1_out[0], tup_b],
        &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
        sp(),
    )?;
    let (lp_n, _) = b.emit_load_param(rid, 1, f_int(), sp())?;
    // Lambda whose body will be mutated to OOB RegionId(99) to hit guards_algebra.rs:311 & 342!
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, ladd) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[ladd])?;
    let (lam_n, lam_v) = b.emit_lambda(rid, lr, 2, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    let (_, fl20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (ps_oob, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[0], fl20, lam_v, c0],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[p2_out[0], p2_out[1]])?;
    let mut m = b.finish();
    m.keypaths.push(ValueKeyPath {
        value: tup_i,
        source: Some(ps[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![
            KeyStep::ConstKey(ConstVal::Int(Int::one())),
            KeyStep::Rank(0),
            KeyStep::DynamicKey(c5),
            KeyStep::Field(fld_a),
        ]),
        origin: OriginDescriptor::new(None, sp()),
    });
    m.keypaths.push(ValueKeyPath {
        value: tup_b,
        source: Some(ps[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![
            KeyStep::ConstKey(ConstVal::Int(Int::one())),
            KeyStep::Rank(0),
            KeyStep::DynamicKey(c5),
            KeyStep::Field(fld_b),
        ]),
        origin: OriginDescriptor::new(None, sp()),
    });

    let ridx = ReplayIndex::build(&m);
    assert!(proved_nonzero_int(&m, &ridx, ValueId(9999)).is_none());
    assert!(proved_nonzero_int(&m, &ridx, alen_p).is_none());
    assert!(proved_nonzero_int(&m, &ridx, alen_a).is_none());
    assert!(proved_nonzero_int(&m, &ridx, c0).is_none());
    assert!(static_failure_atom(&m, &ridx, ValueId(9999)).is_none());
    assert!(lambda_body_of(&m, &ridx, ps[1]).is_none());
    assert!(lambda_arity(&m, &ridx, ps[1]).is_none());
    assert!(is_pure_total_node(&m, &ridx, lp_n));
    assert!(!is_pure_total_node(&m, &ridx, NodeId(9999)));
    assert_eq!(port_const_int_key(&m, &ridx, pc1), Some(Int::from(5)));
    assert!(port_const_int_key(&m, &ridx, pc2).is_none());
    assert!(static_empty_collection(&m, &ridx, add_v).is_none());
    assert!(static_singleton_collection(&m, &ridx, add_v).is_none());
    assert!(classify_scan_monoid(&m, &ridx, c0, 0, &ZirType::Int).is_none());
    assert!(nonzero_int_problem(&Int::zero()).is_none());

    let vidx = VerifyIndex::build(&m);
    assert!(!fuse_pure(&m, &vidx, NodeId(9999)));
    assert!(fuse_atom(&m, &vidx, ValueId(9999)).is_none());
    assert!(fuse_lam_body(&m, &vidx, ps[1]).is_none());
    assert!(fuse_lam_arity(&m, &vidx, ps[1]).is_none());
    assert!(!fuse_positive(&m, &vidx, c0));
    assert!(!fuse_positive(&m, &vidx, alen_p));
    assert!(!fuse_positive(&m, &vidx, alen_a));
    assert!(!fuse_nonzero(&m, &vidx, alen_p));
    assert!(!fuse_nonzero(&m, &vidx, alen_a));
    let _ = find_multi_use_unique_values(&m);
    if let Some(n) = m.nodes.get_mut(lam_n) {
        n.kind = NodeKind::Lambda {
            body: RegionId(99),
            param_count: 2,
            result_count: 1,
        };
    }
    let vidx2 = VerifyIndex::build(&m);
    assert!(
        check_prefix_scan_sound(
            &m,
            &vidx2,
            ps_oob,
            &f_arr_int().ty,
            &FuseCheckContext::strict()
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn cov_verify_borderline_laws_a2_b1_b2_d1_d2_d3_d4() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v3_laws");
    let ctx = LawReplayContext::strict();

    // 1. Law 9 (FoldDisjointUnion) with two AliasClass::Unique SetMakes -> group_b1.rs:244-245!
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
        let (pn, p) = b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, sent, c0], f_int(), sp())?;
        b.set_region_results(rid, &[p])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, &interner)?;
        let mut matched = vec![s1n.0, s2n.0, un.0, pn.0];
        matched.sort_unstable();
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

    // 2. Law 4 on Array(Int) (`group_a2.rs:220`) + Law 20 2-arg key-only on ArrayMake (`group_d1.rs:294`)
    //    + Law 24 OOB RangeGet (`group_d3.rs:137`) + Law 10 non-identity (`group_b2.rs:61-70`).
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c1], f_arr_int(), sp())?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, c_zero) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], c_zero], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred2) = b.emit_lambda(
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
        let (dn_arr, d_arr) =
            b.emit_prim(rid, PrimOp::Discard, &[arr, pred2], f_arr_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c1, c0],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (rg_oob, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, c0], f_int(), sp())?;
        let (rn_bad, _) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pred2], f_arr_int(), sp())?;
        let (sn_bad, _) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], c0], f_arr_int(), sp())?;
        b.set_region_results(rid, &[d_arr])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn_arr,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let h = alpha_hash_module(&m, &interner)?;
        for (law, matched) in [
            (AlgebraLawId::DiscardIdentityFusion, vec![dn_arr.0]),
            (AlgebraLawId::DiscardFamFusion, vec![dn_arr.0]),
            (AlgebraLawId::LookupThroughFam, vec![rg_oob.0]),
            (AlgebraLawId::MapReduceFusion, vec![rn_bad.0]),
            (AlgebraLawId::OrderPreservingReindex, vec![sn_bad.0]),
            (AlgebraLawId::RankPassBijection, vec![rn_bad.0]),
            (AlgebraLawId::OrderReversalDualFold, vec![sn_bad.0]),
        ] {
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

    // 3. Law 22 with Unknown side & non-Lambda pred (`group_d2.rs:139, 153`) + Unique join side (`124`).
    {
        let mut umap = f_map_int();
        umap.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
                ParamSpec::new(umap),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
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
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[jv, ps[2]],
            EdgeFact::typed(j_ty),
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
        let h = alpha_hash_module(&m, &interner)?;
        let cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: vec![RewriteStep {
                before: h,
                after: h,
                matched: vec![jn.0, dn.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::PredicatePushdown,
                    side: None,
                },
            }],
        };
        assert!(replay_law_cert(&m, &m, &cert, &interner, &ctx).is_err());
    }
    Ok(())
}

#[test]
fn r3_02_verify_forged_pos_one_interval_rejected_by_fuse_and_law_guards() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("verify_r3_02_unit");
    let mut forged = f_int();
    forged.domain = Some(zed_zir::DomainSummary {
        interval: Some(zed_zir::IntInterval {
            lo: Some(Int::one()),
            hi: Some(Int::one()),
        }),
        ..zed_zir::DomainSummary::default()
    });
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), forged.clone(), sp())?;
    let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, alen0) = b.emit_prim(rid, PrimOp::ArrayLen, &[emp], forged, sp())?;
    b.set_region_results(rid, &[alen0])?;
    let m = b.finish();
    let vidx = VerifyIndex::build(&m);
    let ridx = ReplayIndex::build(&m);
    assert!(!fuse_positive(&m, &vidx, c0));
    assert!(!fuse_positive(&m, &vidx, alen0));
    assert!(!fuse_nonzero(&m, &vidx, c0));
    assert!(!fuse_nonzero(&m, &vidx, alen0));
    assert!(proved_nonzero_int(&m, &ridx, c0).is_none());
    assert!(proved_nonzero_int(&m, &ridx, alen0).is_none());
    Ok(())
}

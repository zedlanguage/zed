//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `group_b1_scan`,
//! `group_a2`, `group_d2`, `guards`, `monoid`, and `fuse_check/{analyze_loop,
//! purity_cache, prune, guards, guards_algebra}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp,
    RegionKind, ValueKeyPath, ZirRemapOp, ZirType, alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};
use crate::fuse_check::FuseCheckContext;
use crate::fuse_check::guards_algebra::check_prefix_scan_sound;
use crate::fuse_check::index::VerifyIndex;
use crate::fuse_check::prune::find_multi_use_unique_values;
use crate::fuse_check::purity_cache::VerifyPurityCache;

use super::group_b1_scan::{StepSimplify, simplify_step};
use super::guards::{compose_certs, lambda_arity, lambda_body_of, static_failure_atom};
use super::index::{EmitSite, ReplayBatch, ReplayIndex};
use super::monoid::port_const_int_key;
use super::{LawReplayContext, replay_law_cert};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_verify_scan_step_group_d2_captures_a2_and_fuse_check() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("v_misc");
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    };
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(fn_ty.clone())),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(uniq_arr.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, ladd) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[ladd])?;
    let (_, add_lam) = b.emit_lambda(rid, lr, 2, 1, &[], EdgeFact::typed(fn_ty.clone()), sp())?;
    let (lr_bad1, lp_b1) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, neg1) = b.emit_prim(lr_bad1, PrimOp::Neg, &[lp_b1[0]], f_int(), sp())?;
    b.set_region_results(lr_bad1, &[neg1])?;
    let (_, bad1_lam) = b.emit_lambda(
        rid,
        lr_bad1,
        2,
        1,
        &[],
        EdgeFact::typed(fn_ty.clone()),
        sp(),
    )?;
    let (lr_bad2, lp_b2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, same2) = b.emit_prim(lr_bad2, PrimOp::Add, &[lp_b2[0], lp_b2[0]], f_int(), sp())?;
    b.set_region_results(lr_bad2, &[same2])?;
    let (_, bad2_lam) = b.emit_lambda(rid, lr_bad2, 2, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    let (lr_f64, lp_f) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
    )?;
    let (_, fadd) = b.emit_prim(lr_f64, PrimOp::Add, &[lp_f[0], lp_f[1]], f_f64(), sp())?;
    b.set_region_results(lr_f64, &[fadd])?;
    let (_, fadd_lam) = b.emit_lambda(
        rid,
        lr_f64,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64, ZirType::F64],
            results: vec![ZirType::F64],
        }),
        sp(),
    )?;
    let (_, fl_tree) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (ps_bad1, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_tree, bad1_lam, c0],
        f_arr_int(),
        sp(),
    )?;
    let (ps_bad2, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_tree, bad2_lam, c0],
        f_arr_int(),
        sp(),
    )?;
    let (ps_f64, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[1], fl_tree, fadd_lam, f0],
        f_arr_f64(),
        sp(),
    )?;
    let (_, ind_res) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[add_lam, c0, c1],
        &[f_int()],
        sp(),
    )?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, lp_acc) = b.emit_load_param(tb, 1, f_int(), sp())?;
    let (_, t_sum) = b.emit_prim(tb, PrimOp::Add, &[lp_acc, tp[0]], f_int(), sp())?;
    let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[fls, tp[0], t_sum])?;
    let (_, th_v) = b.emit_theta(rid, tb, &[c0, c1], &[f_int(), f_int()], sp())?;
    b.set_region_results(rid, &[ps[3]])?;
    let mut m = b.finish();
    m.keypaths.push(ValueKeyPath {
        value: ind_res[0],
        source: Some(ps[3]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(ps[3])]),
        origin: OriginDescriptor::new(None, sp()),
    });
    let _ = th_v;

    let idx = ReplayIndex::build(&m);
    let mut batch = ReplayBatch::new(&m, vec![ps_bad1.0], vec![ps_bad1], vec![0]);
    let site = EmitSite::before(rid, ps_bad1, sp());
    assert!(
        simplify_step(
            &mut m,
            &idx,
            &mut batch,
            site,
            StepSimplify {
                step_fn: add_lam,
                flags: (1 << 5) | 16,
                init_opt: Some(c1),
                elem: c0,
                elem_ty: ZirType::Int,
                out_fact: f_int(),
                forbid_float: false,
            }
        )
        .is_some()
    );
    assert!(
        simplify_step(
            &mut m,
            &idx,
            &mut batch,
            site,
            StepSimplify {
                step_fn: add_lam,
                flags: (1 << 5) | 16,
                init_opt: Some(c1),
                elem: c0,
                elem_ty: ZirType::Int,
                out_fact: f_bool(),
                forbid_float: false,
            }
        )
        .is_none()
    );
    assert!(
        simplify_step(
            &mut m,
            &idx,
            &mut batch,
            site,
            StepSimplify {
                step_fn: add_lam,
                flags: (1 << 5) | 16,
                init_opt: Some(cb),
                elem: c0,
                elem_ty: ZirType::Int,
                out_fact: f_int(),
                forbid_float: false,
            }
        )
        .is_none()
    );
    assert!(
        simplify_step(
            &mut m,
            &idx,
            &mut batch,
            site,
            StepSimplify {
                step_fn: ps[0],
                flags: 16,
                init_opt: Some(c1),
                elem: c0,
                elem_ty: ZirType::Int,
                out_fact: f_int(),
                forbid_float: false,
            }
        )
        .is_some()
    );
    assert!(
        simplify_step(
            &mut m,
            &idx,
            &mut batch,
            site,
            StepSimplify {
                step_fn: c0,
                flags: 16,
                init_opt: Some(c1),
                elem: c0,
                elem_ty: ZirType::Int,
                out_fact: f_int(),
                forbid_float: false,
            }
        )
        .is_none()
    );

    assert!(compose_certs(None, None, &interner).is_none());
    assert!(static_failure_atom(&m, &idx, c0).is_none());
    assert!(static_failure_atom(&m, &idx, ps[2]).is_none());
    assert!(lambda_body_of(&m, &idx, c0).is_none());
    assert!(lambda_arity(&m, &idx, c0).is_none());
    assert_eq!(port_const_int_key(&m, &idx, ps_bad1), Some(Int::from(20)));
    assert!(port_const_int_key(&m, &idx, zed_zir::NodeId(0)).is_none());

    let vidx = VerifyIndex::build(&m);
    let _ = VerifyPurityCache::build(&m, &vidx);
    let _ = find_multi_use_unique_values(&m);
    assert!(
        check_prefix_scan_sound(
            &m,
            &vidx,
            ps_bad1,
            &f_arr_int().ty,
            &FuseCheckContext::strict()
        )
        .is_err()
    );
    assert!(
        check_prefix_scan_sound(
            &m,
            &vidx,
            ps_bad2,
            &f_arr_int().ty,
            &FuseCheckContext::strict()
        )
        .is_err()
    );
    assert!(
        check_prefix_scan_sound(
            &m,
            &vidx,
            ps_f64,
            &f_arr_f64().ty,
            &FuseCheckContext::strict()
        )
        .is_err()
    );
    assert!(
        check_prefix_scan_sound(
            &m,
            &vidx,
            ps_f64,
            &f_arr_f64().ty,
            &FuseCheckContext::relaxed()
        )
        .is_ok()
    );

    // Law 22 with Set(Int) side + capturing Unique value in predicate -> group_d2.rs:124-179!
    let mut b2 = ModuleBuilder::new();
    let (fid2, r2, p2) = b2.begin_function(
        f,
        &[
            ParamSpec::new(f_set_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(uniq_arr),
        ],
        true,
        sp(),
    )?;
    b2.set_entry(fid2);
    let (_, fl4) = b2.emit_const(r2, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let j_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Unit, ZirType::Int])),
    );
    let (jn, jv) = b2.emit_prim(
        r2,
        PrimOp::Join3,
        &[p2[0], p2[1], fl4],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (pr, pp) = b2.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Unit,
                ZirType::Int,
            ]))),
            ParamSpec::new(EdgeFact {
                alias: AliasClass::Unique,
                ..f_arr_int()
            }),
        ],
    )?;
    let (_, alen) = b2.emit_prim(pr, PrimOp::ArrayLen, &[pp[2]], f_int(), sp())?;
    let (_, gt) = b2.emit_prim(pr, PrimOp::Gt, &[pp[0], alen], f_bool(), sp())?;
    b2.set_region_results(pr, &[gt])?;
    let (_, pred) = b2.emit_lambda(
        r2,
        pr,
        2,
        1,
        &[p2[2]],
        EdgeFact::typed(ZirType::Function {
            params: vec![
                ZirType::Int,
                ZirType::Tuple(vec![ZirType::Unit, ZirType::Int]),
            ],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dn, disc) = b2.emit_prim(
        r2,
        PrimOp::Discard,
        &[jv, pred],
        EdgeFact::typed(j_ty),
        sp(),
    )?;
    b2.set_region_results(r2, &[disc])?;
    let mut m2 = b2.finish();
    m2.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let h2 = alpha_hash_module(&m2, &interner)?;
    let c2 = VerifyCert {
        initial: h2,
        final_addr: h2,
        steps: vec![RewriteStep {
            before: h2,
            after: h2,
            matched: vec![jn.0, dn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::PredicatePushdown,
                side: None,
            },
        }],
    };
    assert!(replay_law_cert(&m2, &m2, &c2, &interner, &LawReplayContext::strict()).is_err());

    // Law 4 (DiscardIdentityFusion) on Set(Int) -> group_a2.rs:200-220!
    let mut b3 = ModuleBuilder::new();
    let (fid3, r3, p3) = b3.begin_function(f, &[ParamSpec::new(f_set_int())], true, sp())?;
    b3.set_entry(fid3);
    let (_, set1) = b3.emit_prim(r3, PrimOp::SetMake, &[], f_set_int(), sp())?;
    let (pr3, _) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, tr) = b3.emit_const(pr3, ConstVal::Bool(true), f_bool(), sp())?;
    b3.set_region_results(pr3, &[tr])?;
    let (_, ptrue) = b3.emit_lambda(
        r3,
        pr3,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dn3, d3) = b3.emit_prim(r3, PrimOp::Discard, &[set1, ptrue], f_set_int(), sp())?;
    let _ = p3;
    b3.set_region_results(r3, &[d3])?;
    let mut m3 = b3.finish();
    m3.remaps.push(NodeRemapInfo {
        node: dn3,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let h3 = alpha_hash_module(&m3, &interner)?;
    let c3 = VerifyCert {
        initial: h3,
        final_addr: h3,
        steps: vec![RewriteStep {
            before: h3,
            after: h3,
            matched: vec![dn3.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DiscardIdentityFusion,
                side: None,
            },
        }],
    };
    assert!(replay_law_cert(&m3, &m3, &c3, &interner, &LawReplayContext::strict()).is_err());
    Ok(())
}

//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `zed-opt`
//! `laws/{group_b1_scan, group_b2, group_d2, group_c1, group_b1, group_d1,
//! group_d3, guards, linear}` and `fuse/{analyze_loop, prune, guards}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueKeyPath,
    ZirRemapOp, ZirType,
};

use crate::fuse::guards::prefix_scan_sound_to_sequentialize;
use crate::fuse::prune::downgrade_shared_container_aliases;
use crate::laws::guards::{lambda_arity, lambda_body_of, static_failure_atom};
use crate::laws::index::ModuleIndex;
use crate::laws::linear::port_const_int_key;
use crate::{FuseConfig, LawConfig, apply_law, fuse_module};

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
fn cov_opt_scan_fast_ops_fn_param_d2_capture_and_c1_else_handle() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt2");
    let boom = interner.intern("boom");
    let cfg = LawConfig::release();

    // 1. Law 8 fast_op codes 5..=10 (BitAnd/BitOr/BitXor + Bool And/Or/Xor) -> group_b2.rs:315-320!
    for &(code, is_bool) in &[
        (5i64, false),
        (6, false),
        (7, false),
        (8, true),
        (9, true),
        (10, true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (elem, init, arr_f) = if is_bool {
            let (_, e) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
            let (_, iv) = b.emit_const(rid, ConstVal::Bool(false), f_bool(), sp())?;
            (
                e,
                iv,
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool))),
            )
        } else {
            let (_, e) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
            let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
            (e, iv, f_arr_int())
        };
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let (_, fl) = b.emit_const(
            rid,
            ConstVal::Int(Int::from((code << 5) | 16)),
            f_int(),
            sp(),
        )?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[elem], arr_f.clone(), sp())?;
        let (_, out) = b.emit_prim(rid, PrimOp::PrefixScan, &[arr, fl, sent, init], arr_f, sp())?;
        b.set_region_results(rid, &[out])?;
        assert_eq!(
            apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?
                .cert
                .steps
                .len(),
            1
        );
    }

    // 2. Law 8 with Function-typed Param step_fn (group_b2.rs:348-350) + atom/unknown elem (group_b1_scan.rs:24-39).
    {
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(EdgeFact::typed(fn_ty)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(boom)))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, fl16) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
        let (_, arr_a) = b.emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[ps[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Atom(Some(boom))))),
            sp(),
        )?;
        let (_, out1) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl16, ps[0], c2],
            f_arr_int(),
            sp(),
        )?;
        let (_, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr_a, fl16, ps[0], c2],
            f_arr_int(),
            sp(),
        )?;
        let (_, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl16, ps[0], c2],
            f_map_int(),
            sp(),
        )?;
        let (_, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, fl16, ps[0], c2],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
            sp(),
        )?;
        b.set_region_results(rid, &[out1])?;
        assert!(
            !apply_law(&b.finish(), &interner, AlgebraLawId::SingletonFold, &cfg)?
                .cert
                .steps
                .is_empty()
        );
    }

    // 3. Law 22 with Set(Int) side + Predicate capturing Unique array -> covers group_d2.rs:203-268!
    {
        let mut uniq_arr = f_arr_int();
        uniq_arr.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_set_int()),
                ParamSpec::new(f_map_int()),
                ParamSpec::new(uniq_arr.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let j_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Unit, ZirType::Int])),
        );
        let (_, jv) = b.emit_prim(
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
                    ZirType::Unit,
                    ZirType::Int,
                ]))),
                ParamSpec::new(uniq_arr),
            ],
        )?;
        let (_, alen) = b.emit_prim(pr, PrimOp::ArrayLen, &[pp[2]], f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], alen], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            pr,
            2,
            1,
            &[ps[2]],
            EdgeFact::typed(ZirType::Function {
                params: vec![
                    ZirType::Int,
                    ZirType::Tuple(vec![ZirType::Unit, ZirType::Int]),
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
        assert_eq!(
            apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?
                .cert
                .steps
                .len(),
            1
        );
    }

    // 4. Law 12 FixUnfolding with nested Lambda, Gamma, ElseHandle + outer Unique ref -> group_c1.rs:112-143!
    {
        let mut uniq_arr = f_arr_int();
        uniq_arr.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_bool()), ParamSpec::new(uniq_arr)],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0_root) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lr, &[lp[0]])?;
        let (_, _) = b.emit_lambda(
            tb,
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
        let (ig0, ip0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ig0, &[ip0[0]])?;
        let (ig1, ip1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ig1, &[ip1[0]])?;
        let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, _) = b.emit_gamma(tb, ps[0], &[c0], &[ig0, ig1], &[f_int()], sp())?;
        let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
        b.set_region_results(eb, &[ep[0]])?;
        let (ha, hp) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(ha, &[hp[0]])?;
        let (da, dp) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        b.set_region_results(da, &[dp[0]])?;
        let (_, eh_v) = b.emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: boom,
                handler: ha,
            }],
            Some(da),
            &[c0],
            &[f_int()],
            sp(),
        )?;
        let (_, alen) = b.emit_prim(tb, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
        let (_, nxt) = b.emit_prim(tb, PrimOp::Add, &[tp[0], alen], f_int(), sp())?;
        let (_, nxt2) = b.emit_prim(tb, PrimOp::Add, &[nxt, eh_v[0]], f_int(), sp())?;
        b.set_region_results(tb, &[ps[0], nxt2])?;
        let (_, th) = b.emit_theta(rid, tb, &[c0_root], &[f_int()], sp())?;
        b.set_region_results(rid, &[th[0]])?;
        assert_eq!(
            apply_law(&b.finish(), &interner, AlgebraLawId::FixUnfolding, &cfg)?
                .cert
                .steps
                .len(),
            1
        );
    }
    Ok(())
}

#[test]
fn cov_opt_b1_d1_d3_guards_linear_and_fuse_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt2_misc");
    let cfg = LawConfig::release();
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. Law 21 DiscardFamFusion with 2-arg key-only predicate on ArrayMake -> group_d1.rs:337!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c10, c20], f_arr_int(), sp())?;
        let (pr, pp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], c0], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred) = b.emit_lambda(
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
        let (dn, disc) = b.emit_prim(rid, PrimOp::Discard, &[arr, pred], f_arr_int(), sp())?;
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
        let _ = apply_law(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
    }

    // 2. fuse/guards prefix_scan_sound_to_sequentialize + fuse/analyze_loop LoadParam + fuse/prune keypath + guards/linear.
    {
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(uniq_arr.clone()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
        let (_, fl_tree) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, ladd) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[ladd])?;
        let (_, add_lam) =
            b.emit_lambda(rid, lr, 2, 1, &[], EdgeFact::typed(fn_ty.clone()), sp())?;
        let (ps_ok, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[ps[0], fl_tree, add_lam, c0],
            f_arr_int(),
            sp(),
        )?;
        let (ps_flt, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[ps[0], fl_tree, add_lam, f0],
            f_arr_int(),
            sp(),
        )?;
        // ThetaBody with LoadParam aliasing acc (analyze_loop.rs:271-296).
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, lp_acc) = b.emit_load_param(tb, 1, f_int(), sp())?;
        let (_, t_sum) = b.emit_prim(tb, PrimOp::Add, &[lp_acc, tp[0]], f_int(), sp())?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0], t_sum])?;
        let (th_n, _) = b.emit_theta(rid, tb, &[c0, c1], &[f_int(), f_int()], sp())?;
        // Out-of-bounds RangeGet for Law 24 (group_d3.rs:141, 156).
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c1, c0],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, rget) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, c0], f_int(), sp())?;
        b.set_region_results(rid, &[ps[1]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: rget,
            source: Some(ps[1]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(ps[1])]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let idx = ModuleIndex::build(&m);
        assert!(prefix_scan_sound_to_sequentialize(
            &m,
            &idx,
            ps_ok,
            &FuseConfig::default()
        ));
        assert!(!prefix_scan_sound_to_sequentialize(
            &m,
            &idx,
            ps_flt,
            &FuseConfig::default()
        ));
        assert!(static_failure_atom(&m, &idx, c0).is_none());
        assert!(static_failure_atom(&m, &idx, ps[2]).is_none());
        assert!(lambda_body_of(&m, &idx, c0).is_none());
        assert!(lambda_arity(&m, &idx, c0).is_none());
        assert_eq!(port_const_int_key(&m, &idx, th_n), Some(Int::one()));
        assert!(port_const_int_key(&m, &idx, zed_zir::NodeId(0)).is_none());
        downgrade_shared_container_aliases(&mut m);
        let _ = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        let _ = fuse_module(&m, &interner, &FuseConfig::default())?;
    }
    Ok(())
}

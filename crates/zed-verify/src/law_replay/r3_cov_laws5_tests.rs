//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `fuse_check/{guards,
//! prune}` and `law_replay/{guards, monoid}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId,
    NodeKind, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueKeyPath,
    ZirType,
};

use crate::fuse_check::guards::{
    check_region_fuse_safe, first_impure_node, is_node_directly_impure,
};
use crate::fuse_check::index::VerifyIndex;
use crate::fuse_check::prune::find_multi_use_unique_values;

use super::guards::{lambda_arity, lambda_body_of, proved_nonzero_int, region_cannot_fail};
use super::index::ReplayIndex;
use super::monoid::check_port_commutation;
use super::{LawReplayContext, PortCommutePolicy};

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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn cov_verify_fuse_guards_prune_and_law_guards_monoid() -> Res {
    let mut interner = Interner::new();
    let f0 = interner.intern("v5_f0");
    let f1 = interner.intern("v5_f1");
    let port_sym = interner.intern("p");
    let fld = interner.intern("a");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    {
        let mut b = ModuleBuilder::new();
        let (id0, r0, p0) = b.begin_function(
            f0,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_arr_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(id0);
        let (_, lp0) = b.emit_load_param(r0, 1, f_arr_int(), sp())?;
        let (_, al_p) = b.emit_prim(r0, PrimOp::ArrayLen, &[lp0], f_int(), sp())?;
        let (_, tup0) = b.emit_prim(
            r0,
            PrimOp::TupleMake,
            &[],
            EdgeFact::typed(ZirType::Tuple(Vec::new())),
            sp(),
        )?;
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cb) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, c5) = b.emit_const(r0, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, c6) = b.emit_const(r0, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, arr1) = b.emit_prim(r0, PrimOp::ArrayMake, &[c5], f_arr_int(), sp())?;
        let (_, arr0) = b.emit_prim(r0, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, al_1) = b.emit_prim(r0, PrimOp::ArrayLen, &[arr1], f_int(), sp())?;
        let (_, al_0) = b.emit_prim(r0, PrimOp::ArrayLen, &[arr0], f_int(), sp())?;
        let (pc1, po1) = b.emit_port_call(
            r0,
            port_sym,
            PortOp::Sync,
            &[p0[0], c5],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        let (pc2, po2) = b.emit_port_call(
            r0,
            port_sym,
            PortOp::Sync,
            &[po1[0], c6],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        let (pc_rd, po3) = b.emit_port_call(
            r0,
            port_sym,
            PortOp::Read,
            &[po2[0]],
            &[f_int(), EdgeFact::typed(ZirType::State(port_sym))],
            sp(),
        )?;
        let (pc_tup, po4) = b.emit_port_call(
            r0,
            port_sym,
            PortOp::Sync,
            &[po3[1], tup0],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        b.set_region_results(r0, &[po4[0], po4[1]])?;
        let mk_iv = |lo: Option<i64>, hi: Option<i64>| {
            let mut ef = f_int();
            ef.domain = Some(zed_zir::DomainSummary {
                interval: Some(zed_zir::IntInterval {
                    lo: lo.map(Int::from),
                    hi: hi.map(Int::from),
                }),
                congruence: None,
                finite_set: None,
                is_bottom: false,
            });
            ef
        };
        let (_, r1, p1) = b.begin_function(
            f1,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new({
                    let mut ef = f_int();
                    ef.domain = Some(zed_zir::DomainSummary {
                        interval: None,
                        congruence: None,
                        finite_set: None,
                        is_bottom: false,
                    });
                    ef
                }),
                ParamSpec::new(mk_iv(Some(1), Some(5))),
                ParamSpec::new(mk_iv(Some(-5), Some(-1))),
                ParamSpec::new(mk_iv(Some(-1), Some(5))),
            ],
            true,
            sp(),
        )?;
        let (n_other, v_other) = b.emit_prim(r1, PrimOp::Neg, &[p1[0]], f_int(), sp())?;
        b.set_region_results(r1, &[v_other])?;
        let mut m = b.finish();
        let vidx = VerifyIndex::build(&m);
        assert_eq!(first_impure_node(&m, pc1), Some(pc1));
        assert!(is_node_directly_impure(&m, NodeId(9999)));
        assert!(!is_node_directly_impure(&m, n_other));
        assert!(check_region_fuse_safe(&m, &vidx, r1, &[], &[], Some(r1), 0).is_ok());
        assert!(check_region_fuse_safe(&m, &vidx, r1, &[], &[], None, 0).is_ok());
        assert!(
            check_region_fuse_safe(&m, &vidx, RegionId(99), &[NodeId(9999)], &[], None, 0).is_err()
        );
        assert!(check_region_fuse_safe(&m, &vidx, r0, &[n_other], &[], None, 0).is_err());

        let ridx = ReplayIndex::build(&m);
        assert!(!region_cannot_fail(&m, &ridx, r0));
        assert!(lambda_body_of(&m, &ridx, zed_zir::ValueId(999)).is_none());
        assert!(lambda_arity(&m, &ridx, zed_zir::ValueId(999)).is_none());
        assert!(proved_nonzero_int(&m, &ridx, al_p).is_none());
        assert_eq!(proved_nonzero_int(&m, &ridx, c5), Some(Int::from(5)));
        assert!(proved_nonzero_int(&m, &ridx, c0).is_none());
        assert!(proved_nonzero_int(&m, &ridx, cb).is_none());
        assert_eq!(proved_nonzero_int(&m, &ridx, al_1), Some(Int::one()));
        assert!(proved_nonzero_int(&m, &ridx, al_0).is_none());
        assert!(proved_nonzero_int(&m, &ridx, p1[0]).is_none());
        assert!(proved_nonzero_int(&m, &ridx, p1[1]).is_none());
        assert_eq!(proved_nonzero_int(&m, &ridx, p1[2]), Some(Int::one()));
        assert_eq!(proved_nonzero_int(&m, &ridx, p1[3]), Some(Int::from(-1)));
        assert!(proved_nonzero_int(&m, &ridx, p1[4]).is_none());

        let mut ctx_d = LawReplayContext::strict();
        ctx_d
            .port_commutativity
            .insert(port_sym, PortCommutePolicy::DistinctKeys);
        assert!(
            check_port_commutation(
                &m,
                &ridx,
                &ctx_d,
                (pc_rd, port_sym),
                (pc_tup, port_sym),
                false
            )
            .is_none()
        );
        assert!(
            check_port_commutation(
                &m,
                &ridx,
                &ctx_d,
                (pc_tup, port_sym),
                (pc1, port_sym),
                false
            )
            .is_none()
        );
        let mut ctx_k = LawReplayContext::strict();
        ctx_k
            .port_commutativity
            .insert(port_sym, PortCommutePolicy::Keypath);
        m.keypaths.push(ValueKeyPath {
            value: c5,
            source: Some(p0[1]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::Rank(0)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let ridx1 = ReplayIndex::build(&m);
        assert!(
            check_port_commutation(&m, &ridx1, &ctx_k, (pc1, port_sym), (pc2, port_sym), false)
                .is_none()
        );
        m.keypaths.push(ValueKeyPath {
            value: c6,
            source: Some(p0[2]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let ridx2 = ReplayIndex::build(&m);
        assert!(
            check_port_commutation(&m, &ridx2, &ctx_k, (pc1, port_sym), (pc2, port_sym), false)
                .is_none()
        );
        m.keypaths[1].source = Some(p0[1]);
        let ridx3 = ReplayIndex::build(&m);
        assert!(
            check_port_commutation(&m, &ridx3, &ctx_k, (pc1, port_sym), (pc2, port_sym), false)
                .is_none()
        );

        if let Some(reg) = m.regions.get_mut(r1) {
            reg.nodes.push(NodeId(9999));
        }
        assert!(check_region_fuse_safe(&m, &vidx, r1, &[n_other], &[], None, 0).is_err());
    }

    {
        let mut b = ModuleBuilder::new();
        let (id0, r0, p0) = b.begin_function(f0, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(id0);
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, u_kp) = b.emit_prim(r0, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_th) = b.emit_prim(r0, PrimOp::ArrayMake, &[c0], uniq_arr, sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0]])?;
        let (_, th) = b.emit_theta(r0, tb, &[c0], &[f_int()], sp())?;
        let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb0, &[c0])?;
        let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb1, &[c0])?;
        let (gn, _) = b.emit_gamma(r0, p0[0], &[], &[gb0, gb1], &[f_int()], sp())?;
        b.set_region_results(r0, &[th[0]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: c0,
            source: Some(u_kp),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(u_kp)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        if let Some(NodeKind::Gamma { branches }) = m.nodes.get(gn).map(|n| n.kind) {
            let s = branches.start as usize;
            m.region_pool[s + 1] = gb0;
        }
        if let Some(dup_fn) = m.funcs.get(id0).cloned() {
            m.funcs.push(dup_fn);
        }
        let bad = find_multi_use_unique_values(&m);
        assert!(bad.contains(&u_kp));
        assert!(bad.contains(&u_th));
        if let Some(NodeKind::Gamma { branches }) = m.nodes.get(gn).map(|n| n.kind) {
            m.region_pool[branches.start as usize] = RegionId(99);
        }
        let _ = find_multi_use_unique_values(&m);
    }
    Ok(())
}

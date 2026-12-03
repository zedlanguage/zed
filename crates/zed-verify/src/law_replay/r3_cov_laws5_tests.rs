//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `fuse_check/{guards,
//! prune}` and `law_replay/{guards, monoid}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId,
    NodeKind, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueKeyPath,
    ZirType, alpha_hash_module,
};

use crate::cert::AlgebraLawId;
use crate::fuse_check::guards::{
    check_region_fuse_safe, first_impure_node, is_node_directly_impure,
};
use crate::fuse_check::index::VerifyIndex;
use crate::fuse_check::prune::find_multi_use_unique_values;

use super::guards::{lambda_arity, lambda_body_of, proved_nonzero_int, region_cannot_fail};
use super::incremental::IncrementalReplayState;
use super::incremental_hash::{finalize_region_digest, hash_node_and_outputs};
use super::index::{EmitSite, ReplayBatch, ReplayIndex};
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

#[test]
fn cov_incremental_return_child_region_and_unique_conflicts() -> Res {
    let mut interner = Interner::new();
    let f0 = interner.intern("inc5_f0");
    let f1 = interner.intern("inc5_f1");
    let f_arr_u = EdgeFact {
        alias: AliasClass::Unique,
        ..EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
    };
    let mut b = ModuleBuilder::new();
    let (fid0, r0, p0) = b.begin_function(
        f0,
        &[ParamSpec::new(f_arr_u), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(fid0);
    let (_, c2) = b.emit_const(r0, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (gb_dead, _) = b.emit_const(gb0, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (n_gam, g_out) = b.emit_gamma(r0, p0[1], &[c2], &[gb0, gb1], &[f_int()], sp())?;
    let n_ret = b.emit_return(r0, &[g_out[0]], sp())?;
    b.set_region_results(r0, &[g_out[0]])?;
    let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], false, sp())?;
    b.set_region_results(r1, &[p1[0]])?;
    let m0 = b.finish();
    let h0 = alpha_hash_module(&m0, &interner)?;

    let mut st = IncrementalReplayState::new(&m0, h0, &interner);
    let mut b_child = ReplayBatch::new(&st.module, vec![gb_dead.0], vec![gb_dead], vec![0]);
    b_child.mark_dead(gb_dead);
    st.commit_batch(b_child, AlgebraLawId::DeadPruning, 0, &interner)?;
    let mut b_sub = ReplayBatch::new(&st.module, vec![n_ret.0], vec![n_ret], vec![0]);
    b_sub.substitute(g_out[0], c2);
    st.commit_batch(b_sub, AlgebraLawId::DeadPruning, 1, &interner)?;
    let mut b_rm = ReplayBatch::new(&st.module, vec![n_ret.0], vec![n_ret], vec![0]);
    b_rm.mark_dead(n_ret);
    st.commit_batch(b_rm, AlgebraLawId::DeadPruning, 2, &interner)?;
    let mut b_em = ReplayBatch::new(&st.module, vec![n_gam.0], vec![n_gam], vec![0]);
    let _ = b_em.emit_node(
        &mut st.module,
        EmitSite::before(r0, n_gam, sp()),
        NodeKind::Return,
        &[c2],
        &[],
    );
    st.commit_batch(b_em, AlgebraLawId::DeadPruning, 3, &interner)?;
    let mut b_gam = ReplayBatch::new(&st.module, vec![n_gam.0], vec![n_gam], vec![0]);
    b_gam.mark_dead(n_gam);
    st.commit_batch(b_gam, AlgebraLawId::DeadPruning, 4, &interner)?;

    let mut st_xr = IncrementalReplayState::new(&m0, h0, &interner);
    let mut b_xr = ReplayBatch::new(&st_xr.module, vec![gb_dead.0], vec![gb_dead], vec![0]);
    let _ = b_xr.emit_prim(
        &mut st_xr.module,
        EmitSite::before(gb0, gb_dead, sp()),
        PrimOp::ArrayLen,
        &[p0[0]],
        f_int(),
    );
    st_xr.commit_batch(b_xr, AlgebraLawId::DeadPruning, 0, &interner)?;

    let mut mk = m0;
    let c2_nid = NodeId(0);
    mk.keypaths.push(ValueKeyPath {
        value: c2,
        source: None,
        transform: LineageTransform::Root,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    });
    let idx_kp = ReplayIndex::build(&mk);
    let vds = vec![Some(zed_hash::Digest::ZERO); mk.values.len()];
    let rds = vec![Some(zed_hash::Digest::ZERO); mk.regions.len()];
    assert!(hash_node_and_outputs(&mk, &idx_kp, c2_nid, &vds, &rds, &interner).is_none());
    mk.edge_facts[0].alias = AliasClass::Region(r0);
    assert!(
        finalize_region_digest(
            &mk,
            r0,
            &vds,
            &[],
            &[],
            &std::collections::BTreeMap::new(),
            &interner
        )
        .is_none()
    );
    Ok(())
}

#[test]
fn cov_subst_unique_into_child_region_falls_back_to_tier3() -> Res {
    // Regression for R3-R2-T1 Finding (2b): `s_val` (Shared, defined in `r0`) has
    // `use_count == 1` ONLY inside child `Lambda` `lr`; substituting `s_val -> u_val`
    // (0-use Unique in `r0`) forces Tier-3 compaction and downgrades `u_val` to `Shared`.
    let mut interner = Interner::new();
    let f0 = interner.intern("f2b_0");
    let f1 = interner.intern("f2b_1");
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_arr_u = EdgeFact {
        alias: AliasClass::Unique,
        ..f_arr.clone()
    };

    for (use_as_result, with_kp) in [(false, false), (true, false), (false, true)] {
        let mut b = ModuleBuilder::new();
        let (fid0, r0, p0) = b.begin_function(
            f0,
            &[
                ParamSpec::new(f_arr.clone()),
                ParamSpec::new(f_arr_u.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid0);
        let (lr, _) = b.create_region(RegionKind::Lambda, &[])?;
        let ret_ty = if use_as_result {
            b.set_region_results(lr, &[p0[0]])?;
            ZirType::Array(Box::new(ZirType::Int))
        } else {
            let (_, len_v) = b.emit_prim(lr, PrimOp::ArrayLen, &[p0[0]], f_int(), sp())?;
            b.set_region_results(lr, &[len_v])?;
            ZirType::Int
        };
        let (n_lam, lam_v) = b.emit_lambda(
            r0,
            lr,
            0,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![],
                results: vec![ret_ty],
            }),
            sp(),
        )?;
        b.set_region_results(r0, &[lam_v])?;
        let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], false, sp())?;
        b.set_region_results(r1, &[p1[0]])?;
        let mut m = b.finish();
        if with_kp {
            m.keypaths.push(ValueKeyPath {
                value: lam_v,
                source: None,
                transform: LineageTransform::Root,
                keypath: KeyPath::root(),
                origin: OriginDescriptor::new(None, sp()),
            });
        }
        let h = alpha_hash_module(&m, &interner)?;
        let mut st = IncrementalReplayState::new(&m, h, &interner);
        let mut batch = ReplayBatch::new(&st.module, vec![n_lam.0], vec![n_lam], vec![0]);
        batch.substitute(p0[0], p0[1]);
        st.commit_batch(batch, AlgebraLawId::DeadPruning, 0, &interner)?;
        assert!(find_multi_use_unique_values(&st.module).is_empty());
        assert_eq!(st.current_digest, alpha_hash_module(&st.module, &interner)?);
    }
    // Same-region 1-use subst of Shared -> 0-use Unique stays in Tier-1 (`subst_reaches_other_region == false`).
    for mode in 0u8..3 {
        let mut b = ModuleBuilder::new();
        let (fid0, r0, p0) = b.begin_function(
            f0,
            &[
                ParamSpec::new(f_arr.clone()),
                ParamSpec::new(f_arr_u.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid0);
        let (n_anchor, anchor_out) = match mode {
            1 => (
                b.emit_const(r0, ConstVal::Int(Int::one()), f_int(), sp())?
                    .0,
                p0[0],
            ),
            2 => {
                let (ln, _) = b.emit_prim(r0, PrimOp::ArrayLen, &[p0[0]], f_int(), sp())?;
                let (_, cv) = b.emit_const(r0, ConstVal::Int(Int::one()), f_int(), sp())?;
                (ln, cv)
            }
            _ => b.emit_prim(r0, PrimOp::ArrayLen, &[p0[0]], f_int(), sp())?,
        };
        b.set_region_results(r0, &[anchor_out])?;
        let m_same = b.finish();
        let h_same = alpha_hash_module(&m_same, &interner)?;
        let mut st_same = IncrementalReplayState::new(&m_same, h_same, &interner);
        let mut batch_same =
            ReplayBatch::new(&st_same.module, vec![n_anchor.0], vec![n_anchor], vec![0]);
        if mode == 2 {
            batch_same.mark_dead(n_anchor);
        }
        batch_same.substitute(p0[0], p0[1]);
        st_same.commit_batch(batch_same, AlgebraLawId::DeadPruning, 0, &interner)?;
        st_same.sync_all_dirty_regions();
        assert_eq!(
            st_same.current_digest,
            alpha_hash_module(&st_same.module, &interner)?
        );
    }
    Ok(())
}

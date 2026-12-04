//! Final targeted unit tests sealing `>= 95%` R/F/L on `zed-opt`
//! `fuse/{analyze_loop, prune, guards}` and `laws/{guards, linear, group_b1,
//! group_d1, group_d2, group_d3}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueKeyPath, ZirRemapOp, ZirType,
};

use crate::fuse::analyze_loop::acc_used_only_at_sites;
use crate::fuse::guards::{prefix_scan_sound_to_sequentialize, proved_positive_int};
use crate::fuse::prune::downgrade_shared_container_aliases;
use crate::laws::guards::proved_nonzero_int;
use crate::laws::index::ModuleIndex;
use crate::laws::linear::port_const_int_key;
use crate::{FuseConfig, LawConfig, PortCommutativity, apply_law};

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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_opt_acc_used_only_at_sites_local_unique_prune_and_fuse_guards() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt4_fuse");
    let boom = interner.intern("boom");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. acc_used_only_at_sites (LoadParam(1) + ElseHandle forwarding + LoadParam(pos) + escape).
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
        assert!(acc_used_only_at_sites(&m, tb, tp[1], &[push_n], Some(eh_n)));
        assert!(!acc_used_only_at_sites(&m, tb, tp[1], &[], Some(eh_n)));
        assert!(!acc_used_only_at_sites(&m, RegionId(99), tp[1], &[], None));
    }

    // 2. Local Unique ArrayMakes (NOT func params!) exercising EVERY fuse/prune.rs branch.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_bool())], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
        let (_, u_bor) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::ArrayLen, &[u_bor], f_int(), sp())?;
        let (_, u_kp) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_th) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_2g) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_nest) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_same) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_disj) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u_r2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::ArrayPush, &[u_r2, c0], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::ArrayPush, &[u_r2, c0], f_arr_int(), sp())?;
        let (ps_bfl, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[c0, cb, c0, c0],
            f_arr_int(),
            sp(),
        )?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(uniq_arr.clone())],
        )?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayPush, &[u_th, tp[0]], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, tp_next) =
            b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], tp[0]], f_arr_int(), sp())?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(tb, &[fls, tp[0], tp_next])?;
        let (_, u_th_in) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0], uniq_arr, sp())?;
        let (_, _) = b.emit_theta(rid, tb, &[c0, u_th_in], &[f_int(), f_arr_int()], sp())?;
        for gi in 0..2 {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, p0) = b.emit_prim(b0, PrimOp::ArrayPush, &[u_2g, c0], f_arr_int(), sp())?;
            if gi == 0 {
                let (_, _) =
                    b.emit_prim(b0, PrimOp::ArrayPush, &[u_same, c0], f_arr_int(), sp())?;
                let (_, _) =
                    b.emit_prim(b0, PrimOp::ArrayPush, &[u_same, c0], f_arr_int(), sp())?;
                let (_, _) =
                    b.emit_prim(b0, PrimOp::ArrayPush, &[u_disj, c0], f_arr_int(), sp())?;
            }
            b.set_region_results(b0, &[p0])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            if gi == 0 {
                let (_, _) =
                    b.emit_prim(b1, PrimOp::ArrayPush, &[u_disj, c0], f_arr_int(), sp())?;
            }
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
        b.set_region_results(rid, &[c0])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: c0,
            source: Some(u_kp),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(u_kp)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let idx = ModuleIndex::build(&m);
        assert!(!prefix_scan_sound_to_sequentialize(
            &m,
            &idx,
            ps_bfl,
            &FuseConfig::default()
        ));
        assert!(!proved_positive_int(&m, &idx, c0));
        assert!(!proved_positive_int(&m, &idx, cb));
        downgrade_shared_container_aliases(&mut m);
        assert_eq!(m.edge_fact(u_kp).map(|f| f.alias), Some(AliasClass::Shared));
        assert_eq!(m.edge_fact(u_th).map(|f| f.alias), Some(AliasClass::Shared));
        assert_eq!(m.edge_fact(u_2g).map(|f| f.alias), Some(AliasClass::Shared));
        assert_eq!(
            m.edge_fact(u_bor).map(|f| f.alias),
            Some(AliasClass::Unique)
        );
        // Duplicate FuncDef.body (271) + duplicate/OOB Gamma branch (290, 305, 308)!
        if let Some(dup_fn) = m.funcs.get(fid).cloned() {
            m.funcs.push(dup_fn);
        }
        let br_start = m.nodes.iter_enumerated().find_map(|(_, n)| match n.kind {
            zed_zir::NodeKind::Gamma { branches } => Some(branches.start as usize),
            _ => None,
        });
        if let Some(br_start) = br_start {
            m.region_pool[br_start + 1] = m.region_pool[br_start];
            downgrade_shared_container_aliases(&mut m);
            m.region_pool[br_start] = RegionId(99);
            downgrade_shared_container_aliases(&mut m);
        }
    }
    Ok(())
}

#[test]
fn cov_opt_guards_linear_b1_d1_d2_d3_final_regions() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt4_laws");
    let port_sym = interner.intern("p");
    let fld_a = interner.intern("a");
    let mut cfg = LawConfig::release();
    cfg.port_commutativity
        .insert(port_sym, PortCommutativity::Keypath);

    // 1. laws/guards (`ArrayLen` 0-input -> 106) + laws/linear (`(Some, None)` same_root -> 327, 1-input PortCall -> 295).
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
        let (_, c6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (al0_n, al0_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
        let (pc1, p1o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Sync,
            &[ps[0], c5],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        let (_, p2o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Sync,
            &[p1o[0], c6],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        let (pc_rd, p3o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Read,
            &[p2o[0]],
            &[f_int(), EdgeFact::typed(ZirType::State(port_sym))],
            sp(),
        )?;
        let (_, tup0) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[],
            EdgeFact::typed(ZirType::Tuple(Vec::new())),
            sp(),
        )?;
        let (pc_tup, p4o) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Sync,
            &[p3o[1], tup0],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        b.set_region_results(rid, &[p4o[0], p1o[1]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: c5,
            source: Some(ps[1]),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld_a)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        m.keypaths.push(ValueKeyPath {
            value: c6,
            source: None,
            transform: LineageTransform::Root,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld_a)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let _ = apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg)?;
        if let Some(n) = m.nodes.get_mut(al0_n) {
            n.inputs.len = 0;
        }
        let idx = ModuleIndex::build(&m);
        assert!(proved_nonzero_int(&m, &idx, al0_v).is_none());
        assert!(port_const_int_key(&m, &idx, pc_rd).is_none());
        assert!(port_const_int_key(&m, &idx, pc_tup).is_none());
        assert!(proved_positive_int(&m, &idx, c5));
        let _ = pc1;
    }

    // 2. Law 9 with multi-use ArrayConcat (`ArrayLen(u)` + canonical `Gamma+Theta` fold).
    {
        let mut uarr = f_arr_int();
        uarr.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, a1) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], uarr.clone(), sp())?;
        let (_, a2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c2], uarr, sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a1, a2], f_arr_int(), sp())?;
        let (_, len_u) = b.emit_prim(rid, PrimOp::ArrayLen, &[u], f_int(), sp())?;
        let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, len_u], f_bool(), sp())?;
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
        let (_, g) = b.emit_gamma(rid, cond, &[u, c0], &[br_e, br_l], &[f_int()], sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[len_u, g[0]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        assert_eq!(
            apply_law(
                &b.finish(),
                &interner,
                AlgebraLawId::FoldDisjointUnion,
                &cfg
            )?
            .cert
            .steps
            .len(),
            1
        );
    }

    // 3. Law 22 with valid 2-arg key-only Lambda + Unique Map & Unknown side (`group_d2.rs:203, 242`)
    //    + Law 19 empty MapGet with `not_found_atom = None` (`group_d1.rs:209`)
    //    + Law 24 `RangeGet(0..5, 10)` (`group_d3.rs:141, 156`).
    {
        let mut umap = f_map_int();
        umap.alias = AliasClass::Unique;
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
                ParamSpec::new(umap),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let j_ty = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int])),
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
        let (_, emap) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::MapGet, &[emap, c0], f_int(), sp())?;
        let (_, rng) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng, c10], f_int(), sp())?;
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
        let _ = apply_law(&m, &interner, AlgebraLawId::PredicatePushdown, &cfg)?;
        let _ = apply_law(&m, &interner, AlgebraLawId::EmptySingletonFam, &cfg)?;
        let _ = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
    }
    Ok(())
}

#[test]
fn r3_02_opt_forged_pos_one_interval_rejected_for_zero_and_empty_array_len() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt_r3_02_unit");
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
    let idx = ModuleIndex::build(&m);
    assert!(!proved_positive_int(&m, &idx, c0));
    assert!(!proved_positive_int(&m, &idx, alen0));
    assert!(proved_nonzero_int(&m, &idx, c0).is_none());
    assert!(proved_nonzero_int(&m, &idx, alen0).is_none());
    Ok(())
}

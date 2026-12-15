//! Targeted unit tests sealing `>= 95%` R/F/L coverage on the remaining
//! `zed-opt` borderline modules: `laws/{guards, group_b1_scan, group_b1,
//! group_d1, group_d2, group_d3, linear}` and `fuse/{analyze_loop, guards, prune}`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp,
    PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirAdKind, ZirAdSite, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
};

use crate::fuse::guards::prefix_scan_sound_to_sequentialize;
use crate::fuse::prune::downgrade_shared_container_aliases;
use crate::laws::guards::{lambda_arity, lambda_body_of, proved_nonzero_int, static_failure_atom};
use crate::laws::index::ModuleIndex;
use crate::laws::linear::port_const_int_key;
use crate::{
    AdOptConfig, FuseConfig, LawConfig, PortCommutativity, apply_law, fuse_module,
    optimize_ad_module,
};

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
fn cov_opt_guards_linear_b1_b1scan_d1_d2_d3_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt3_laws");
    let port_sym = interner.intern("p");
    let fld_a = interner.intern("a");
    let fld_b = interner.intern("b");
    let mut cfg = LawConfig::release();
    cfg.port_commutativity
        .insert(port_sym, PortCommutativity::Keypath);

    // 1. laws/guards.rs `?` None paths + laws/linear.rs KeyStep::ConstKey/Rank/DynamicKey + TupleMake.
    {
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
        let (_, c5b) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[p1_out[1], p2_out[1]], f_int(), sp())?;
        b.set_region_results(rid, &[p2_out[0], sum])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: tup_i,
            source: Some(ps[0]),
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
            value: tup_b,
            source: Some(ps[0]),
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
        let idx = ModuleIndex::build(&m);
        assert!(proved_nonzero_int(&m, &idx, ValueId(9999)).is_none());
        assert!(proved_nonzero_int(&m, &idx, alen_p).is_none());
        assert!(proved_nonzero_int(&m, &idx, alen_a).is_none());
        assert!(proved_nonzero_int(&m, &idx, c0).is_none());
        assert!(static_failure_atom(&m, &idx, ValueId(9999)).is_none());
        assert!(lambda_body_of(&m, &idx, ps[1]).is_none());
        assert!(lambda_arity(&m, &idx, ps[1]).is_none());
        assert_eq!(port_const_int_key(&m, &idx, pc1), Some(Int::from(5)));
        assert!(port_const_int_key(&m, &idx, pc2).is_none());
        let _ = apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg)?;
        let _ = apply_law(&m, &interner, AlgebraLawId::EmptySingletonFam, &cfg)?;
    }

    // 2. Law 8 Unknown output (`group_b1_scan.rs:39`) + Law 9 Unique SetUnion (`group_b1.rs:398-399`).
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
        let (_, s1) = b.emit_prim(rid, PrimOp::SetMake, &[c1], uset.clone(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c2], uset, sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_int(), sp())?;
        let (_, p1) = b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, sent, c0], f_int(), sp())?;
        let (_, arr1) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
        let (_, _) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr1, fl, sent, c0],
            EdgeFact::typed(ZirType::Unknown),
            sp(),
        )?;
        b.set_region_results(rid, &[p1])?;
        let m = b.finish();
        let _ = apply_law(&m, &interner, AlgebraLawId::SingletonFold, &cfg)?;
        let _ = apply_law(&m, &interner, AlgebraLawId::FoldDisjointUnion, &cfg)?;
    }

    // 3. Law 22 Unknown side + Unique side + non-Lambda pred (`group_d2.rs:203, 224, 242`)
    //    + Law 24 non-const Range/MapMake (`group_d3.rs:135, 200, 203`).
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
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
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
        let (dn, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[jv, ps[2]],
            EdgeFact::typed(j_ty),
            sp(),
        )?;
        let (_, rng_d) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, ps[2]],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (_, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_d, c0], f_int(), sp())?;
        let (_, mp) = b.emit_prim(rid, PrimOp::MapMake, &[ps[2], c0], f_map_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::MapGet, &[mp, c0], f_int(), sp())?;
        let (_, _) = b.emit_prim(rid, PrimOp::MapGet, &[mp, ps[2]], f_int(), sp())?;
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
        let _ = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
    }
    Ok(())
}

#[test]
fn cov_opt_fuse_analyze_loop_load_param_guards_and_prune_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("opt3_fuse");
    let port_sym = interner.intern("io");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // Two fusible Merger loops whose ThetaBody uses LoadParam(1) inside a nested GammaBranch
    // (covers fuse/analyze_loop.rs:271-296) + PrefixScan with bad lambda (fuse/guards.rs:175, 211)
    // + PortCall (fuse/guards.rs:363) + sibling Gamma Unique reuse (fuse/prune.rs:349-447).
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(uniq_arr.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[c0, len], f_bool(), sp())?;

    let emit_lp_sum = |b: &mut ModuleBuilder| -> Result<ValueId, Box<dyn Error>> {
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[c0])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, lp_acc) = b.emit_load_param(tb, 1, f_int(), sp())?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, lp_in) = b.emit_load_param(g0, 0, f_int(), sp())?;
        let (_, s0) = b.emit_prim(g0, PrimOp::Add, &[lp_acc, x], f_int(), sp())?;
        let _ = lp_in;
        b.set_region_results(g0, &[s0])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, s1) = b.emit_prim(g1, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        b.set_region_results(g1, &[s1])?;
        let (_, gv) = b.emit_gamma(tb, ps[1], &[c0], &[g0, g1], &[f_int()], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[ct, ni, gv[0]])?;
        let (_, t) = b.emit_theta(lb, tb, &[c0, c0], &[f_int(), f_int()], sp())?;
        b.set_region_results(lb, &[t[1]])?;
        let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        Ok(g[0])
    };

    let s1 = emit_lp_sum(&mut b)?;
    let s2 = emit_lp_sum(&mut b)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    let (_, fl20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (lr1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr1, &[lp1[0]])?;
    let (_, lam1) = b.emit_lambda(
        rid,
        lr1,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (ps_bad1, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[0], fl20, lam1, c0],
        f_arr_int(),
        sp(),
    )?;
    let (_, pc_out) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Sync,
        &[ps[3], c1],
        &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
        sp(),
    )?;
    // Sibling Gamma consuming Unique ps[2] + also referenced in root -> fuse/prune.rs!
    let (ub0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, up0) = b.emit_prim(ub0, PrimOp::ArrayPush, &[ps[2], sum], f_arr_int(), sp())?;
    b.set_region_results(ub0, &[up0])?;
    let (ub1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, up1) = b.emit_prim(
        ub1,
        PrimOp::ArrayPush,
        &[ps[2], pc_out[1]],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(ub1, &[up1])?;
    let (_, ug) = b.emit_gamma(rid, ps[1], &[], &[ub0, ub1], &[f_arr_int()], sp())?;
    b.set_region_results(rid, &[pc_out[0], ug[0]])?;
    let mut m = b.finish();
    let idx = ModuleIndex::build(&m);
    assert!(!prefix_scan_sound_to_sequentialize(
        &m,
        &idx,
        ps_bad1,
        &FuseConfig::default()
    ));
    downgrade_shared_container_aliases(&mut m);
    let _ = fuse_module(&m, &interner, &FuseConfig::default())?;
    Ok(())
}

fn affine_reindex_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

#[test]
fn reindex_fusion_rejects_arity2_key_lambdas_and_ad_opt_scopes_reals() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let p_map = [ParamSpec::new(f_map_int())];
    let (fid, rid, ps) = b.begin_function(it.intern("law2_a2"), &p_map, true, sp())?;
    b.set_entry(fid);
    let (l1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(l1, &[lp1[0]])?;
    let fn1 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, u_lam) = b.emit_lambda(rid, l1, 1, 1, &[], fn1, sp())?;
    let p_int2 = [ParamSpec::new(f_int()), ParamSpec::new(f_int())];
    let (l2, lp2) = b.create_region(RegionKind::Lambda, &p_int2)?;
    b.set_region_results(l2, &[lp2[0]])?;
    let fn2 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, b_lam) = b.emit_lambda(rid, l2, 2, 1, &[], fn2, sp())?;
    let spec = affine_reindex_spec(&it);
    let mut cur = ps[0];
    // Both `(b_lam -> u_lam)` and `(u_lam -> b_lam)` must be rejected (0 rewrites).
    for lam in [b_lam, u_lam, b_lam] {
        (_, cur) = b.emit_reindex(rid, cur, lam, None, spec.clone(), f_map_int(), sp())?;
    }
    b.set_region_results(rid, &[cur])?;
    let res = apply_law(
        &b.finish(),
        &it,
        AlgebraLawId::ReindexFusion,
        &LawConfig::default(),
    )?;
    assert_eq!(res.stats.rewrites_applied, 0);

    // Scoped `#reals` AD cleanup: non-AD and strict-IEEE AD functions keep `x * 0.0`.
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let fp1 = [ParamSpec::new(f_f64.clone())];
    let mut ba = ModuleBuilder::new();
    let mut add_mul_zero = |sym, exp| -> Result<zed_zir::FuncId, zed_zir::ZirError> {
        let (f, r, p) = ba.begin_function(sym, &fp1, exp, sp())?;
        let (_, z) = ba.emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f_f64.clone(), sp())?;
        let (_, m) = ba.emit_prim(r, PrimOp::Mul, &[p[0], z], f_f64.clone(), sp())?;
        ba.set_region_results(r, &[m])?;
        Ok(f)
    };
    let f_user = add_mul_zero(it.intern("user_ieee"), true)?;
    let f_strict = add_mul_zero(it.intern("ad_strict"), true)?;
    let f_hlp = add_mul_zero(SymId(0x7800_0001), false)?;
    let (f_reals, rr, pr) = ba.begin_function(it.intern("ad_reals"), &fp1, true, sp())?;
    let (_, bt) = ba.emit_const(rr, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = ba.create_region(RegionKind::GammaBranch, &[])?;
    let f64s = std::slice::from_ref(&f_f64);
    let (_, cu) = ba.emit_apply(br0, ApplyTarget::Direct(f_user), &[pr[0]], f64s, sp())?;
    ba.set_region_results(br0, &cu)?;
    let (br1, _) = ba.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ch) = ba.emit_apply(br1, ApplyTarget::Direct(f_hlp), &[pr[0]], f64s, sp())?;
    let (_, z_r) = ba.emit_const(br1, ConstVal::F64(CanonF64::new(0.0)), f_f64.clone(), sp())?;
    let (_, ar) = ba.emit_prim(br1, PrimOp::Add, &[ch[0], z_r], f_f64.clone(), sp())?;
    ba.set_region_results(br1, &[ar])?;
    let (_, gr) = ba.emit_gamma(rr, bt, &[], &[br0, br1], f64s, sp())?;
    ba.set_region_results(rr, &gr)?;
    let mut ma = ba.finish();
    let mk_site = |func, use_reals| ZirAdSite {
        func,
        primal_func: f_user,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    };
    ma.ad_sites = vec![mk_site(f_strict, false), mk_site(f_reals, true)];
    let strict_out = optimize_ad_module(&ma, &AdOptConfig::strict_ieee())?;
    assert_eq!(strict_out.stats.identities_folded, 0);
    let out = optimize_ad_module(&ma, &AdOptConfig::reals())?;
    assert_eq!(out.stats.identities_folded, 2);
    for fid in [f_user, f_strict] {
        let body = out.module.funcs.get(fid).ok_or("missing func")?.body;
        let reg = out.module.regions.get(body).ok_or("missing reg")?;
        let has_mul = reg.nodes.iter().any(|&n| {
            out.module
                .nodes
                .get(n)
                .is_some_and(|nd| matches!(nd.kind, NodeKind::Prim(PrimOp::Mul)))
        });
        assert!(has_mul);
    }
    Ok(())
}

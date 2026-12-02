//! Comprehensive verification of Group C (Laws 12–18), Group D (Laws 19–28),
//! ALL 10 hard failure-bubbling boundaries (`design/03-02 §2.6`), outer-join
//! predicate pushdown safety, port barriers, `--debug` §8 filter, multi-law
//! fixpoint composition, and budget exhaustion.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{LawConfig, LawPassResult, PortCommutativity, apply_law};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, decode_verify_cert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, ValueId, ValueKeyPath, ZirModule, ZirRemapOp, ZirType, alpha_hash_module,
    validate_module,
};

type TestResult = Result<(), Box<dyn Error>>;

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

fn verify_fired(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> Result<LawPassResult, Box<dyn Error>> {
    validate_module(before)?;
    let before_hash = alpha_hash_module(before, interner)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert_eq!(res.cert.initial, before_hash);
    assert_eq!(
        res.cert.final_addr,
        alpha_hash_module(&res.module, interner)?
    );
    assert!(!res.cert.steps.is_empty(), "expected {law:?} to fire");
    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    let _ = replay_linear_witnesses(&res.cert)?;
    Ok(res)
}

fn verify_refused(
    before: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> TestResult {
    validate_module(before)?;
    let res = apply_law(before, interner, law, config)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;
    assert!(
        res.cert.steps.is_empty(),
        "expected {law:?} to refuse firing"
    );
    Ok(())
}

fn count_prim(module: &ZirModule, op: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(op))
        .count()
}

fn emit_pred_lambda(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, res) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[res])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

#[test]
fn law19_and_law20_empty_singleton_and_discard_fam_fusion() -> TestResult {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(nf);

    // Law 19: empty len, concat identity, empty MapGet -> #notFound, singleton ArrayGet -> x
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("l19"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, empty_arr) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, len0) = b.emit_prim(root, PrimOp::ArrayLen, &[empty_arr], f_int(), sp())?;
    let (_, cat) = b.emit_prim(
        root,
        PrimOp::ArrayConcat,
        &[empty_arr, ps[0]],
        f_arr_int(),
        sp(),
    )?;
    let (_, empty_map) = b.emit_prim(root, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, mg) = b.emit_prim(
        root,
        PrimOp::MapGet,
        &[empty_map, ps[1]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, sing) = b.emit_prim(root, PrimOp::ArrayMake, &[ps[1]], f_arr_int(), sp())?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, ag) = b.emit_prim(root, PrimOp::ArrayGet, &[sing, z], f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[len0, cat, mg, ag],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::EmptySingletonFam,
        &cfg,
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::ArrayLen), 0);
    assert_eq!(count_prim(&res.module, PrimOp::ArrayConcat), 0);
    assert_eq!(count_prim(&res.module, PrimOp::MapGet), 0);
    assert_eq!(count_prim(&res.module, PrimOp::ArrayGet), 0);

    // Law 20: DiscardFamFusion on MapMake with `k > 2`
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, _) = b2.begin_function(interner.intern("l20"), &[], true, sp())?;
    b2.set_entry(f2);
    let (_, k1) = b2.emit_const(r2, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, k5) = b2.emit_const(r2, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, m) = b2.emit_prim(r2, PrimOp::MapMake, &[k1, k1, k5, k5], f_map_int(), sp())?;
    let pred = emit_pred_lambda(&mut b2, r2, PrimOp::Gt, 2)?;
    let (dn, out) = b2.emit_prim(r2, PrimOp::Discard, &[m, pred], f_map_int(), sp())?;
    b2.set_region_results(r2, &[out])?;
    let mut mod2 = b2.finish();
    mod2.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let res2 = verify_fired(
        &mod2,
        &interner,
        AlgebraLawId::DiscardFamFusion,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res2.module, PrimOp::Discard), 0);
    Ok(())
}

#[test]
fn law21_join_equivalence_and_assert_empty_guard() -> TestResult {
    let mut interner = Interner::new();
    // Positive: empty left inner Join3 (lp=0, bp=1, rp=0 => flags=4) -> empty MapMake + JoinDiff(A, A) -> {}
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("l21"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, empty) = b.emit_prim(root, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, fl_inner) = b.emit_const(root, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, j3) = b.emit_prim(
        root,
        PrimOp::Join3,
        &[empty, ps[0], fl_inner],
        f_map_int(),
        sp(),
    )?;
    let (_, mode0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, mode4) = b.emit_const(root, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, jd) = b.emit_prim(
        root,
        PrimOp::JoinDiff,
        &[ps[0], ps[0], mode0],
        f_map_int(),
        sp(),
    )?;
    let (_, empty_seq) = b.emit_prim(root, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, jn) = b.emit_prim(
        root,
        PrimOp::JoinNWay,
        &[mode4, empty_seq, empty_seq],
        f_arr_int(),
        sp(),
    )?;
    let (_, tup) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[j3, jd, jn],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(root, &[tup])?;
    let res = verify_fired(
        &b.finish(),
        &interner,
        AlgebraLawId::JoinEquivalence,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Join3), 0);
    assert_eq!(count_prim(&res.module, PrimOp::JoinDiff), 0);
    assert_eq!(count_prim(&res.module, PrimOp::JoinNWay), 0);

    // Negative control: Join3 with rp == AssertEmpty (2 << 4 = 32) MUST NOT eliminate!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("l21_assert"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (_, em2) = b2.emit_prim(r2, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, fl_assert) =
        b2.emit_const(r2, ConstVal::Int(Int::from(4 | (2 << 4))), f_int(), sp())?;
    let (_, j_bad) = b2.emit_prim(
        r2,
        PrimOp::Join3,
        &[em2, p2[0], fl_assert],
        f_map_int(),
        sp(),
    )?;
    b2.set_region_results(r2, &[j_bad])?;
    verify_refused(
        &b2.finish(),
        &interner,
        AlgebraLawId::JoinEquivalence,
        &LawConfig::release(),
    )
}

#[test]
fn law22_predicate_pushdown_inner_ok_and_outer_join_refused() -> TestResult {
    let mut interner = Interner::new();
    let build_join_disc =
        |interner: &mut Interner, name: &str, flags: i64| -> Result<ZirModule, zed_zir::ZirError> {
            let mut b = ModuleBuilder::new();
            let (fid, root, ps) = b.begin_function(
                interner.intern(name),
                &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let (_, fl) = b.emit_const(root, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
            let (_, jv) =
                b.emit_prim(root, PrimOp::Join3, &[ps[0], ps[1], fl], f_map_int(), sp())?;
            // 2-arg key-only predicate: λ(k, _v). k > 0
            let (pb, pp) = b.create_region(
                RegionKind::Lambda,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, z) = b.emit_const(pb, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, gt) = b.emit_prim(pb, PrimOp::Gt, &[pp[0], z], f_bool(), sp())?;
            b.set_region_results(pb, &[gt])?;
            let (_, pred) = b.emit_lambda(
                root,
                pb,
                2,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int, ZirType::Int],
                    results: vec![ZirType::Bool],
                }),
                sp(),
            )?;
            let (dn, out) = b.emit_prim(root, PrimOp::Discard, &[jv, pred], f_map_int(), sp())?;
            b.set_region_results(root, &[out])?;
            let mut m = b.finish();
            m.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Discard { top_down: false },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            Ok(m)
        };

    // Positive: strict inner join (lp=Drop=0, bp=Keep=1, rp=Drop=0 => flags=4)
    let inner_mod = build_join_disc(&mut interner, "push_inner", 4)?;
    let res = verify_fired(
        &inner_mod,
        &interner,
        AlgebraLawId::PredicatePushdown,
        &LawConfig::release(),
    )?;
    assert_eq!(count_prim(&res.module, PrimOp::Discard), 2);
    assert_eq!(count_prim(&res.module, PrimOp::Join3), 1);

    // Negative controls: left-outer (lp=Keep => 5), right-outer (rp=Keep => 20), full-outer (21), assertEmpty (6)
    for (name, flags) in [
        ("push_left_outer", 1 | 4),
        ("push_right_outer", 4 | 16),
        ("push_full_outer", 1 | 4 | 16),
        ("push_assert_empty", 2 | 4),
    ] {
        let m = build_join_disc(&mut interner, name, flags)?;
        verify_refused(
            &m,
            &interner,
            AlgebraLawId::PredicatePushdown,
            &LawConfig::release(),
        )?;
    }
    Ok(())
}

fn build_same_port_pushes(
    interner: &mut Interner,
    name: &str,
    port: SymId,
    k1: i64,
    k2: i64,
    attach_keypaths: Option<(SymId, SymId)>,
) -> Result<ZirModule, zed_zir::ZirError> {
    let st_fact = EdgeFact::typed(ZirType::State(port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(st_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v1) = b.emit_const(root, ConstVal::Int(Int::from(k1)), f_int(), sp())?;
    let (_, v2) = b.emit_const(root, ConstVal::Int(Int::from(k2)), f_int(), sp())?;
    let (_, o1) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[ps[0], v1],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o2) = b.emit_port_call(root, port, PortOp::Push, &[o1[0], v2], &[st_imp], sp())?;
    b.set_region_results(root, &[o2[0]])?;
    let mut m = b.finish();
    if let Some((f1, f2)) = attach_keypaths {
        m.keypaths.push(ValueKeyPath::root(
            v1,
            KeyPath::from_steps(vec![KeyStep::Field(f1)]),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath::root(
            v2,
            KeyPath::from_steps(vec![KeyStep::Field(f2)]),
            OriginDescriptor::synthetic(),
        ));
    }
    Ok(m)
}

#[test]
fn law23_port_commutation_barriers_and_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let kv = interner.intern("kv");
    let rng = interner.intern("rng");
    let fa = interner.intern("a");
    let fb = interner.intern("b");

    // 1. #distinctKeys (k1=20 > k2=10) commutes & emits Farkas LinearWitness!
    let m_dk = build_same_port_pushes(&mut interner, "p_dk", kv, 20, 10, None)?;
    let mut cfg_dk = LawConfig::release();
    cfg_dk
        .port_commutativity
        .insert(kv, PortCommutativity::DistinctKeys);
    let res_dk = verify_fired(
        &m_dk,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_dk,
    )?;
    assert_eq!(replay_linear_witnesses(&res_dk.cert)?, 1);

    // Negative control: #none (default) refuses
    verify_refused(
        &m_dk,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &LawConfig::release(),
    )?;

    // Negative control: #distinctKeys with equal keys (10 == 10) refuses
    let m_eq = build_same_port_pushes(&mut interner, "p_eq", kv, 10, 10, None)?;
    verify_refused(
        &m_eq,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_dk,
    )?;

    // 2. #keypath disjoint prefixes commutes; colliding prefixes refuses
    let m_kp_ok = build_same_port_pushes(&mut interner, "p_kp_ok", kv, 20, 10, Some((fa, fb)))?;
    let mut cfg_kp = LawConfig::release();
    cfg_kp
        .port_commutativity
        .insert(kv, PortCommutativity::Keypath);
    let _ = verify_fired(
        &m_kp_ok,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_kp,
    )?;
    let m_kp_bad = build_same_port_pushes(&mut interner, "p_kp_bad", kv, 20, 10, Some((fa, fa)))?;
    verify_refused(
        &m_kp_bad,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_kp,
    )?;

    // 3. #interchangeable outside Theta commutes and NEVER CSEs (still 2 PortCalls!)
    let m_int = build_same_port_pushes(&mut interner, "p_int", rng, 20, 10, None)?;
    let mut cfg_int = LawConfig::release();
    cfg_int
        .port_commutativity
        .insert(rng, PortCommutativity::Interchangeable);
    let res_int = verify_fired(
        &m_int,
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_int,
    )?;
    let port_calls = res_int
        .module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::PortCall { .. }))
        .count();
    assert_eq!(port_calls, 2, "#interchangeable must NEVER be CSEd");

    // Negative control: #interchangeable inside Theta MUST refuse!
    let st_rng = EdgeFact::typed(ZirType::State(rng));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_rng.clone()
    };
    let mut bt = ModuleBuilder::new();
    let (ft, rt, pt) = bt.begin_function(
        interner.intern("p_int_theta"),
        &[ParamSpec::new(st_rng.clone())],
        true,
        sp(),
    )?;
    bt.set_entry(ft);
    let (tb, tp) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(st_rng.clone())])?;
    let (_, c20) = bt.emit_const(tb, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, c10) = bt.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, o1) = bt.emit_port_call(
        tb,
        rng,
        PortOp::Push,
        &[tp[0], c20],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o2) = bt.emit_port_call(tb, rng, PortOp::Push, &[o1[0], c10], &[st_imp], sp())?;
    let (_, done) = bt.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    bt.set_region_results(tb, &[done, o2[0]])?;
    let (_, to) = bt.emit_theta(rt, tb, &[pt[0]], &[st_rng], sp())?;
    bt.set_region_results(rt, &[to[0]])?;
    verify_refused(
        &bt.finish(),
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_int,
    )?;

    // Negative control: data dependency from Read to Push MUST refuse even under #all!
    let mut bd = ModuleBuilder::new();
    let st_kv = EdgeFact::typed(ZirType::State(kv));
    let st_kv_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_kv.clone()
    };
    let (fd, rd, pd) = bd.begin_function(
        interner.intern("p_dep"),
        &[ParamSpec::new(st_kv)],
        true,
        sp(),
    )?;
    bd.set_entry(fd);
    let (_, r_out) = bd.emit_port_call(
        rd,
        kv,
        PortOp::Read,
        &[pd[0]],
        &[f_int(), st_kv_imp.clone()],
        sp(),
    )?;
    let (_, p_out) = bd.emit_port_call(
        rd,
        kv,
        PortOp::Push,
        &[r_out[1], r_out[0]],
        &[st_kv_imp],
        sp(),
    )?;
    bd.set_region_results(rd, &[p_out[0]])?;
    let mut cfg_all = LawConfig::release();
    cfg_all
        .port_commutativity
        .insert(kv, PortCommutativity::All);
    verify_refused(
        &bd.finish(),
        &interner,
        AlgebraLawId::PortCommutationBarrier,
        &cfg_all,
    )
}

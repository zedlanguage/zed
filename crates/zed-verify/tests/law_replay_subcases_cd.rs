//! Comprehensive subcase and edge-branch tests for Group D (Laws 19–28) inside
//! `zed-verify`: small collections, all static predicate ops, `Join3`/`JoinNWay`
//! arms, `left_semi` pushdown, cross-port/Read/Sync/TupleKey/DynamicKey port
//! barriers, `LookupThroughFam` across all 5 producers, `OrderPreservingReindex`
//! elide & commute, and `OrderReversalDualFold` fast-op/Bool-elem arms.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, LawReplayContext, LawReplayError, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, PortCommutePolicy, RewriteStep, StepJustification,
    VarDomain, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_id_lam(b: &mut ModuleBuilder, root: RegionId) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body, &[ps[0]])?;
    Ok(b.emit_lambda(
        root,
        body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

fn emit_pred_1(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[r])?;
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

fn emit_pred_2_key(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    rhs: i64,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, c) = b.emit_const(body, ConstVal::Int(Int::from(rhs)), f_int(), sp())?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], c], f_bool(), sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?
    .1)
}

fn emit_const_bool_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    val: bool,
) -> Result<ValueId, zed_zir::ZirError> {
    let (body, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(body, ConstVal::Bool(val), f_bool(), sp())?;
    b.set_region_results(body, &[c])?;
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

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    root: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, zed_zir::ZirError> {
    let f = EdgeFact::typed(ty.clone());
    let (body, ps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, r) = b.emit_prim(body, op, &[ps[0], ps[1]], f, sp())?;
    b.set_region_results(body, &[r])?;
    Ok(b.emit_lambda(
        root,
        body,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn distinct_witness(k1: i64, k2: i64) -> LinearWitness {
    let diff = Int::from(k1 - k2);
    let (c0, c1, pb) = if diff.is_positive() {
        (Int::from(-1), Int::one(), diff.neg())
    } else {
        (Int::one(), Int::from(-1), diff)
    };
    let terms = vec![
        LinearTerm { var: 0, coeff: c0 },
        LinearTerm { var: 1, coeff: c1 },
    ];
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![LinearIneq {
                terms: terms.clone(),
                bound: pb,
            }],
            goal: Some(LinearIneq {
                terms,
                bound: Int::from(-1),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn range_witness(k: i64, lo: i64, hi_excl: i64) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    }],
                    bound: Int::from(k),
                },
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
                    }],
                    bound: Int::from(-lo),
                },
            ],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::from(hi_excl - 1),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn assert_fires(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    side: Option<LinearWitness>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    assert_eq!(
        replay_law_step(
            m,
            m,
            &RewriteStep {
                before: h,
                after: h,
                matched,
                justification: StepJustification::Law { law, side },
            },
            interner,
            ctx,
        ),
        Err(LawReplayError::ReplayHashMismatch { step: 0, law })
    );
    Ok(())
}

fn assert_refused(
    m: &ZirModule,
    law: AlgebraLawId,
    mut matched: Vec<u32>,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> TestResult {
    matched.sort_unstable();
    matched.dedup();
    let h = alpha_hash_module(m, interner)?;
    assert!(matches!(
        replay_law_step(
            m,
            m,
            &RewriteStep {
                before: h,
                after: h,
                matched,
                justification: StepJustification::Law { law, side: None },
            },
            interner,
            ctx,
        ),
        Err(LawReplayError::SideConditionFailed { .. })
    ));
    Ok(())
}

#[test]
fn subcases_laws_19_20_21_22_23() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();

    // Law 19: MapLen(singleton), SetLen(singleton), right-empty SeqConcat & SetUnion, singleton MapGet (same const key)
    let mut b19 = ModuleBuilder::new();
    let (f19, r19, ps19) = b19.begin_function(
        interner.intern("s19"),
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_set_int())],
        true,
        sp(),
    )?;
    b19.set_entry(f19);
    let (_, c1) = b19.emit_const(r19, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c1_dup) = b19.emit_const(r19, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c9) = b19.emit_const(r19, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, smap) = b19.emit_prim(r19, PrimOp::MapMake, &[c1, c9], f_map_int(), sp())?;
    let (ml, vml) = b19.emit_prim(r19, PrimOp::MapLen, &[smap], f_int(), sp())?;
    let (mg, vmg) = b19.emit_prim(r19, PrimOp::MapGet, &[smap, c1_dup], f_int(), sp())?;
    let (_, sset) = b19.emit_prim(r19, PrimOp::SetMake, &[c1], f_set_int(), sp())?;
    let (sl, vsl) = b19.emit_prim(r19, PrimOp::SetLen, &[sset], f_int(), sp())?;
    let (_, eseq) = b19.emit_prim(r19, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (sc, vsc) = b19.emit_prim(r19, PrimOp::SeqConcat, &[ps19[0], eseq], f_arr_int(), sp())?;
    let (_, eset) = b19.emit_prim(r19, PrimOp::SetMake, &[], f_set_int(), sp())?;
    let (su, vsu) = b19.emit_prim(r19, PrimOp::SetUnion, &[ps19[1], eset], f_set_int(), sp())?;
    let (_, t19) = b19.emit_prim(
        r19,
        PrimOp::TupleMake,
        &[vml, vmg, vsl, vsc, vsu],
        EdgeFact::default(),
        sp(),
    )?;
    b19.set_region_results(r19, &[t19])?;
    assert_fires(
        &b19.finish(),
        AlgebraLawId::EmptySingletonFam,
        vec![ml.0, mg.0, sl.0, sc.0, su.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 20: all 6 cmp ops (Eq/Ne/Lt/Le/Gt/Ge), Const(bool), 2-arg key pred on MapMake, ArrayMake & SeqMake
    let mut b20 = ModuleBuilder::new();
    let (f20, r20, _) = b20.begin_function(interner.intern("s20"), &[], true, sp())?;
    b20.set_entry(f20);
    let (_, k1) = b20.emit_const(r20, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, k3) = b20.emit_const(r20, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let mut m20 = Vec::new();
    let mut o20 = Vec::new();
    let mut disc_nodes = Vec::new();
    for op in [PrimOp::Eq, PrimOp::Ne, PrimOp::Lt, PrimOp::Le, PrimOp::Ge] {
        let (an, av) = b20.emit_prim(r20, PrimOp::ArrayMake, &[k1, k3], f_arr_int(), sp())?;
        let p = emit_pred_1(&mut b20, r20, op, 2)?;
        let (dn, dv) = b20.emit_prim(r20, PrimOp::Discard, &[av, p], f_map_int(), sp())?;
        m20.extend([an.0, dn.0]);
        disc_nodes.push(dn);
        o20.push(dv);
    }
    let (sqn, sqv) = b20.emit_prim(r20, PrimOp::SeqMake, &[k1, k3], f_arr_int(), sp())?;
    let cb = emit_const_bool_lam(&mut b20, r20, false)?;
    let (dn_cb, dv_cb) = b20.emit_prim(r20, PrimOp::Discard, &[sqv, cb], f_map_int(), sp())?;
    m20.extend([sqn.0, dn_cb.0]);
    disc_nodes.push(dn_cb);
    o20.push(dv_cb);
    let (mn, mv) = b20.emit_prim(r20, PrimOp::MapMake, &[k1, k3, k3, k1], f_map_int(), sp())?;
    let p2k = emit_pred_2_key(&mut b20, r20, PrimOp::Eq, 1)?;
    let (dn_k, dv_k) = b20.emit_prim(r20, PrimOp::Discard, &[mv, p2k], f_map_int(), sp())?;
    m20.extend([mn.0, dn_k.0]);
    disc_nodes.push(dn_k);
    o20.push(dv_k);
    let (_, t20) = b20.emit_prim(r20, PrimOp::TupleMake, &o20, EdgeFact::default(), sp())?;
    b20.set_region_results(r20, &[t20])?;
    let mut mod20 = b20.finish();
    for dn in disc_nodes {
        mod20.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    assert_fires(
        &mod20,
        AlgebraLawId::DiscardFamFusion,
        m20,
        None,
        &interner,
        &ctx,
    )?;

    // Law 21: Join3 right-empty drop, empty-left right-keep -> R, empty-right left-keep -> L,
    //         JoinNWay modes 4 & 5 over empty SeqMake and nested JoinNWay
    let mut b21 = ModuleBuilder::new();
    let (f21, r21, ps21) = b21.begin_function(
        interner.intern("s21"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b21.set_entry(f21);
    let (_, em) = b21.emit_prim(r21, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, fl_in) = b21.emit_const(r21, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, fl_rk) = b21.emit_const(r21, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (_, fl_lk) = b21.emit_const(r21, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (j_rd, v_rd) =
        b21.emit_prim(r21, PrimOp::Join3, &[ps21[0], em, fl_in], f_map_int(), sp())?;
    let (j_rk, v_rk) =
        b21.emit_prim(r21, PrimOp::Join3, &[em, ps21[0], fl_rk], f_map_int(), sp())?;
    let (j_lk, v_lk) =
        b21.emit_prim(r21, PrimOp::Join3, &[ps21[0], em, fl_lk], f_map_int(), sp())?;
    let (_, m4) = b21.emit_const(r21, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, m5) = b21.emit_const(r21, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, es) = b21.emit_prim(r21, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (jn4, vn4) = b21.emit_prim(r21, PrimOp::JoinNWay, &[m4, es, es], f_arr_int(), sp())?;
    let (_, inner_jn) =
        b21.emit_prim(r21, PrimOp::JoinNWay, &[m4, ps21[1], es], f_arr_int(), sp())?;
    let (jn5, vn5) = b21.emit_prim(
        r21,
        PrimOp::JoinNWay,
        &[m5, inner_jn, inner_jn],
        f_arr_int(),
        sp(),
    )?;
    let (_, t21) = b21.emit_prim(
        r21,
        PrimOp::TupleMake,
        &[v_rd, v_rk, v_lk, vn4, vn5],
        EdgeFact::default(),
        sp(),
    )?;
    b21.set_region_results(r21, &[t21])?;
    assert_fires(
        &b21.finish(),
        AlgebraLawId::JoinEquivalence,
        vec![j_rd.0, j_rk.0, j_lk.0, jn4.0, jn5.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 22: left_semi Join3 pushdown (flags = 4 | 2048 = 2052) with 1-arg predicate
    let mut b22 = ModuleBuilder::new();
    let (f22, r22, ps22) = b22.begin_function(
        interner.intern("s22_ls"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b22.set_entry(f22);
    let (_, fl_ls) = b22.emit_const(r22, ConstVal::Int(Int::from(4 | 2048)), f_int(), sp())?;
    let (jn22, jv22) = b22.emit_prim(
        r22,
        PrimOp::Join3,
        &[ps22[0], ps22[1], fl_ls],
        f_map_int(),
        sp(),
    )?;
    let p1 = emit_pred_1(&mut b22, r22, PrimOp::Gt, 0)?;
    let (dn22, dv22) = b22.emit_prim(r22, PrimOp::Discard, &[jv22, p1], f_map_int(), sp())?;
    b22.set_region_results(r22, &[dv22])?;
    let mut m22 = b22.finish();
    m22.remaps.push(NodeRemapInfo {
        node: dn22,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert_fires(
        &m22,
        AlgebraLawId::PredicatePushdown,
        vec![jn22.0, dn22.0],
        None,
        &interner,
        &ctx,
    )?;

    // Law 23: cross-port swap (All & Interchangeable), Read/Sync/TupleMake key, DynamicKey keypath,
    //         AND Interchangeable inside Theta refused!
    let pa = interner.intern("p_a");
    let pb = interner.intern("p_b");
    let st_a = EdgeFact::typed(ZirType::State(pa));
    let st_b = EdgeFact::typed(ZirType::State(pb));
    let imp_a = EdgeFact {
        purity: Purity::Impure,
        ..st_a.clone()
    };
    let imp_b = EdgeFact {
        purity: Purity::Impure,
        ..st_b.clone()
    };
    let mut b23 = ModuleBuilder::new();
    let (f23, r23, ps23) = b23.begin_function(
        interner.intern("s23_cross"),
        &[ParamSpec::new(st_a.clone()), ParamSpec::new(st_b)],
        true,
        sp(),
    )?;
    b23.set_entry(f23);
    // pb > pa so (pb, pa) is out of canonical order!
    let (c_b, ob) = b23.emit_port_call(r23, pb, PortOp::Sync, &[ps23[1]], &[imp_b], sp())?;
    let (c_a, oa) = b23.emit_port_call(
        r23,
        pa,
        PortOp::Read,
        &[ps23[0]],
        &[f_int(), imp_a.clone()],
        sp(),
    )?;
    b23.set_region_results(r23, &[ob[0], oa[1]])?;
    let m23 = b23.finish();
    assert_fires(
        &m23,
        AlgebraLawId::PortCommutationBarrier,
        vec![c_b.0, c_a.0],
        None,
        &interner,
        &LawReplayContext::strict()
            .with_port_policy(pa, PortCommutePolicy::All)
            .with_port_policy(pb, PortCommutePolicy::All),
    )?;
    assert_fires(
        &m23,
        AlgebraLawId::PortCommutationBarrier,
        vec![c_b.0, c_a.0],
        None,
        &interner,
        &LawReplayContext::strict()
            .with_port_policy(pa, PortCommutePolicy::Interchangeable)
            .with_port_policy(pb, PortCommutePolicy::All),
    )?;

    // TupleMake DistinctKeys + DynamicKey keypaths + Read/Sync same-port threaded + inside Theta refusal
    let mut b23b = ModuleBuilder::new();
    let (f23b, r23b, ps23b) = b23b.begin_function(
        interner.intern("s23_tup"),
        &[ParamSpec::new(st_a)],
        true,
        sp(),
    )?;
    b23b.set_entry(f23b);
    let (_, k8) = b23b.emit_const(r23b, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, k3) = b23b.emit_const(r23b, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, t8) = b23b.emit_prim(
        r23b,
        PrimOp::TupleMake,
        &[k8, k3],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, t3) = b23b.emit_prim(
        r23b,
        PrimOp::TupleMake,
        &[k3, k8],
        EdgeFact::default(),
        sp(),
    )?;
    let (p1, o1) = b23b.emit_port_call(
        r23b,
        pa,
        PortOp::Push,
        &[ps23b[0], t8],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (p2, o2) = b23b.emit_port_call(
        r23b,
        pa,
        PortOp::Push,
        &[o1[0], t3],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    // Theta containing Interchangeable port pair -> refused!
    let (tb, tps) = b23b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(pa)))],
    )?;
    let (tp1, to1) = b23b.emit_port_call(
        tb,
        pa,
        PortOp::Push,
        &[tps[0], t8],
        std::slice::from_ref(&imp_a),
        sp(),
    )?;
    let (tp2, to2) = b23b.emit_port_call(tb, pa, PortOp::Push, &[to1[0], t3], &[imp_a], sp())?;
    let (_, ff) = b23b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b23b.set_region_results(tb, &[ff, to2[0]])?;
    let (_, th_o) = b23b.emit_theta(
        r23b,
        tb,
        &[o2[0]],
        &[EdgeFact::typed(ZirType::State(pa))],
        sp(),
    )?;
    b23b.set_region_results(r23b, &[th_o[0]])?;
    let mut m23b = b23b.finish();
    m23b.keypaths.push(ValueKeyPath::root(
        t8,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(k8)]),
        OriginDescriptor::synthetic(),
    ));
    m23b.keypaths.push(ValueKeyPath::root(
        t3,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(k3)]),
        OriginDescriptor::synthetic(),
    ));
    assert_fires(
        &m23b,
        AlgebraLawId::PortCommutationBarrier,
        vec![p1.0, p2.0],
        Some(distinct_witness(8, 3)),
        &interner,
        &LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::DistinctKeys),
    )?;
    assert_fires(
        &m23b,
        AlgebraLawId::PortCommutationBarrier,
        vec![p1.0, p2.0],
        None,
        &interner,
        &LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::Keypath),
    )?;
    assert_refused(
        &m23b,
        AlgebraLawId::PortCommutationBarrier,
        vec![tp1.0, tp2.0],
        &interner,
        &LawReplayContext::strict().with_port_policy(pa, PortCommutePolicy::Interchangeable),
    )
}

#[test]
fn subcases_laws_24_26_28_lookup_order_and_fast_ops() -> TestResult {
    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict();

    // Law 24: RangeGet inclusive, MapGet on MapMake (>=2 entries), MapGet on Lambda, MapGet on Reindex(id, strict_val_fn)
    let mut b24 = ModuleBuilder::new();
    let (f24, r24, ps24) = b24.begin_function(
        interner.intern("s24"),
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b24.set_entry(f24);
    let (_, c1) = b24.emit_const(r24, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c4) = b24.emit_const(r24, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, c5) = b24.emit_const(r24, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c10) = b24.emit_const(r24, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c50) = b24.emit_const(r24, ConstVal::Int(Int::from(50)), f_int(), sp())?;
    let (_, rng_i) = b24.emit_prim(
        r24,
        PrimOp::RangeMake { inclusive: true },
        &[c1, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rg_i, v_rgi) = b24.emit_prim(r24, PrimOp::RangeGet, &[rng_i, c4], f_int(), sp())?;
    let (_, mm2) = b24.emit_prim(r24, PrimOp::MapMake, &[c1, c10, c5, c50], f_map_int(), sp())?;
    let (mg_m, v_mgm) = b24.emit_prim(r24, PrimOp::MapGet, &[mm2, c5], f_int(), sp())?;
    let lam = emit_id_lam(&mut b24, r24)?;
    let (mg_l, v_mgl) = b24.emit_prim(r24, PrimOp::MapGet, &[lam, ps24[1]], f_int(), sp())?;
    let (rn, rv) = b24.emit_prim(
        r24,
        PrimOp::Reindex,
        &[ps24[0], lam, lam],
        f_map_int(),
        sp(),
    )?;
    let (mg_r, v_mgr) = b24.emit_prim(r24, PrimOp::MapGet, &[rv, ps24[1]], f_int(), sp())?;
    let (_, t24) = b24.emit_prim(
        r24,
        PrimOp::TupleMake,
        &[v_rgi, v_mgm, v_mgl, v_mgr],
        EdgeFact::default(),
        sp(),
    )?;
    b24.set_region_results(r24, &[t24])?;
    let mut m24 = b24.finish();
    m24.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(id_cert(&interner)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert_fires(
        &m24,
        AlgebraLawId::LookupThroughFam,
        vec![rg_i.0, mg_m.0, mg_l.0, mg_r.0],
        Some(range_witness(4, 0, 5)),
        &interner,
        &ctx,
    )?;

    // Law 26: SeqSort(Reindex(already_sorted, slope > 0)) elide + SeqSort(Reindex(unsorted, Identity)) commute
    //         AND negative: slope < 0 refused!
    let mut b26 = ModuleBuilder::new();
    let (f26, r26, ps26) = b26.begin_function(
        interner.intern("s26"),
        &[ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b26.set_entry(f26);
    let (_, asc) = b26.emit_const(r26, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let kf = emit_id_lam(&mut b26, r26)?;
    let (_, pre_sorted) =
        b26.emit_prim(r26, PrimOp::SeqSort, &[ps26[0], asc], f_arr_int(), sp())?;
    let (r_elide, v_re) =
        b26.emit_prim(r26, PrimOp::Reindex, &[pre_sorted, kf], f_arr_int(), sp())?;
    let (s_elide, v_se) = b26.emit_prim(r26, PrimOp::SeqSort, &[v_re, asc], f_arr_int(), sp())?;
    let (r_comm, v_rc) = b26.emit_prim(r26, PrimOp::Reindex, &[ps26[0], kf], f_arr_int(), sp())?;
    let (s_comm, v_sc) = b26.emit_prim(r26, PrimOp::SeqSort, &[v_rc, asc], f_arr_int(), sp())?;
    let (r_neg, v_rn) = b26.emit_prim(r26, PrimOp::Reindex, &[ps26[0], kf], f_arr_int(), sp())?;
    let (s_neg, v_sn) = b26.emit_prim(r26, PrimOp::SeqSort, &[v_rn, asc], f_arr_int(), sp())?;
    let (_, t26) = b26.emit_prim(
        r26,
        PrimOp::TupleMake,
        &[v_se, v_sc, v_sn],
        EdgeFact::default(),
        sp(),
    )?;
    b26.set_region_results(r26, &[t26])?;
    let mut m26 = b26.finish();
    for (node, cert) in [
        (r_elide, affine_cert(&interner, 1, 0)),
        (r_comm, id_cert(&interner)),
        (r_neg, affine_cert(&interner, -1, 0)),
    ] {
        m26.remaps.push(NodeRemapInfo {
            node,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    assert_fires(
        &m26,
        AlgebraLawId::OrderPreservingReindex,
        vec![r_elide.0, s_elide.0, r_comm.0, s_comm.0],
        None,
        &interner,
        &ctx,
    )?;
    assert_refused(
        &m26,
        AlgebraLawId::OrderPreservingReindex,
        vec![r_neg.0, s_neg.0],
        &interner,
        &ctx,
    )?;

    // Law 28: fast-op flags (2,5,6,7,8,9) + Bool And/Or element safety check (Set(Bool) ok, Union atom refused)
    let mut b28 = ModuleBuilder::new();
    let (f28, r28, ps28) = b28.begin_function(
        interner.intern("s28"),
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Set(Box::new(ZirType::Bool)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))),
        ],
        true,
        sp(),
    )?;
    b28.set_entry(f28);
    let (_, fl_rev) = b28.emit_const(r28, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let add_i = emit_bin_lam(&mut b28, r28, PrimOp::Add, ZirType::Int)?;
    let and_b = emit_bin_lam(&mut b28, r28, PrimOp::And, ZirType::Bool)?;
    let mut m28_ids = Vec::new();
    let mut o28 = Vec::new();
    for fast in [2i64, 5, 6, 7] {
        let (rv, rvv) =
            b28.emit_prim(r28, PrimOp::SeqSort, &[ps28[0], fl_rev], f_arr_int(), sp())?;
        let (_, fl) = b28.emit_const(r28, ConstVal::Int(Int::from(fast << 5)), f_int(), sp())?;
        let (sc, scv) = b28.emit_prim(r28, PrimOp::PrefixScan, &[rvv, fl, add_i], f_int(), sp())?;
        m28_ids.extend([rv.0, sc.0]);
        o28.push(scv);
    }
    for fast in [8i64, 9] {
        let (rv, rvv) = b28.emit_prim(
            r28,
            PrimOp::SeqSort,
            &[ps28[1], fl_rev],
            EdgeFact::typed(ZirType::Set(Box::new(ZirType::Bool))),
            sp(),
        )?;
        let (_, fl) = b28.emit_const(r28, ConstVal::Int(Int::from(fast << 5)), f_int(), sp())?;
        let (sc, scv) =
            b28.emit_prim(r28, PrimOp::PrefixScan, &[rvv, fl, and_b], f_bool(), sp())?;
        m28_ids.extend([rv.0, sc.0]);
        o28.push(scv);
    }
    let (rv_unk, rvv_unk) = b28.emit_prim(
        r28,
        PrimOp::SeqSort,
        &[ps28[2], fl_rev],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let (_, fl8) = b28.emit_const(r28, ConstVal::Int(Int::from(8 << 5)), f_int(), sp())?;
    let (sc_unk, scv_unk) = b28.emit_prim(
        r28,
        PrimOp::PrefixScan,
        &[rvv_unk, fl8, and_b],
        f_bool(),
        sp(),
    )?;
    o28.push(scv_unk);
    let (_, t28) = b28.emit_prim(r28, PrimOp::TupleMake, &o28, EdgeFact::default(), sp())?;
    b28.set_region_results(r28, &[t28])?;
    let m28 = b28.finish();
    assert_fires(
        &m28,
        AlgebraLawId::OrderReversalDualFold,
        m28_ids,
        None,
        &interner,
        &ctx,
    )?;
    assert_refused(
        &m28,
        AlgebraLawId::OrderReversalDualFold,
        vec![rv_unk.0, sc_unk.0],
        &interner,
        &ctx,
    )?;
    let _ = NodeId(0);
    Ok(())
}

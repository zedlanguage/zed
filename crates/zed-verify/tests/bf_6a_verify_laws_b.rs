//! Non-vacuous `zed-verify` law-replay regression tests (`R3-19`, `R3-20`, and
//! Item 10 `DeadPruning` causal consumer-before-producer replay).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, Combine, FarkasCert, FarkasStep, FuseCheckContext, FuseCheckError,
    FusionCert, LawReplayContext, LawReplayError, LinearIneq, LinearProblem, LinearTerm,
    LinearWitness, PortCommutePolicy, RewriteStep, StepJustification, VarDomain, VerifyCert,
    replay_law_cert, verify_fusion_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp,
    PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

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
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let (entry, detail) = if slope == 1 && offset == 0 {
        (ZirCatalogEntry::Identity, ZirWitnessDetail::Identity)
    } else {
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(slope),
                offset: Int::from(offset),
            },
        )
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn single_law_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    mut matched: Vec<u32>,
    law: AlgebraLawId,
) -> Result<VerifyCert, Box<dyn Error>> {
    matched.sort_unstable();
    let hb = alpha_hash_module(before, interner)?;
    let ha = alpha_hash_module(after, interner)?;
    assert_ne!(
        hb, ha,
        "forged negative test must use distinct before/after modules"
    );
    Ok(VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb,
            after: ha,
            matched,
            justification: StepJustification::Law { law, side: None },
        }],
    })
}

fn assert_side_cond_failed(
    res: Result<zed_verify::Grade, LawReplayError>,
    expected_law: AlgebraLawId,
) {
    assert!(
        matches!(
            res,
            Err(LawReplayError::SideConditionFailed { law, .. }) if law == expected_law
        ),
        "expected SideConditionFailed({expected_law:?}), got {res:?}"
    );
}

fn emit_affine_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    offset: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    Ok(b.emit_lambda(
        rid,
        lr,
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

#[test]
fn r3_19_verify_law26_non_identity_and_law27_carrier_change_rejected() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law26_27");
    let ctx = LawReplayContext::strict();

    // (a) Law 26: forged non-identity affine certs (slope=2, offset=0) and (slope=1, offset=5) rejected.
    for (slope, offset, expect_ok) in [(2i64, 0i64, false), (1, 5, false), (1, 0, true)] {
        let mk_mod = |drop_outer: bool| -> Result<(ZirModule, NodeId, NodeId), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
            b.set_entry(fid);
            let (_, asc) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, s1) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], asc], f_arr_int(), sp())?;
            let id_k = emit_affine_lambda(&mut b, rid, 0)?;
            let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[s1, id_k], f_arr_int(), sp())?;
            let (sn, out) = if drop_outer {
                (rn, reidx)
            } else {
                b.emit_prim(rid, PrimOp::SeqSort, &[reidx, asc], f_arr_int(), sp())?
            };
            b.set_region_results(rid, &[out])?;
            let mut m = b.finish();
            m.remaps.push(NodeRemapInfo {
                node: rn,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(affine_cert(&interner, slope, offset)),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            Ok((m, rn, sn))
        };
        let (before, rn, sn) = mk_mod(false)?;
        let (after, _, _) = mk_mod(true)?;
        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![rn.0, sn.0],
            AlgebraLawId::OrderPreservingReindex,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "identity Law 26 control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::OrderPreservingReindex);
        }
    }

    // (b) Law 27: Reindex(Reindex(arr)) changing Array <-> Map rejected; Map <-> Map accepted.
    for (in_fact, out_fact, expect_ok) in [
        (f_arr_int(), f_map_int(), false),
        (f_map_int(), f_map_int(), true),
    ] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &[ParamSpec::new(in_fact.clone())], true, sp())?;
        bb.set_entry(bf);
        let kp = emit_affine_lambda(&mut bb, br, 1)?;
        let km = emit_affine_lambda(&mut bb, br, -1)?;
        let (n1, r1) = bb.emit_prim(br, PrimOp::Reindex, &[bps[0], kp], f_map_int(), sp())?;
        let (n2, r2) = bb.emit_prim(br, PrimOp::Reindex, &[r1, km], out_fact, sp())?;
        bb.set_region_results(br, &[r2])?;
        let mut before = bb.finish();
        for (node, off) in [(n1, 1i64), (n2, -1i64)] {
            before.remaps.push(NodeRemapInfo {
                node,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(affine_cert(&interner, 1, off)),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        ab.set_entry(af);
        let _ = emit_affine_lambda(&mut ab, ar, 1)?;
        let _ = emit_affine_lambda(&mut ab, ar, -1)?;
        ab.set_region_results(ar, &[aps[0]])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![n1.0, n2.0],
            AlgebraLawId::RankPassBijection,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "Map<->Map Law 27 control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::RankPassBijection);
        }
    }

    // (c) Law 27: Rev(Rev(rng)) changing Range <-> Array rejected; Array <-> Array accepted.
    for (in_fact, out_fact, expect_ok) in [
        (f_rng_int(), f_arr_int(), false),
        (f_arr_int(), f_arr_int(), true),
    ] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &[ParamSpec::new(in_fact.clone())], true, sp())?;
        bb.set_entry(bf);
        let (_, rev_fl) = bb.emit_const(br, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (s1n, s1) = bb.emit_prim(br, PrimOp::SeqSort, &[bps[0], rev_fl], f_arr_int(), sp())?;
        let (s2n, s2) = bb.emit_prim(br, PrimOp::SeqSort, &[s1, rev_fl], out_fact, sp())?;
        bb.set_region_results(br, &[s2])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        ab.set_entry(af);
        let _ = ab.emit_const(ar, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        ab.set_region_results(ar, &[aps[0]])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![s1n.0, s2n.0],
            AlgebraLawId::RankPassBijection,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(
                res.is_ok(),
                "Array<->Array Rev(Rev) control must pass: {res:?}"
            );
        } else {
            assert_side_cond_failed(res, AlgebraLawId::RankPassBijection);
        }
    }
    Ok(())
}

#[test]
fn r3_20_verify_law23_keypath_isolated_negative_guards() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law23_kp");
    let port_sym = interner.intern("store");
    let fld_a = interner.intern("a");
    let fld_b = interner.intern("b");
    let root0 = OriginDescriptor::new(Some(interner.intern("orig_0")), sp());
    let root1 = OriginDescriptor::new(Some(interner.intern("orig_1")), sp());
    let mut ctx = LawReplayContext::strict();
    ctx.port_commutativity
        .insert(port_sym, PortCommutePolicy::Keypath);

    let check_case = |src1: Option<usize>,
                      src2: Option<usize>,
                      o1: OriginDescriptor,
                      o2: OriginDescriptor,
                      t1: LineageTransform,
                      t2: LineageTransform,
                      st1: KeyStep,
                      st2: KeyStep,
                      expect_ok: bool|
     -> TestRes {
        let st_fact = EdgeFact::typed(ZirType::State(port_sym));
        let st_imp = EdgeFact {
            purity: Purity::Impure,
            ..st_fact.clone()
        };
        let build_pair = |swapped: bool| -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(
                f,
                &[
                    ParamSpec::new(st_fact.clone()),
                    ParamSpec::new(f_int()),
                    ParamSpec::new(f_int()),
                ],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
            let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
            let (first_k, second_k) = if swapped { (k2, k1) } else { (k1, k2) };
            let (p1n, p1) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Push,
                &[ps[0], first_k],
                std::slice::from_ref(&st_imp),
                sp(),
            )?;
            let (p2n, p2) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Push,
                &[p1[0], second_k],
                std::slice::from_ref(&st_imp),
                sp(),
            )?;
            b.set_region_results(rid, &[p2[0]])?;
            let mut m = b.finish();
            m.keypaths.push(ValueKeyPath {
                value: k1,
                source: src1.map(|i| ps[i]),
                transform: t1.clone(),
                keypath: KeyPath::from_steps(vec![st1.clone()]),
                origin: o1,
            });
            m.keypaths.push(ValueKeyPath {
                value: k2,
                source: src2.map(|i| ps[i]),
                transform: t2.clone(),
                keypath: KeyPath::from_steps(vec![st2.clone()]),
                origin: o2,
            });
            Ok((m, vec![p1n.0, p2n.0]))
        };
        let (before, matched) = build_pair(false)?;
        let (after, _) = build_pair(true)?;
        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            matched,
            AlgebraLawId::PortCommutationBarrier,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "Law 23 positive control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::PortCommutationBarrier);
        }
        Ok(())
    };

    // Positive controls.
    check_case(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        true,
    )?;
    check_case(
        None,
        None,
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        true,
    )?;

    // Isolated Guard 1: distinct non-None `source` (Some(ps[1]) vs Some(ps[2]), all else identical!).
    check_case(
        Some(1),
        Some(2),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        false,
    )?;

    // Isolated Guard 2: distinct `origin` on (None, None).
    check_case(
        None,
        None,
        root0,
        root1,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        false,
    )?;

    // Isolated Guard 3: `LineageTransform::Widen` on k1 and separately on k2.
    check_case(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Widen,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        false,
    )?;
    check_case(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Widen,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
        false,
    )?;

    // Isolated Guard 4: mixed step kinds (Field vs Rank).
    check_case(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Rank(0),
        false,
    )?;
    Ok(())
}

#[test]
fn item10_verify_dead_pruning_consumer_lt_producer_proved_and_live_consumer_rejected() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_dead_prune_order");
    let ctx = LawReplayContext::strict();

    let build_pair =
        |live_extra_use: bool| -> Result<(ZirModule, ZirModule, NodeId, NodeId), Box<dyn Error>> {
            let mut bb = ModuleBuilder::new();
            let (bf, root, ps) = bb.begin_function(
                f,
                &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
                true,
                sp(),
            )?;
            bb.set_entry(bf);
            let (b0, _) = bb.create_region(RegionKind::GammaBranch, &[])?;
            let (b1, _) = bb.create_region(RegionKind::GammaBranch, &[])?;
            // Emit dead consumer in b0 BEFORE outer producer so c_nid < p_nid!
            let (c_nid, _) = bb.emit_prim(b0, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
            let (_, r0) = bb.emit_const(b0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
            bb.set_region_results(b0, &[r0])?;
            let (_, r1) = bb.emit_const(b1, ConstVal::Int(Int::from(20)), f_int(), sp())?;
            bb.set_region_results(b1, &[r1])?;
            let (p_nid, p_val) = bb.emit_prim(root, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
            let (_, g_out) = bb.emit_gamma(root, ps[0], &[], &[b0, b1], &[f_int()], sp())?;
            let final_b = if live_extra_use {
                bb.emit_prim(root, PrimOp::Add, &[g_out[0], p_val], f_int(), sp())?
                    .1
            } else {
                g_out[0]
            };
            bb.set_region_results(root, &[final_b])?;
            let mut before = bb.finish();
            let c_start = before.nodes.get(c_nid).ok_or("c_nid")?.inputs.start as usize;
            before.value_pool[c_start] = p_val;
            assert!(c_nid.0 < p_nid.0);

            let mut ab = ModuleBuilder::new();
            let (af, aroot, aps) = ab.begin_function(
                f,
                &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
                true,
                sp(),
            )?;
            ab.set_entry(af);
            let (ab0, _) = ab.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ar0) = ab.emit_const(ab0, ConstVal::Int(Int::from(10)), f_int(), sp())?;
            ab.set_region_results(ab0, &[ar0])?;
            let (ab1, _) = ab.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ar1) = ab.emit_const(ab1, ConstVal::Int(Int::from(20)), f_int(), sp())?;
            ab.set_region_results(ab1, &[ar1])?;
            let (_, ag) = ab.emit_gamma(aroot, aps[0], &[], &[ab0, ab1], &[f_int()], sp())?;
            ab.set_region_results(aroot, &[ag[0]])?;
            let after = ab.finish();
            Ok((before, after, c_nid, p_nid))
        };

    // (a) Causal dead chain across regions (`c_nid < p_nid`) replays as Grade::Proved!
    let (before_ok, after_ok, c_ok, p_ok) = build_pair(false)?;
    let cert_ok = single_law_cert(
        &before_ok,
        &after_ok,
        &interner,
        vec![c_ok.0, p_ok.0],
        AlgebraLawId::DeadPruning,
    )?;
    let grade = replay_law_cert(&before_ok, &after_ok, &cert_ok, &interner, &ctx)?;
    assert_eq!(grade, zed_verify::Grade::Proved);

    // (b) Negative control: real live consumer of `p_nid` remains -> SideConditionFailed!
    let (before_bad, after_bad, c_bad, p_bad) = build_pair(true)?;
    let cert_bad = single_law_cert(
        &before_bad,
        &after_bad,
        &interner,
        vec![c_bad.0, p_bad.0],
        AlgebraLawId::DeadPruning,
    )?;
    let err = replay_law_cert(&before_bad, &after_bad, &cert_bad, &interner, &ctx);
    assert!(
        matches!(
            err,
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::DeadPruning,
                ..
            })
        ),
        "forged DeadPruning deleting a live producer must fail SideConditionFailed, got {err:?}"
    );
    Ok(())
}

fn f_forged_pos_one() -> EdgeFact {
    let mut fact = f_int();
    fact.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::one()),
            hi: Some(Int::one()),
        }),
        ..DomainSummary::default()
    });
    fact
}

fn nonzero_one_witness() -> LinearWitness {
    let ineq = |bound: i64| LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: Int::from(bound),
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![ineq(-1)],
            goal: Some(ineq(-1)),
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

fn make_law_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    mut matched: Vec<u32>,
    law: AlgebraLawId,
    side: Option<LinearWitness>,
) -> Result<VerifyCert, Box<dyn Error>> {
    matched.sort_unstable();
    let hb = alpha_hash_module(before, interner)?;
    let ha = alpha_hash_module(after, interner)?;
    assert_ne!(hb, ha, "test before/after hashes must be distinct");
    Ok(VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb,
            after: ha,
            matched,
            justification: StepJustification::Law { law, side },
        }],
    })
}

fn emit_div_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    denom: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, q) = b.emit_prim(tb, PrimOp::Div, &[x, denom], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[q, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (gn, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, g[0]))
}

#[test]
fn r3_02_verify_forged_pos_one_interval_rejected_in_fuse_check_and_law_replay() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_r3_02");
    let law_ctx = LawReplayContext::strict();
    let fuse_ctx = FuseCheckContext::strict();

    // (a) `verify_fusion_cert` rejects bare unguarded Theta on empty ArrayMake([]) with forged [1, 1] on ArrayLen.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, forged_len) =
            b.emit_prim(rid, PrimOp::ArrayLen, &[empty], f_forged_pos_one(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let mut tns = Vec::new();
        let mut outs = Vec::new();
        for k in [3i64, 5i64] {
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[empty, tp[0]], f_int(), sp())?;
            let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
            let (_, prod) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], prod], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, forged_len], f_bool(), sp())?;
            b.set_region_results(tb, &[ct, ni, na])?;
            let (tn, t) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
            tns.push(tn);
            outs.push(t[1]);
        }
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[outs[0], outs[1]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();
        let hb = alpha_hash_module(&before, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: hb,
            steps: vec![RewriteStep {
                before: hb,
                after: hb,
                matched: vec![tns[0].0, tns[1].0],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![tns[0].0],
                    consumers: vec![tns[1].0],
                    fused: 0,
                }),
            }],
        };
        let err = verify_fusion_cert(&before, &before, &cert, &interner, &fuse_ctx);
        assert!(
            matches!(err, Err(FuseCheckError::ReplayMismatch { reason, .. }) if reason.contains("len >= 1")),
            "forged [1,1] on ArrayLen(ArrayMake([])) must be rejected for bare Theta, got {err:?}"
        );
    }

    // (b) `verify_fusion_cert` rejects Div(x, Const(0)) AND Div(x, ArrayLen(ArrayMake([]))) with forged [1, 1] as ImpureBarrier.
    for use_empty_len in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let denom = if use_empty_len {
            let (_, emp) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            b.emit_prim(rid, PrimOp::ArrayLen, &[emp], f_forged_pos_one(), sp())?
                .1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::zero()), f_forged_pos_one(), sp())?
                .1
        };
        let (g1, o1) = emit_div_sum_loop(&mut b, rid, ps[0], denom, 2)?;
        let (g2, o2) = emit_div_sum_loop(&mut b, rid, ps[0], denom, 4)?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[o1, o2], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();
        let hb = alpha_hash_module(&before, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: hb,
            steps: vec![RewriteStep {
                before: hb,
                after: hb,
                matched: vec![g1.0, g2.0],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![g1.0],
                    consumers: vec![g2.0],
                    fused: 0,
                }),
            }],
        };
        let err = verify_fusion_cert(&before, &before, &cert, &interner, &fuse_ctx);
        assert!(
            matches!(
                err,
                Err(FuseCheckError::ReplayMismatch { reason, .. }) if reason.contains("non-total")
            ),
            "forged [1,1] Div must be rejected as non-total loop body (use_empty_len={use_empty_len}), got {err:?}"
        );
    }

    // (c) `replay_law_cert` (`DeadPruning`) rejects forged [1, 1] on Const(0) AND ArrayLen(ArrayMake([])) even with a valid Farkas witness!
    for use_empty_len in [false, true] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        bb.set_entry(bf);
        let b_denom = if use_empty_len {
            let (_, emp) = bb.emit_prim(br, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            bb.emit_prim(br, PrimOp::ArrayLen, &[emp], f_forged_pos_one(), sp())?
                .1
        } else {
            bb.emit_const(br, ConstVal::Int(Int::zero()), f_forged_pos_one(), sp())?
                .1
        };
        let (div_n, _) = bb.emit_prim(br, PrimOp::Div, &[bps[0], b_denom], f_int(), sp())?;
        bb.set_region_results(br, &[bps[0]])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
        ab.set_entry(af);
        let _ = if use_empty_len {
            let (_, emp) = ab.emit_prim(ar, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            ab.emit_prim(ar, PrimOp::ArrayLen, &[emp], f_forged_pos_one(), sp())?
                .1
        } else {
            ab.emit_const(ar, ConstVal::Int(Int::zero()), f_forged_pos_one(), sp())?
                .1
        };
        ab.set_region_results(ar, &[aps[0]])?;
        let after = ab.finish();

        let cert = make_law_cert(
            &before,
            &after,
            &interner,
            vec![div_n.0],
            AlgebraLawId::DeadPruning,
            Some(nonzero_one_witness()),
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &law_ctx);
        assert!(
            matches!(
                res,
                Err(LawReplayError::SideConditionFailed {
                    law: AlgebraLawId::DeadPruning,
                    ..
                })
            ),
            "DeadPruning must reject forged [1,1] Div (use_empty_len={use_empty_len}), got {res:?}"
        );
    }
    Ok(())
}

//! TCB verification soundness audit tests for `zed-verify`:
//! 1. Surplus linear witness & forged-interval rejection in `replay_law_cert`.
//! 2. Incremental Tier-1/2/3 replay (`BTreeSeq` splits/merges/unlinks on `> 128` nodes)
//!    with exact parity against `replay_law_trace` & `verify_combined_cert`.
//! 3. Forged multi-use `AliasClass::Unique` (`ForgedUniqueAlias`) & `HighReindex` checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, BuilderKind, Combine, CombinedReplayContext, FarkasCert, FarkasStep,
    FuseCheckContext, FuseCheckError, FusionCert, LawReplayContext, LawReplayError, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification, VarDomain,
    VerifyCert, replay_law_cert, replay_law_trace, verify_combined_cert, verify_fusion_cert,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind,
    ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert,
    alpha_hash_module,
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn iv_fact(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: lo.map(Int::from),
            hi: hi.map(Int::from),
        }),
        ..DomainSummary::default()
    });
    f
}

fn single_var_ineq(var: u32, coeff: i64, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var,
            coeff: Int::from(coeff),
        }],
        bound,
    }
}

fn trivial_entail_cert(prem_idx: u32) -> FarkasCert {
    FarkasCert {
        steps: vec![
            FarkasStep::Premise(prem_idx),
            FarkasStep::NegatedGoal,
            FarkasStep::Combine(Combine {
                r1: 0,
                w1: Int::one(),
                r2: 1,
                w2: Int::one(),
                divisor: None,
            }),
        ],
    }
}

fn nonzero_witness(val: i64) -> LinearWitness {
    let (coeff, p_bound, g_bound) = if val > 0 {
        (-1, Int::from(-val), Int::from(-1))
    } else {
        (1, Int::from(val), Int::from(-1))
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![single_var_ineq(0, coeff, p_bound)],
            goal: Some(single_var_ineq(0, coeff, g_bound)),
        },
        cert: trivial_entail_cert(0),
    }
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let detail = if slope == 1 && offset == 0 {
        ZirWitnessDetail::Identity
    } else {
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        }
    };
    let entry = if slope == 1 && offset == 0 {
        ZirCatalogEntry::Identity
    } else {
        ZirCatalogEntry::StrictMonotone
    };
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

// ============================================================================
// 1. DomainFact Semantic IR Binding — All 4 Kinds Positive + Adversarial Rejects
// ============================================================================

#[test]
fn surplus_linear_witness_and_forged_interval_rejected_in_law_replay() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) DeadPruning of pure Const(1) needs ZERO linear witness; passing Some(lw) must fail!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (dead_c, _) = b.emit_const(rid, ConstVal::Int(Int::from(99)), f_int(), sp())?;
    b.set_region_results(rid, &[ps[0]])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af, ar, aps) = a.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    a.set_entry(af);
    a.set_region_results(ar, &[aps[0]])?;
    let after = a.finish();

    let hb = alpha_hash_module(&before, &interner)?;
    let ha = alpha_hash_module(&after, &interner)?;
    let cert_surplus = VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb,
            after: ha,
            matched: vec![dead_c.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: Some(nonzero_witness(7)),
            },
        }],
    };
    let err = replay_law_cert(
        &before,
        &after,
        &cert_surplus,
        &interner,
        &LawReplayContext::strict(),
    );
    assert!(matches!(
        err,
        Err(LawReplayError::LinearWitnessMismatch { .. })
    ));

    // (b) Forged [1,1] interval on literal Const(0) divisor in DeadPruning rejected!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b2.set_entry(f2);
    let (_, z_forged) = b2.emit_const(
        r2,
        ConstVal::Int(Int::zero()),
        iv_fact(Some(1), Some(1)),
        sp(),
    )?;
    let (div_n, _) = b2.emit_prim(r2, PrimOp::Div, &[p2[0], z_forged], f_int(), sp())?;
    b2.set_region_results(r2, &[p2[0]])?;
    let before2 = b2.finish();
    let hb2 = alpha_hash_module(&before2, &interner)?;
    let cert_forged = VerifyCert {
        initial: hb2,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb2,
            after: ha,
            matched: vec![div_n.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: Some(nonzero_witness(1)),
            },
        }],
    };
    assert!(
        replay_law_cert(
            &before2,
            &after,
            &cert_forged,
            &interner,
            &LawReplayContext::strict(),
        )
        .is_err()
    );
    Ok(())
}

// ============================================================================
// 3. Incremental Tier-1/2/3 Replay (>128 nodes BTreeSeq splits/merges) Parity
// ============================================================================

#[test]
fn incremental_tier1_btree_splits_merges_and_trace_parity() -> TestRes {
    // Build a 160-node chain of IdentityReindex in 2 functions (exercising BTreeSeq leaf &
    // interior node splits, unlinks, merges, rank lookups, and incremental hashing across 80
    // consecutive single-site steps), verifying replay_law_cert == replay_law_trace == verify_combined_cert!
    let mut interner = Interner::new();
    let f0 = interner.intern("f0");
    let f1 = interner.intern("f1");
    let id_c = affine_cert(&interner, 1, 0);

    type ModAndNodes = (ZirModule, Vec<NodeId>, Vec<NodeId>);
    let build_mod = |n0: usize, n1: usize| -> Result<ModAndNodes, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid0, r0, p0) = b.begin_function(f0, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid0);
        let (l0, lp0) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(l0, &[lp0[0]])?;
        let (_, id0) = b.emit_lambda(
            r0,
            l0,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let mut cur = p0[0];
        let mut ns0 = Vec::with_capacity(n0);
        for _ in 0..n0 {
            let (rn, rv) = b.emit_prim(r0, PrimOp::Reindex, &[cur, id0], f_map_int(), sp())?;
            ns0.push(rn);
            cur = rv;
        }
        b.set_region_results(r0, &[cur])?;

        let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_map_int())], true, sp())?;
        let (l1, lp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(l1, &[lp1[0]])?;
        let (_, id1) = b.emit_lambda(
            r1,
            l1,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let mut cur1 = p1[0];
        let mut ns1 = Vec::with_capacity(n1);
        for _ in 0..n1 {
            let (rn, rv) = b.emit_prim(r1, PrimOp::Reindex, &[cur1, id1], f_map_int(), sp())?;
            ns1.push(rn);
            cur1 = rv;
        }
        b.set_region_results(r1, &[cur1])?;

        let mut m = b.finish();
        for &rn in ns0.iter().chain(ns1.iter()) {
            m.remaps.push(NodeRemapInfo {
                node: rn,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(id_c.clone()),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        Ok((m, ns0, ns1))
    };

    // 90 nodes in f0 + 70 nodes in f1 = 160 nodes (multi-level BTreeSeq splits!).
    // Peel 50 nodes from f0 one step at a time, then 30 from f1 one step at a time.
    let (before, _, _) = build_mod(90, 70)?;
    let mut cur_h = alpha_hash_module(&before, &interner)?;
    let mut steps = Vec::new();
    let mut trace = Vec::new();
    for step_i in 0..50usize {
        let rem0 = 90 - step_i - 1;
        let (prev_m, prev_ns0, _) = build_mod(90 - step_i, 70)?;
        let _ = prev_m;
        let target = prev_ns0[0];
        let (next_m, _, _) = build_mod(rem0, 70)?;
        let next_h = alpha_hash_module(&next_m, &interner)?;
        steps.push(RewriteStep {
            before: cur_h,
            after: next_h,
            matched: vec![target.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        });
        trace.push(next_m);
        cur_h = next_h;
    }
    for step_i in 0..30usize {
        let rem1 = 70 - step_i - 1;
        let (_, _, prev_ns1) = build_mod(40, 70 - step_i)?;
        let target = prev_ns1[0];
        let (next_m, _, _) = build_mod(40, rem1)?;
        let next_h = alpha_hash_module(&next_m, &interner)?;
        steps.push(RewriteStep {
            before: cur_h,
            after: next_h,
            matched: vec![target.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        });
        trace.push(next_m);
        cur_h = next_h;
    }
    let after = trace.last().ok_or("empty trace")?.clone();
    let cert = VerifyCert {
        initial: alpha_hash_module(&before, &interner)?,
        final_addr: cur_h,
        steps,
    };
    replay_law_cert(
        &before,
        &after,
        &cert,
        &interner,
        &LawReplayContext::strict(),
    )?;
    let trace_refs: Vec<&ZirModule> = trace.iter().collect();
    replay_law_trace(
        &before,
        &trace_refs,
        &cert,
        &interner,
        &LawReplayContext::strict(),
    )?;
    let rep = verify_combined_cert(
        &before,
        &after,
        &cert,
        &interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(rep.law_steps, 80);
    Ok(())
}

// ============================================================================
// 4. Forged Multi-Use AliasClass::Unique & Non-Identity HighReindex Rejection
// ============================================================================

#[test]
fn fuse_check_rejects_forged_unique_alias_and_non_identity_high_reindex() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    // (a) Forged multi-use AliasClass::Unique on fused output rejected with ForgedUniqueAlias!
    {
        let emit_map_loop = |b: &mut ModuleBuilder,
                             rid: RegionId,
                             src: ValueId,
                             out_f: EdgeFact|
         -> Result<(NodeId, NodeId, ValueId), Box<dyn Error>> {
            let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
            let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
            let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], out_f.clone(), sp())?;
            let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(eb, &[init])?;
            let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(out_f.clone())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, one], f_int(), sp())?;
            let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], out_f.clone(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[ct, ni, pu])?;
            let (tn, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), out_f.clone()], sp())?;
            b.set_region_results(lb, &[t[1]])?;
            let (gn, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[out_f], sp())?;
            Ok((gn, tn, g[0]))
        };

        let mut uniq_arr = f_arr_int();
        uniq_arr.alias = AliasClass::Unique;

        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (g1_n, _, g1_v) = emit_map_loop(&mut b, rid, ps[0], uniq_arr.clone())?;
        let (g2_n, _, g2_v) = emit_map_loop(&mut b, rid, g1_v, uniq_arr.clone())?;
        let (_, dup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[g2_v, g2_v],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Array(Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[dup])?;
        let before = b.finish();

        // Build an "after" that STILL falsely marks fused output AliasClass::Unique despite TupleMake(v, v)!
        let mut a = ModuleBuilder::new();
        let (af, ar, aps) = a.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        a.set_entry(af);
        let (_, tf_n, gf_v) = emit_map_loop(&mut a, ar, aps[0], uniq_arr)?;
        let (_, dup2) = a.emit_prim(
            ar,
            PrimOp::TupleMake,
            &[gf_v, gf_v],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Array(Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        a.set_region_results(ar, &[dup2])?;
        let after_forged = a.finish();

        let hb = alpha_hash_module(&before, &interner)?;
        let ha = alpha_hash_module(&after_forged, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched: vec![g1_n.0, g2_n.0],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Appender,
                    producers: vec![g1_n.0],
                    consumers: vec![g2_n.0],
                    fused: tf_n.0,
                }),
            }],
        };
        let res = verify_fusion_cert(
            &before,
            &after_forged,
            &cert,
            &interner,
            &FuseCheckContext::strict(),
        );
        assert!(
            matches!(res, Err(FuseCheckError::ForgedUniqueAlias { .. })),
            "expected ForgedUniqueAlias, got {res:?}"
        );
    }

    // (b) HighReindex with non-identity bijection (slope=2) + ArrayPush rejected with KeyValidityViolation!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lr, &[lp[0]])?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, pu) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[ct, ni, pu])?;
        let (tn, t) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
        b.set_region_results(lb, &[t[1]])?;
        let (gn, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
        let (_, id_k) = b.emit_lambda(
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
        )?;
        let (rn, reidx) = b.emit_prim(rid, PrimOp::Reindex, &[g[0], id_k], f_arr_int(), sp())?;
        b.set_region_results(rid, &[reidx])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(affine_cert(&interner, 2, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let hb = alpha_hash_module(&before, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: hb,
            steps: vec![RewriteStep {
                before: hb,
                after: hb,
                matched: vec![gn.0, rn.0],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Appender,
                    producers: vec![gn.0],
                    consumers: vec![rn.0],
                    fused: tn.0,
                }),
            }],
        };
        let res = verify_fusion_cert(
            &before,
            &before,
            &cert,
            &interner,
            &FuseCheckContext::strict(),
        );
        assert!(
            matches!(res, Err(FuseCheckError::KeyValidityViolation { .. })),
            "expected KeyValidityViolation on non-identity HighReindex, got {res:?}"
        );
    }
    Ok(())
}

// ============================================================================
// 5. Round-2 TCB Tier-1 & Law Replay Soundness Regressions
// ============================================================================

#[test]
fn r3_r2_tier1_capturing_gamma_unique_entry_and_law_negatives() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let boom = interner.intern("boom");
    let nf = interner.intern("notFound");
    let ctx = LawReplayContext::strict().with_not_found_atom(nf);

    let emit_id_lam = |b: &mut ModuleBuilder, rid: RegionId| -> Result<ValueId, Box<dyn Error>> {
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(lr, &[lp[0]])?;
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
    };

    // (1a) Transitive edit into capturing Gamma branches (BOTH direct result capture AND child-node input capture):
    //      Reindex(m, id) -> v0 feeds MapLen(v0) -> v1, captured by Gamma1 br0.results=[v1] and Gamma2 Neg(v1).
    {
        let build = |with_reindex: bool| -> Result<(ZirModule, Option<NodeId>), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(
                f,
                &[ParamSpec::new(f_map_int()), ParamSpec::new(f_bool())],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let id_l = emit_id_lam(&mut b, rid)?;
            let (rn_opt, v0) = if with_reindex {
                let (rn, rv) =
                    b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_l], f_map_int(), sp())?;
                (Some(rn), rv)
            } else {
                (None, ps[0])
            };
            let (_, v1) = b.emit_prim(rid, PrimOp::MapLen, &[v0], f_int(), sp())?;
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(br0, &[v1])?;
            let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(br1, &[z0])?;
            let (_, g1) = b.emit_gamma(rid, ps[1], &[], &[br0, br1], &[f_int()], sp())?;
            let (br2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, neg_v1) = b.emit_prim(br2, PrimOp::Neg, &[v1], f_int(), sp())?;
            b.set_region_results(br2, &[neg_v1])?;
            let (br3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(br3, &[z0])?;
            let (_, g2) = b.emit_gamma(rid, ps[1], &[], &[br2, br3], &[f_int()], sp())?;
            let (_, out) = b.emit_prim(rid, PrimOp::Add, &[g1[0], g2[0]], f_int(), sp())?;
            b.set_region_results(rid, &[out])?;
            let mut m = b.finish();
            if let Some(rn) = rn_opt {
                m.remaps.push(NodeRemapInfo {
                    node: rn,
                    op: ZirRemapOp::Reindex {
                        move_kind: RemapMoveKind::Repack,
                        has_val_fn: false,
                    },
                    cert: Some(affine_cert(&interner, 1, 0)),
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                });
            }
            Ok((m, rn_opt))
        };
        let (before, rn) = build(true)?;
        let (after, _) = build(false)?;
        let hb = alpha_hash_module(&before, &interner)?;
        let ha = alpha_hash_module(&after, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched: vec![rn.ok_or("missing reindex")?.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            }],
        };
        replay_law_cert(&before, &after, &cert, &interner, &ctx)?;
        verify_combined_cert(
            &before,
            &after,
            &cert,
            &interner,
            &CombinedReplayContext::strict(),
        )?;
    }

    // (1b) Tier-1 Unique consistency:
    //      (i) Unique Function entry param with all-borrowed reads -> ACCEPTED;
    //      (ii) Non-entry-param Unique array with all-borrowed reads (ArrayLen + ArrayGet) -> ACCEPTED;
    //      (iii) Non-entry-param Unique array with conflicting writes (ArrayPush + ArrayPush) -> REJECTED!
    //      (iv) Unique Function entry param with conflicting writes (ArrayPush + ArrayPush) -> REJECTED!
    for mode in 0..4u8 {
        let mut uniq_map = f_map_int();
        uniq_map.alias = AliasClass::Unique;
        let build = |with_reindex: bool| -> Result<(ZirModule, Option<NodeId>), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let params = if mode == 0 || mode == 3 {
                vec![ParamSpec::new(uniq_map.clone())]
            } else {
                Vec::new()
            };
            let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
            b.set_entry(fid);
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let src = if mode == 0 || mode == 3 {
                ps[0]
            } else {
                b.emit_prim(rid, PrimOp::MapMake, &[z0, z0], uniq_map.clone(), sp())?
                    .1
            };
            let id_l = emit_id_lam(&mut b, rid)?;
            let (rn_opt, v0) = if with_reindex {
                let (rn, rv) =
                    b.emit_prim(rid, PrimOp::Reindex, &[src, id_l], f_map_int(), sp())?;
                (Some(rn), rv)
            } else {
                (None, src)
            };
            let out = if mode >= 2 {
                let (_, a1) = b.emit_prim(rid, PrimOp::ArrayPush, &[src, z0], f_arr_int(), sp())?;
                let (_, a2) = b.emit_prim(rid, PrimOp::ArrayPush, &[v0, z0], f_arr_int(), sp())?;
                let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[a1], f_int(), sp())?;
                let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[a2], f_int(), sp())?;
                b.emit_prim(rid, PrimOp::Add, &[l1, l2], f_int(), sp())?.1
            } else {
                let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
                let (_, e0) = b.emit_prim(rid, PrimOp::ArrayGet, &[v0, z0], f_int(), sp())?;
                b.emit_prim(rid, PrimOp::Add, &[l1, e0], f_int(), sp())?.1
            };
            b.set_region_results(rid, &[out])?;
            let mut m = b.finish();
            if let Some(rn) = rn_opt {
                m.remaps.push(NodeRemapInfo {
                    node: rn,
                    op: ZirRemapOp::Reindex {
                        move_kind: RemapMoveKind::Repack,
                        has_val_fn: false,
                    },
                    cert: Some(affine_cert(&interner, 1, 0)),
                    lineage: LineageTransform::Preserve,
                    empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                    may_collide: false,
                });
            }
            Ok((m, rn_opt))
        };
        let (before, rn) = build(true)?;
        let (after, _) = build(false)?;
        let hb = alpha_hash_module(&before, &interner)?;
        let ha = alpha_hash_module(&after, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched: vec![rn.ok_or("missing reindex")?.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            }],
        };
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if mode >= 2 {
            assert!(
                matches!(res, Err(LawReplayError::ForgedUniqueAlias { .. })),
                "conflicting Unique must be rejected with ForgedUniqueAlias, got {res:?}"
            );
        } else {
            res?;
        }
    }

    // (2) Verifier rejects forged Law 8 exclusive closure scan returning #boom!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[v1], f_arr_int(), sp())?;
        let (_, flags) = b.emit_const(rid, ConstVal::Int(Int::from(1 | 16)), f_int(), sp())?;
        let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (lr, _) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, atom) = b.emit_const(
            lr,
            ConstVal::Atom(boom),
            EdgeFact::typed(ZirType::Atom(Some(boom))),
            sp(),
        )?;
        b.set_region_results(lr, &[atom])?;
        let (_, step_fn) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Atom(Some(boom))],
            }),
            sp(),
        )?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[arr, flags, step_fn, init],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let before = b.finish();
        let hb = alpha_hash_module(&before, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: hb,
            steps: vec![RewriteStep {
                before: hb,
                after: hb,
                matched: vec![sn.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::SingletonFold,
                    side: None,
                },
            }],
        };
        assert!(matches!(
            replay_law_cert(&before, &before, &cert, &interner, &ctx),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::SingletonFold,
                ..
            })
        ));
    }

    // (3) Verifier rejects forged Law 24 lookup_reindex_val on Array and atom-admitting Map sources!
    for src_fact in [
        f_arr_int(),
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(boom)),
            ])),
        )),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(src_fact), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let id_l = emit_id_lam(&mut b, rid)?;
        let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c1) = b.emit_const(vr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, va) = b.emit_prim(vr, PrimOp::Add, &[vp[0], c1], f_int(), sp())?;
        b.set_region_results(vr, &[va])?;
        let (_, vf) = b.emit_lambda(
            rid,
            vr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (rn, reidx) =
            b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_l, vf], f_map_int(), sp())?;
        let (gn, got) = b.emit_prim(
            rid,
            PrimOp::MapGet,
            &[reidx, ps[1]],
            EdgeFact::default(),
            sp(),
        )?;
        b.set_region_results(rid, &[got])?;
        let mut before = b.finish();
        before.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
            },
            cert: Some(affine_cert(&interner, 1, 0)),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let hb = alpha_hash_module(&before, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: hb,
            steps: vec![RewriteStep {
                before: hb,
                after: hb,
                matched: vec![gn.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::LookupThroughFam,
                    side: None,
                },
            }],
        };
        assert!(matches!(
            replay_law_cert(&before, &before, &cert, &interner, &ctx),
            Err(LawReplayError::SideConditionFailed {
                law: AlgebraLawId::LookupThroughFam,
                ..
            })
        ));
    }
    Ok(())
}

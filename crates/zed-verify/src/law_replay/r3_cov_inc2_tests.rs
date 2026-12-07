//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `incremental`,
//! `incremental_commit`, and `incremental_edits`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, OriginDescriptor, ParamSpec, PrimOp, Purity, RegionKind, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirError,
    ZirInjectivityCert, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

use crate::cert::{
    AlgebraLawId, BuilderKind, DomainFactKind, FusionCert, LinearWitness, RewriteStep,
    StepJustification, VerifyCert,
};
use crate::linear::{FarkasCert, LinearProblem};

use super::incremental::IncrementalReplayState;
use super::incremental_commit::map_invalid_zir;
use super::index::{EmitSite, ReplayBatch};
use super::{LawReplayContext, replay_law_cert};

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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_incremental_init_fallbacks_and_all_three_commit_tiers() -> Res {
    assert!(
        map_invalid_zir::<()>(
            Err(ZirError::FuncOutOfBounds {
                func: FuncId(0),
                count: 0
            }),
            0
        )
        .is_err()
    );

    let mut interner = Interner::new();
    let f0 = interner.intern("inc_f0");
    let f1 = interner.intern("inc_f1");
    let fld = interner.intern("fld");
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);

    let bad_lw = LinearWitness {
        problem: LinearProblem {
            domains: Vec::new(),
            premises: Vec::new(),
            goal: None,
        },
        cert: FarkasCert { steps: Vec::new() },
    };

    // 1. Direct Apply + wrong expected_hash + KeyPath on param + >MAX_TIER1_EFFECTS -> hits
    //    incremental.rs:136-143, 192, 229, 329-330 & incremental_commit.rs:133!
    {
        let mut bd = ModuleBuilder::new();
        let (d0, dr0, dp0) = bd.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
        bd.set_entry(d0);
        let (_, cv) = bd.emit_const(dr0, ConstVal::Int(Int::one()), f_int(), sp())?;
        let mut imp = f_int();
        imp.purity = Purity::Impure;
        for _ in 0..70 {
            let _ = bd.emit_prim(dr0, PrimOp::Add, &[dp0[0], cv], imp.clone(), sp())?;
        }
        let (av_n, av) = bd.emit_prim(dr0, PrimOp::Add, &[dp0[0], cv], f_int(), sp())?;
        bd.set_region_results(dr0, &[av])?;
        let (_, dr1, dp1) = bd.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
        let (call_n, call_v) =
            bd.emit_apply(dr1, ApplyTarget::Direct(d0), &[dp1[0]], &[f_int()], sp())?;
        bd.set_region_results(dr1, &[call_v[0]])?;
        let mut md = bd.finish();
        let hd = alpha_hash_module(&md, &interner)?;
        let mut st_bad_hash = IncrementalReplayState::new(&md, Digest::ZERO, &interner);
        let oob_step = RewriteStep {
            before: Digest::ZERO,
            after: Digest::ZERO,
            matched: vec![500],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        };
        assert!(
            st_bad_hash
                .apply_law_step(&oob_step, 0, &interner, &LawReplayContext::strict())
                .is_err()
        );
        // Trigger eligible_tier2 func_has_calls rejection -> Tier-3!
        let mut st_call = IncrementalReplayState::new(&md, hd, &interner);
        let mut b_call = ReplayBatch::new(&st_call.module, vec![av_n.0], vec![av_n], vec![0]);
        let _ = b_call.emit_const(
            &mut st_call.module,
            EmitSite::before(dr0, av_n, sp()),
            ConstVal::Int(Int::zero()),
            f_int(),
        );
        let _ = call_n;
        st_call.commit_batch(b_call, AlgebraLawId::DeadPruning, 0, &interner)?;

        // KeyPath on param hits incremental.rs:192 (`enter_region_hash` returns None).
        md.keypaths.push(ValueKeyPath {
            value: dp0[0],
            source: None,
            transform: LineageTransform::Root,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let h_kp = alpha_hash_module(&md, &interner)?;
        let mut st_kp = IncrementalReplayState::new(&md, h_kp, &interner);
        let ds_oob = RewriteStep {
            before: h_kp,
            after: h_kp,
            matched: vec![999],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: bad_lw.clone(),
            },
        };
        assert!(
            st_kp
                .verify_domain_fact(&ds_oob, DomainFactKind::BoundsCheck, &bad_lw, 0)
                .is_err()
        );
        let _ = st_kp.materialize_compacted();
    }

    // 2. Build a 2-function Tier-1-eligible module with live result chain, unreached chain,
    //    impure node, Unique param, and GammaBranch.
    let mut uniq_f = f_map_int();
    uniq_f.alias = AliasClass::Unique;
    let mut b = ModuleBuilder::new();
    let (fid0, r0, p0) = b.begin_function(
        f0,
        &[ParamSpec::new(f_bool()), ParamSpec::new(uniq_f)],
        true,
        sp(),
    )?;
    b.set_entry(fid0);
    let (c0_n, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (unr_n, unr_v) = b.emit_prim(r0, PrimOp::Add, &[c0, c1], f_int(), sp())?;
    let (unr_use, _) = b.emit_prim(r0, PrimOp::Add, &[unr_v, c1], f_int(), sp())?;
    let (live_n, live_v) = b.emit_prim(r0, PrimOp::Add, &[c0, c1], f_int(), sp())?;
    let mut imp_f = f_int();
    imp_f.purity = Purity::Impure;
    let (_, _) = b.emit_prim(r0, PrimOp::Add, &[c0, c1], imp_f, sp())?;
    let (bf, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
    b.set_region_results(bf, &[bp0[0]])?;
    let (bt, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
    let (bt_dead, _) = b.emit_const(bt, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(bt, &[bp1[0]])?;
    let (gn, g) = b.emit_gamma(r0, p0[0], &[p0[1]], &[bf, bt], &[f_map_int()], sp())?;
    b.set_region_results(r0, &[live_v, g[0]])?;
    let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
    let (f1_c, _) = b.emit_const(r1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(r1, &[p1[0]])?;
    let m0 = b.finish();
    let h0 = alpha_hash_module(&m0, &interner)?;

    // Direct apply_law_step & verify_domain_fact error branches.
    let mut st = IncrementalReplayState::new(&m0, h0, &interner);
    for step in [
        RewriteStep {
            before: h0,
            after: h0,
            matched: vec![2, 1],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        },
        RewriteStep {
            before: h0,
            after: h0,
            matched: vec![999],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        },
        RewriteStep {
            before: h0,
            after: h0,
            matched: vec![0],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Merger,
                producers: vec![0],
                consumers: vec![],
                fused: 0,
            }),
        },
        RewriteStep {
            before: h0,
            after: h0,
            matched: vec![0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: Some(bad_lw.clone()),
            },
        },
    ] {
        assert!(
            st.apply_law_step(&step, 0, &interner, &LawReplayContext::strict())
                .is_err()
        );
    }
    for matched in [vec![2, 1], vec![999]] {
        let ds = RewriteStep {
            before: h0,
            after: h0,
            matched,
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: bad_lw.clone(),
            },
        };
        assert!(
            st.verify_domain_fact(&ds, DomainFactKind::BoundsCheck, &bad_lw, 0)
                .is_err()
        );
    }

    // Pure Tier-1 commit (NO new remap!) rewriting BOTH an unreached node (`unr_use` -> commit:291-296)
    // AND region.results (`live_v -> new_v` -> edits:169-187, 251-295)!
    {
        let mut st_t1 = IncrementalReplayState::new(&m0, h0, &interner);
        let mut batch = ReplayBatch::new(
            &st_t1.module,
            vec![unr_n.0, live_n.0],
            vec![unr_n, live_n],
            vec![0, 1],
        );
        let (_, nv) = batch.emit_prim(
            &mut st_t1.module,
            EmitSite::before(r0, live_n, sp()),
            PrimOp::Add,
            &[c1, c0],
            f_int(),
        );
        batch.substitute(unr_v, c0);
        batch.substitute(live_v, nv);
        batch.mark_dead(unr_n);
        batch.mark_dead(live_n);
        st_t1.commit_batch(batch, AlgebraLawId::DeadPruning, 0, &interner)?;
    }

    // Tier-1 bad insert_before anchor (edits:26), unique-use rejection (commit:196), dead ScopeViolation (edits:226),
    // Tier-2 GammaBranch edit (commit:105, edits:49-53), dead Gamma fallback to Tier-3 (commit:126),
    // and multi-func Tier-3 commit!
    {
        let mut st_bad_ins = IncrementalReplayState::new(&m0, h0, &interner);
        let mut b_ins =
            ReplayBatch::new(&st_bad_ins.module, vec![unr_use.0], vec![unr_use], vec![0]);
        let _ = b_ins.emit_const(
            &mut st_bad_ins.module,
            EmitSite::before(r0, NodeId(999), sp()),
            ConstVal::Int(Int::zero()),
            f_int(),
        );
        assert!(
            st_bad_ins
                .commit_batch(b_ins, AlgebraLawId::DeadPruning, 0, &interner)
                .is_err()
        );

        // Same-scope borrowed MapLen read on Unique Function entry param is allowed (falls back cleanly).
        let mut st_u = IncrementalReplayState::new(&m0, h0, &interner);
        let mut b_u = ReplayBatch::new(&st_u.module, vec![unr_use.0], vec![unr_use], vec![0]);
        let _ = b_u.emit_prim(
            &mut st_u.module,
            EmitSite::before(r0, unr_use, sp()),
            PrimOp::MapLen,
            &[p0[1]],
            f_int(),
        );
        st_u.commit_batch(b_u, AlgebraLawId::DeadPruning, 0, &interner)?;
        let mat_u = st_u.materialize_compacted();
        assert_eq!(st_u.current_digest, alpha_hash_module(&mat_u, &interner)?);

        // init_func_tier1 fallback checks: capturing child input/result, pre-existing multi-use Unique output,
        // and depth>0 Unique param with use_count > 1.
        for kind in 0..4u8 {
            let mut bf2 = ModuleBuilder::new();
            let (id2, rf2, pf2) = bf2.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
            bf2.set_entry(id2);
            let (_, z0) = bf2.emit_const(rf2, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, z1) = bf2.emit_const(rf2, ConstVal::Int(Int::one()), f_int(), sp())?;
            match kind {
                0 => {
                    let (lr, _) = bf2.create_region(RegionKind::Lambda, &[])?;
                    let (_, lv) = bf2.emit_prim(lr, PrimOp::Add, &[z0, z1], f_int(), sp())?;
                    bf2.set_region_results(lr, &[lv])?;
                    let (_, _) = bf2.emit_lambda(
                        rf2,
                        lr,
                        0,
                        1,
                        &[],
                        EdgeFact::typed(ZirType::Function {
                            params: Vec::new(),
                            results: vec![ZirType::Int],
                        }),
                        sp(),
                    )?;
                    bf2.set_region_results(rf2, &[pf2[0]])?;
                }
                1 => {
                    let (lr, _) = bf2.create_region(RegionKind::Lambda, &[])?;
                    bf2.set_region_results(lr, &[z0])?;
                    let (_, _) = bf2.emit_lambda(
                        rf2,
                        lr,
                        0,
                        1,
                        &[],
                        EdgeFact::typed(ZirType::Function {
                            params: Vec::new(),
                            results: vec![ZirType::Int],
                        }),
                        sp(),
                    )?;
                    bf2.set_region_results(rf2, &[pf2[0]])?;
                }
                2 => {
                    let mut uf = f_map_int();
                    uf.alias = AliasClass::Unique;
                    let (_, mv) = bf2.emit_prim(rf2, PrimOp::MapMake, &[], uf, sp())?;
                    let (_, l1) = bf2.emit_prim(rf2, PrimOp::MapLen, &[mv], f_int(), sp())?;
                    let (_, l2) = bf2.emit_prim(rf2, PrimOp::MapLen, &[mv], f_int(), sp())?;
                    let (_, sum) = bf2.emit_prim(rf2, PrimOp::Add, &[l1, l2], f_int(), sp())?;
                    bf2.set_region_results(rf2, &[sum])?;
                }
                _ => {
                    let mut uf = f_map_int();
                    uf.alias = AliasClass::Unique;
                    let (lr, lp) = bf2.create_region(RegionKind::Lambda, &[ParamSpec::new(uf)])?;
                    let (_, l1) = bf2.emit_prim(lr, PrimOp::MapLen, &[lp[0]], f_int(), sp())?;
                    let (_, l2) = bf2.emit_prim(lr, PrimOp::MapLen, &[lp[0]], f_int(), sp())?;
                    let (_, sum) = bf2.emit_prim(lr, PrimOp::Add, &[l1, l2], f_int(), sp())?;
                    bf2.set_region_results(lr, &[sum])?;
                    let (_, _) = bf2.emit_lambda(
                        rf2,
                        lr,
                        1,
                        1,
                        &[],
                        EdgeFact::typed(ZirType::Function {
                            params: vec![ZirType::Map(
                                Box::new(ZirType::Int),
                                Box::new(ZirType::Int),
                            )],
                            results: vec![ZirType::Int],
                        }),
                        sp(),
                    )?;
                    bf2.set_region_results(rf2, &[pf2[0]])?;
                }
            }
            let mf2 = bf2.finish();
            let hf2 = alpha_hash_module(&mf2, &interner)?;
            let stf2 = IncrementalReplayState::new(&mf2, hf2, &interner);
            assert!(!stf2.func_tier1_ok[0]);
        }

        let dp = AlgebraLawId::DeadPruning;
        let mut st_dead = IncrementalReplayState::new(&m0, h0, &interner);
        let mut b_dead = ReplayBatch::new(&st_dead.module, vec![c0_n.0], vec![c0_n], vec![0]);
        b_dead.mark_dead(c0_n);
        assert!(st_dead.commit_batch(b_dead, dp, 0, &interner).is_err());

        let mut st_bt = IncrementalReplayState::new(&m0, h0, &interner);
        let mut b_bt = ReplayBatch::new(&st_bt.module, vec![bt_dead.0], vec![bt_dead], vec![0]);
        b_bt.mark_dead(bt_dead);
        st_bt.commit_batch(b_bt, dp, 0, &interner)?;

        let mut st_gam = IncrementalReplayState::new(&m0, h0, &interner);
        let mut b_gam = ReplayBatch::new(&st_gam.module, vec![gn.0], vec![gn], vec![0]);
        b_gam.substitute(g[0], p0[1]);
        b_gam.mark_dead(gn);
        st_gam.commit_batch(b_gam, dp, 0, &interner)?;

        let mut st_t3 = IncrementalReplayState::new(&m0, h0, &interner);
        let m_ids = vec![unr_use.0, f1_c.0];
        let mut b_t3 = ReplayBatch::new(&st_t3.module, m_ids, vec![unr_use, f1_c], vec![0, 1]);
        b_t3.mark_dead(unr_use);
        b_t3.mark_dead(f1_c);
        st_t3.commit_batch(b_t3, dp, 0, &interner)?;
    }
    let cert_empty = VerifyCert {
        initial: h0,
        final_addr: h0,
        steps: Vec::new(),
    };
    replay_law_cert(
        &m0,
        &m0,
        &cert_empty,
        &interner,
        &LawReplayContext::strict(),
    )?;
    Ok(())
}

#[test]
fn deferred_tier_direct_call_and_parbool_zero_tier3_commits() -> Res {
    let p_int = [ParamSpec::new(f_int())];
    for use_parbool in [false, true] {
        let mut int = Interner::new();
        let mut b = ModuleBuilder::new();
        let (root, out) = if use_parbool {
            let (fid, root, _) = b.begin_function(int.intern("pb"), &[], true, sp())?;
            b.set_entry(fid);
            let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
            let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
            let (_, pv) = b.emit_par_bool(
                root,
                zed_zir::ParBoolOp::And,
                false,
                &[],
                &[b0, b1],
                f_bool(),
                sp(),
            )?;
            for (br, val) in [(b0, true), (b1, false)] {
                let (_, tv) = b.emit_const(br, ConstVal::Bool(val), f_bool(), sp())?;
                b.set_region_results(br, &[tv])?;
            }
            (root, pv)
        } else {
            let (id_f, id_r, id_p) = b.begin_function(int.intern("id"), &p_int, false, sp())?;
            b.set_region_results(id_r, &[id_p[0]])?;
            let (fid, root, ps) = b.begin_function(int.intern("main"), &p_int, true, sp())?;
            b.set_entry(fid);
            (
                root,
                b.emit_apply(root, ApplyTarget::Direct(id_f), &[ps[0]], &[f_int()], sp())?
                    .1[0],
            )
        };
        let mut dead = Vec::new();
        for k in 2i64..=4 {
            dead.push(
                b.emit_const(root, ConstVal::Int(Int::from(k)), f_int(), sp())?
                    .0
                    .0,
            );
        }
        b.set_region_results(root, &[out])?;
        let before = b.finish();
        let mut st = IncrementalReplayState::new(&before, alpha_hash_module(&before, &int)?, &int);
        let ctx = LawReplayContext::default();
        for (i, &id) in dead.iter().rev().enumerate() {
            let cid = if i > 0 && use_parbool { id - 2 } else { id };
            let step = RewriteStep {
                before: Digest::ZERO,
                after: Digest::ZERO,
                matched: vec![cid],
                justification: StepJustification::Law {
                    law: AlgebraLawId::DeadPruning,
                    side: None,
                },
            };
            st.apply_law_step(&step, i, &int, &ctx)?;
        }
        assert_eq!((st.tier3_commits, st.digest_deferred), (0, true));
        let exp = alpha_hash_module(&st.materialize_compacted(), &int)?;
        st.finish(exp, dead.len(), &int)?;
        assert!(!st.digest_deferred);
    }
    Ok(())
}

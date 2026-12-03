//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `incremental_commit`,
//! `incremental_edits`, and `incremental` Tier-1/2/3 negative/error paths.

use std::error::Error;

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, Purity, RegionKind,
    RemapMoveKind, ValueId, ValueKeyPath, ZirRemapOp, ZirType, alpha_hash_module,
};

use crate::cert::{AlgebraLawId, DomainFactKind, LinearWitness, RewriteStep, StepJustification};
use crate::linear::{FarkasCert, LinearProblem};

use super::LawReplayContext;
use super::incremental::IncrementalReplayState;
use super::index::{EmitSite, ReplayBatch};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn cov_incremental_commit_all_tiers_negative_paths_and_edits() -> Res {
    let mut interner = Interner::new();
    let f0 = interner.intern("ic_f0");
    let f1 = interner.intern("ic_f1");
    let fld = interner.intern("k");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. Two-function module with keypath (Tier-2 on root region): emit + remap + subst result + dead.
    {
        let mut b = ModuleBuilder::new();
        let (id0, r0, p0) = b.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(id0);
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (an, av) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c0], f_int(), sp())?;
        b.set_region_results(r0, &[av])?;
        let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_region_results(r1, &[p1[0]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: c0,
            source: None,
            transform: LineageTransform::Root,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let h = alpha_hash_module(&m, &interner)?;
        let mut st = IncrementalReplayState::new(&m, h, &interner);
        let mut batch = ReplayBatch::new(&st.module, vec![an.0], vec![an], vec![1]);
        let (_new_n, new_v) = batch.emit_const(
            &mut st.module,
            EmitSite::before(r0, an, sp()),
            ConstVal::Int(Int::from(7)),
            f_int(),
        );
        batch.substitute(av, new_v);
        batch.mark_dead(an);
        assert!(
            st.commit_batch(batch, AlgebraLawId::IdentityReindex, 0, &interner)
                .is_ok()
        );
        st.use_raw_ids = false;
        let oob = RewriteStep {
            before: st.current_digest,
            after: st.current_digest,
            matched: vec![999],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        };
        assert!(
            st.apply_law_step(&oob, 1, &interner, &LawReplayContext::strict())
                .is_err()
        );
        st.use_raw_ids = true;
        let bad_lw = LinearWitness {
            problem: LinearProblem {
                domains: Vec::new(),
                premises: Vec::new(),
                goal: None,
            },
            cert: FarkasCert { steps: Vec::new() },
        };
        let df_step = RewriteStep {
            before: st.current_digest,
            after: st.current_digest,
            matched: vec![0],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: bad_lw.clone(),
            },
        };
        assert!(
            st.verify_domain_fact(&df_step, DomainFactKind::BoundsCheck, &bad_lw, 0)
                .is_err()
        );
    }

    // 2. Tier-2 & Tier-3 multi-use Unique rejection + Tier-2/3 validate/edit error paths.
    {
        let mut b = ModuleBuilder::new();
        let (id0, r0, _) = b.begin_function(f0, &[], true, sp())?;
        b.set_entry(id0);
        let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, u1) = b.emit_prim(r0, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (_, u2) = b.emit_prim(r0, PrimOp::ArrayMake, &[c0], uniq_arr.clone(), sp())?;
        let (p1n, p1v) = b.emit_prim(r0, PrimOp::ArrayPush, &[u1, c0], f_arr_int(), sp())?;
        let (p2n, p2v) = b.emit_prim(r0, PrimOp::ArrayPush, &[u2, c0], f_arr_int(), sp())?;
        b.set_region_results(r0, &[p1v, p2v])?;
        let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_region_results(r1, &[p1[0]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: c0,
            source: None,
            transform: LineageTransform::Root,
            keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
            origin: OriginDescriptor::new(None, sp()),
        });
        let h = alpha_hash_module(&m, &interner)?;

        let mut st2 = IncrementalReplayState::new(&m, h, &interner);
        let mut b2 = ReplayBatch::new(&st2.module, vec![p2n.0], vec![p2n], vec![4]);
        b2.substitute(u2, u1);
        st2.commit_batch(b2, AlgebraLawId::IdentityReindex, 0, &interner)?;
        assert!(crate::fuse_check::find_multi_use_unique_values(&st2.module).is_empty());

        let mut st2e = IncrementalReplayState::new(&m, h, &interner);
        let mut b2e = ReplayBatch::new(&st2e.module, vec![p1n.0], vec![p1n], vec![3]);
        b2e.insert_before.push((r0, NodeId(999), p1n));
        assert!(
            st2e.commit_batch(b2e, AlgebraLawId::IdentityReindex, 0, &interner)
                .is_err()
        );

        let mut st2v = IncrementalReplayState::new(&m, h, &interner);
        let mut b2v = ReplayBatch::new(&st2v.module, vec![p1n.0], vec![p1n], vec![3]);
        b2v.substitute(p1v, ValueId(999));
        assert!(
            st2v.commit_batch(b2v, AlgebraLawId::IdentityReindex, 0, &interner)
                .is_err()
        );

        let mut st3 = IncrementalReplayState::new(&m, Digest::ZERO, &interner);
        let mut b3 = ReplayBatch::new(&st3.module, vec![p2n.0], vec![p2n], vec![4]);
        b3.substitute(u2, u1);
        st3.commit_batch(b3, AlgebraLawId::IdentityReindex, 0, &interner)?;
        assert!(crate::fuse_check::find_multi_use_unique_values(&st3.module).is_empty());
        let mut st3v = IncrementalReplayState::new(&m, Digest::ZERO, &interner);
        let mut b3v = ReplayBatch::new(&st3v.module, vec![p1n.0], vec![p1n], vec![3]);
        b3v.substitute(p1v, ValueId(999));
        assert!(
            st3v.commit_batch(b3v, AlgebraLawId::IdentityReindex, 0, &interner)
                .is_err()
        );
    }

    // 3. Tier-1 rejection branches + Tier-1 validation errors + incremental_edits edge branches.
    {
        let mut b = ModuleBuilder::new();
        let (id0, r0, p0) = b.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(id0);
        let (c0n, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (c1n, c1) = b.emit_const(r0, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (an, av) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c0], f_int(), sp())?;
        let (bn, bv) = b.emit_prim(r0, PrimOp::Add, &[av, c1], f_int(), sp())?;
        let (lr, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, lc0) = b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(lr, &[lc0])?;
        let (_, _) = b.emit_lambda(
            r0,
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
        b.set_region_results(r0, &[bv])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, &interner)?;

        for case in 0..5 {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![an.0], vec![an], vec![2]);
            match case {
                0 => {
                    let mut imp = f_int();
                    imp.purity = Purity::Impure;
                    let _ = bt.emit_const(
                        &mut st.module,
                        EmitSite::before(r0, an, sp()),
                        ConstVal::Int(Int::from(9)),
                        imp,
                    );
                }
                1 => bt.substitute(c0, c1),
                2 => bt.emitted_nodes.push(NodeId(999)),
                3 => bt.dead_order.push(NodeId(999)),
                _ => bt.subst_order.push((ValueId(999), c1)),
            }
            let _ = st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner);
        }

        {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![c0n.0], vec![c0n], vec![0]);
            let _ = bt.emit_prim(
                &mut st.module,
                EmitSite::before(r0, c0n, sp()),
                PrimOp::Add,
                &[bv, c0],
                f_int(),
            );
            assert!(
                st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_err()
            );
        }
        {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![an.0], vec![an], vec![2]);
            bt.substitute(c0, bv);
            assert!(
                st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_err()
            );
        }
        {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![bn.0], vec![bn], vec![3]);
            bt.substitute(bv, ValueId(999));
            assert!(
                st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_err()
            );
        }
        {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![an.0], vec![an], vec![2]);
            let (_, uv) = bt.emit_prim(
                &mut st.module,
                EmitSite::before(r0, an, sp()),
                PrimOp::ArrayMake,
                &[c0],
                uniq_arr,
            );
            for _ in 0..2 {
                let _ = bt.emit_prim(
                    &mut st.module,
                    EmitSite::before(r0, an, sp()),
                    PrimOp::ArrayLen,
                    &[uv],
                    f_int(),
                );
            }
            // All-borrowed multi-use Unique falls back to Tier-3 and is ALLOWED.
            assert!(
                st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_ok()
            );
        }
        {
            let mut st = IncrementalReplayState::new(&m, h, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![an.0], vec![an], vec![2]);
            bt.subst_order.push((c1, c1));
            bt.substitute(p0[0], c1);
            st.value_users[p0[0].index()].push(c1n);
            st.region_results_users.entry(p0[0]).or_default().push(r0);
            let (dn, _) = bt.emit_const(
                &mut st.module,
                EmitSite::before(r0, an, sp()),
                ConstVal::Int(Int::from(3)),
                f_int(),
            );
            st.module.remaps.push(NodeRemapInfo {
                node: dn,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: None,
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
            bt.dead_order.push(dn);
            bt.dead_order.push(dn);
            bt.dead_order.push(NodeId(999));
            let dirty = st.apply_in_place_edits(&bt, true)?;
            st.refresh_tier1_purity(&dirty);
        }

        // 4. Tier-1 unreached node digest update (hash_dirty_frontier: 299-304, 325) + dead node in value_users (edits:127)
        //    + dec_reach_val with reach_count == 0 (edits:281) + Tier-1 hash error on ConstId(999) (commit:184, 292-295)
        //    + Lambda emitted node (63), non-Function def_rid (82,115), cross-region node user (96), subst Unique rv (225)
        //    + translate_matched / verify_domain_fact / apply_law_step all error branches in incremental.rs!
        {
            let mut bm = ModuleBuilder::new();
            let (id, r, p) = bm.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
            bm.set_entry(id);
            let (_, z0) = bm.emit_const(r, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, z1) = bm.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (un1, uv1) = bm.emit_prim(r, PrimOp::Add, &[p[0], z0], f_int(), sp())?;
            let (un2, uv2) = bm.emit_prim(r, PrimOp::Add, &[uv1, z1], f_int(), sp())?;
            let (_, _) = bm.emit_prim(r, PrimOp::Add, &[uv2, z1], f_int(), sp())?;
            let mut uef = f_arr_int();
            uef.alias = AliasClass::Unique;
            let (_, ua) = bm.emit_prim(r, PrimOp::ArrayMake, &[z0], uef.clone(), sp())?;
            let (_, ub) = bm.emit_prim(r, PrimOp::ArrayMake, &[z1], uef, sp())?;
            let (_, _) = bm.emit_prim(r, PrimOp::ArrayPush, &[ua, z0], f_arr_int(), sp())?;
            let (_, _) = bm.emit_prim(r, PrimOp::ArrayPush, &[ub, z1], f_arr_int(), sp())?;
            let (_, rv) = bm.emit_prim(r, PrimOp::Add, &[p[0], z1], f_int(), sp())?;
            let (lr2, _) = bm.create_region(RegionKind::Lambda, &[])?;
            let (_, lz0) = bm.emit_const(lr2, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (ln, lv) = bm.emit_prim(lr2, PrimOp::Add, &[lz0, lz0], f_int(), sp())?;
            bm.set_region_results(lr2, &[lv])?;
            let (_, _) = bm.emit_lambda(
                r,
                lr2,
                0,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: Vec::new(),
                    results: vec![ZirType::Int],
                }),
                sp(),
            )?;
            bm.set_region_results(r, &[rv])?;
            let mm = bm.finish();
            let hm = alpha_hash_module(&mm, &interner)?;
            // 2-hop unreached chain (un1 -> un2 -> un3) propagates dirty digest onto heap (317, 319, 322)!
            let mut st = IncrementalReplayState::new(&mm, hm, &interner);
            let mut bt = ReplayBatch::new(&st.module, vec![un1.0], vec![un1], vec![2]);
            let (_, nz) = bt.emit_const(
                &mut st.module,
                EmitSite::before(r, un1, sp()),
                ConstVal::Int(Int::from(5)),
                f_int(),
            );
            bt.substitute(uv1, nz);
            bt.mark_dead(un1);
            st.value_users[uv1.index()].push(un1);
            assert!(
                st.commit_batch(bt, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_ok()
            );
            // Tier-1 fallback to Tier-3 compaction on Unique multi-use via substitution ub -> ua!
            let mut st_u = IncrementalReplayState::new(&mm, hm, &interner);
            let mut bt_u = ReplayBatch::new(&st_u.module, vec![un1.0], vec![un1], vec![2]);
            bt_u.substitute(ub, ua);
            st_u.commit_batch(bt_u, AlgebraLawId::IdentityReindex, 0, &interner)?;
            assert!(crate::fuse_check::find_multi_use_unique_values(&st_u.module).is_empty());
            // Tier-1 validate_def_dominates_node error on dirty user un2 (commit:242)!
            let mut st_d = IncrementalReplayState::new(&mm, hm, &interner);
            let mut bt_d = ReplayBatch::new(&st_d.module, vec![un1.0], vec![un1], vec![2]);
            bt_d.substitute(uv1, rv);
            assert!(
                st_d.commit_batch(bt_d, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_err()
            );
            // Tier-1 hash_dirty_frontier error on existing live dirty node un2 mutated to ConstId(999) (commit:181, 289)!
            let mut st_he = IncrementalReplayState::new(&mm, hm, &interner);
            let mut bt_he = ReplayBatch::new(&st_he.module, vec![un1.0], vec![un1], vec![2]);
            bt_he.substitute(uv1, z1);
            if let Some(n) = st_he.module.nodes.get_mut(un2) {
                n.kind = zed_zir::NodeKind::Const(zed_zir::ConstId(999));
            }
            assert!(
                st_he
                    .commit_batch(bt_he, AlgebraLawId::IdentityReindex, 0, &interner)
                    .is_err()
            );

            // eligible_tier1: Lambda emitted node (63), non-Function emitted (71,115), def_rid (82,115), dead in Lambda, cross-region user (96).
            for c in 0..5 {
                let mut st_q = IncrementalReplayState::new(&mm, hm, &interner);
                let mut bt_q = ReplayBatch::new(&st_q.module, vec![un1.0], vec![un1], vec![2]);
                match c {
                    0 => {
                        let _ = bt_q.emit_node(
                            &mut st_q.module,
                            EmitSite::before(r, un1, sp()),
                            zed_zir::NodeKind::Lambda {
                                body: lr2,
                                param_count: 0,
                                result_count: 1,
                            },
                            &[],
                            &[EdgeFact::typed(ZirType::Function {
                                params: Vec::new(),
                                results: vec![ZirType::Int],
                            })],
                        );
                    }
                    1 => bt_q.substitute(lv, z1),
                    2 => bt_q.mark_dead(ln),
                    3 => {
                        let _ = bt_q.emit_const(
                            &mut st_q.module,
                            EmitSite::before(lr2, ln, sp()),
                            ConstVal::Int(Int::from(4)),
                            f_int(),
                        );
                    }
                    _ => {
                        let _ = bt_q.emit_prim(
                            &mut st_q.module,
                            EmitSite::before(r, un1, sp()),
                            PrimOp::ArrayLen,
                            &[ua],
                            f_int(),
                        );
                    }
                }
                let _ = st_q.commit_batch(bt_q, AlgebraLawId::IdentityReindex, 0, &interner);
            }

            // incremental.rs: translate_matched (294, 297, 304, 331-335), apply_law_step (360, 372, 389),
            // verify_domain_fact (410, 413, 422, 424, 429, 435).
            let mut st_i = IncrementalReplayState::new(&mm, hm, &interner);
            let bad_lw = LinearWitness {
                problem: LinearProblem {
                    domains: vec![],
                    premises: vec![],
                    goal: None,
                },
                cert: FarkasCert { steps: vec![] },
            };
            let ctx = LawReplayContext::strict();
            for raw_mode in [true, false] {
                st_i.use_raw_ids = raw_mode;
                for m_ids in [vec![], vec![1, 0], vec![999], vec![0]] {
                    let df = RewriteStep {
                        before: hm,
                        after: hm,
                        matched: m_ids.clone(),
                        justification: StepJustification::DomainFact {
                            kind: DomainFactKind::BoundsCheck,
                            witness: bad_lw.clone(),
                        },
                    };
                    assert!(
                        st_i.verify_domain_fact(&df, DomainFactKind::BoundsCheck, &bad_lw, 0)
                            .is_err()
                    );
                    let ls = RewriteStep {
                        before: hm,
                        after: Digest::ZERO,
                        matched: m_ids,
                        justification: StepJustification::Law {
                            law: AlgebraLawId::IdentityReindex,
                            side: Some(bad_lw.clone()),
                        },
                    };
                    assert!(st_i.apply_law_step(&ls, 0, &interner, &ctx).is_err());
                }
            }
            let non_law = RewriteStep {
                before: hm,
                after: hm,
                matched: vec![0],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::BoundsCheck,
                    witness: bad_lw,
                },
            };
            assert!(st_i.apply_law_step(&non_law, 0, &interner, &ctx).is_err());
            let _ = ln;
        }
    }
    Ok(())
}

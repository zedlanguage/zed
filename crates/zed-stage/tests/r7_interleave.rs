//! Comprehensive tests for `R7-01/interleave-sched` (`zed-stage::interleave`):
//! - Zero-duplication PE-barrier preemption (`max_check_executions <= 1`),
//!   dead-arm pruning, and `PromoteToPe` reverse-cone promotion.
//! - Deterministic `DynamicDemand` waiter lists, same-batch concurrent demands,
//!   and deadlock-free Wait-SCC cycle-waiter refusal with exact `CycleWitness`
//!   vs. Bourdoncle WTO purely-`Iterable` SCC solving.
//! - Multi-layer `Check <-> mix <-> Spec <-> FactWave` quiescent orchestration,
//!   `FactWaveCache` `O(1)` early cutoff, and workspace frontier scheduling.
//! - Full `f::residual` compile-time introspection wired to `ResidualZir` +
//!   `SpecDedupTable` + `MixResidualCache` + `read_callable_residual`, enforcing
//!   the `#hint` ceiling (`E_INTROSPECT_STAGE_VIOLATION`) and declaration
//!   restriction (`E_INTROSPECT_DECL_REQUIRED`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_check::effects::FactSummary;
use zed_check::introspect::{
    CallableOperand, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, EvalStage,
    IntrospectStage,
};
use zed_ds::{Id, WtoElem};
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{ConstVal, FuncId, RegionId};

use zed_stage::bta::{BtaConfig, BtaSeeds, ValueBta, analyze_bta};
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactGuardPred, FactWaveError, FactWaveGuard, GuardArmSpec,
};
use zed_stage::interleave::{
    CanonicalNodeKey, DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler,
    InterleaveError, InterleaveOutcome, ParallelDagExecutor, ReadyConeItem, ResidualQueryContext,
    ResidualQueryError, SerialConeRunner, UnitSource, build_residual_zir_view,
    canonical_kind_def_key, inspect_ast_residual_reads, inspect_unit_residual_reads,
    interleave_unit_source, interleave_workspace_units, query_callable_residual,
    query_staged_callable_residual,
};
use zed_stage::{
    BindingTime, CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, MixL1Key, MixResidualCache,
    NodeStatus, SpecArg, SpecKey, StageError, StageLimits, compile_unit_interleaved,
    compute_spec_key,
};

type TestRes = Result<(), Box<dyn Error>>;

struct ScriptedExec {
    pe_action: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
    check_action: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
    wto_ok: bool,
    settled_order: Vec<CanonicalNodeKey>,
    wto_calls: Vec<Vec<CompileNodeId>>,
}

impl DagSettleHooks for ScriptedExec {
    fn on_node_settled(&mut self, _dag: &CompileDag, item: ReadyConeItem, _status: &NodeStatus) {
        self.settled_order.push(item.key);
    }

    fn solve_iterable_scc(
        &mut self,
        _dag: &CompileDag,
        members: &[CompileNodeId],
        _wto: &[WtoElem],
    ) -> bool {
        self.wto_calls.push(members.to_vec());
        self.wto_ok
    }
}

impl ParallelDagExecutor for ScriptedExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        if item.is_pe {
            (self.pe_action)(item.node_id())
        } else {
            (self.check_action)(item.node_id())
        }
    }
}

#[test]
fn interleave_dag_pe_preemption_zero_duplication_and_pruning() -> TestRes {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let pe_a = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(1),
            def: Some(DefId(1)),
            key_hash: Digest::ZERO,
        },
        "pe_a",
        sp,
    );
    let pe_b = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(2),
            def: None,
            key_hash: Digest::ZERO,
        },
        "pe_b",
        sp,
    );
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(0),
            if_expr: ExprId(3),
            then_node: None,
            else_node: None,
        },
        "guard",
        sp,
    );
    let live_arm = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(0),
            expr: ExprId(4),
        },
        "live_arm",
        sp,
    );
    let dead_arm = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(0),
            expr: ExprId(5),
        },
        "dead_arm",
        sp,
    );
    let dead_child = dag.add_node(CompileNodeKind::Elab(DeclId(0)), "dead_child", sp);
    let promote_chk = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(2)),
        },
        "promote_chk",
        sp,
    );
    let promote_pe_dup = dag.add_node(
        CompileNodeKind::EvalTypeExpr {
            decl: DeclId(2),
            def: None,
        },
        "pe_dup_promote",
        sp,
    );
    let consumer = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(3),
            def: None,
        },
        "consumer",
        sp,
    );
    let spec_node = dag.add_node(
        CompileNodeKind::PeSpecialize {
            def: DefId(3),
            spec_key: Digest::ZERO,
        },
        "spec_node",
        sp,
    );
    let res_node = dag.add_node(CompileNodeKind::Resolve(DefId(4)), "resolve_single", sp);
    let sig_node = dag.add_node(CompileNodeKind::Sig(DefId(5)), "sig_single", sp);
    let dom_node = dag.add_node(CompileNodeKind::Domains(0), "dom_single", sp);
    let fx_node = dag.add_node(CompileNodeKind::Effects(0), "fx_single", sp);

    // Check canonical key discriminants cover every CompileNodeKind variant.
    for nid in [
        pe_a,
        pe_b,
        guard,
        live_arm,
        dead_child,
        promote_chk,
        promote_pe_dup,
        consumer,
        spec_node,
        res_node,
        sig_node,
        dom_node,
        fx_node,
    ] {
        let k = dag.node(nid).ok_or("missing node")?;
        let _ = canonical_kind_def_key(&k.kind);
    }

    dag.add_edge(pe_a, guard, EdgeKind::PeOutcome);
    dag.add_edge(pe_b, guard, EdgeKind::PeOutcome);
    dag.add_edge(guard, live_arm, EdgeKind::PeOutcome);
    dag.add_edge(guard, dead_arm, EdgeKind::PeOutcome);
    dag.add_edge(dead_arm, dead_child, EdgeKind::HardDep);
    dag.add_edge(live_arm, consumer, EdgeKind::HardDep);
    dag.add_edge(promote_chk, consumer, EdgeKind::HardDep);
    dag.add_edge(spec_node, consumer, EdgeKind::PeOutcome);
    dag.add_edge(res_node, sig_node, EdgeKind::HardDep);
    dag.add_edge(sig_node, dom_node, EdgeKind::HardDep);
    dag.add_edge(dom_node, fx_node, EdgeKind::HardDep);

    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut exec = ScriptedExec {
        pe_action: Box::new(move |id| {
            if id == guard {
                InterleaveOutcome::PruneArms {
                    guard_const: Some(ConstVal::Bool(true)),
                    pruned: vec![dead_arm],
                }
            } else if id == promote_pe_dup {
                // PE node returning PromoteToPe must settle fail-closed as Residualized.
                InterleaveOutcome::PromoteToPe
            } else if id == spec_node {
                InterleaveOutcome::Residualized
            } else {
                InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(7)))
            }
        }),
        check_action: Box::new(move |id| {
            if id == promote_chk {
                InterleaveOutcome::PromoteToPe
            } else {
                InterleaveOutcome::SettledDynamic
            }
        }),
        wto_ok: true,
        settled_order: Vec::new(),
        wto_calls: Vec::new(),
    };
    let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert!(metrics.base.max_check_executions <= 1);
    assert!(metrics.pe_batches_run >= 2);
    assert!(metrics.check_batches_run >= 1);
    assert!(metrics.max_parallel_batch_width >= 2);
    assert_eq!(sched.status(dead_arm), Some(&NodeStatus::Pruned));
    assert_eq!(sched.status(dead_child), Some(&NodeStatus::Pruned));
    assert_eq!(metrics.base.check_executions[dead_arm.index()], 0);
    assert_eq!(
        sched.status(promote_chk),
        Some(&NodeStatus::FinalStatic(ConstVal::Int(Int::from(7))))
    );
    assert_eq!(
        sched.status(promote_pe_dup),
        Some(&NodeStatus::Residualized)
    );
    assert_eq!(sched.status(consumer), Some(&NodeStatus::FinalDynamic));
    assert!(sched.canonical_key(pe_a).is_some());
    assert_eq!(sched.statuses().len(), dag.len());
    assert_ne!(metrics.canonical_digest, Digest::ZERO);
    Ok(())
}

#[test]
fn interleave_dynamic_demand_waiters_reverse_pe_cone_and_same_batch_demand() -> TestRes {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    // Chain: root_chk -> mid_chk (unpromoted); requester yields demand_pe(mid_chk),
    // which must walk reverse cone root_chk <- mid_chk and promote BOTH to PE!
    let root_chk = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(10)),
        },
        "root_chk",
        sp,
    );
    let mid_chk = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(11)),
        },
        "mid_chk",
        sp,
    );
    let requester = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(12)),
        },
        "requester",
        sp,
    );
    // Same-batch concurrent demand: sibling_a (def 1) settles before sibling_b (def 20)
    // in Batch 1, while sibling_b yields DynamicDemand(sibling_a) -> must re-enqueue, NOT poison!
    let sibling_a = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(3),
            def: Some(DefId(1)),
        },
        "sibling_a",
        sp,
    );
    let sibling_b = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(4),
            def: Some(DefId(20)),
        },
        "sibling_b",
        sp,
    );
    // Fail-closed paths: out-of-bounds demand, poisoned target demand, and repeated-yield livelock.
    let bad_oob = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(5),
            def: Some(DefId(30)),
        },
        "bad_oob",
        sp,
    );
    let bad_src = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(6),
            def: Some(DefId(2)),
        },
        "bad_src",
        sp,
    );
    let bad_waiter = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(7),
            def: Some(DefId(31)),
        },
        "bad_waiter",
        sp,
    );
    let livelock_node = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(8),
            def: Some(DefId(32)),
        },
        "livelock",
        sp,
    );

    dag.add_edge(root_chk, mid_chk, EdgeKind::HardDep);

    let req_yielded = AtomicUsize::new(0);
    let sib_b_yielded = AtomicUsize::new(0);
    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut exec = ScriptedExec {
        pe_action: Box::new(|_| InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(99)))),
        check_action: Box::new(move |id| {
            if id == requester {
                if req_yielded.fetch_add(1, Ordering::Relaxed) == 0 {
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq::demand_pe(mid_chk)],
                    }
                } else {
                    InterleaveOutcome::SettledDynamic
                }
            } else if id == sibling_b {
                if sib_b_yielded.fetch_add(1, Ordering::Relaxed) == 0 {
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq::demand(sibling_a)],
                    }
                } else {
                    InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(42)))
                }
            } else if id == bad_oob {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand(CompileNodeId(999))],
                }
            } else if id == bad_src {
                InterleaveOutcome::Poisoned
            } else if id == bad_waiter {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand(bad_src)],
                }
            } else if id == livelock_node {
                // Always yields on already-settled sibling_a -> first adds edge, second poisons cleanly!
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand(sibling_a)],
                }
            } else {
                InterleaveOutcome::SettledDynamic
            }
        }),
        wto_ok: true,
        settled_order: Vec::new(),
        wto_calls: Vec::new(),
    };
    let m = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert!(m.base.max_check_executions <= 1);
    assert!(m.promotions_to_pe >= 1);
    assert!(m.waiter_registrations >= 1);
    assert!(m.waiter_wakeups >= 1);
    assert!(m.dynamic_demands_added >= 3);
    assert_eq!(sched.status(requester), Some(&NodeStatus::FinalDynamic));
    assert_eq!(
        sched.status(sibling_b),
        Some(&NodeStatus::FinalStatic(ConstVal::Int(Int::from(42))))
    );
    assert_eq!(sched.status(bad_oob), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(bad_waiter), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(livelock_node), Some(&NodeStatus::Poisoned));
    Ok(())
}

#[test]
fn interleave_deadlock_free_wait_scc_refusal_vs_pure_iterable_wto() -> TestRes {
    let sp = Span::synthetic();
    // 1. Dynamic mutual Once demand cycle (a <-> b) + self-demand cycle (c -> c) + downstream d:
    //    must terminate without deadlock and emit exact Tarjan CycleWitnesses!
    let mut dag = CompileDag::new();
    let a = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(1)),
        },
        "a",
        sp,
    );
    let b = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(2)),
        },
        "b",
        sp,
    );
    let c = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(3)),
        },
        "c",
        sp,
    );
    let d = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(3),
            def: Some(DefId(4)),
        },
        "d",
        sp,
    );
    dag.add_edge(a, d, EdgeKind::HardDep);

    // Also include a purely Iterable HardDep SCC (i0 <-> i1) gated behind a PE node `pe_pre`,
    // plus a failing Iterable SCC (f0 <-> f1) to cover poison path.
    let pe_pre = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(9),
            def: None,
            key_hash: Digest::ZERO,
        },
        "pe_pre",
        sp,
    );
    let i0 = dag.add_node(CompileNodeKind::Domains(1), "i0", sp);
    let i1 = dag.add_node(CompileNodeKind::Domains(2), "i1", sp);
    dag.add_edge(pe_pre, i0, EdgeKind::PeOutcome);
    dag.add_edge(i0, i1, EdgeKind::HardDep);
    dag.add_edge(i1, i0, EdgeKind::HardDep);

    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut exec = ScriptedExec {
        pe_action: Box::new(|_| InterleaveOutcome::SettledStatic(ConstVal::Bool(true))),
        check_action: Box::new(move |id| {
            if id == a {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq {
                        target: b,
                        promote_target_to_pe: false,
                        edge_kind: EdgeKind::PePrecondition,
                    }],
                }
            } else if id == b {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand(a)],
                }
            } else if id == c {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand(c)],
                }
            } else {
                InterleaveOutcome::SettledDynamic
            }
        }),
        wto_ok: true,
        settled_order: Vec::new(),
        wto_calls: Vec::new(),
    };
    let m = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert_eq!(m.base.refused_cycles.len(), 2);
    assert_eq!(m.base.refused_cycles[0].once_node, a);
    assert_eq!(m.base.refused_cycles[0].cycle_nodes, vec![a, b, a]);
    assert_eq!(m.base.refused_cycles[1].once_node, c);
    assert_eq!(m.base.refused_cycles[1].cycle_nodes, vec![c, c]);
    assert_eq!(sched.status(a), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(b), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(d), Some(&NodeStatus::Poisoned));
    assert_eq!(m.iterable_sccs_solved, 1);
    assert_eq!(exec.wto_calls, vec![vec![i0, i1]]);
    assert_eq!(sched.status(i0), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(i1), Some(&NodeStatus::FinalDynamic));

    // 2. Dynamically formed purely-Iterable SCC solved via WTO + failing WTO SCC poisons cleanly.
    let mut dag2 = CompileDag::new();
    let x0 = dag2.add_node(CompileNodeKind::Effects(10), "x0", sp);
    let x1 = dag2.add_node(CompileNodeKind::Effects(11), "x1", sp);
    let mut s2 = InterleaveDagScheduler::new(&dag2, None, StageLimits::default());
    let mut e2 = ScriptedExec {
        pe_action: Box::new(|_| InterleaveOutcome::Residualized),
        check_action: Box::new(move |id| {
            if id == x0 {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq {
                        target: x1,
                        promote_target_to_pe: false,
                        edge_kind: EdgeKind::HardDep,
                    }],
                }
            } else {
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq {
                        target: x0,
                        promote_target_to_pe: false,
                        edge_kind: EdgeKind::HardDep,
                    }],
                }
            }
        }),
        wto_ok: false,
        settled_order: Vec::new(),
        wto_calls: Vec::new(),
    };
    let m2 = s2.run(&mut dag2, &mut e2, &SerialConeRunner)?;
    assert_eq!(m2.iterable_sccs_solved, 1);
    assert_eq!(s2.status(x0), Some(&NodeStatus::Poisoned));
    assert_eq!(s2.status(x1), Some(&NodeStatus::Poisoned));

    // 3. Explicit StageLimits::work_limit refusal.
    let mut dag3 = CompileDag::new();
    let _n0 = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: None,
        },
        "n0",
        sp,
    );
    let _n1 = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: None,
        },
        "n1",
        sp,
    );
    let tight = StageLimits {
        work_limit: 1,
        ..StageLimits::default()
    };
    let mut s3 = InterleaveDagScheduler::new(&dag3, None, tight);
    let mut e3 = ScriptedExec {
        pe_action: Box::new(|_| InterleaveOutcome::Residualized),
        check_action: Box::new(|_| InterleaveOutcome::SettledDynamic),
        wto_ok: true,
        settled_order: Vec::new(),
        wto_calls: Vec::new(),
    };
    assert_eq!(
        s3.run(&mut dag3, &mut e3, &SerialConeRunner).err(),
        Some(StageError::WorkLimitExceeded { limit: 1 })
    );
    Ok(())
}

#[test]
fn interleave_multi_layer_driver_residual_introspection_and_hint_ceiling() -> TestRes {
    let mut interner = Interner::new();
    let src = r#"
DEBUG = false;
log_side(x: int) -> int { log <- Utf8String(x); x }
maybe_log(flag: bool, x: int) -> int = if flag { log_side(x) } else { x * 2 + 1 };
helper(n: int) -> int = maybe_log(DEBUG, n) + maybe_log(false, n);
main() -> int = helper(10);
"#;
    let unit = UnitSource {
        unit_id: 7,
        file_id: FileId(7),
        name: "spec_unit.zed".to_owned(),
        source: src.to_owned(),
    };
    let cfg = InterleaveConfig::default()
        .with_limits(StageLimits::default())
        .with_spec_caps(16, 4);
    let mut cache = MixResidualCache::with_limits(cfg.limits);
    let empty_ct = FastHashSet::default();
    let out = interleave_unit_source(&unit, cfg, &[], &empty_ct, &mut cache, &mut interner)?;
    assert!(out.staged.metrics.max_check_executions <= 1);
    assert!(out.mix.is_some());
    assert!(out.fact_wave.barrier_quiescence_verified);
    assert_ne!(out.pre_spec_digest, Digest::ZERO);
    assert_ne!(out.residual_digest, Digest::ZERO);
    assert_ne!(out.canonical_digest, Digest::ZERO);

    // O(1) early-cutoff check on settled FactWaveCache.
    if let Some(first) = out.fact_wave.settled.first() {
        assert_eq!(
            out.fact_cache.check_early_cutoff(
                first.id,
                first.canonical_hash,
                first.local_fact_digest
            ),
            EarlyCutoffOutcome::ReuseUnchanged(first.settled_digest)
        );
    }

    // Direct `f::residual` query wired to ResidualZir + SpecDedupTable + MixResidualCache + ZirView!
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let fid = res.residual_module.entry.unwrap_or(FuncId(0));
    let fdef = res
        .residual_module
        .funcs
        .get(fid)
        .ok_or("missing entry func")?;
    let decl_op = CallableOperand::DeclaredFn {
        func_id: fid,
        body: fdef.body,
        name: interner.resolve(fdef.name).unwrap_or("_").to_owned(),
    };
    let sp = Span::synthetic();
    let res_bta = analyze_bta(
        &res.residual_module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    let ctx = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: Some(&cache),
        bta: Some(&res_bta),
        interner: &interner,
    };
    let view = query_callable_residual(&ctx, &decl_op, None, None, EvalStage::CompileTime, sp)?;
    assert_eq!(view.stage, IntrospectStage::CompileTimeOnly);
    assert_eq!(view.body, fdef.body);
    assert_ne!(view.residual_digest, Digest::ZERO);

    // SpecKey lookup against SpecDedupTable & L1/L2 MixResidualCache hit!
    if let Some(shared) = out.staged.spec_dedup.table.shared_entries().first()
        && let Some(&sk) = shared.merged_keys.first()
    {
        let sview =
            query_callable_residual(&ctx, &decl_op, Some(sk), None, EvalStage::CompileTime, sp)?;
        assert_eq!(sview.canonical_spec, Some(shared.id));
        assert!(sview.cache_hit);
    }

    // ZirView build over ResidualZir succeeds cleanly.
    let zview = build_residual_zir_view(res, &interner, "spec_unit.zed");
    assert!(!zview.reachable(fdef.body).is_empty());

    // Compile-time #hint ceiling enforcement: Runtime stage MUST fail with E_INTROSPECT_STAGE_VIOLATION!
    let err_rt = query_callable_residual(&ctx, &decl_op, None, None, EvalStage::Runtime, sp);
    assert!(matches!(
        err_rt,
        Err(ResidualQueryError::Introspect(ref d)) if d.code.0 == E_INTROSPECT_STAGE_VIOLATION
    ));

    // Declaration restriction: LocalFnValue MUST fail with E_INTROSPECT_DECL_REQUIRED!
    let local_op = CallableOperand::LocalFnValue {
        var_name: "cb".to_owned(),
    };
    let err_local =
        query_callable_residual(&ctx, &local_op, None, None, EvalStage::CompileTime, sp);
    assert!(matches!(
        err_local,
        Err(ResidualQueryError::Introspect(ref d)) if d.code.0 == E_INTROSPECT_DECL_REQUIRED
    ));

    // LiteralLambda + MissingResidualFunc + MissingResidualRegion + UnknownSpecKey + BTA HintEscape!
    let lam_op = CallableOperand::LiteralLambda { body: fdef.body };
    let lam_view = query_staged_callable_residual(
        &out.staged,
        &lam_op,
        None,
        EvalStage::CompileTime,
        sp,
        Some(&cache),
        &interner,
    )?;
    assert_eq!(lam_view.body, fdef.body);

    let bad_fn = CallableOperand::DeclaredFn {
        func_id: FuncId(9999),
        body: fdef.body,
        name: "missing".to_owned(),
    };
    assert!(matches!(
        query_callable_residual(&ctx, &bad_fn, None, None, EvalStage::CompileTime, sp),
        Err(ResidualQueryError::MissingResidualFunc { .. })
    ));
    let bad_reg = CallableOperand::LiteralLambda {
        body: RegionId(9999),
    };
    assert!(matches!(
        query_callable_residual(&ctx, &bad_reg, None, None, EvalStage::CompileTime, sp),
        Err(ResidualQueryError::MissingResidualRegion { .. })
    ));
    let missing_key = compute_spec_key(DefId(9999), &[SpecArg::Dynamic], &interner);
    assert!(matches!(
        query_callable_residual(
            &ctx,
            &decl_op,
            Some(missing_key),
            None,
            EvalStage::CompileTime,
            sp
        ),
        Err(ResidualQueryError::UnknownSpecKey(_))
    ));
    let ctx_no_dedup = ResidualQueryContext {
        residual: res,
        spec_dedup: None,
        mix_cache: None,
        bta: None,
        interner: &interner,
    };
    assert!(matches!(
        query_callable_residual(
            &ctx_no_dedup,
            &decl_op,
            Some(SpecKey {
                def: DefId(0),
                args_hash: Digest::ZERO
            }),
            None,
            EvalStage::CompileTime,
            sp
        ),
        Err(ResidualQueryError::UnknownSpecKey(_))
    ));

    // BTA dynamic hint escape fail-closed check.
    let mut bad_bta = res_bta.clone();
    bad_bta.values.fill(ValueBta {
        bt: BindingTime::Dynamic,
        is_hint: true,
        ..ValueBta::DYNAMIC
    });
    let l1_probe = MixL1Key {
        func: fid,
        def: None,
        args_hash: Digest::ZERO,
        bta_digest: Digest::ZERO,
        limits: cfg.limits,
    };
    let ctx_escape = ResidualQueryContext {
        residual: res,
        spec_dedup: None,
        mix_cache: Some(&cache),
        bta: Some(&bad_bta),
        interner: &interner,
    };
    assert!(matches!(
        query_callable_residual(
            &ctx_escape,
            &decl_op,
            None,
            Some(&l1_probe),
            EvalStage::CompileTime,
            sp
        ),
        Err(ResidualQueryError::HintCeilingEscape { .. })
    ));

    // Self-referential FactWaveGuard -> FactWaveError::SelfReferentialFactGuard,
    // and wave cap `max_waves: 0` -> InterleaveError::WaveBudgetExceeded!
    if let Some(first) = out.fact_wave.settled.first() {
        let self_guard = FactWaveGuard {
            id: 1,
            owner: first.id,
            subject: first.id,
            predicate: FactGuardPred::WritesExternal,
            then_arm: GuardArmSpec {
                local_facts: FactSummary::empty(),
                callees: Vec::new(),
            },
            else_arm: GuardArmSpec {
                local_facts: FactSummary::empty(),
                callees: Vec::new(),
            },
            span: sp,
        };
        let err_guard = interleave_unit_source(
            &unit,
            cfg,
            &[self_guard],
            &empty_ct,
            &mut cache,
            &mut interner,
        );
        assert!(matches!(
            err_guard,
            Err(InterleaveError::FactWave(
                FactWaveError::SelfReferentialFactGuard { .. }
            ))
        ));

        let mut zero_waves = cfg;
        zero_waves.max_waves = 0;
        let err_waves =
            interleave_unit_source(&unit, zero_waves, &[], &empty_ct, &mut cache, &mut interner);
        assert!(matches!(
            err_waves,
            Err(InterleaveError::WaveBudgetExceeded { max_waves: 0 })
        ));
    }

    // Surface AST `f::residual` inspection: compile-time ok, runtime rejected, local param rejected!
    let residual_src = r#"
helper(n: int) -> int = n + 1;
ct_reader() -> int = { local _r = helper::residual; 1 };
rt_reader(p: int) -> int = { local _r1 = helper::residual; local _r2 = p::residual; p };
main() -> int = ct_reader() + rt_reader(5);
"#;
    let parsed_r = zed_syntax::parse_module(FileId(12), residual_src, &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved_r =
        zed_resolve::resolve_unit(&parsed_r.arena, &parsed_r.top_decls, &interner, &prelude);
    let ct_def = resolved_r
        .defs
        .iter_enumerated()
        .find_map(|(did, info)| (interner.resolve(info.name) == Some("ct_reader")).then_some(did))
        .ok_or("missing ct_reader def")?;
    let mut ct_defs = FastHashSet::default();
    ct_defs.insert(ct_def);
    let ctx2 = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: Some(&cache),
        bta: Some(&res_bta),
        interner: &interner,
    };
    let (v2, d2) = inspect_ast_residual_reads(&parsed_r, &resolved_r, &ctx2, &ct_defs);
    assert_eq!(v2.len(), 1);
    assert!(d2.iter().any(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION));
    assert!(d2.iter().any(|d| d.code.0 == E_INTROSPECT_DECL_REQUIRED));

    let (v_clean, d_clean) =
        inspect_unit_residual_reads(&out.staged, res, Some(&cache), None, &ct_defs, &interner);
    assert!(v_clean.is_empty() && d_clean.is_empty());
    let mut ei = Interner::new();
    let bad_staged = compile_unit_interleaved(
        FileId(13),
        "bad() -> int = true;\nmain() -> int = bad();\n",
        &mut ei,
        StageLimits::default(),
    )?;
    assert!(bad_staged.residual.is_none());
    assert!(matches!(
        query_staged_callable_residual(
            &bad_staged,
            &decl_op,
            None,
            EvalStage::CompileTime,
            sp,
            None,
            &ei
        ),
        Err(ResidualQueryError::MissingResidualModule)
    ));
    Ok(())
}

#[test]
fn interleave_workspace_units_canonical_order_and_cycle_refusal() -> TestRes {
    let units = vec![
        UnitSource {
            unit_id: 20,
            file_id: FileId(20),
            name: "u20.zed".to_owned(),
            source: "f(x: int) -> int = x + 20;\nmain() -> int = f(22);\n".to_owned(),
        },
        UnitSource {
            unit_id: 5,
            file_id: FileId(5),
            name: "u5.zed".to_owned(),
            source: "K = 10;\nmain() -> int = K * 4 + 2;\n".to_owned(),
        },
        UnitSource {
            unit_id: 12,
            file_id: FileId(12),
            name: "u12.zed".to_owned(),
            source: "main() -> int = if true { 42 } else { 0 };\n".to_owned(),
        },
    ];
    let deps = vec![(5, 20), (12, 20)];
    let ws_a = interleave_workspace_units(
        &units,
        &deps,
        InterleaveConfig::default(),
        &SerialConeRunner,
    )?;
    let mut rev_units = units.clone();
    rev_units.reverse();
    let ws_b = interleave_workspace_units(
        &rev_units,
        &deps,
        InterleaveConfig::default(),
        &SerialConeRunner,
    )?;

    assert_eq!(ws_a.workspace_digest, ws_b.workspace_digest);
    assert_eq!(
        ws_a.units.iter().map(|u| u.unit_id).collect::<Vec<_>>(),
        vec![5, 12, 20]
    );
    assert!(ws_a.schedule.max_parallel_batch_width >= 2);
    assert!(ws_a.schedule.base.max_check_executions <= 1);

    // Cyclic unit dependency -> WaitSccCycle without deadlock.
    let cyc = interleave_workspace_units(
        &units,
        &[(5, 12), (12, 5)],
        InterleaveConfig::default(),
        &SerialConeRunner,
    );
    assert!(matches!(cyc, Err(InterleaveError::WaitSccCycle { .. })));

    // Invalid workspace checks: duplicate unit_id, unknown src/dst dep.
    let dup = vec![units[0].clone(), units[0].clone()];
    assert!(matches!(
        interleave_workspace_units(&dup, &[], InterleaveConfig::default(), &SerialConeRunner),
        Err(InterleaveError::InvalidWorkspace { .. })
    ));
    assert!(matches!(
        interleave_workspace_units(
            &units,
            &[(999, 5)],
            InterleaveConfig::default(),
            &SerialConeRunner
        ),
        Err(InterleaveError::InvalidWorkspace { .. })
    ));
    assert!(matches!(
        interleave_workspace_units(
            &units,
            &[(5, 999)],
            InterleaveConfig::default(),
            &SerialConeRunner
        ),
        Err(InterleaveError::InvalidWorkspace { .. })
    ));
    Ok(())
}

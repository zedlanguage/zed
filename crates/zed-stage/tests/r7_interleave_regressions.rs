//! Standing-Rule `#1077` regressions for `R7-01/interleave-sched`
//! (`P0-1` Iterable SCC boundary / stale `ready_scc_q` / stalled fail-closed,
//! `P0-2` cross-module BTA guard / `reg.params` hint escape / fail-closed AST
//! `::residual` classification, and `P1` arity & config synchronization).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_check::introspect::{
    CallableOperand, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, EvalStage,
};
use zed_ds::Id;
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::ConstVal;

use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    NoopSettleHooks, ParallelDagExecutor, ReadyConeItem, ResidualQueryContext, ResidualQueryError,
    SerialConeRunner, UnitSource, inspect_ast_residual_reads, interleave_unit_source,
    query_callable_residual,
};
use zed_stage::{
    BindingTime, CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, MixResidualCache,
    NodeStatus, StageError, StageLimits,
};

type TestRes = Result<(), Box<dyn Error>>;

struct SimpleExec {
    on_pe: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
    on_chk: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
}

impl DagSettleHooks for SimpleExec {}

impl ParallelDagExecutor for SimpleExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        if item.is_pe {
            (self.on_pe)(item.node_id())
        } else {
            (self.on_chk)(item.node_id())
        }
    }
}

#[test]
fn r7_p0_1_iterable_scc_promotion_stale_queue_and_stalled_fail_closed() -> TestRes {
    let sp = Span::synthetic();

    // 1a. Reverse PE promotion MUST stop at Iterable SCC boundary (`ext -> i0 <-> i1 -> c`):
    //     concurrent `req` demands PE on `c`, yet `ext` settles before `[i0, i1]` solves via WTO,
    //     and neither `i0` nor `i1` ever executes through `eval_once`!
    struct TraceHooks {
        ext: CompileNodeId,
        i0: CompileNodeId,
        i1: CompileNodeId,
        c: CompileNodeId,
        req: CompileNodeId,
        req_yielded: AtomicUsize,
        ext_settled_before_scc: AtomicUsize,
        scc_solved: AtomicUsize,
        iter_eval_once_hits: AtomicUsize,
        c_ran_as_pe: AtomicUsize,
    }
    impl DagSettleHooks for TraceHooks {
        fn solve_iterable_scc(
            &mut self,
            _dag: &CompileDag,
            members: &[CompileNodeId],
            _wto: &[zed_ds::WtoElem],
        ) -> bool {
            assert!(members.contains(&self.i0) && members.contains(&self.i1));
            self.scc_solved.fetch_add(1, Ordering::Relaxed);
            true
        }
        fn on_node_settled(&mut self, _dag: &CompileDag, item: ReadyConeItem, _st: &NodeStatus) {
            if item.node_id() == self.ext && self.scc_solved.load(Ordering::Relaxed) == 0 {
                self.ext_settled_before_scc.fetch_add(1, Ordering::Relaxed);
            }
        }
    }
    impl ParallelDagExecutor for TraceHooks {
        fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
            let id = item.node_id();
            if id == self.i0 || id == self.i1 {
                self.iter_eval_once_hits.fetch_add(1, Ordering::Relaxed);
            }
            if id == self.req && self.req_yielded.fetch_add(1, Ordering::Relaxed) == 0 {
                return InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand_pe(self.c)],
                };
            }
            if id == self.c && item.is_pe {
                self.c_ran_as_pe.fetch_add(1, Ordering::Relaxed);
                return InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(9)));
            }
            InterleaveOutcome::SettledDynamic
        }
    }

    let mut dag1 = CompileDag::new();
    let ext = dag1.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(10)),
        },
        "ext",
        sp,
    );
    let i0 = dag1.add_node(CompileNodeKind::Domains(1), "i0", sp);
    let i1 = dag1.add_node(CompileNodeKind::Domains(2), "i1", sp);
    let c = dag1.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(11)),
        },
        "c",
        sp,
    );
    let req = dag1.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(1)),
        },
        "req",
        sp,
    );
    dag1.add_edge(ext, i0, EdgeKind::HardDep);
    dag1.add_edge(i0, i1, EdgeKind::HardDep);
    dag1.add_edge(i1, i0, EdgeKind::HardDep);
    dag1.add_edge(i1, c, EdgeKind::HardDep);
    let mut s1 = InterleaveDagScheduler::new(&dag1, None, StageLimits::default());
    let mut h1 = TraceHooks {
        ext,
        i0,
        i1,
        c,
        req,
        req_yielded: AtomicUsize::new(0),
        ext_settled_before_scc: AtomicUsize::new(0),
        scc_solved: AtomicUsize::new(0),
        iter_eval_once_hits: AtomicUsize::new(0),
        c_ran_as_pe: AtomicUsize::new(0),
    };
    let m1 = s1.run(&mut dag1, &mut h1, &SerialConeRunner)?;
    assert_eq!(h1.iter_eval_once_hits.load(Ordering::Relaxed), 0);
    assert_eq!(h1.ext_settled_before_scc.load(Ordering::Relaxed), 1);
    assert_eq!(h1.scc_solved.load(Ordering::Relaxed), 1);
    assert_eq!(h1.c_ran_as_pe.load(Ordering::Relaxed), 1);
    assert!(m1.base.max_check_executions <= 1);
    assert_eq!(s1.status(i0), Some(&NodeStatus::FinalDynamic));
    assert_eq!(s1.status(i1), Some(&NodeStatus::FinalDynamic));

    // 1b. Stale `ready_scc_q` after `Once` cycle refusal + poison: `a <-> b` (`Once`), `a -> s0 <-> s1` (`Iterable`).
    let mut dag2 = CompileDag::new();
    let a = dag2.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(0)),
        },
        "a",
        sp,
    );
    let b = dag2.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(1)),
        },
        "b",
        sp,
    );
    let s0 = dag2.add_node(CompileNodeKind::Domains(10), "s0", sp);
    let s1_n = dag2.add_node(CompileNodeKind::Domains(11), "s1", sp);
    dag2.add_edge(a, b, EdgeKind::HardDep);
    dag2.add_edge(b, a, EdgeKind::HardDep);
    dag2.add_edge(a, s0, EdgeKind::HardDep);
    dag2.add_edge(s0, s1_n, EdgeKind::HardDep);
    dag2.add_edge(s1_n, s0, EdgeKind::HardDep);
    let mut s2 = InterleaveDagScheduler::new(&dag2, None, StageLimits::default());
    let mut e2 = SimpleExec {
        on_pe: Box::new(|_| InterleaveOutcome::Residualized),
        on_chk: Box::new(|_| InterleaveOutcome::SettledDynamic),
    };
    let m2 = s2.run(&mut dag2, &mut e2, &SerialConeRunner)?;
    assert_eq!(m2.base.refused_cycles.len(), 1);
    assert_eq!(m2.iterable_sccs_solved, 0);
    assert_eq!(m2.base.check_executions[s0.index()], 0);
    assert_eq!(m2.base.check_executions[s1_n.index()], 0);
    assert_eq!(s2.status(s0), Some(&NodeStatus::Poisoned));
    assert_eq!(s2.status(s1_n), Some(&NodeStatus::Poisoned));

    // 1c. Stale `ready_scc_q` pruned by PE `PruneArms`: zero execution of pruned Iterable SCC!
    let mut dag3 = CompileDag::new();
    let _guard = dag3.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(0),
            def: Some(DefId(0)),
            key_hash: Digest::ZERO,
        },
        "guard",
        sp,
    );
    let p0 = dag3.add_node(CompileNodeKind::Effects(20), "p0", sp);
    let p1 = dag3.add_node(CompileNodeKind::Effects(21), "p1", sp);
    dag3.add_edge(p0, p1, EdgeKind::HardDep);
    dag3.add_edge(p1, p0, EdgeKind::HardDep);
    let mut s3 = InterleaveDagScheduler::new(&dag3, None, StageLimits::default());
    let mut e3 = SimpleExec {
        on_pe: Box::new(move |_| InterleaveOutcome::PruneArms {
            guard_const: Some(ConstVal::Int(Int::from(0))),
            pruned: vec![p0],
        }),
        on_chk: Box::new(|_| InterleaveOutcome::SettledDynamic),
    };
    let m3 = s3.run(&mut dag3, &mut e3, &SerialConeRunner)?;
    assert_eq!(m3.iterable_sccs_solved, 0);
    assert_eq!(m3.base.check_executions[p0.index()], 0);
    assert_eq!(m3.base.check_executions[p1.index()], 0);
    assert_eq!(s3.status(p0), Some(&NodeStatus::Pruned));
    assert_eq!(s3.status(p1), Some(&NodeStatus::Pruned));

    // 1d. Iterable cycle with `EdgeKind::PeOutcome` (`has_pe_edge == true`) fails closed with refusal witness.
    let mut dag4 = CompileDag::new();
    let q0 = dag4.add_node(CompileNodeKind::Domains(30), "q0", sp);
    let q1 = dag4.add_node(CompileNodeKind::Domains(31), "q1", sp);
    dag4.add_edge(q0, q1, EdgeKind::PeOutcome);
    dag4.add_edge(q1, q0, EdgeKind::HardDep);
    let mut s4 = InterleaveDagScheduler::new(&dag4, None, StageLimits::default());
    let mut e4 = SimpleExec {
        on_pe: Box::new(|_| InterleaveOutcome::Residualized),
        on_chk: Box::new(|_| InterleaveOutcome::SettledDynamic),
    };
    let m4 = s4.run(&mut dag4, &mut e4, &SerialConeRunner)?;
    assert_eq!(m4.iterable_sccs_solved, 0);
    assert_eq!(m4.base.refused_cycles.len(), 1);
    assert_eq!(s4.status(q0), Some(&NodeStatus::Refused));
    assert_eq!(s4.status(q1), Some(&NodeStatus::Poisoned));

    // 1e. Partial-SCC prune leaves an acyclic stalled Iterable orphan -> `handle_stalled_sccs`
    //     fails closed by poisoning it (zero unsettled `Pending`/`InReadyCheck` nodes at exit!).
    let mut dag4b = CompileDag::new();
    let _g_part = dag4b.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(1),
            def: Some(DefId(0)),
            key_hash: Digest::ZERO,
        },
        "g_part",
        sp,
    );
    let keep_pred = dag4b.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(2),
            def: Some(DefId(1)),
            key_hash: Digest::ZERO,
        },
        "keep_pred",
        sp,
    );
    let o0 = dag4b.add_node(CompileNodeKind::Domains(40), "o0", sp);
    let o1 = dag4b.add_node(CompileNodeKind::Domains(41), "o1", sp);
    dag4b.add_edge(keep_pred, o1, EdgeKind::HardDep);
    dag4b.add_edge(o0, o1, EdgeKind::HardDep);
    dag4b.add_edge(o1, o0, EdgeKind::HardDep);
    let mut s4b = InterleaveDagScheduler::new(&dag4b, None, StageLimits::default());
    let mut e4b = SimpleExec {
        on_pe: Box::new(move |id| {
            if id == keep_pred {
                InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(1)))
            } else {
                InterleaveOutcome::PruneArms {
                    guard_const: Some(ConstVal::Int(Int::from(0))),
                    pruned: vec![o0],
                }
            }
        }),
        on_chk: Box::new(|_| InterleaveOutcome::SettledDynamic),
    };
    let m4b = s4b.run(&mut dag4b, &mut e4b, &SerialConeRunner)?;
    assert_eq!(m4b.iterable_sccs_solved, 0);
    assert_eq!(s4b.status(o0), Some(&NodeStatus::Pruned));
    assert_eq!(s4b.status(o1), Some(&NodeStatus::Poisoned));

    // P1-a. `commit_once_batch` rejects mismatched `outcomes.len() != batch.items.len()` fail-closed.
    let mut dag5 = CompileDag::new();
    let _n0 = dag5.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(0)),
        },
        "n0",
        sp,
    );
    let mut s5 = InterleaveDagScheduler::new(&dag5, None, StageLimits::default());
    let batch = s5.next_once_batch(&dag5)?.ok_or("expected batch")?;
    let mismatch = s5.commit_once_batch(&mut dag5, &batch, Vec::new(), &mut NoopSettleHooks);
    assert!(matches!(
        mismatch,
        Err(StageError::InvalidZir(zed_zir::ZirError::ArityMismatch {
            expected: 1,
            got: 0,
            ..
        }))
    ));
    Ok(())
}

#[test]
fn r7_p0_2_residual_bta_module_mismatch_params_and_fail_closed_ast() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let empty_ct = FastHashSet::default();

    // P1-b: direct struct field override of `k_spec` / `d_spec` is synced into `run_mix_layer`.
    let cfg = InterleaveConfig {
        k_spec: 2,
        d_spec: 2,
        ..InterleaveConfig::default()
    };
    let unit = UnitSource {
        unit_id: 7,
        file_id: FileId(70),
        name: "p02.zed".to_owned(),
        source: "helper(x: int) -> int = x + 1;\nmain() -> int = helper(41);\n".to_owned(),
    };
    let mut cache = MixResidualCache::with_limits(cfg.limits);
    let out = interleave_unit_source(&unit, cfg, &[], &empty_ct, &mut cache, &mut interner)?;
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let helper_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(f, fd)| (interner.resolve(fd.name) == Some("helper")).then_some(f))
        .ok_or("missing helper")?;
    let helper_def = res
        .residual_module
        .funcs
        .get(helper_fid)
        .ok_or("missing helper def")?;
    let helper_op = CallableOperand::DeclaredFn {
        func_id: helper_fid,
        body: helper_def.body,
        name: "helper".to_owned(),
    };

    // 2a. Cross-module `BtaSummary` mismatch fails closed with `BtaModuleMismatch` (no silent ValueId aliasing!).
    let mut wrong_bta = analyze_bta(
        &res.residual_module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    wrong_bta.values.pop();
    let ctx_mismatch = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: None,
        bta: Some(&wrong_bta),
        interner: &interner,
    };
    assert!(matches!(
        query_callable_residual(
            &ctx_mismatch,
            &helper_op,
            None,
            None,
            EvalStage::CompileTime,
            sp
        ),
        Err(ResidualQueryError::BtaModuleMismatch { .. })
    ));

    // 2b. `reg.params` `#hint` Dynamic escape caught even when NO node output is marked hint!
    let mut param_bta = analyze_bta(
        &res.residual_module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    let param_vid = res
        .residual_module
        .regions
        .get(helper_def.body)
        .and_then(|r| r.params.first().copied())
        .ok_or("helper missing region param")?;
    param_bta.values[param_vid.index()].is_hint = true;
    param_bta.values[param_vid.index()].bt = BindingTime::Dynamic;
    let ctx_param = ResidualQueryContext {
        residual: res,
        spec_dedup: None,
        mix_cache: None,
        bta: Some(&param_bta),
        interner: &interner,
    };
    assert!(matches!(
        query_callable_residual(
            &ctx_param,
            &helper_op,
            None,
            None,
            EvalStage::CompileTime,
            sp
        ),
        Err(ResidualQueryError::HintCeilingEscape { .. })
    ));

    // 2c. Fail-closed AST classification for runtime lambda, compile-time lambda, non-decl call,
    //     overloaded receiver, and absent/DCE'd declared fn at Runtime!
    let ast_src = r#"
helper(x: int) -> int = x;
ov(x: int) -> int = x;
ov(x: bool) -> int = 1;
get_fn() -> int = 0;
ct_cases() -> int = {
    local _lam = ((x: int) -> x)::residual;
    local _call = helper(1)::residual;
    local _ov = ov::residual;
    0
};
rt_cases() -> int = {
    local _lam = ((x: int) -> x)::residual;
    local _dce = absent_rt::residual;
    0
};
pad1(x: int) -> int = x;
pad2(x: int) -> int = x;
pad3(x: int) -> int = x;
absent_rt(x: int) -> int = x;
"#;
    let parsed = zed_syntax::parse_module(FileId(71), ast_src, &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let ct_def = resolved
        .defs
        .iter_enumerated()
        .find_map(|(d, i)| (interner.resolve(i.name) == Some("ct_cases")).then_some(d))
        .ok_or("missing ct_cases")?;
    let mut ct_defs = FastHashSet::default();
    ct_defs.insert(ct_def);
    let ctx_ast = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: None,
        bta: None,
        interner: &interner,
    };
    let (ast_views, ast_diags) = inspect_ast_residual_reads(&parsed, &resolved, &ctx_ast, &ct_defs);
    assert!(ast_views.is_empty());
    // 5 fail-closed reads total: 3 STAGE_VIOLATION (ct lam, rt lam, rt absent_rt) + 2 DECL_REQUIRED (call, ov).
    assert_eq!(ast_diags.len(), 5);
    assert_eq!(
        ast_diags
            .iter()
            .filter(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
            .count(),
        3
    );
    assert_eq!(
        ast_diags
            .iter()
            .filter(|d| d.code.0 == E_INTROSPECT_DECL_REQUIRED)
            .count(),
        2
    );
    Ok(())
}

#[test]
fn u2_r5_canonical_reversed_def_id_kills_m5_and_iter_fanin() -> TestRes {
    let sp = Span::synthetic();
    // 1. Reversed `def_id` vs `node_id` in a single unit hits the bucket-sort path (`nbuckets=4 <= 2*8`)
    //    and MUST sort by `(unit_id, def_id, node_id)` identically to the fallback comparison sort (kills M5).
    let mut dag_rev = CompileDag::new();
    let rev_defs: [u32; 8] = [70, 60, 50, 40, 30, 20, 10, 0];
    let mut rev_nodes = Vec::new();
    for (i, &d) in rev_defs.iter().enumerate() {
        rev_nodes.push(dag_rev.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(i as u32),
                def: Some(DefId(d)),
            },
            format!("rev_{i}"),
            sp,
        ));
    }
    let mut s_bucket = InterleaveDagScheduler::new(&dag_rev, Some(&[0; 8]), StageLimits::default());
    let b_bucket = s_bucket.next_once_batch(&dag_rev)?.ok_or("bucket batch")?;
    let mut s_fallback =
        InterleaveDagScheduler::new(&dag_rev, Some(&[99; 8]), StageLimits::default());
    let b_fallback = s_fallback
        .next_once_batch(&dag_rev)?
        .ok_or("fallback batch")?;
    let expected_order: Vec<CompileNodeId> = rev_nodes.into_iter().rev().collect();
    let got_bucket: Vec<CompileNodeId> = b_bucket.items.iter().map(|it| it.node_id()).collect();
    let got_fallback: Vec<CompileNodeId> = b_fallback.items.iter().map(|it| it.node_id()).collect();
    assert_eq!(got_bucket, expected_order);
    assert_eq!(got_fallback, expected_order);

    // 2. Mixed `Sig(Iterable) -> CheckDecl(Once)` and shared-target fan-in `DynamicDemand`.
    let mut dag_mix = CompileDag::new();
    let mut reqs = Vec::new();
    for i in 0..16u32 {
        let chk = dag_mix.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(i),
                def: Some(DefId(i)),
            },
            format!("chk_{i}"),
            sp,
        );
        reqs.push(chk);
    }
    let pre = dag_mix.add_node(CompileNodeKind::Sig(DefId(1000)), "pre", sp);
    let target = dag_mix.add_node(CompileNodeKind::Sig(DefId(1001)), "target", sp);
    dag_mix.add_edge(pre, target, EdgeKind::HardDep);
    let mut s_mix = InterleaveDagScheduler::new(&dag_mix, None, StageLimits::default());
    let seen = std::sync::Mutex::new(FastHashSet::default());
    let mut exec = SimpleExec {
        on_pe: Box::new(|_| InterleaveOutcome::Residualized),
        on_chk: Box::new(move |id| {
            if id != pre && id != target {
                let first = seen.lock().ok().is_some_and(|mut g| g.insert(id));
                if first {
                    return InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq::demand(target)],
                    };
                }
            }
            InterleaveOutcome::SettledDynamic
        }),
    };
    let m_mix = s_mix.run(&mut dag_mix, &mut exec, &SerialConeRunner)?;
    assert_eq!(m_mix.waiter_registrations, 16);
    assert_eq!(m_mix.waiter_wakeups, 16);
    assert_eq!(m_mix.dynamic_demands_added, 16);
    for id in reqs {
        assert_eq!(s_mix.status(id), Some(&NodeStatus::FinalDynamic));
    }
    Ok(())
}

#[test]
fn u5_r6_stale_check_batch_item_promoted_to_pe_is_not_committed_as_check() -> TestRes {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let req = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(1)),
        },
        "req",
        sp,
    );
    let ext = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(10)),
        },
        "ext",
        sp,
    );
    let c = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(11)),
        },
        "c",
        sp,
    );
    dag.add_edge(ext, c, EdgeKind::HardDep);
    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let req_yielded = AtomicUsize::new(0);
    let mut exec = SimpleExec {
        on_pe: Box::new(move |id| {
            let v = if id == ext { 7 } else { 42 };
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(v)))
        }),
        on_chk: Box::new(move |id| {
            if id == req && req_yielded.fetch_add(1, Ordering::Relaxed) == 0 {
                return InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand_pe(c)],
                };
            }
            InterleaveOutcome::SettledDynamic
        }),
    };
    let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert_eq!(metrics.base.pe_executions[ext.index()], 1);
    assert_eq!(metrics.base.check_executions[ext.index()], 0);
    assert_eq!(metrics.base.pe_executions[c.index()], 1);
    assert_eq!(
        sched.status(ext),
        Some(&NodeStatus::FinalStatic(ConstVal::Int(Int::from(7))))
    );
    assert_eq!(
        sched.status(c),
        Some(&NodeStatus::FinalStatic(ConstVal::Int(Int::from(42))))
    );
    assert_eq!(sched.status(req), Some(&NodeStatus::FinalDynamic));
    Ok(())
}

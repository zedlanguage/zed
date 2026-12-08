//! Focused branch, edge-case, and fail-closed coverage tests for
//! `R7-01/interleave-sched` (`zed-stage::interleave`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_check::introspect::{
    CallableOperand, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, EvalStage,
};
use zed_diag::DiagDoc;
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{ConstVal, FuncId};

use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveError,
    InterleaveOutcome, ParallelConeRunner, ParallelDagExecutor, ReadyConeItem,
    ResidualQueryContext, SerialConeRunner, UnitSource, compute_unit_canonical_digest,
    inspect_ast_residual_reads, interleave_unit_source, query_callable_residual,
};
use zed_stage::{
    BindingTime, CacheInsertRequest, CanonicalSpecHash, CompileDag, CompileNodeId, CompileNodeKind,
    EdgeKind, MixL1Key, MixResidualCache, NodeStatus, StageError, StageLimits, StageTag,
};

type TestRes = Result<(), Box<dyn Error>>;

struct EdgeExec {
    on_pe: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
    on_chk: Box<dyn Fn(CompileNodeId) -> InterleaveOutcome + Sync>,
}

impl DagSettleHooks for EdgeExec {}

impl ParallelDagExecutor for EdgeExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        if item.is_pe {
            (self.on_pe)(item.node_id())
        } else {
            (self.on_chk)(item.node_id())
        }
    }
}

#[test]
fn interleave_multi_demand_sorting_deferred_poison_and_multi_waiter_wakeups() -> TestRes {
    assert_eq!(SerialConeRunner.worker_count(), 1);
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();

    // 1. Multi-hop reverse PE cone: p0 -> p1 -> p2; w1 and w2 BOTH yield multi-demand lists
    //    covering all 4 EdgeKind variants so demands.sort_unstable_by_key, edge_kind_tag,
    //    wlist.sort_unstable_by_key, and reverse-cone Pending promotion all execute!
    let p0 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(100)),
        },
        "p0",
        sp,
    );
    let p1 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(101)),
        },
        "p1",
        sp,
    );
    let p2 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(102)),
        },
        "p2",
        sp,
    );
    dag.add_edge(p0, p1, EdgeKind::HardDep);
    dag.add_edge(p1, p2, EdgeKind::HardDep);

    // Unsettled PE node `pe_live` demanded dynamically by `w1` -> triggers contam propagation on demand!
    let pe_gate = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(10),
            def: Some(DefId(10)),
            key_hash: Digest::ZERO,
        },
        "pe_gate",
        sp,
    );
    let pe_live = dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(11),
            def: Some(DefId(11)),
            key_hash: Digest::ZERO,
        },
        "pe_live",
        sp,
    );
    dag.add_edge(pe_gate, pe_live, EdgeKind::PeOutcome);

    let w1 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(3),
            def: Some(DefId(3)),
        },
        "w1",
        sp,
    );
    let w2 = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(4),
            def: Some(DefId(4)),
        },
        "w2",
        sp,
    );

    // 2. Deferred poison while `pe_dirty_preds > 0` on both a plain node (`dp_node`) AND an
    //    Iterable SCC (`scc_a <-> scc_b`)!
    let bad_chk = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(5),
            def: Some(DefId(5)),
        },
        "bad_chk",
        sp,
    );
    let dp_node = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(6),
            def: Some(DefId(6)),
        },
        "dp_node",
        sp,
    );
    let scc_a = dag.add_node(CompileNodeKind::Domains(20), "scc_a", sp);
    let scc_b = dag.add_node(CompileNodeKind::Domains(21), "scc_b", sp);
    dag.add_edge(bad_chk, dp_node, EdgeKind::HardDep);
    dag.add_edge(pe_live, dp_node, EdgeKind::PeOutcome);
    dag.add_edge(bad_chk, scc_a, EdgeKind::HardDep);
    dag.add_edge(pe_live, scc_a, EdgeKind::PeOutcome);
    dag.add_edge(scc_a, scc_b, EdgeKind::HardDep);
    dag.add_edge(scc_b, scc_a, EdgeKind::HardDep);

    // Ready check node `c_later` contaminated while waiting in ready_check_q (exercises deferred pop!).
    let c_later = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(7),
            def: Some(DefId(200)),
        },
        "c_later",
        sp,
    );
    let c_prom = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(8),
            def: Some(DefId(1)),
        },
        "c_prom",
        sp,
    );
    dag.add_edge(c_prom, c_later, EdgeKind::HardDep);

    let y1 = AtomicUsize::new(0);
    let y2 = AtomicUsize::new(0);
    let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut exec = EdgeExec {
        on_pe: Box::new(|_| InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(5)))),
        on_chk: Box::new(move |id| {
            if id == w1 && y1.fetch_add(1, Ordering::Relaxed) == 0 {
                return InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![
                        DynamicDemandReq::demand_pe(p2),
                        DynamicDemandReq {
                            target: pe_live,
                            promote_target_to_pe: false,
                            edge_kind: EdgeKind::PePrecondition,
                        },
                        DynamicDemandReq {
                            target: p1,
                            promote_target_to_pe: false,
                            edge_kind: EdgeKind::HardDep,
                        },
                        DynamicDemandReq::demand(p2),
                    ],
                };
            }
            if id == w2 && y2.fetch_add(1, Ordering::Relaxed) == 0 {
                return InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![
                        DynamicDemandReq::demand(p2),
                        DynamicDemandReq::demand(pe_live),
                    ],
                };
            }
            if id == bad_chk {
                return InterleaveOutcome::Poisoned;
            }
            if id == c_prom {
                return InterleaveOutcome::PromoteToPe;
            }
            InterleaveOutcome::SettledDynamic
        }),
    };
    let m = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    assert!(m.base.max_check_executions <= 1);
    assert!(m.waiter_registrations >= 2);
    assert!(m.waiter_wakeups >= 2);
    assert!(m.promotions_to_pe >= 3);
    assert_eq!(sched.status(w1), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(w2), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(dp_node), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(scc_a), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(scc_b), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(c_later), Some(&NodeStatus::FinalDynamic));

    // 3. Two disjoint dynamically formed Iterable SCCs + one downstream Iterable SCC (`has_ext_pred`).
    let mut dag2 = CompileDag::new();
    let a0 = dag2.add_node(CompileNodeKind::Effects(1), "a0", sp);
    let a1 = dag2.add_node(CompileNodeKind::Effects(2), "a1", sp);
    let b0 = dag2.add_node(CompileNodeKind::Effects(3), "b0", sp);
    let b1 = dag2.add_node(CompileNodeKind::Effects(4), "b1", sp);
    let c0 = dag2.add_node(CompileNodeKind::Effects(5), "c0", sp);
    let c1 = dag2.add_node(CompileNodeKind::Effects(6), "c1", sp);
    dag2.add_edge(a0, c0, EdgeKind::HardDep);
    dag2.add_edge(c0, c1, EdgeKind::HardDep);
    dag2.add_edge(c1, c0, EdgeKind::HardDep);
    let mut s2 = InterleaveDagScheduler::new(&dag2, None, StageLimits::default());
    let mut e2 = EdgeExec {
        on_pe: Box::new(|_| InterleaveOutcome::Residualized),
        on_chk: Box::new(move |id| {
            let tgt = if id == a0 {
                a1
            } else if id == a1 {
                a0
            } else if id == b0 {
                b1
            } else {
                b0
            };
            InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq {
                    target: tgt,
                    promote_target_to_pe: false,
                    edge_kind: EdgeKind::HardDep,
                }],
            }
        }),
    };
    let m2 = s2.run(&mut dag2, &mut e2, &SerialConeRunner)?;
    assert_eq!(m2.iterable_sccs_solved, 3);
    assert_eq!(s2.status(c1), Some(&NodeStatus::FinalDynamic));

    // 4. Same-batch PromoteToPe + Poisoned barrier: deferred poison on plain node AND
    //    multi-PE-contaminated Iterable SCC (`check_iterable_scc_unblocked` clean=false -> clean=true
    //    with both `poison_pending` and `contam_propagated` members), plus multi-hop `prune_roots`
    //    cascade, duplicate prune root, diamond reverse-PE dedup, and stalled-SCC work limit!
    let mut dag3 = CompileDag::new();
    let prom_a = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(0)),
        },
        "prom_a",
        sp,
    );
    let prom_b = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(1)),
        },
        "prom_b",
        sp,
    );
    let bad_c = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(2),
            def: Some(DefId(2)),
        },
        "bad_c",
        sp,
    );
    let dp_plain = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(3),
            def: Some(DefId(3)),
        },
        "dp_plain",
        sp,
    );
    let scc_x = dag3.add_node(CompileNodeKind::Domains(30), "scc_x", sp);
    let scc_y = dag3.add_node(CompileNodeKind::Domains(31), "scc_y", sp);
    let post_scc = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(4),
            def: Some(DefId(4)),
        },
        "post_scc",
        sp,
    );
    dag3.add_edge(prom_a, dp_plain, EdgeKind::HardDep);
    dag3.add_edge(bad_c, dp_plain, EdgeKind::HardDep);
    dag3.add_edge(prom_a, scc_x, EdgeKind::HardDep);
    dag3.add_edge(bad_c, scc_x, EdgeKind::HardDep);
    dag3.add_edge(prom_b, scc_y, EdgeKind::HardDep);
    dag3.add_edge(scc_x, scc_y, EdgeKind::HardDep);
    dag3.add_edge(scc_y, scc_x, EdgeKind::HardDep);
    dag3.add_edge(scc_y, post_scc, EdgeKind::HardDep);

    // Multi-hop prune cascade + duplicate prune root: guard -> dead_a -> dead_b.
    let guard = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(5),
            def: Some(DefId(5)),
        },
        "guard",
        sp,
    );
    let dead_a = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(6),
            def: Some(DefId(6)),
        },
        "dead_a",
        sp,
    );
    let dead_b = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(7),
            def: Some(DefId(7)),
        },
        "dead_b",
        sp,
    );
    dag3.add_edge(guard, dead_a, EdgeKind::HardDep);
    dag3.add_edge(dead_a, dead_b, EdgeKind::HardDep);

    // Diamond reverse-PE cone dedup: d_top -> {d_l, d_r} -> d_bot; d_bot promoted from dynamic demand.
    let d_top = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(8),
            def: Some(DefId(8)),
        },
        "d_top",
        sp,
    );
    let d_l = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(9),
            def: Some(DefId(9)),
        },
        "d_l",
        sp,
    );
    let d_r = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(10),
            def: Some(DefId(10)),
        },
        "d_r",
        sp,
    );
    let d_bot = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(11),
            def: Some(DefId(11)),
        },
        "d_bot",
        sp,
    );
    let d_req = dag3.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(12),
            def: Some(DefId(12)),
        },
        "d_req",
        sp,
    );
    dag3.add_edge(d_top, d_l, EdgeKind::HardDep);
    dag3.add_edge(d_top, d_r, EdgeKind::HardDep);
    dag3.add_edge(d_l, d_bot, EdgeKind::HardDep);
    dag3.add_edge(d_r, d_bot, EdgeKind::HardDep);

    let d_req_once = AtomicUsize::new(0);
    let mut s3 = InterleaveDagScheduler::new(&dag3, None, StageLimits::default());
    let mut e3 = EdgeExec {
        on_pe: Box::new(|_| InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(7)))),
        on_chk: Box::new(move |id| {
            if id == prom_a || id == prom_b {
                return InterleaveOutcome::PromoteToPe;
            }
            if id == bad_c {
                return InterleaveOutcome::Poisoned;
            }
            if id == guard {
                return InterleaveOutcome::PruneArms {
                    guard_const: Some(ConstVal::Int(Int::from(1))),
                    pruned: vec![dead_a, dead_a],
                };
            }
            if id == d_req && d_req_once.fetch_add(1, Ordering::Relaxed) == 0 {
                return InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq::demand_pe(d_bot)],
                };
            }
            InterleaveOutcome::SettledDynamic
        }),
    };
    let m3 = s3.run(&mut dag3, &mut e3, &SerialConeRunner)?;
    assert!(m3.base.max_check_executions <= 1);
    assert_eq!(s3.status(dp_plain), Some(&NodeStatus::Poisoned));
    assert_eq!(s3.status(scc_x), Some(&NodeStatus::Poisoned));
    assert_eq!(s3.status(scc_y), Some(&NodeStatus::Poisoned));
    assert_eq!(s3.status(post_scc), Some(&NodeStatus::Poisoned));
    assert_eq!(s3.status(dead_a), Some(&NodeStatus::Pruned));
    assert_eq!(s3.status(dead_b), Some(&NodeStatus::Pruned));
    assert_eq!(s3.status(d_req), Some(&NodeStatus::FinalDynamic));

    // Stalled-SCC work_limit overflow fails closed with WorkLimitExceeded.
    let mut dag_lim = CompileDag::new();
    let lc0 = dag_lim.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: Some(DefId(0)),
        },
        "lc0",
        sp,
    );
    let lc1 = dag_lim.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: Some(DefId(1)),
        },
        "lc1",
        sp,
    );
    dag_lim.add_edge(lc0, lc1, EdgeKind::HardDep);
    dag_lim.add_edge(lc1, lc0, EdgeKind::HardDep);
    let lim = StageLimits {
        work_limit: 1,
        ..StageLimits::default()
    };
    let mut s_lim = InterleaveDagScheduler::new(&dag_lim, None, lim);
    let mut e_lim = EdgeExec {
        on_pe: Box::new(|_| InterleaveOutcome::Residualized),
        on_chk: Box::new(|_| InterleaveOutcome::SettledDynamic),
    };
    assert!(matches!(
        s_lim.run(&mut dag_lim, &mut e_lim, &SerialConeRunner),
        Err(StageError::WorkLimitExceeded { limit: 1 })
    ));
    Ok(())
}

#[test]
fn interleave_driver_error_paths_residual_l1_hit_and_digest_coverage() -> TestRes {
    let mut interner = Interner::new();
    let cfg = InterleaveConfig::default();
    let empty_ct = FastHashSet::default();

    // 1. Type-errored unit runs through interleave_unit_source cleanly with `mix == None`.
    let bad_u = UnitSource {
        unit_id: 1,
        file_id: FileId(1),
        name: "bad.zed".to_owned(),
        source: "bad() -> int = true;\nmain() -> int = bad();\n".to_owned(),
    };
    let mut cache = MixResidualCache::with_limits(cfg.limits);
    let bad_out = interleave_unit_source(&bad_u, cfg, &[], &empty_ct, &mut cache, &mut interner)?;
    assert!(bad_out.mix.is_none());
    assert!(bad_out.staged.typed.has_errors());

    // 2. Unit with cyclic compile-time constant -> WaitSccCycle from interleave_unit_source.
    let cyc_u = UnitSource {
        unit_id: 2,
        file_id: FileId(2),
        name: "cyc.zed".to_owned(),
        source: "A = B + 1;\nB = A + 1;\nmain() -> int = A;\n".to_owned(),
    };
    let cyc_res = interleave_unit_source(&cyc_u, cfg, &[], &empty_ct, &mut cache, &mut interner);
    assert!(matches!(cyc_res, Err(InterleaveError::WaitSccCycle { .. })));

    // 3. Enforce_residual_hint_ceiling = false branch + pruned branch (`StageTag::Pruned`) +
    //    shared spec lookup + L1 cache hit + non-residual hint read (`x::cost`) + multi-view sort!
    let src = r#"
DEBUG = false;
log_side(x: int) -> int { log <- Utf8String(x); x }
maybe_log(flag: bool, x: int) -> int = if flag { log_side(x) } else { x * 2 + 1 };
main() -> int = maybe_log(DEBUG, 10) + maybe_log(false, 20);
"#;
    let good_u = UnitSource {
        unit_id: 3,
        file_id: FileId(3),
        name: "good.zed".to_owned(),
        source: src.to_owned(),
    };
    let mut cfg_no_hint = cfg;
    cfg_no_hint.enforce_residual_hint_ceiling = false;
    let out = interleave_unit_source(
        &good_u,
        cfg_no_hint,
        &[],
        &empty_ct,
        &mut cache,
        &mut interner,
    )?;
    let res = out.staged.residual.as_ref().ok_or("missing residual")?;
    let sp = Span::synthetic();

    // Shared specialized FuncId resolved directly via resolve_operand_func + L1 hit via peek_l1!
    let shared_fid = out
        .staged
        .spec_dedup
        .table
        .shared_entries()
        .first()
        .and_then(|e| e.zir_func)
        .unwrap_or(FuncId(0));
    let fdef = res
        .residual_module
        .funcs
        .get(shared_fid)
        .ok_or("missing func")?;
    let l1_key = MixL1Key {
        func: shared_fid,
        def: Some(DefId(0)),
        args_hash: Digest::from_bytes([7u8; 32]),
        bta_digest: Digest::ZERO,
        limits: cfg.limits,
    };
    let _ = cache.insert(CacheInsertRequest {
        key: l1_key,
        canonical_hash: CanonicalSpecHash(Digest::from_bytes([8u8; 32])),
        specialized_func: shared_fid,
        surviving_params: vec![0],
        folded_const: None,
        estimated_bytes: 128,
    })?;
    let ctx = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: Some(&cache),
        bta: None,
        interner: &interner,
    };
    let op = CallableOperand::DeclaredFn {
        func_id: shared_fid,
        body: fdef.body,
        name: interner.resolve(fdef.name).unwrap_or("_").to_owned(),
    };
    let view = query_callable_residual(&ctx, &op, None, Some(&l1_key), EvalStage::CompileTime, sp)?;
    assert!(view.cache_hit);

    // Base-entry lookup + mix_cache: None + StageTag::Pruned counting in ResidualZir.
    let base_fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(f, fd)| (interner.resolve(fd.name) == Some("main")).then_some(f))
        .unwrap_or(FuncId(0));
    let base_fdef = res
        .residual_module
        .funcs
        .get(base_fid)
        .ok_or("missing base func")?;
    let mut res_pruned = res.clone();
    let pruned_vid = res_pruned
        .residual_module
        .regions
        .get(base_fdef.body)
        .and_then(|reg| {
            reg.nodes
                .iter()
                .flat_map(|&nid| res_pruned.residual_module.node_outputs(nid).unwrap_or(&[]))
                .copied()
                .next()
        })
        .ok_or("missing output value in base func")?;
    let _ = res_pruned.side_table.insert(pruned_vid, StageTag::Pruned);
    let ctx_base_none = ResidualQueryContext {
        residual: &res_pruned,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: None,
        bta: None,
        interner: &interner,
    };
    let base_op = CallableOperand::DeclaredFn {
        func_id: base_fid,
        body: base_fdef.body,
        name: "main".to_owned(),
    };
    let base_view = query_callable_residual(
        &ctx_base_none,
        &base_op,
        None,
        None,
        EvalStage::CompileTime,
        sp,
    )?;
    assert!(!base_view.cache_hit);
    assert!(base_view.pruned_nodes >= 1);

    // Multi-read AST with `x::cost` (skipped non-residual hint) + 2 compile-time `::residual` reads
    // + unresolved receiver (`unknown_fn::residual`) + missing-from-residual decl (`absent_fn::residual`)!
    let ast_src = r#"
maybe_log(flag: bool, x: int) -> int = x;
log_side(x: int) -> int = x;
ct_two(x: int) -> int = {
    local _c = x::cost;
    local _r1 = log_side::residual;
    local _r2 = maybe_log::residual;
    local _r3 = unknown_fn::residual;
    local _r4 = absent_fn::residual;
    x
};
rt_bad(p: int) -> int = { local _r = p::residual; p };
pad1(x: int) -> int = x;
pad2(x: int) -> int = x;
pad3(x: int) -> int = x;
pad4(x: int) -> int = x;
pad5(x: int) -> int = x;
absent_fn(x: int) -> int = x;
"#;
    let parsed = zed_syntax::parse_module(FileId(30), ast_src, &mut interner);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let ct_def = resolved
        .defs
        .iter_enumerated()
        .find_map(|(d, i)| (interner.resolve(i.name) == Some("ct_two")).then_some(d))
        .ok_or("missing ct_two")?;
    let mut ct_defs = FastHashSet::default();
    ct_defs.insert(ct_def);
    let ctx2 = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: Some(&cache),
        bta: None,
        interner: &interner,
    };
    let (views, diags) = inspect_ast_residual_reads(&parsed, &resolved, &ctx2, &ct_defs);
    assert_eq!(views.len(), 2);
    // rt_bad (`p::residual`) + unknown_fn::residual -> DECL_REQUIRED; absent_fn::residual -> STAGE_VIOLATION!
    assert_eq!(diags.len(), 3);
    assert!(diags.iter().any(|d| d.code.0 == E_INTROSPECT_DECL_REQUIRED));
    assert!(
        diags
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
    );

    // inspect_ast_residual_reads NEVER swallows HintCeilingEscape: emits E_INTROSPECT_STAGE_VIOLATION!
    let mut esc_bta = analyze_bta(
        &res.residual_module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    for vb in &mut esc_bta.values {
        vb.is_hint = true;
        vb.bt = BindingTime::Dynamic;
    }
    let ctx_esc = ResidualQueryContext {
        residual: res,
        spec_dedup: Some(&out.staged.spec_dedup.table),
        mix_cache: None,
        bta: Some(&esc_bta),
        interner: &interner,
    };
    let (esc_views, esc_diags) = inspect_ast_residual_reads(&parsed, &resolved, &ctx_esc, &ct_defs);
    assert!(esc_views.len() < views.len());
    assert!(esc_diags.len() > diags.len());
    assert!(
        esc_diags
            .iter()
            .filter(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
            .count()
            >= 2
    );

    let d_with = compute_unit_canonical_digest(
        3,
        out.pre_spec_digest,
        out.residual_digest,
        out.fact_wave.wave_digest,
        &views,
        &diags,
    );
    let d_empty = compute_unit_canonical_digest(
        3,
        out.pre_spec_digest,
        out.residual_digest,
        out.fact_wave.wave_digest,
        &[],
        &[DiagDoc::error("E_TEST", sp, "synthetic test diag")],
    );
    assert_ne!(d_with, d_empty);
    Ok(())
}

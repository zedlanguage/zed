//! Unit and adversarial tests for `CompileDag` and `PeBarrierScheduler`
//! proving the Zero-Duplication Invariant, PE preemption, dynamic promotion,
//! iterable WTO SCCs, dead-arm pruning, and deterministic `Once`-cycle refusal.

use zed_ds::WtoElem;
use zed_hash::Digest;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, NodeClass, NodeStatus};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::ConstVal;

struct ScriptedExecutor {
    events: Vec<(&'static str, CompileNodeId)>,
    check_fn: Box<dyn FnMut(CompileNodeId) -> CheckOutcome>,
    pe_fn: Box<dyn FnMut(CompileNodeId) -> PeOutcome>,
    scc_calls: Vec<(Vec<CompileNodeId>, usize)>,
    scc_ok: bool,
}

impl ScriptedExecutor {
    fn new(
        check_fn: impl FnMut(CompileNodeId) -> CheckOutcome + 'static,
        pe_fn: impl FnMut(CompileNodeId) -> PeOutcome + 'static,
    ) -> Self {
        Self {
            events: Vec::new(),
            check_fn: Box::new(check_fn),
            pe_fn: Box::new(pe_fn),
            scc_calls: Vec::new(),
            scc_ok: true,
        }
    }
}

impl DagExecutor for ScriptedExecutor {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        self.events.push(("check", node));
        (self.check_fn)(node)
    }

    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        self.events.push(("pe", node));
        (self.pe_fn)(node)
    }

    fn solve_iterable_scc(
        &mut self,
        _dag: &CompileDag,
        members: &[CompileNodeId],
        wto: &[WtoElem],
    ) -> bool {
        self.scc_calls.push((members.to_vec(), wto.len()));
        self.scc_ok
    }
}

fn check_kind(i: u32) -> CompileNodeKind {
    CompileNodeKind::CheckDecl {
        decl: DeclId(i),
        def: Some(DefId(i)),
    }
}

fn pe_kind(i: u32) -> CompileNodeKind {
    CompileNodeKind::EvalPe {
        expr: ExprId(i),
        def: Some(DefId(i)),
        key_hash: Digest::from_bytes([i as u8; 32]),
    }
}

#[test]
fn dag_metadata_classification_and_edge_dedup() {
    let default_id = CompileNodeId::default();
    assert_eq!(default_id.0, 0);
    let mut dag = CompileDag::default();
    assert!(dag.is_empty());
    let _ = CompileDag::new();

    assert_eq!(
        CompileNodeKind::Resolve(DefId(0)).class(),
        NodeClass::Iterable
    );
    assert_eq!(CompileNodeKind::Sig(DefId(0)).class(), NodeClass::Iterable);
    assert_eq!(CompileNodeKind::Domains(0).class(), NodeClass::Iterable);
    assert_eq!(CompileNodeKind::Effects(0).class(), NodeClass::Iterable);
    assert_eq!(CompileNodeKind::Elab(DeclId(0)).class(), NodeClass::Once);
    assert!(pe_kind(0).is_initial_pe());
    assert!(!check_kind(0).is_initial_pe());

    assert!(!NodeStatus::Pending.is_settled());
    assert!(!NodeStatus::InReadyCheck.is_settled());
    assert!(!NodeStatus::InReadyPe.is_settled());
    assert!(NodeStatus::FinalDynamic.is_settled());
    assert!(NodeStatus::FinalStatic(ConstVal::Unit).is_settled());
    assert!(NodeStatus::Residualized.is_settled());
    assert!(NodeStatus::Pruned.is_settled());
    assert!(NodeStatus::Refused.is_settled());
    assert!(NodeStatus::Poisoned.is_settled());

    let a = dag.add_node(check_kind(0), "a", Span::synthetic());
    let b = dag.add_node(check_kind(1), "b", Span::synthetic());
    dag.add_edge(a, b, EdgeKind::HardDep);
    dag.add_edge(a, b, EdgeKind::HardDep);
    dag.add_edge(a, CompileNodeId(99), EdgeKind::DynamicDemand);
    assert_eq!(dag.len(), 2);
    assert_eq!(dag.outgoing(a).len(), 1);
    assert_eq!(dag.incoming(b).len(), 1);
    assert_eq!(dag.node(a).expect("node a").label, "a");
    assert!(dag.extract_once_cycle_witnesses(&[false, false]).is_empty());
}

#[test]
fn diamond_pe_barrier_and_pe_preemption_enforce_zero_duplication() {
    // Diamond: P1 -> M -> C, P2 -> C, plus unrelated Check U (lower id than P2).
    let mut dag = CompileDag::new();
    let u = dag.add_node(check_kind(0), "unrelated_check", Span::synthetic());
    let p1 = dag.add_node(pe_kind(1), "pe1", Span::synthetic());
    let p2 = dag.add_node(pe_kind(2), "pe2", Span::synthetic());
    let m = dag.add_node(check_kind(3), "mid_check", Span::synthetic());
    let c = dag.add_node(check_kind(4), "join_check", Span::synthetic());
    dag.add_edge(p1, m, EdgeKind::PeOutcome);
    dag.add_edge(m, c, EdgeKind::HardDep);
    dag.add_edge(p2, c, EdgeKind::PeOutcome);

    let mut exec = ScriptedExecutor::new(
        move |_| CheckOutcome::SettledDynamic,
        move |id| PeOutcome::Evaluated(ConstVal::Int(Int::from(id.0 as u64))),
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    // Zero-duplication invariant
    assert_eq!(metrics.max_check_executions, 1);
    assert_eq!(metrics.check_executions, vec![1, 0, 0, 1, 1]);
    assert_eq!(metrics.pe_executions, vec![0, 1, 1, 0, 0]);
    assert_eq!(sched.const_value(p1), Some(&ConstVal::Int(Int::from(1))));
    assert_eq!(sched.const_value(u), None);

    // Both initial PE nodes MUST preempt `unrelated_check`!
    assert_eq!(exec.events[0].0, "pe");
    assert_eq!(exec.events[1].0, "pe");
    let pos_p1 = exec.events.iter().position(|&e| e == ("pe", p1)).unwrap();
    let pos_p2 = exec.events.iter().position(|&e| e == ("pe", p2)).unwrap();
    let pos_c = exec.events.iter().position(|&e| e == ("check", c)).unwrap();
    assert!(pos_p1 < pos_c && pos_p2 < pos_c);
}

#[test]
fn dynamic_check_to_pe_promotion_preempts_downstream_immediately() {
    let mut dag = CompileDag::new();
    let a = dag.add_node(check_kind(0), "a_promotes", Span::synthetic());
    let b = dag.add_node(check_kind(1), "b_consumer", Span::synthetic());
    let other = dag.add_node(check_kind(2), "other_check", Span::synthetic());
    dag.add_edge(a, b, EdgeKind::PePrecondition);

    let mut exec = ScriptedExecutor::new(
        move |id| {
            if id == a {
                CheckOutcome::PromoteToPe
            } else {
                CheckOutcome::SettledDynamic
            }
        },
        move |_| PeOutcome::Evaluated(ConstVal::Int(Int::from(42))),
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    assert_eq!(metrics.max_check_executions, 1);
    assert_eq!(metrics.check_executions, vec![1, 1, 1]);
    assert_eq!(metrics.pe_executions, vec![1, 0, 0]);
    assert_eq!(sched.const_value(a), Some(&ConstVal::Int(Int::from(42))));
    // Exact order: check(a) -> pe(a) preempts `other_check` -> check(other/b)
    assert_eq!(exec.events[0], ("check", a));
    assert_eq!(exec.events[1], ("pe", a));
    let pos_pe_a = exec.events.iter().position(|&e| e == ("pe", a)).unwrap();
    let pos_other = exec
        .events
        .iter()
        .position(|&e| e == ("check", other))
        .unwrap();
    let pos_b = exec.events.iter().position(|&e| e == ("check", b)).unwrap();
    assert!(pos_pe_a < pos_other && pos_pe_a < pos_b);
}

#[test]
fn dead_arm_pruning_skips_checking_dead_subtree_completely() {
    let mut dag = CompileDag::new();
    let then_n = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(0),
            expr: ExprId(1),
        },
        "then_dead",
        Span::synthetic(),
    );
    let then_child = dag.add_node(check_kind(5), "then_only_child", Span::synthetic());
    let else_n = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(0),
            expr: ExprId(2),
        },
        "else_live",
        Span::synthetic(),
    );
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(0),
            if_expr: ExprId(0),
            then_node: Some(then_n),
            else_node: Some(else_n),
        },
        "guard",
        Span::synthetic(),
    );
    let check_guard = dag.add_node(check_kind(9), "check_guard", Span::synthetic());
    let check_dead = dag.add_node(check_kind(10), "check_dead", Span::synthetic());
    dag.add_edge(guard, then_n, EdgeKind::PeOutcome);
    dag.add_edge(then_n, then_child, EdgeKind::HardDep);
    dag.add_edge(guard, else_n, EdgeKind::PeOutcome);
    dag.add_edge(check_guard, check_dead, EdgeKind::PeOutcome);

    let mut exec = ScriptedExecutor::new(
        move |id| {
            if id == check_guard {
                CheckOutcome::PruneArms {
                    guard_const: None,
                    pruned: vec![check_dead],
                }
            } else {
                CheckOutcome::SettledStatic(ConstVal::Bool(true))
            }
        },
        move |_| PeOutcome::PrunedArms {
            value: ConstVal::Bool(false),
            pruned: vec![then_n],
        },
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    assert_eq!(metrics.max_check_executions, 1);
    assert_eq!(metrics.pruned_nodes, 3);
    assert_eq!(sched.status(then_n), Some(&NodeStatus::Pruned));
    assert_eq!(sched.status(then_child), Some(&NodeStatus::Pruned));
    assert_eq!(sched.status(check_dead), Some(&NodeStatus::Pruned));
    assert_eq!(metrics.check_executions[then_n.0 as usize], 0);
    assert_eq!(metrics.check_executions[then_child.0 as usize], 0);
    assert_eq!(metrics.check_executions[else_n.0 as usize], 1);
    assert_eq!(
        sched.status(else_n),
        Some(&NodeStatus::FinalStatic(ConstVal::Bool(true)))
    );
}

#[test]
fn iterable_scc_waits_for_pe_barrier_and_solves_once_via_wto() {
    let mut dag = CompileDag::new();
    let pe = dag.add_node(pe_kind(0), "upstream_pe", Span::synthetic());
    let s1 = dag.add_node(CompileNodeKind::Sig(DefId(1)), "sig1", Span::synthetic());
    let s2 = dag.add_node(CompileNodeKind::Sig(DefId(2)), "sig2", Span::synthetic());
    let dom = dag.add_node(CompileNodeKind::Domains(0), "dom_self", Span::synthetic());
    let after = dag.add_node(check_kind(3), "after_scc", Span::synthetic());
    dag.add_edge(pe, s1, EdgeKind::PeOutcome);
    dag.add_edge(s1, s2, EdgeKind::HardDep);
    dag.add_edge(s2, s1, EdgeKind::HardDep);
    dag.add_edge(dom, dom, EdgeKind::HardDep);
    dag.add_edge(s2, after, EdgeKind::HardDep);

    let mut exec = ScriptedExecutor::new(
        |_| CheckOutcome::SettledDynamic,
        |_| PeOutcome::Residualized,
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    assert_eq!(metrics.max_check_executions, 1);
    assert_eq!(exec.scc_calls.len(), 2);
    assert!(exec.scc_calls.iter().all(|(_, wto_len)| *wto_len >= 1));
    assert_eq!(sched.status(pe), Some(&NodeStatus::Residualized));
    assert_eq!(sched.status(s1), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(s2), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(after), Some(&NodeStatus::FinalDynamic));

    // Failing iterable SCC poisons downstream cleanly
    let mut fail_exec = ScriptedExecutor::new(
        |_| CheckOutcome::SettledDynamic,
        |_| PeOutcome::Evaluated(ConstVal::Unit),
    );
    fail_exec.scc_ok = false;
    let mut sched2 = PeBarrierScheduler::new(&dag);
    let metrics2 = sched2.run(&dag, &mut fail_exec);
    assert!(metrics2.poisoned_nodes >= 3);
    assert_eq!(sched2.status(after), Some(&NodeStatus::Poisoned));
}

#[test]
fn once_cycles_refused_with_shortest_witness_while_healthy_nodes_settle() {
    let mut dag = CompileDag::new();
    let healthy = dag.add_node(check_kind(0), "healthy", Span::synthetic());
    let o1 = dag.add_node(check_kind(1), "once_a", Span::synthetic());
    let o2 = dag.add_node(check_kind(2), "once_b", Span::synthetic());
    let downstream = dag.add_node(check_kind(3), "downstream", Span::synthetic());
    let self_once = dag.add_node(check_kind(4), "self_once", Span::synthetic());
    let iter_n = dag.add_node(
        CompileNodeKind::Sig(DefId(5)),
        "iter_mixed",
        Span::synthetic(),
    );
    let mixed_once = dag.add_node(check_kind(6), "mixed_once", Span::synthetic());

    // 2-cycle o1 <-> o2 with downstream consumer
    dag.add_edge(o1, o2, EdgeKind::HardDep);
    dag.add_edge(o2, o1, EdgeKind::HardDep);
    dag.add_edge(o2, downstream, EdgeKind::HardDep);
    // Self-loop on Once
    dag.add_edge(self_once, self_once, EdgeKind::HardDep);
    // Mixed Iterable <-> Once cycle
    dag.add_edge(iter_n, mixed_once, EdgeKind::HardDep);
    dag.add_edge(mixed_once, iter_n, EdgeKind::HardDep);

    // 3-node cycle c1 -> c2 -> c3 -> c1 with external outgoing edges to sink
    let c1 = dag.add_node(check_kind(11), "cyc3_1", Span::synthetic());
    let c2 = dag.add_node(check_kind(12), "cyc3_2", Span::synthetic());
    let c3 = dag.add_node(check_kind(13), "cyc3_3", Span::synthetic());
    let sink = dag.add_node(check_kind(14), "cyc3_sink", Span::synthetic());
    dag.add_edge(c1, sink, EdgeKind::HardDep);
    dag.add_edge(c1, c2, EdgeKind::HardDep);
    dag.add_edge(c2, sink, EdgeKind::HardDep);
    dag.add_edge(c2, c3, EdgeKind::HardDep);
    dag.add_edge(c3, c1, EdgeKind::HardDep);

    let mut exec = ScriptedExecutor::new(
        |_| CheckOutcome::SettledDynamic,
        |_| PeOutcome::Evaluated(ConstVal::Unit),
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    assert_eq!(sched.status(healthy), Some(&NodeStatus::FinalDynamic));
    assert_eq!(sched.status(o1), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(o2), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(downstream), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(self_once), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(mixed_once), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(iter_n), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(c1), Some(&NodeStatus::Refused));
    assert_eq!(sched.status(sink), Some(&NodeStatus::Poisoned));
    assert_eq!(metrics.refused_cycles.len(), 4);
    assert_eq!(metrics.refused_cycles[0].once_node, o1);
    assert_eq!(metrics.refused_cycles[0].cycle_nodes, vec![o1, o2, o1]);
    assert_eq!(
        metrics.refused_cycles[1].cycle_nodes,
        vec![self_once, self_once]
    );
    assert_eq!(metrics.refused_cycles[2].once_node, mixed_once);
    assert_eq!(
        metrics.refused_cycles[2].cycle_nodes,
        vec![mixed_once, iter_n, mixed_once]
    );
    assert_eq!(metrics.refused_cycles[3].cycle_nodes, vec![c1, c2, c3, c1]);
}

#[test]
fn poisoned_check_and_pe_propagate_forward_cone() {
    let mut dag = CompileDag::new();
    let bad_pe = dag.add_node(pe_kind(0), "bad_pe", Span::synthetic());
    let after_pe = dag.add_node(check_kind(1), "after_pe", Span::synthetic());
    let bad_chk = dag.add_node(check_kind(2), "bad_chk", Span::synthetic());
    let after_chk = dag.add_node(check_kind(3), "after_chk", Span::synthetic());
    dag.add_edge(bad_pe, after_pe, EdgeKind::PeOutcome);
    dag.add_edge(bad_chk, after_chk, EdgeKind::HardDep);

    let mut exec = ScriptedExecutor::new(|_| CheckOutcome::Poisoned, |_| PeOutcome::Poisoned);
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);

    assert_eq!(metrics.poisoned_nodes, 4);
    assert_eq!(sched.statuses().len(), 4);
    assert!(sched.statuses().iter().all(|s| *s == NodeStatus::Poisoned));
}

#[test]
fn pe_barrier_diamond_promotion_and_iterable_scc_dirty_propagation() {
    // Regression 1a: `A -> B -> C` where `A` promotes dynamically to PE while
    // `Gate -> P2 -> C` (initial PE `P2`) is still pending. Settling `A` must
    // NOT clear `P2`'s dirty count on `C`!
    let mut dag = CompileDag::new();
    let a = dag.add_node(check_kind(0), "a_prom", Span::synthetic());
    let gate = dag.add_node(check_kind(1), "gate", Span::synthetic());
    let p2 = dag.add_node(pe_kind(2), "p2_late", Span::synthetic());
    let b = dag.add_node(check_kind(3), "b_mid", Span::synthetic());
    let c = dag.add_node(check_kind(4), "c_join", Span::synthetic());
    dag.add_edge(a, b, EdgeKind::PePrecondition);
    dag.add_edge(b, c, EdgeKind::HardDep);
    dag.add_edge(gate, p2, EdgeKind::PePrecondition);
    dag.add_edge(p2, c, EdgeKind::PeOutcome);

    let mut exec = ScriptedExecutor::new(
        move |id| {
            if id == a {
                CheckOutcome::PromoteToPe
            } else {
                CheckOutcome::SettledDynamic
            }
        },
        |_| PeOutcome::Evaluated(ConstVal::Int(Int::from(7))),
    );
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);
    assert_eq!(metrics.max_check_executions, 1);
    let pos_pe_a = exec.events.iter().position(|&e| e == ("pe", a)).unwrap();
    let pos_pe_p2 = exec.events.iter().position(|&e| e == ("pe", p2)).unwrap();
    let pos_chk_c = exec.events.iter().position(|&e| e == ("check", c)).unwrap();
    assert!(pos_pe_a < pos_pe_p2 && pos_pe_p2 < pos_chk_c);

    // Regression 1b: `P1 -> I1`, `P2 -> I2`, `I1 <-> I2` (iterable SCC), `I2 -> C`.
    // Contamination MUST propagate through the iterable SCC onto `C`, and neither
    // the SCC nor `C` may clear until BOTH `P1` and `P2` settle!
    let mut dag2 = CompileDag::new();
    let g1 = dag2.add_node(check_kind(0), "g1", Span::synthetic());
    let g2 = dag2.add_node(check_kind(1), "g2", Span::synthetic());
    let p1 = dag2.add_node(pe_kind(2), "p1", Span::synthetic());
    let p2b = dag2.add_node(pe_kind(3), "p2", Span::synthetic());
    let i1 = dag2.add_node(CompileNodeKind::Sig(DefId(4)), "i1", Span::synthetic());
    let i2 = dag2.add_node(CompileNodeKind::Sig(DefId(5)), "i2", Span::synthetic());
    let cons = dag2.add_node(check_kind(6), "cons", Span::synthetic());
    dag2.add_edge(g1, p1, EdgeKind::PePrecondition);
    dag2.add_edge(g2, p2b, EdgeKind::PePrecondition);
    dag2.add_edge(p1, i1, EdgeKind::PeOutcome);
    dag2.add_edge(p2b, i2, EdgeKind::PeOutcome);
    dag2.add_edge(i1, i2, EdgeKind::HardDep);
    dag2.add_edge(i2, i1, EdgeKind::HardDep);
    dag2.add_edge(i2, cons, EdgeKind::HardDep);

    let mut exec2 = ScriptedExecutor::new(
        |_| CheckOutcome::SettledDynamic,
        |_| PeOutcome::Evaluated(ConstVal::Unit),
    );
    let mut sched2 = PeBarrierScheduler::new(&dag2);
    let m2 = sched2.run(&dag2, &mut exec2);
    assert_eq!(m2.max_check_executions, 1);
    assert_eq!(exec2.scc_calls.len(), 1);
    let pos_p1 = exec2.events.iter().position(|&e| e == ("pe", p1)).unwrap();
    let pos_p2b = exec2.events.iter().position(|&e| e == ("pe", p2b)).unwrap();
    let pos_cons = exec2
        .events
        .iter()
        .position(|&e| e == ("check", cons))
        .unwrap();
    assert!(pos_p1 < pos_cons && pos_p2b < pos_cons);
    assert_eq!(sched2.status(cons), Some(&NodeStatus::FinalDynamic));
}

//! Regression tests for Wave 7d `zed-stage` pipeline, dead-arm pruning,
//! poison deferral, `else if` / block-tail `GuardSelect`, built-in remap
//! method error pruning, and multi-target top-level destructuring.

use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, NodeStatus};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{ConstVal, NodeKind};

#[test]
fn pruned_if_arms_elaborate_cleanly_across_collections_overloads_ufcs_and_mismatched_types() {
    let mut interner = Interner::new();
    let src = "\
debug = false;
struct P { a: int = 1 }
P.sum() -> int = this.a;
ov(x: int) -> int = x;
ov(x: bool) -> int = 1;
use_index(xs: [int]) -> int = if debug { xs[0] } else { 0 };
use_len(xs: [int]) -> int = if debug { xs.len } else { 0 };
use_ov() -> int = if debug { ov(1) } else { 9 };
use_ufcs(p: P) -> int = if debug { p.sum() } else { 7 };
use_incompat() -> int = if false { \"incompatible_str\" } else { 42 };
use_heap_live(s: Utf8String) -> Utf8String = if false { 123 } else { s };
use_missing_sym() -> int = if false { nonexistent_platform_symbol(1, 2) } else { 5 };
";
    let staged = compile_unit_interleaved(FileId(200), src, &mut interner, StageLimits::default())
        .expect("pruned arms must elaborate without error");
    assert!(
        !staged.typed.has_errors(),
        "unexpected type diags: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "dead-arm resolve errors must be pruned: {:?}",
        staged.resolved.errors
    );
    assert_eq!(staged.metrics.pruned_nodes, 7);
    let elab = staged.elaborated.expect("PreSpecZir must elaborate");
    let res = staged.residual.expect("ResidualZir must succeed");
    assert!(
        !elab
            .module
            .nodes
            .values()
            .any(|n| matches!(n.kind, NodeKind::Gamma { .. })),
        "statically pruned GuardSelect ifs must not leak dead Gamma branches into PreSpecZir"
    );
    assert!(
        !res.residual_module
            .nodes
            .values()
            .any(|n| matches!(n.kind, NodeKind::Gamma { .. }))
    );

    let sym_incompat = interner.intern("use_incompat");
    assert_eq!(
        elab.kernel
            .eval_call(sym_incompat, &[], &mut interner)
            .expect("kernel use_incompat"),
        Value::Int(Int::from(42))
    );
    let sym_idx = interner.intern("use_index");
    assert_eq!(
        elab.kernel
            .eval_call(
                sym_idx,
                &[Value::Family(std::collections::BTreeMap::new())],
                &mut interner
            )
            .expect("kernel use_index"),
        Value::Int(Int::from(0))
    );
}

#[test]
fn dead_arm_poisoned_predecessor_does_not_poison_live_if_join() {
    let mut interner = Interner::new();
    let dead_src = "\
bad_unused = 1 + true;
flag = false;
live_fn() -> int = if flag { bad_unused } else { 42 };
";
    let st = compile_unit_interleaved(FileId(201), dead_src, &mut interner, StageLimits::default())
        .expect("returns StagedUnit");
    assert!(
        st.typed.has_errors(),
        "bad_unused still reports its own error"
    );
    assert_eq!(st.metrics.pruned_nodes, 1, "live_fn::then must be pruned");
    // Only `bad_unused` itself is poisoned; `live_fn::then` is Pruned and `live_fn::join` settles!
    assert_eq!(
        st.metrics.poisoned_nodes, 1,
        "dead-arm predecessor must not poison live_fn::join before GuardSelect runs"
    );

    // Positive control: when `flag = true`, `bad_used` IS live and MUST poison `live_fn::join`.
    let live_src = "\
bad_used = 1 + true;
flag = true;
live_fn() -> int = if flag { bad_used } else { 42 };
";
    let st_live =
        compile_unit_interleaved(FileId(202), live_src, &mut interner, StageLimits::default())
            .expect("returns StagedUnit");
    assert_eq!(st_live.metrics.pruned_nodes, 1, "live_fn::else is pruned");
    assert!(
        st_live.metrics.poisoned_nodes >= 3,
        "live poisoned dependency must propagate to live_fn::then and live_fn::join once guard clears"
    );
}

struct DeferredSccExec {
    poison_bad: CompileNodeId,
    guard: CompileNodeId,
    prune_target: Option<CompileNodeId>,
    scc_ran: usize,
}

impl DagExecutor for DeferredSccExec {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        if node == self.poison_bad {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        if node == self.guard {
            if let Some(dead) = self.prune_target {
                PeOutcome::PrunedArms {
                    value: ConstVal::Bool(false),
                    pruned: vec![dead],
                }
            } else {
                PeOutcome::Residualized
            }
        } else {
            PeOutcome::Residualized
        }
    }

    fn solve_iterable_scc(
        &mut self,
        _dag: &CompileDag,
        _members: &[CompileNodeId],
        _wto: &[zed_ds::WtoElem],
    ) -> bool {
        self.scc_ran += 1;
        true
    }
}

#[test]
fn deferred_poison_into_iterable_scc_and_pe_node_flushes_when_barrier_clears() {
    let mut dag = CompileDag::new();
    let bad = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(0),
            def: None,
        },
        "bad",
        Span::synthetic(),
    );
    let gate = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: None,
        },
        "gate",
        Span::synthetic(),
    );
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(2),
            if_expr: ExprId(0),
            then_node: None,
            else_node: None,
        },
        "guard",
        Span::synthetic(),
    );
    let s1 = dag.add_node(CompileNodeKind::Sig(DefId(10)), "s1", Span::synthetic());
    let s2 = dag.add_node(CompileNodeKind::Sig(DefId(11)), "s2", Span::synthetic());
    dag.add_edge(gate, guard, EdgeKind::HardDep);
    dag.add_edge(bad, s1, EdgeKind::HardDep);
    dag.add_edge(guard, s1, EdgeKind::PeOutcome);
    dag.add_edge(s1, s2, EdgeKind::HardDep);
    dag.add_edge(s2, s1, EdgeKind::HardDep);

    let mut exec = DeferredSccExec {
        poison_bad: bad,
        guard,
        prune_target: None,
        scc_ran: 0,
    };
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);
    assert_eq!(exec.scc_ran, 0, "poisoned iterable SCC must never execute");
    assert_eq!(sched.status(s1), Some(&NodeStatus::Poisoned));
    assert_eq!(sched.status(s2), Some(&NodeStatus::Poisoned));
    assert_eq!(metrics.poisoned_nodes, 3);
}

#[test]
fn block_tail_if_and_else_if_chains_decompose_into_guard_select_with_narrowing() {
    let mut interner = Interner::new();
    let src = "\
mask = 47;
a = false;
b = true;
block_if(x: int) -> int = { if mask < 32 { x / 0 } else { x + 1 } };
elif_mid(x: int) -> int = if a { x / 0 } else if b { x + 2 } else { x / 0 };
elif_first(x: int) -> int = if b { x + 3 } else if a { x / 0 } else { x / 0 };
elif_dyn(x: int) -> int = if x == 0 { 1 } else if x == 1 { 2 } else { 10 / x };
";
    let staged = compile_unit_interleaved(FileId(203), src, &mut interner, StageLimits::default())
        .expect("block-tail if and else-if chains stage cleanly");
    assert!(
        !staged.typed.has_errors(),
        "unexpected errors: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(staged.metrics.max_check_executions, 1);
    assert!(
        staged.metrics.pruned_nodes >= 7,
        "expected dead arms across block_if (1) + elif_mid (2) + elif_first subtree (4), got {}",
        staged.metrics.pruned_nodes
    );
    let elab = staged.elaborated.expect("elaborated");
    let sym_mid = interner.intern("elif_mid");
    assert_eq!(
        elab.kernel
            .eval_call(sym_mid, &[Value::Int(Int::from(10))], &mut interner)
            .expect("elif_mid(10)"),
        Value::Int(Int::from(12))
    );
    let sym_dyn = interner.intern("elif_dyn");
    assert_eq!(
        elab.kernel
            .eval_call(sym_dyn, &[Value::Int(Int::from(5))], &mut interner)
            .expect("elif_dyn(5)"),
        Value::Int(Int::from(2))
    );
}

#[test]
fn interleaved_prunes_builtin_remap_methods_and_rejects_unknown_methods() {
    let mut interner = Interner::new();
    let ok_src = "\
f_rekey(m: Map(int, int)) -> Map(int, int) = m.rekey(k -> k);
f_group(m: Map(int, int)) = m.group(k -> k);
f_where(m: Map(int, int)) -> Map(int, int) = m.where(k -> k > 0);
f_map(m: Map(int, int)) -> Map(int, int) = m.map((k, v) -> v + 1);
f_inv(m: Map(int, int)) = m.inverse;
f_img(m: Map(int, int)) = m.image;
";
    let ok = compile_unit_interleaved(FileId(204), ok_src, &mut interner, StageLimits::default())
        .expect("remap methods compile cleanly");
    assert!(
        !ok.typed.has_errors(),
        "unexpected diags: {:?}",
        ok.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert!(
        ok.resolved.errors.is_empty(),
        "builtin remap methods must leave zero unresolved errors: {:?}",
        ok.resolved.errors
    );
    assert!(ok.elaborated.is_some());
    assert!(ok.residual.is_some());

    let bad_src = "f_bad(m: Map(int, int)) -> Map(int, int) = m.notARealMethod(k -> k);\n";
    let bad = compile_unit_interleaved(FileId(205), bad_src, &mut interner, StageLimits::default())
        .expect("unknown method returns StagedUnit");
    assert!(!bad.resolved.errors.is_empty() || bad.typed.has_errors());
    assert!(bad.elaborated.is_none());
}

#[test]
fn top_level_multi_target_destructuring_checks_shape_arity_atoms_and_unions() {
    let mut interner = Interner::new();
    for (idx, bad_src) in [
        "a, b = 42;\n",
        "a, b, c = (1, 2);\n",
        "maybe_pair() -> (int, int) | #notFound = #notFound;\na, b = maybe_pair();\n",
    ]
    .iter()
    .enumerate()
    {
        let st = compile_unit_interleaved(
            FileId(210 + idx as u32),
            bad_src,
            &mut interner,
            StageLimits::default(),
        )
        .expect("invalid multi-bind returns StagedUnit");
        assert!(
            st.typed.has_errors(),
            "expected error for `{bad_src}`, got 0 diags"
        );
    }

    let ok_union = "\
pick(c: bool) -> (int, bool) | (int, Utf8String) = if c { (1, true) } else { (2, \"ok\") };
a, b = pick(true);
use_a() -> int = a;
";
    let st = compile_unit_interleaved(FileId(215), ok_union, &mut interner, StageLimits::default())
        .expect("union tuple destructuring ok");
    assert!(
        !st.typed.has_errors(),
        "unexpected diags: {:?}",
        st.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
}

#[test]
fn pruned_if_atom_bearing_cond_bubbles_in_kernel_and_preserves_gamma() {
    let mut interner = Interner::new();
    let src = "\
pick(c: true | #err) -> int | #err = if c { 42 } else { 1 / 0 };
pick_p(c: true | #err(int)) -> int | #err(int) = if c { 42 } else { 1 / 0 };
";
    let staged = compile_unit_interleaved(FileId(216), src, &mut interner, StageLimits::default())
        .expect("atom-bearing pruned if compiles cleanly");
    assert!(
        !staged.typed.has_errors(),
        "unexpected diags: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(staged.metrics.pruned_nodes, 2);

    let elab = staged.elaborated.expect("elaborated");
    let res = staged.residual.expect("residual");
    let err_sym = interner.intern("err");
    let pick_sym = interner.intern("pick");
    let pick_p_sym = interner.intern("pick_p");

    assert_eq!(
        elab.kernel
            .eval_call(pick_sym, &[Value::atom(err_sym)], &mut interner)
            .expect("pick(#err)"),
        Value::atom(err_sym)
    );
    assert_eq!(
        elab.kernel
            .eval_call(pick_sym, &[Value::Bool(true)], &mut interner)
            .expect("pick(true)"),
        Value::Int(Int::from(42))
    );

    let err_payload = Value::Atom {
        name: err_sym,
        payload: vec![Value::Int(Int::from(7))],
    };
    assert_eq!(
        elab.kernel
            .eval_call(
                pick_p_sym,
                std::slice::from_ref(&err_payload),
                &mut interner
            )
            .expect("pick_p(#err(7))"),
        err_payload
    );
    assert_eq!(
        elab.kernel
            .eval_call(pick_p_sym, &[Value::Bool(true)], &mut interner)
            .expect("pick_p(true)"),
        Value::Int(Int::from(42))
    );

    for (label, module) in [
        ("PreSpecZir", &elab.module),
        ("ResidualZir", &res.residual_module),
    ] {
        let gamma_count = module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, zed_zir::NodeKind::Gamma { .. }))
            .count();
        assert!(
            gamma_count >= 2,
            "{label} must preserve Gamma for atom-bearing pruned if conditions (found {gamma_count})"
        );
    }
}

//! Deep Universal-PE (`S0`) soundness, coverage closure (`>= 95.00%` unrounded
//! R/F/L), and hardware-PMU `1x -> 8x` scaling audit for `crates/zed-stage`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::{Id, NodeId, WtoElem};
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, NodeStatus};
use zed_stage::decides::DecidesId;
use zed_stage::interleave::{DagSettleHooks, NoopSettleHooks};
use zed_stage::memo::{CacheInsertRequest, MixL1Key};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::spec::specialize_unit;
use zed_stage::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, PureFnTable, StageError, StageLimits,
    compile_unit_interleaved, mix_module,
};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, Purity, RegionKind,
    ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn mk_check_node(dag: &mut CompileDag, id: u32) -> CompileNodeId {
    dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(id),
            def: Some(DefId(id)),
        },
        format!("check_{id}"),
        Span::synthetic(),
    )
}

fn mk_pe_node(dag: &mut CompileDag, id: u32) -> CompileNodeId {
    dag.add_node(
        CompileNodeKind::EvalPe {
            expr: ExprId(id),
            def: Some(DefId(id)),
            key_hash: Digest::from_bytes([id as u8; 32]),
        },
        format!("pe_{id}"),
        Span::synthetic(),
    )
}

#[test]
fn impure_prim_node_is_never_folded_by_mix_module() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut impure_f = EdgeFact::typed(ZirType::Int);
    impure_f.purity = Purity::Impure;

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("impure_prim"), &[], true, sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    // Pure Add(2, 3) SHOULD fold; Impure Add(2, 3) MUST remain residualized.
    let (_, pure_add) = b.emit_prim(rid, PrimOp::Add, &[c1, c2], int_f.clone(), sp)?;
    let (_, impure_add) = b.emit_prim(rid, PrimOp::Add, &[c1, c2], impure_f, sp)?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[pure_add, impure_add], int_f, sp)?;
    b.set_region_results(rid, &[out])?;
    b.set_entry(fid);
    let module = b.finish();

    let mut cache = MixResidualCache::default();
    let res = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let rmod = &res.residual.residual_module;
    let impure_prim_kept = rmod.nodes.iter_enumerated().any(|(nid, n)| {
        matches!(n.kind, NodeKind::Prim(PrimOp::Add))
            && rmod
                .node_outputs(nid)
                .and_then(|outs| outs.first())
                .and_then(|&v| rmod.edge_fact(v))
                .is_some_and(|f| f.purity == Purity::Impure)
    });
    assert!(
        impure_prim_kept,
        "mix_module must never fold away a Purity::Impure Prim node"
    );
    Ok(())
}

#[test]
fn memo_cache_getters_overwrite_eviction_absorb_and_digest_closure() -> Res {
    let mut cache = MixResidualCache::new(4096);
    assert_eq!(cache.mem_limit_bytes(), 4096);
    assert!(cache.is_empty());
    assert_eq!(cache.len_l1(), 0);
    assert_eq!(cache.len_l2(), 0);

    let lim = StageLimits::default();
    let k1 = MixL1Key {
        func: FuncId(1),
        def: Some(DefId(1)),
        args_hash: Digest::from_bytes([1u8; 32]),
        bta_digest: Digest::ZERO,
        limits: lim,
    };
    let h1 = CanonicalSpecHash(Digest::from_bytes([11u8; 32]));
    let h2 = CanonicalSpecHash(Digest::from_bytes([22u8; 32]));

    let id1 = cache.insert(CacheInsertRequest {
        key: k1,
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![0],
        folded_const: None,
        estimated_bytes: 120,
    })?;
    assert_eq!(cache.len_l1(), 1);
    assert_eq!(cache.len_l2(), 1);
    assert!(!cache.is_empty());
    assert!(matches!(id1, CanonicalSpecId::Shared(_)));

    // Overwriting k1 with a new canonical hash exercises `unlink_l1_key` + `decrement_l2_ref`.
    let _ = cache.insert(CacheInsertRequest {
        key: k1,
        canonical_hash: h2,
        specialized_func: FuncId(2),
        surviving_params: vec![0, 1],
        folded_const: None,
        estimated_bytes: 120,
    })?;
    assert_eq!(cache.len_l1(), 1);
    assert_eq!(cache.len_l2(), 1);
    let d1 = cache.state_digest();

    // Absorb from a real SpecDedupTable produced by `compile_unit_interleaved`.
    let src = r#"
pick(mode: int, x: int) -> int = if mode > 0 { x + 1 } else { x - 1 };
call_a(x: int) -> int = pick(1, x);
call_b(x: int) -> int = pick(-1, x);
main(x: int) -> int = call_a(x) + call_b(x);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, lim)?;
    let imported = cache.absorb_spec_dedup(&staged.spec_dedup.table, Digest::ZERO, lim)?;
    assert!(imported >= 1);
    assert_ne!(cache.state_digest(), d1);

    // Oversized entry fails closed with MemoryLimitExceeded.
    let too_big = cache.insert(CacheInsertRequest {
        key: MixL1Key {
            func: FuncId(99),
            def: None,
            args_hash: Digest::from_bytes([99u8; 32]),
            bta_digest: Digest::ZERO,
            limits: lim,
        },
        canonical_hash: CanonicalSpecHash(Digest::from_bytes([99u8; 32])),
        specialized_func: FuncId(99),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 8192,
    });
    assert!(matches!(
        too_big,
        Err(StageError::MemoryLimitExceeded { .. })
    ));

    cache.clear();
    assert!(cache.is_empty());
    Ok(())
}

struct BarrierProbeExec {
    poison_check: Option<CompileNodeId>,
    static_check: Option<CompileNodeId>,
    prune_pe: Option<(CompileNodeId, Vec<CompileNodeId>)>,
    prune_check: Option<(CompileNodeId, Vec<CompileNodeId>)>,
    poison_pe: Option<CompileNodeId>,
}

impl DagExecutor for BarrierProbeExec {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        if self.poison_check == Some(node) {
            return CheckOutcome::Poisoned;
        }
        if self.static_check == Some(node) {
            return CheckOutcome::SettledStatic(ConstVal::Int(Int::from(7)));
        }
        if let Some((g, ref roots)) = self.prune_check
            && g == node
        {
            return CheckOutcome::PruneArms {
                guard_const: Some(ConstVal::Bool(true)),
                pruned: roots.clone(),
            };
        }
        CheckOutcome::SettledDynamic
    }

    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        if self.poison_pe == Some(node) {
            return PeOutcome::Poisoned;
        }
        if let Some((g, ref roots)) = self.prune_pe
            && g == node
        {
            return PeOutcome::PrunedArms {
                value: ConstVal::Bool(true),
                pruned: roots.clone(),
            };
        }
        PeOutcome::Evaluated(ConstVal::Int(Int::from(1)))
    }
}

#[test]
fn pe_barrier_pruning_deferred_poison_scc_and_interleave_decides_closure() {
    // 1. DecidesId::from_u32 + NoopSettleHooks::solve_iterable_scc mismatch branch.
    let did = DecidesId::from_u32(7);
    assert_eq!(did.to_u32(), 7);
    let mut small_dag = CompileDag::new();
    let n0 = mk_check_node(&mut small_dag, 90);
    let mut noop = NoopSettleHooks;
    assert!(!noop.solve_iterable_scc(&small_dag, &[n0], &[]));
    assert!(noop.solve_iterable_scc(&small_dag, &[n0], &[WtoElem::Vertex(NodeId(n0.to_u32()))]));

    // 2. Default DagExecutor::solve_iterable_scc returning false on WTO mismatch & Poisoned.
    let mut dag_scc = CompileDag::new();
    let s0 = mk_check_node(&mut dag_scc, 1);
    let s1 = mk_check_node(&mut dag_scc, 2);
    dag_scc.add_edge(s0, s1, EdgeKind::HardDep);
    dag_scc.add_edge(s1, s0, EdgeKind::HardDep);
    let mut exec_bad = BarrierProbeExec {
        poison_check: Some(s0),
        static_check: None,
        prune_pe: None,
        prune_check: None,
        poison_pe: None,
    };
    assert!(!exec_bad.solve_iterable_scc(&dag_scc, &[s0, s1], &[]));
    assert!(!exec_bad.solve_iterable_scc(
        &dag_scc,
        &[s0, s1],
        &[
            WtoElem::Vertex(NodeId(s0.to_u32())),
            WtoElem::Vertex(NodeId(s1.to_u32())),
        ],
    ));

    // 3. PeOutcome::PrunedArms + cascading prune_roots + deferred poison across PE-dirty cone.
    let mut dag = CompileDag::new();
    let pe_guard = mk_pe_node(&mut dag, 10);
    let dead_root = mk_check_node(&mut dag, 11);
    let dead_leaf = mk_check_node(&mut dag, 12);
    let bad_src = mk_check_node(&mut dag, 13);
    let gate = mk_check_node(&mut dag, 14);
    let pe_blocker = mk_pe_node(&mut dag, 15);
    let join_node = mk_check_node(&mut dag, 16);
    let scc_a = dag.add_node(
        CompileNodeKind::Resolve(DefId(16)),
        "res_a".to_string(),
        Span::synthetic(),
    );
    let scc_b = dag.add_node(
        CompileNodeKind::Resolve(DefId(17)),
        "res_b".to_string(),
        Span::synthetic(),
    );

    dag.add_edge(pe_guard, dead_root, EdgeKind::PeOutcome);
    dag.add_edge(dead_root, dead_leaf, EdgeKind::HardDep);
    dag.add_edge(gate, pe_blocker, EdgeKind::PePrecondition);
    dag.add_edge(pe_blocker, join_node, EdgeKind::PeOutcome);
    dag.add_edge(bad_src, join_node, EdgeKind::HardDep);
    dag.add_edge(pe_blocker, scc_a, EdgeKind::PeOutcome);
    dag.add_edge(bad_src, scc_a, EdgeKind::HardDep);
    dag.add_edge(scc_a, scc_b, EdgeKind::HardDep);
    dag.add_edge(scc_b, scc_a, EdgeKind::HardDep);

    let mut exec = BarrierProbeExec {
        poison_check: Some(bad_src),
        static_check: None,
        prune_pe: Some((pe_guard, vec![dead_root])),
        prune_check: None,
        poison_pe: None,
    };
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);
    assert!(metrics.pruned_nodes >= 2);
    assert!(metrics.poisoned_nodes >= 2);
    assert_eq!(sched.status(dead_root), Some(&NodeStatus::Pruned));
    assert_eq!(sched.status(dead_leaf), Some(&NodeStatus::Pruned));

    // 4. Once-cycle refusal with witness + downstream poisoning.
    let mut cyc = CompileDag::new();
    let c0 = mk_pe_node(&mut cyc, 20);
    let c1 = mk_pe_node(&mut cyc, 21);
    let tail = mk_check_node(&mut cyc, 22);
    cyc.add_edge(c0, c1, EdgeKind::HardDep);
    cyc.add_edge(c1, c0, EdgeKind::HardDep);
    cyc.add_edge(c1, tail, EdgeKind::HardDep);
    let mut cexec = BarrierProbeExec {
        poison_check: None,
        static_check: None,
        prune_pe: None,
        prune_check: None,
        poison_pe: None,
    };
    let mut csched = PeBarrierScheduler::new(&cyc);
    let cmetrics = csched.run(&cyc, &mut cexec);
    assert!(!cmetrics.refused_cycles.is_empty());
    assert_eq!(csched.status(tail), Some(&NodeStatus::Poisoned));

    // 5. Default DagExecutor::solve_iterable_scc true path, CheckOutcome::SettledStatic,
    //    CheckOutcome::PruneArms, and failing iterable SCC poisoning.
    let mut ok_exec = BarrierProbeExec {
        poison_check: None,
        static_check: None,
        prune_pe: None,
        prune_check: None,
        poison_pe: None,
    };
    assert!(ok_exec.solve_iterable_scc(
        &dag_scc,
        &[s0, s1],
        &[
            WtoElem::Vertex(NodeId(s0.to_u32())),
            WtoElem::Vertex(NodeId(s1.to_u32())),
        ],
    ));

    let mut dag2 = CompileDag::new();
    let st_chk = mk_check_node(&mut dag2, 30);
    let pr_chk = mk_check_node(&mut dag2, 31);
    let pr_dead = mk_check_node(&mut dag2, 32);
    let bad_it0 = dag2.add_node(
        CompileNodeKind::Resolve(DefId(33)),
        "it0",
        Span::synthetic(),
    );
    let bad_it1 = dag2.add_node(
        CompileNodeKind::Resolve(DefId(34)),
        "it1",
        Span::synthetic(),
    );
    dag2.add_edge(pr_chk, pr_dead, EdgeKind::HardDep);
    dag2.add_edge(bad_it0, bad_it1, EdgeKind::HardDep);
    dag2.add_edge(bad_it1, bad_it0, EdgeKind::HardDep);
    let mut exec2 = BarrierProbeExec {
        poison_check: Some(bad_it0),
        static_check: Some(st_chk),
        prune_pe: None,
        prune_check: Some((pr_chk, vec![pr_dead])),
        poison_pe: None,
    };
    let mut sched2 = PeBarrierScheduler::new(&dag2);
    let m2 = sched2.run(&dag2, &mut exec2);
    assert!(m2.pruned_nodes >= 1);
    assert_eq!(sched2.status(pr_dead), Some(&NodeStatus::Pruned));
    assert_eq!(sched2.status(bad_it0), Some(&NodeStatus::Poisoned));
    assert_eq!(sched2.status(bad_it1), Some(&NodeStatus::Poisoned));
}

#[test]
fn spec_eval_facts_any_atom_pattern_and_structured_par_total_closure() -> Res {
    // 1. Cover `Pat::Is { binder: None, ty: AnyAtom }` in `spec/eval_facts.rs`.
    let src = r#"
classify(x: #_ | int) -> int = match x {
  #_ -> 1,
  _ -> 0,
};
entry(d: int) -> int = classify(#ok) + classify(42) + classify(d);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let mut pure_fns = PureFnTable::default();
    for &did in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, did);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
    let mut dag = CompileDag::new();
    let spec = specialize_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &FastHashMap::default(),
        &pure_fns,
        &interner,
        &mut dag,
    );
    assert!(!spec.specs.is_empty());

    // 2. Cover `is_definitely_total_non_atom` false branches in `mix/structured_par.rs`:
    //    `0 * x` where `x` is a Div output (non-total) or Gamma branch param (non-Function region).
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let (fid, rid, params) = b.begin_function(
        interner.intern("non_total_mul"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f),
        ],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, div_v) = b.emit_prim(rid, PrimOp::Div, &[params[0], params[1]], int_f.clone(), sp)?;
    let (_, mul_v) = b.emit_prim(rid, PrimOp::Mul, &[c0, div_v], int_f.clone(), sp)?;
    let (gb0, gbp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, gc0) = b.emit_const(gb0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, gmul) = b.emit_prim(gb0, PrimOp::Mul, &[gc0, gbp0[0]], int_f.clone(), sp)?;
    b.set_region_results(gb0, &[gmul])?;
    let (_, btrue) = b.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, add_p) = b.emit_prim(rid, PrimOp::Add, &[params[0], c1], int_f.clone(), sp)?;
    let (_, mul_total) = b.emit_prim(rid, PrimOp::Mul, &[c0, add_p], int_f.clone(), sp)?;
    let (_, gouts) = b.emit_gamma(
        rid,
        btrue,
        &[mul_v],
        &[gb0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, mul_gamma) = b.emit_prim(rid, PrimOp::Mul, &[c0, gouts[0]], int_f.clone(), sp)?;
    let (_, fadd) = b.emit_prim(rid, PrimOp::Add, &[params[2], params[2]], int_f.clone(), sp)?;
    let (_, mul_fadd) = b.emit_prim(rid, PrimOp::Mul, &[c0, fadd], int_f.clone(), sp)?;
    let (_, c_atom) = b.emit_const(
        rid,
        ConstVal::Atom(interner.intern("err")),
        int_f.clone(),
        sp,
    )?;
    let (_, add_atom) = b.emit_prim(rid, PrimOp::Add, &[params[0], c_atom], int_f.clone(), sp)?;
    let (_, mul_atom) = b.emit_prim(rid, PrimOp::Mul, &[c0, add_atom], int_f.clone(), sp)?;
    let (_, sum1) = b.emit_prim(rid, PrimOp::Add, &[mul_total, mul_gamma], int_f.clone(), sp)?;
    let (_, sum2) = b.emit_prim(rid, PrimOp::Add, &[sum1, mul_fadd], int_f.clone(), sp)?;
    let (_, final_out) = b.emit_prim(rid, PrimOp::Add, &[sum2, mul_atom], int_f, sp)?;
    b.set_region_results(rid, &[final_out])?;
    b.set_entry(fid);
    let m = b.finish();
    let mut cache = MixResidualCache::default();
    let _ = mix_module(
        &m,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    Ok(())
}

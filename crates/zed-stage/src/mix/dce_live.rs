//! Strictly iterative `O(V + E)` pure-leaf liveness analysis for post-`mix`
//! residual [`ZirModule`] compaction (`R7-01/mix-eval`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{Node, NodeId, NodeKind, PrimOp, Purity, ValueId, ValueOrigin, ZirModule};

/// Computes the per-node liveness bitmap keeping every side-effecting,
/// structured, or potentially trapping node plus all transitive SSA inputs of
/// live nodes and region results.
pub(crate) fn compute_live_nodes(module: &ZirModule) -> Vec<bool> {
    let mut live = vec![false; module.nodes.len()];
    let mut work: Vec<ValueId> = Vec::new();

    for (_, reg) in module.regions.iter_enumerated() {
        work.extend_from_slice(&reg.results);
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if !is_eliminable_pure_node(module, nid, node) {
            live[nid.index()] = true;
            work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
        }
    }
    while let Some(vid) = work.pop() {
        if let Some(def) = module.values.get(vid)
            && let ValueOrigin::NodeOutput { node, .. } = def.origin
            && !live[node.index()]
        {
            live[node.index()] = true;
            work.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
        }
    }
    live
}

fn is_eliminable_pure_node(module: &ZirModule, nid: NodeId, node: &Node) -> bool {
    let all_pure = module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    });
    if !all_pure {
        return false;
    }
    match node.kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Neg
                | PrimOp::And
                | PrimOp::Or
                | PrimOp::Not
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
        ),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParBoolOp, RegionId, RegionKind,
        ValueId, ZirModule, ZirType,
    };

    use crate::StageLimits;
    use crate::mix::eval_zir::{ZirEvalStop, eval_zir_func_metered};
    use crate::mix::local_hash::hash_specialized_body;

    fn build_const_par_bool(
        op: ParBoolOp,
        full_scan: bool,
        vals: &[ConstVal],
        interner: &mut Interner,
    ) -> (ZirModule, FuncId, RegionId) {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let rf = b.begin_function(interner.intern("pb"), &[], true, sp);
        assert!(rf.is_ok());
        let (fid, rid, _) = rf.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let rdead = b.emit_const(
            rid,
            ConstVal::Int(Int::from(99)),
            EdgeFact::typed(ZirType::Int),
            sp,
        );
        assert!(rdead.is_ok());
        let mut brs = Vec::new();
        for v in vals {
            let rbr = b.create_region(RegionKind::ParBoolBranch, &[]);
            assert!(rbr.is_ok());
            let (br, _) = rbr.unwrap_or((RegionId(0), Vec::new()));
            let f = match v {
                ConstVal::Bool(_) => EdgeFact::typed(ZirType::Bool),
                ConstVal::Atom(s) => EdgeFact::typed(ZirType::Atom(Some(*s))),
                _ => EdgeFact::typed(ZirType::Int),
            };
            let rc = b.emit_const(br, v.clone(), f, sp);
            assert!(rc.is_ok());
            assert!(
                b.set_region_results(br, &[rc.unwrap_or((NodeId(0), ValueId(0))).1])
                    .is_ok()
            );
            brs.push(br);
        }
        let rp = b.emit_par_bool(
            rid,
            op,
            full_scan,
            &[],
            &brs,
            EdgeFact::typed(ZirType::Bool),
            sp,
        );
        assert!(rp.is_ok());
        assert!(
            b.set_region_results(rid, &[rp.unwrap_or((NodeId(0), ValueId(0))).1])
                .is_ok()
        );
        (b.finish(), fid, rid)
    }

    #[test]
    fn par_bool_eval_zir_and_local_hash_full_semantics() {
        let mut interner = Interner::new();
        let a1 = interner.intern("a1");
        let a2 = interner.intern("a2");
        let def = StageLimits::default();

        // Short-circuit absorbing Bool (`And` false, `Or` true) + non-absorbing multi-branch.
        let (m1, f1, r1) = build_const_par_bool(
            ParBoolOp::And,
            false,
            &[ConstVal::Bool(false), ConstVal::Int(Int::from(1))],
            &mut interner,
        );
        assert_eq!(
            eval_zir_func_metered(&m1, f1, &[], &mut interner, def),
            Ok(ConstVal::Bool(false))
        );
        assert_ne!(
            hash_specialized_body(&m1, f1, r1, zed_hash::Digest::ZERO, &[], &interner).0,
            zed_hash::Digest::ZERO
        );

        let (m2, f2, _) = build_const_par_bool(
            ParBoolOp::Or,
            false,
            &[ConstVal::Bool(false), ConstVal::Bool(true)],
            &mut interner,
        );
        assert_eq!(
            eval_zir_func_metered(&m2, f2, &[], &mut interner, def),
            Ok(ConstVal::Bool(true))
        );

        // Short-circuit Atom vs full_scan first-atom preservation + non-Bool fail-closed.
        let (m3, f3, _) = build_const_par_bool(
            ParBoolOp::And,
            false,
            &[ConstVal::Atom(a1), ConstVal::Atom(a2)],
            &mut interner,
        );
        assert_eq!(
            eval_zir_func_metered(&m3, f3, &[], &mut interner, def),
            Ok(ConstVal::Atom(a1))
        );

        let (m4, f4, _) = build_const_par_bool(
            ParBoolOp::And,
            true,
            &[
                ConstVal::Bool(false),
                ConstVal::Atom(a1),
                ConstVal::Atom(a2),
            ],
            &mut interner,
        );
        assert_eq!(
            eval_zir_func_metered(&m4, f4, &[], &mut interner, def),
            Ok(ConstVal::Atom(a1))
        );

        let (m5, f5, _) = build_const_par_bool(
            ParBoolOp::Or,
            true,
            &[ConstVal::Bool(true), ConstVal::Int(Int::from(7))],
            &mut interner,
        );
        assert_eq!(
            eval_zir_func_metered(&m5, f5, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );

        let (m6, f6, _) = build_const_par_bool(ParBoolOp::And, false, &[], &mut interner);
        assert_eq!(
            eval_zir_func_metered(&m6, f6, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
    }

    #[test]
    fn par_bool_dce_compaction_preserves_semantics() {
        let mut interner = Interner::new();
        let def = StageLimits::default();
        let (m, f, _) = build_const_par_bool(
            ParBoolOp::And,
            true,
            &[ConstVal::Bool(true), ConstVal::Bool(true)],
            &mut interner,
        );
        let orig_nodes = m.nodes.len();
        let res = crate::mix::dce::compact_dead_pure_nodes(m);
        assert!(res.is_ok());
        let fallback = ZirModule::new();
        let compacted = res.unwrap_or(fallback);
        assert!(compacted.nodes.len() < orig_nodes);
        assert_eq!(
            eval_zir_func_metered(&compacted, f, &[], &mut interner, def),
            Ok(ConstVal::Bool(true))
        );
    }

    fn add_par_fork_dce(
        b: &mut ModuleBuilder,
        body: RegionId,
        fm: zed_zir::ForkMode,
        g_opt: Option<ValueId>,
        x: ValueId,
    ) -> ValueId {
        use zed_zir::{JoinMode, ParForkEmitSpec, ParamSpec, WorkQuantum};
        let sp = Span::synthetic();
        let ps = [ParamSpec::typed(None, ZirType::Int)];
        let (b0, p0) = b
            .create_region(RegionKind::ParForkBranch, &ps)
            .unwrap_or((RegionId(0), Vec::new()));
        let _ = b.set_region_results(b0, &[p0[0]]);
        let (b1, p1) = b
            .create_region(RegionKind::ParForkBranch, &ps)
            .unwrap_or((RegionId(0), Vec::new()));
        let _ = b.set_region_results(b1, &[p1[0]]);
        let (_, outs) = b
            .emit_par_fork(
                body,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: fm,
                    spec_arm_mask: 0,
                    guard: g_opt,
                    forwarded_inputs: &[x],
                    branches: &[b0, b1],
                    branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
                    out_facts: &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp,
            )
            .unwrap_or((NodeId(0), Vec::new()));
        outs[0]
    }

    fn build_par_fork_dag_dce_module(interner: &mut Interner, guarded: bool) -> ZirModule {
        use zed_zir::{
            DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, ForkMode, ParamSpec,
            WorkQuantum,
        };
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) = b
            .begin_function(
                interner.intern("pf_dag_dce"),
                &[
                    ParamSpec::typed(None, ZirType::Int),
                    ParamSpec::typed(None, ZirType::Bool),
                ],
                true,
                sp,
            )
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        b.set_entry(fid);
        let _ = b.emit_const(
            body,
            ConstVal::Int(Int::from(1234)),
            EdgeFact::typed(ZirType::Int),
            sp,
        );
        let fm = if guarded {
            ForkMode::Guarded
        } else {
            ForkMode::Always
        };
        let g_opt = guarded.then_some(ps[1]);
        let pf0 = add_par_fork_dce(&mut b, body, fm, g_opt, ps[0]);
        let pi = [ParamSpec::typed(None, ZirType::Int)];
        let (c0, c0p) = b
            .create_region(RegionKind::DagChunk, &pi)
            .unwrap_or((RegionId(0), Vec::new()));
        let _ = b.set_region_results(c0, &[c0p[0]]);
        let (c1, c1p) = b
            .create_region(RegionKind::DagChunk, &pi)
            .unwrap_or((RegionId(0), Vec::new()));
        let _ = b.set_region_results(c1, &[c1p[0]]);
        let (_, dag_outs) = b
            .emit_dag_schedule(
                body,
                DagScheduleEmitSpec {
                    fork_mode: fm,
                    guard: g_opt,
                    outer_inputs: &[pf0],
                    chunks: vec![
                        DagChunkMeta {
                            region: c0,
                            quantum: WorkQuantum::constant(40, 60, 0),
                            heft_rank: 20,
                            lpt_rank: 20,
                            heft_lane: 0,
                            input_sources: vec![DagInputSource::OuterInput(0)],
                            result_count: 1,
                        },
                        DagChunkMeta {
                            region: c1,
                            quantum: WorkQuantum::constant(40, 60, 0),
                            heft_rank: 10,
                            lpt_rank: 10,
                            heft_lane: 1,
                            input_sources: vec![DagInputSource::ChunkOutput {
                                chunk: 0,
                                result_idx: 0,
                            }],
                            result_count: 1,
                        },
                    ],
                    edges: vec![DagChunkEdge {
                        from_chunk: 0,
                        to_chunk: 1,
                    }],
                    output_sources: vec![(1, 0)],
                    out_facts: &[EdgeFact::typed(ZirType::Int)],
                },
                sp,
            )
            .unwrap_or((NodeId(0), Vec::new()));
        let _ = b.set_region_results(body, &dag_outs);
        b.finish()
    }

    #[test]
    fn par_fork_and_dag_dce_compaction_preserves_plans() {
        let mut interner = Interner::new();
        for guarded in [false, true] {
            let m = build_par_fork_dag_dce_module(&mut interner, guarded);
            assert!(zed_zir::validate_module(&m).is_ok());
            let orig_nodes = m.nodes.len();
            let compacted =
                crate::mix::dce::compact_dead_pure_nodes(m).unwrap_or_else(|_| ZirModule::new());
            assert!(zed_zir::validate_module(&compacted).is_ok());
            assert!(compacted.nodes.len() < orig_nodes);
            assert_eq!(compacted.par_fork_plans.len(), 1);
            assert_eq!(compacted.dag_schedules.len(), 1);
            assert_eq!(compacted.par_fork_plans[0].guard.is_some(), guarded);
        }
    }
}

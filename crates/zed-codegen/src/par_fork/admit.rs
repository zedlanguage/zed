//! Compile-time fork admission for `ParFork` / `DagSchedule` under the active
//! [`ParLowering`] policy (GitHub Issue #6 minimum parallel work quantum).
//!
//! A fork is lowered onto the scheduler only when the work that can leave the
//! critical lane — the summed per-lane work upper bounds minus the heaviest
//! lane — reaches the calibrated `min_fork_us` quantum. Proven-smaller forks
//! and every fork on `SchedulerModel::SerialCooperative` targets lower inline
//! with zero thunks, zero environment packing, and zero runtime calls.
//!
//! # Equal-output crossover proof
//!
//! Inline and scheduled lowering evaluate the same pure branch regions with the
//! same forwarded inputs: `JoinMode::All` materializes every lane result at its
//! fixed lane index, and the short-circuit / speculative join modes resolve to
//! the language-defined deterministic value. This is the same equivalence that
//! `ForkMode::Guarded` (runtime switch) and `@fuel` lowering (always inline)
//! already rely on, so admission never changes any result or diagnostic.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ForkMode, JoinMode, NodeId, NodeKind, ParForkPlan, WorkQuantum, ZirModule};

use crate::strategy::{ParLowering, TargetSpec};

/// Returns `true` iff a fork whose lanes carry `quanta` should be lowered onto
/// the parallel scheduler under `policy`.
///
/// Forks without a calibrated plan (`quanta` empty) or with any super-constant
/// lane keep their declared mode, since no sub-quantum bound is proven.
#[must_use]
pub(crate) fn admits_parallel<'a>(
    policy: ParLowering,
    quanta: impl IntoIterator<Item = &'a WorkQuantum>,
) -> bool {
    let min_fork_us = match policy {
        ParLowering::SerialInline => return false,
        ParLowering::Scheduled { min_fork_us } => u64::from(min_fork_us),
    };
    let mut total = 0u64;
    let mut heaviest = 0u64;
    let mut lanes = 0usize;
    for q in quanta {
        if q.super_constant {
            return true;
        }
        let ub = u64::from(q.work_ub_us);
        total = total.saturating_add(ub);
        heaviest = heaviest.max(ub);
        lanes += 1;
    }
    lanes == 0 || total - heaviest >= min_fork_us
}

/// Returns `true` iff the `ParFork`/`DagSchedule` at `nid` lowers onto the
/// parallel scheduler under `policy` (declared `Always`/`Guarded` mode and a
/// non-sub-quantum calibrated plan).
pub(crate) fn admit_par_node(
    zir: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    policy: ParLowering,
    plans: &FastHashMap<NodeId, &ParForkPlan>,
) -> bool {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            ..
        } => {
            let plan = plans.get(&nid).copied();
            if matches!(join_mode, JoinMode::SpeculativeSelect)
                && plan.is_some_and(|p| p.cryptosafe)
            {
                return false;
            }
            admits_parallel(policy, plan.map_or(&[][..], |p| p.branch_quanta.as_slice()))
        }
        NodeKind::DagSchedule {
            fork_mode: ForkMode::Always | ForkMode::Guarded,
            schedule_idx,
            ..
        } => admits_parallel(
            policy,
            zir.dag_schedule_plan(schedule_idx)
                .map_or(&[][..], |p| p.chunks.as_slice())
                .iter()
                .map(|c| &c.quantum),
        ),
        _ => false,
    }
}

/// Returns `(declared, admitted)` fork counts for `zir` under `spec`, exposing
/// the compile-time minimum-quantum admission decision for audits and tests.
#[must_use]
pub fn count_admitted_par_forks(zir: &ZirModule, spec: &TargetSpec) -> (usize, usize) {
    let policy = spec.par_lowering();
    let mut plans: FastHashMap<NodeId, &ParForkPlan> = FastHashMap::default();
    for p in &zir.par_fork_plans {
        plans.insert(p.node, p);
    }
    let mut declared = 0usize;
    let mut admitted = 0usize;
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            NodeKind::ParFork {
                fork_mode: ForkMode::Always | ForkMode::Guarded,
                ..
            } | NodeKind::DagSchedule {
                fork_mode: ForkMode::Always | ForkMode::Guarded,
                ..
            }
        ) {
            declared += 1;
            admitted += usize::from(admit_par_node(zir, nid, node.kind, policy, &plans));
        }
    }
    (declared, admitted)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SCHED: ParLowering = ParLowering::Scheduled { min_fork_us: 30 };

    #[test]
    fn quantum_admission_inlines_proven_small_forks_only() {
        let small = WorkQuantum::constant(1, 5, 0);
        let big = WorkQuantum::constant(40, 50, 0);
        assert!(!admits_parallel(SCHED, &[small, small]));
        assert!(!admits_parallel(SCHED, &[big, small]));
        assert!(admits_parallel(SCHED, &[big, big]));
        assert!(admits_parallel(SCHED, &[small; 7]));
        assert!(!admits_parallel(SCHED, &[small; 6]));
        assert!(admits_parallel(SCHED, &[]));
        let grows = WorkQuantum {
            super_constant: true,
            ..small
        };
        assert!(admits_parallel(SCHED, &[grows, small]));
        assert!(!admits_parallel(ParLowering::SerialInline, &[big, big]));
        assert!(!admits_parallel(ParLowering::SerialInline, &[]));
    }

    #[test]
    fn count_admitted_par_forks_counts_par_fork_and_dag_schedule() {
        use zed_zir::{DagChunkMeta, DagSchedulePlan, IdSpan, Node, RegionId};

        let mut zir = ZirModule::new();
        let pf_nid = zir.nodes.push(Node {
            kind: NodeKind::ParFork {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                branches: IdSpan::EMPTY,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
            region: RegionId(0),
        });
        zir.par_fork_plans.push(ParForkPlan {
            node: pf_nid,
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 2],
            guard: None,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        });
        let ds_nid = zir.nodes.push(Node {
            kind: NodeKind::DagSchedule {
                fork_mode: ForkMode::Guarded,
                schedule_idx: 0,
                chunks: IdSpan::EMPTY,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
            region: RegionId(0),
        });
        zir.dag_schedules.push(DagSchedulePlan {
            node: ds_nid,
            fork_mode: ForkMode::Guarded,
            chunks: vec![
                DagChunkMeta {
                    region: RegionId(0),
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 0,
                    lpt_rank: 0,
                    heft_lane: 0,
                    input_sources: vec![],
                    result_count: 0,
                },
                DagChunkMeta {
                    region: RegionId(0),
                    quantum: WorkQuantum::constant(40, 50, 0),
                    heft_rank: 0,
                    lpt_rank: 0,
                    heft_lane: 1,
                    input_sources: vec![],
                    result_count: 0,
                },
            ],
            edges: vec![],
            output_sources: vec![],
        });
        let host = TargetSpec::default();
        assert_eq!(count_admitted_par_forks(&zir, &host), (2, 2));
        assert_eq!(count_admitted_par_forks(&zir, &host.single_core()), (2, 0));
        // Fail-closed @cryptosafe SpeculativeSelect must downgrade to sequential inline.
        let cs_nid = zir.nodes.push(Node {
            kind: NodeKind::ParFork {
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0b11,
                branches: IdSpan::EMPTY,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
            region: RegionId(0),
        });
        zir.par_fork_plans.push(ParForkPlan {
            node: cs_nid,
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 3],
            guard: None,
            spec_mem_headroom_pct: 25,
            cryptosafe: true,
        });
        assert_eq!(count_admitted_par_forks(&zir, &host), (3, 2));
    }

    #[test]
    fn par_fork_inline_err_and_outer_capture_coverage() {
        use crate::{AtomTable, JitConfig, JitModule, OptLevel};
        use zed_intern::Interner;
        use zed_num::Int;
        use zed_rt::{OwnedWord, RtContext, builtin_atom};
        use zed_span::Span;
        use zed_zir::{
            ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ModuleBuilder,
            ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
        };
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let sp = Span::synthetic();
        let (i_f, u_f) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Unknown),
        );
        let (big_q, small_q) = (
            WorkQuantum::constant(80, 100, 0),
            WorkQuantum::constant(1, 1, 0),
        );
        fn mk_pf<'a>(
            modes: (JoinMode, ForkMode),
            mask: u32,
            guard: Option<zed_zir::ValueId>,
            fwd: &'a [zed_zir::ValueId],
            brs: &'a [zed_zir::RegionId],
            outs: &'a [EdgeFact],
            q: WorkQuantum,
        ) -> ParForkEmitSpec<'a> {
            ParForkEmitSpec {
                join_mode: modes.0,
                fork_mode: modes.1,
                spec_arm_mask: mask,
                guard,
                forwarded_inputs: fwd,
                branches: brs,
                out_facts: outs,
                branch_quanta: vec![q; brs.len()],
                cryptosafe: false,
                spec_mem_headroom_pct: 25,
            }
        }
        let mut b = ModuleBuilder::new();
        let fn_ps = [ParamSpec::new(i_f.clone()), ParamSpec::new(u_f.clone())];
        let (fid, reg, ps) = b
            .begin_function(interner.intern("pf_cov"), &fn_ps, true, sp)
            .expect("fn");
        b.set_entry(fid);
        let (x_v, u_v) = (ps[0], ps[1]);
        let (p0, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("p0");
        let (_, r0) = b
            .emit_prim(p0, PrimOp::Add, &[x_v, x_v], i_f.clone(), sp)
            .expect("r0");
        b.set_region_results(p0, &[r0]).expect("rr0");
        let (p1, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("p1");
        let (_, c1) = b
            .emit_const(p1, ConstVal::Int(Int::from(1)), i_f.clone(), sp)
            .expect("c1");
        let (_, r1) = b
            .emit_prim(p1, PrimOp::Add, &[x_v, c1], i_f.clone(), sp)
            .expect("r1");
        b.set_region_results(p1, &[r1]).expect("rr1");
        let pair_i = [i_f.clone(), i_f.clone()];
        let (_, outs) = b
            .emit_par_fork(
                reg,
                mk_pf(
                    (JoinMode::All, ForkMode::Always),
                    0,
                    None,
                    &[],
                    &[p0, p1],
                    &pair_i,
                    big_q,
                ),
                sp,
            )
            .expect("pf");
        let (e0, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("e0");
        let (_, ev0) = b
            .emit_const(e0, ConstVal::Str("ok".into()), u_f.clone(), sp)
            .expect("ev0");
        b.set_region_results(e0, &[ev0]).expect("re0");
        let (e1, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("e1");
        let (_, ev1) = b
            .emit_const(e1, ConstVal::Atom(interner.intern("err")), u_f.clone(), sp)
            .expect("ev1");
        b.set_region_results(e1, &[ev1]).expect("re1");
        let pair_u = [u_f.clone(), u_f.clone()];
        let _ = b
            .emit_par_fork(
                reg,
                mk_pf(
                    (JoinMode::All, ForkMode::Always),
                    0,
                    None,
                    &[],
                    &[e0, e1],
                    &pair_u,
                    small_q,
                ),
                sp,
            )
            .expect("epf");
        let (bb0, bp0) = b
            .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(u_f.clone())])
            .expect("bb0");
        b.set_region_results(bb0, &[bp0[0]]).expect("rbb0");
        let (bb1, bp1) = b
            .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(u_f.clone())])
            .expect("bb1");
        b.set_region_results(bb1, &[bp1[0]]).expect("rbb1");
        let _ = b
            .emit_par_fork(
                reg,
                mk_pf(
                    (JoinMode::CancelOnFalse, ForkMode::Always),
                    0,
                    None,
                    &[u_v],
                    &[bb0, bb1],
                    std::slice::from_ref(&u_f),
                    small_q,
                ),
                sp,
            )
            .expect("bpf");
        let (d0, dp0) = b
            .create_region(RegionKind::DagChunk, &[ParamSpec::new(i_f.clone())])
            .expect("d0");
        let (_, dr0) = b
            .emit_prim(d0, PrimOp::Add, &[dp0[0], x_v], i_f.clone(), sp)
            .expect("dr0");
        b.set_region_results(d0, &[dr0]).expect("rd0");
        let (d1, dp1) = b
            .create_region(RegionKind::DagChunk, &[ParamSpec::new(i_f.clone())])
            .expect("d1");
        let (_, dr1) = b
            .emit_prim(d1, PrimOp::Add, &[dp1[0], x_v], i_f.clone(), sp)
            .expect("dr1");
        b.set_region_results(d1, &[dr1]).expect("rd1");
        let mk_c = |region, inp| DagChunkMeta {
            region,
            quantum: big_q,
            heft_rank: 1,
            lpt_rank: 1,
            heft_lane: 0,
            input_sources: vec![inp],
            result_count: 1,
        };
        let dag_spec = DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[outs[0], outs[1]],
            chunks: vec![
                mk_c(d0, DagInputSource::OuterInput(0)),
                mk_c(d1, DagInputSource::OuterInput(1)),
            ],
            edges: vec![],
            output_sources: vec![(0, 0)],
            out_facts: std::slice::from_ref(&i_f),
        };
        let _ = b.emit_dag_schedule(reg, dag_spec, sp).expect("dag");
        let (sc, _) = b.create_region(RegionKind::ParForkBranch, &[]).expect("sc");
        let (_, scv) = b
            .emit_const(sc, ConstVal::Str("no".into()), u_f.clone(), sp)
            .expect("scv");
        b.set_region_results(sc, &[scv]).expect("rsc");
        let (sa0, _) = b
            .create_region(RegionKind::ParForkBranch, &[])
            .expect("sa0");
        let (_, sv0) = b
            .emit_const(sa0, ConstVal::Int(Int::from(1)), u_f.clone(), sp)
            .expect("sv0");
        b.set_region_results(sa0, &[sv0]).expect("rsa0");
        let (sa1, _) = b
            .create_region(RegionKind::ParForkBranch, &[])
            .expect("sa1");
        let (_, sv1) = b
            .emit_const(sa1, ConstVal::Int(Int::from(2)), u_f.clone(), sp)
            .expect("sv1");
        b.set_region_results(sa1, &[sv1]).expect("rsa1");
        let (_, so) = b
            .emit_par_fork(
                reg,
                mk_pf(
                    (JoinMode::SpeculativeSelect, ForkMode::Guarded),
                    0b11,
                    Some(u_v),
                    &[],
                    &[sc, sa0, sa1],
                    std::slice::from_ref(&u_f),
                    big_q,
                ),
                sp,
            )
            .expect("spec");
        b.set_region_results(reg, &[so[0]]).expect("r");
        let zir = b.finish();
        let rc = plan_module_rc(&zir).expect("rc");
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
        )
        .expect("jit");
        let mut rt = RtContext::new(256 * 1024);
        let w = jit
            .call_func_owned(fid, &mut rt, &[&OwnedWord::int(5), &OwnedWord::bool(true)])
            .expect("call");
        assert_eq!(w.as_raw_word().as_atom(), Some(builtin_atom::TYPE_MISMATCH));
        assert_eq!(rt.heap.live_objects(), 0);
    }
}

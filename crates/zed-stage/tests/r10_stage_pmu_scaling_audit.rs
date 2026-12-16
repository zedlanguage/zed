//! Hardware-PMU `1x -> 8x` scaling & fail-closed negative controls for
//! `MixResidualCache` and `PeBarrierScheduler` in `crates/zed-stage`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::memo::{CacheInsertRequest, MixL1Key};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::spec_dedup::CanonicalSpecHash;
use zed_stage::{MixResidualCache, StageLimits};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{ConstVal, FuncId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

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
fn pmu_scaling_memo_cache_and_pe_barrier_plus_negative_controls() -> Res {
    // 1. MixResidualCache O(1) L1 lookup (ExpectZero, Sublinear <= 1.5x).
    let rep_lookup = check_scaling(
        "stage_audit_memo_l1_lookup_o1",
        512,
        3,
        |n| {
            let mut cache = MixResidualCache::new(n * 1024 + 4096);
            let lim = StageLimits::default();
            let mut keys = Vec::with_capacity(n);
            for i in 0..n {
                let mut kb = [0u8; 32];
                kb[..8].copy_from_slice(&(i as u64).to_le_bytes());
                let key = MixL1Key {
                    func: FuncId(i as u32),
                    def: None,
                    args_hash: Digest::from_bytes(kb),
                    bta_digest: Digest::ZERO,
                    limits: lim,
                };
                let _ = cache.insert(CacheInsertRequest {
                    key,
                    canonical_hash: CanonicalSpecHash(Digest::from_bytes(kb)),
                    specialized_func: FuncId(i as u32),
                    surviving_params: vec![0],
                    folded_const: None,
                    estimated_bytes: 64,
                });
                keys.push(key);
            }
            (cache, keys)
        },
        |(cache, keys)| {
            let mut hits = 0usize;
            for idx in 0..64 {
                let k = &keys[(idx * 7) % keys.len()];
                if cache.peek_l1(k).is_some() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    rep_lookup.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_lookup.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. PeBarrierScheduler O(n) linear DAG scaling (MustAllocate, Linear >= 5.0x).
    let rep_dag = check_scaling(
        "stage_audit_pe_barrier_linear_chain",
        256,
        3,
        |n| {
            let mut dag = CompileDag::new();
            let mut prev = mk_pe_node(&mut dag, 0);
            for i in 1..n {
                let cur = mk_check_node(&mut dag, i as u32);
                dag.add_edge(prev, cur, EdgeKind::HardDep);
                prev = cur;
            }
            dag
        },
        |dag| {
            let mut exec = BarrierProbeExec {
                poison_check: None,
                static_check: None,
                prune_pe: None,
                prune_check: None,
                poison_pe: None,
            };
            let mut sched = PeBarrierScheduler::new(dag);
            black_box(sched.run(dag, &mut exec).max_check_executions)
        },
    )?;
    rep_dag.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep_dag.assert_bytes(BytesExpectation::MustAllocate)?;

    // 3. Fail-closed negative controls.
    let neg_quad = check_scaling(
        "stage_audit_neg_quadratic",
        96,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_dag.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

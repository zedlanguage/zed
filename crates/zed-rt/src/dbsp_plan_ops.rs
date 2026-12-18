//! Per-node runtime state and node evaluators of the long-lived multi-output DBSP
//! plan handle (`ZedPL/zedc#7`): staged `AltNeu` old/new roots whose commit is a pure
//! move, incremental distinct, epoch rings for delays and sliding windows, and staged
//! mutable-edge nested reachability (`ZedPL/zedc#8`).

#![forbid(unsafe_code)]

use crate::dbsp::{
    DbspError, FixConfig, FixTerminationWitness, MutableReach, ReachPrepared, WaveStamp, ZDelay,
};
use crate::dbsp_plan::{JoinProjection, PlanNode, PlanOp};
use crate::zset::{ZArrangement, ZBatch, ZEntry};

pub(crate) type Batch = ZBatch<i64, i64>;
type Arr = ZArrangement<i64, i64>;

/// Committed root plus optional staged successor (`AltNeu` old/new pair whose
/// commit is a pure move).
pub(crate) struct Staged {
    pub(crate) committed: Arr,
    pub(crate) staged: Option<Arr>,
}

impl Staged {
    pub(crate) const fn new() -> Self {
        Self {
            committed: ZArrangement::new(),
            staged: None,
        }
    }

    /// Current-wave view `R^{new}` (staged if present, else committed).
    pub(crate) fn current(&self) -> &Arr {
        self.staged.as_ref().unwrap_or(&self.committed)
    }

    pub(crate) fn stage_integrate(&mut self, delta: &Batch) -> Result<(), DbspError> {
        if delta.is_empty() {
            return Ok(());
        }
        let mut next = self.current().share()?;
        next.integrate(delta)?;
        self.staged = Some(next);
        Ok(())
    }

    pub(crate) fn commit(&mut self) {
        if let Some(next) = self.staged.take() {
            self.committed = next;
        }
    }
}

/// Per-node runtime state.
pub(crate) enum NodeState {
    Stateless,
    Distinct(Staged),
    Ring {
        ring: ZDelay<i64, i64>,
        pending: Batch,
    },
    Reach(Box<ReachState>),
}

/// Boxed nested-reach operator state (allocated once at instantiation).
pub(crate) struct ReachState {
    pub(crate) reach: MutableReach<i64, i64>,
    pub(crate) staged: Option<ReachPrepared<i64, i64>>,
}

impl NodeState {
    pub(crate) fn commit(&mut self) {
        match self {
            Self::Stateless => {}
            Self::Distinct(s) => s.commit(),
            Self::Ring { ring, pending } => {
                let _expired = ring.step(std::mem::take(pending));
            }
            Self::Reach(state) => {
                if let Some(prepared) = state.staged.take() {
                    let _outcome = state.reach.commit(prepared);
                }
            }
        }
    }

    pub(crate) fn rollback(&mut self) {
        match self {
            Self::Stateless => {}
            Self::Distinct(s) => s.staged = None,
            Self::Ring { pending, .. } => *pending = ZBatch::empty(),
            Self::Reach(state) => state.staged = None,
        }
    }
}

/// Fresh empty runtime state for operator `op`.
pub(crate) fn node_init(op: PlanOp) -> Result<NodeState, DbspError> {
    Ok(match op {
        PlanOp::Distinct { .. } => NodeState::Distinct(Staged::new()),
        PlanOp::Delay { depth: n, .. } | PlanOp::WaveWindow { width: n, .. } => NodeState::Ring {
            ring: ZDelay::new(n)?,
            pending: ZBatch::empty(),
        },
        PlanOp::NestedReach { max_steps, .. } => {
            let witness = FixTerminationWitness::ExplicitFuel { fuel: max_steps };
            let cfg = FixConfig::with_witness(max_steps, witness)?;
            NodeState::Reach(Box::new(ReachState {
                reach: MutableReach::new(&ZBatch::empty(), cfg)?,
                staged: None,
            }))
        }
        PlanOp::Input { .. }
        | PlanOp::Map { .. }
        | PlanOp::Filter { .. }
        | PlanOp::Add { .. }
        | PlanOp::Negate { .. }
        | PlanOp::Join { .. } => NodeState::Stateless,
    })
}

impl NodeState {
    /// Appends this node's committed state to `batches` / `depths` (diagnostics).
    pub(crate) fn snapshot_into(&self, batches: &mut Vec<Batch>, depths: &mut Vec<usize>) {
        match self {
            Self::Stateless => {}
            Self::Distinct(s) => batches.push(s.committed.to_batch()),
            Self::Ring { ring, .. } => batches.extend(ring.slots_oldest_first()),
            Self::Reach(state) => {
                batches.push(state.reach.edges().to_batch());
                batches.push(state.reach.runner().state().to_batch());
                depths.push(state.reach.runner().trace_depth());
            }
        }
    }
}

fn invalid_state() -> DbspError {
    DbspError::InvalidPlan {
        reason: "plan node state does not match its operator",
    }
}

fn project_rows(rows: Batch2, proj: JoinProjection, out: &mut Vec<ZEntry<i64, i64>>) {
    out.reserve(rows.len());
    for e in rows.into_entries() {
        let (l, r) = e.val;
        out.push(ZEntry::new(
            proj.key.pick(e.key, l, r),
            proj.val.pick(e.key, l, r),
            e.weight,
        ));
    }
}

type Batch2 = ZBatch<i64, (i64, i64)>;

pub(crate) fn join_delta(
    arrangements: &[Option<Staged>],
    prev: &[Batch],
    left: PlanNode,
    right: PlanNode,
    proj: JoinProjection,
) -> Result<Batch, DbspError> {
    let (dl, dr) = (&prev[left.index()], &prev[right.index()]);
    if dl.is_empty() && dr.is_empty() {
        return Ok(ZBatch::empty());
    }
    let (Some(la), Some(ra)) = (&arrangements[left.index()], &arrangements[right.index()]) else {
        return Err(invalid_state());
    };
    let mut rows = Vec::new();
    if !dl.is_empty() {
        project_rows(ra.committed.stream_join(dl)?, proj, &mut rows);
    }
    if !dr.is_empty() {
        project_rows(la.current().stream_join_right(dr)?, proj, &mut rows);
    }
    if rows.is_empty() {
        return Ok(ZBatch::empty());
    }
    Ok(ZBatch::from_unsorted(rows)?)
}

pub(crate) fn stage_distinct(state: &mut NodeState, delta: &Batch) -> Result<Batch, DbspError> {
    let NodeState::Distinct(s) = state else {
        return Err(invalid_state());
    };
    if delta.is_empty() {
        return Ok(ZBatch::empty());
    }
    let mut next = s.committed.share()?;
    let out = next.diff_distinct(delta)?;
    s.staged = Some(next);
    Ok(out)
}

pub(crate) fn stage_ring(
    state: &mut NodeState,
    input: &Batch,
    window: bool,
) -> Result<Batch, DbspError> {
    let NodeState::Ring { ring, pending } = state else {
        return Err(invalid_state());
    };
    let oldest = ring.peek_oldest();
    if input.is_empty() && oldest.is_empty() {
        if !pending.is_empty() {
            *pending = ZBatch::empty();
        }
        return Ok(ZBatch::empty());
    }
    let out = if window {
        input.sub(oldest)?
    } else {
        oldest.clone()
    };
    pending.clone_from(input);
    Ok(out)
}

pub(crate) fn stage_reach(
    state: &mut NodeState,
    epoch: u64,
    edges: &Batch,
    seeds: &Batch,
) -> Result<Batch, DbspError> {
    let NodeState::Reach(st) = state else {
        return Err(invalid_state());
    };
    if edges.is_empty() && seeds.is_empty() {
        return Ok(ZBatch::empty());
    }
    let prepared = st.reach.prepare(WaveStamp::root(epoch), seeds, edges)?;
    let out = prepared.outcome().delta_out.clone();
    st.staged = Some(prepared);
    Ok(out)
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    use crate::dbsp_plan::{JoinColumn, PlanOp};
    use crate::zset::ZEntry;

    #[test]
    fn node_state_mismatch_empty_and_rollback_paths() {
        let mut s = NodeState::Stateless;
        let b = ZBatch::from_unsorted([ZEntry::new(1, 2, 1)]).expect("unit batch");
        let big = ZBatch::from_unsorted([ZEntry::new(1, 2, i64::MAX)]).expect("max batch");
        assert!(stage_distinct(&mut s, &b).is_err());
        assert!(stage_ring(&mut s, &b, false).is_err());
        assert!(stage_reach(&mut s, 0, &b, &b).is_err());
        s.rollback();

        let proj = JoinProjection {
            key: JoinColumn::Key,
            val: JoinColumn::Left,
        };
        let prev = vec![b.clone(), ZBatch::empty()];
        assert!(join_delta(&[None, None], &prev, PlanNode(0), PlanNode(1), proj).is_err());
        assert!(
            join_delta(
                &[Some(Staged::new()), None],
                &prev,
                PlanNode(0),
                PlanNode(1),
                proj,
            )
            .is_err()
        );

        let mut a0 = Staged::new();
        a0.stage_integrate(&ZBatch::empty()).expect("empty noop");
        a0.commit();
        a0.stage_integrate(&big).expect("stage a0");
        a0.commit();
        let mut a1 = Staged::new();
        a1.stage_integrate(&big).expect("stage a1");
        a1.commit();
        assert!(a0.stage_integrate(&b).is_err());
        let arrs_big = vec![Some(a0), Some(a1)];
        let prev_l = vec![big.clone(), ZBatch::empty()];
        let prev_r = vec![ZBatch::empty(), big.clone()];
        let prev_empty = vec![ZBatch::empty(), ZBatch::empty()];
        assert!(
            join_delta(&arrs_big, &prev_empty, PlanNode(0), PlanNode(1), proj)
                .expect("empty join")
                .is_empty()
        );
        assert!(join_delta(&arrs_big, &prev_l, PlanNode(0), PlanNode(1), proj).is_err());
        assert!(join_delta(&arrs_big, &prev_r, PlanNode(0), PlanNode(1), proj).is_err());

        // Trigger ZBatch::from_unsorted(rows)? overflow in join_delta via two rows
        // projecting to the same (Const(0), Const(0)).
        let two_keys =
            ZBatch::from_unsorted([ZEntry::new(1, 1, 1), ZEntry::new(2, 1, 1)]).expect("two keys");
        let two_big =
            ZBatch::from_unsorted([ZEntry::new(1, 2, i64::MAX), ZEntry::new(2, 2, i64::MAX)])
                .expect("two big");
        let mut a_two_l = Staged::new();
        a_two_l.stage_integrate(&two_keys).expect("stage two_l");
        a_two_l.commit();
        let mut a_two_r = Staged::new();
        a_two_r.stage_integrate(&two_big).expect("stage two_r");
        a_two_r.commit();
        let proj_const = JoinProjection {
            key: JoinColumn::Const(0),
            val: JoinColumn::Const(0),
        };
        assert!(
            join_delta(
                &[Some(a_two_l), Some(a_two_r)],
                &[two_keys, ZBatch::empty()],
                PlanNode(0),
                PlanNode(1),
                proj_const,
            )
            .is_err()
        );
        assert!(
            node_init(PlanOp::Delay {
                src: PlanNode(0),
                depth: 0,
            })
            .is_err()
        );
        assert!(
            node_init(PlanOp::NestedReach {
                edges: PlanNode(0),
                seeds: PlanNode(1),
                max_steps: 0,
            })
            .is_err()
        );
    }

    #[test]
    fn stage_distinct_ring_and_reach_error_and_rollback_paths() {
        let b = ZBatch::from_unsorted([ZEntry::new(1, 2, 1)]).expect("unit batch");
        let big = ZBatch::from_unsorted([ZEntry::new(1, 2, i64::MAX)]).expect("max batch");

        let mut d = node_init(PlanOp::Distinct { src: PlanNode(0) }).expect("distinct");
        assert!(
            stage_distinct(&mut d, &ZBatch::empty())
                .expect("empty distinct")
                .is_empty()
        );
        assert!(stage_distinct(&mut d, &big).is_ok());
        d.commit();
        assert!(stage_distinct(&mut d, &b).is_err());
        d.rollback();
        d.commit();

        let mut r = node_init(PlanOp::Delay {
            src: PlanNode(0),
            depth: 1,
        })
        .expect("delay");
        assert!(stage_ring(&mut r, &big, true).is_ok());
        r.commit();
        let neg = ZBatch::from_unsorted([ZEntry::new(1, 2, -2)]).expect("neg batch");
        assert!(stage_ring(&mut r, &neg, true).is_err());
        r.rollback();
        r.commit();

        let mut nr = node_init(PlanOp::NestedReach {
            edges: PlanNode(0),
            seeds: PlanNode(1),
            max_steps: 4,
        })
        .expect("reach");
        assert!(
            stage_reach(&mut nr, 0, &ZBatch::empty(), &ZBatch::empty())
                .expect("empty reach")
                .is_empty()
        );
        assert!(stage_reach(&mut nr, 1, &ZBatch::empty(), &b).is_ok());
        nr.rollback();
        assert!(stage_reach(&mut nr, 1, &big, &b).is_ok());
        nr.commit();
        assert!(stage_reach(&mut nr, 2, &b, &b).is_err());
        nr.rollback();
        nr.commit();
    }
}

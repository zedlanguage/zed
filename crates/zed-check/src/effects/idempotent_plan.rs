//! Tier-2 live-patch rewind eligibility oracle (`can_promote_idempotent_rewind`)
//! and adjacent duplicate write coalescing planner (`plan_adjacent_write_coalescing`)
//! (`design/05-09 §§4.3, 4.7`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};

use super::idempotent::EffectOpNode;

/// External write trace record captured for an active frame during live patching
/// (`design/05-09 §4.3`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FrameWriteRecord {
    /// Canonical port operation name (e.g. `"kv.put"`, `"log.append"`).
    pub port_op: String,
    /// BLAKE3 digest of evaluated arguments.
    pub arg_digest: [u8; 32],
    /// Whether this write satisfies `idempotentWrite == true`.
    pub idempotent_write: bool,
    /// Optional statically resolved key identity for multi-write disjointness.
    pub key_id: Option<u64>,
    /// `true` iff `#distinctKeys` proves keys on `port_op` do not alias.
    pub has_distinct_keys_proof: bool,
}

/// Reason why an active frame cannot promote from Tier 3 to Tier 2 rewind.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RewindRejectReason {
    /// Frame already executed a non-idempotent external write (`1 != 2`).
    NonIdempotentWriteExecuted {
        /// Offending port operation name.
        port_op: String,
    },
    /// Executed multi-write prefix is not composite-idempotent (e.g. conflicting
    /// writes to the same port without `#distinctKeys` proof).
    NonIdempotentExecutedPrefix {
        /// Conflicting port operation name.
        port_op: String,
    },
    /// New version removed an already-executed idempotent write (`1 -> 0` unsound!).
    ExecutedIdempotentWriteDeleted {
        /// Deleted port operation name.
        port_op: String,
    },
    /// New version retained the port op but changed its evaluated arguments.
    ArgumentsChanged {
        /// Port operation whose arguments diverged.
        port_op: String,
    },
    /// New version inserted writes before/between or reordered the executed prefix.
    WriteOrderChanged {
        /// First executed port operation whose strict prefix position mismatched.
        port_op: String,
    },
}

/// Tier-2 vs Tier-3 live-patch rewind decision (`design/05-09 §4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LivePatchTierDecision {
    /// Safe to rewind frame to entry and replay new version (Tier 2).
    Tier2PureEntryRewindAndReplay {
        /// Number of already-executed idempotent writes safely replayed.
        replayed_idempotent_writes: usize,
    },
    /// Fail closed: must defer patch to next effect boundary (Tier 3).
    Tier3EffectBoundaryDefer {
        /// Exact soundness reason blocking Tier-2 promotion.
        reason: RewindRejectReason,
    },
}

struct PrefixOpState<'a> {
    all_distinct_keys: bool,
    first_op: &'a str,
    first_key: Option<u64>,
    first_arg: [u8; 32],
    multiple_distinct: bool,
}

fn port_of(port_op: &str) -> &str {
    port_op.rsplit_once('.').map_or("", |(port, _)| port)
}

fn check_executed_prefix_idempotent(
    executed_writes: &[FrameWriteRecord],
) -> Result<(), RewindRejectReason> {
    let mut op_state: FastHashMap<&str, PrefixOpState<'_>> = FastHashMap::default();
    let mut seen_keys: FastHashMap<(&str, u64), (&str, [u8; 32])> = FastHashMap::default();
    for ew in executed_writes {
        if !ew.idempotent_write {
            return Err(RewindRejectReason::NonIdempotentWriteExecuted {
                port_op: ew.port_op.clone(),
            });
        }
        let port = port_of(ew.port_op.as_str());
        if let Some(st) = op_state.get_mut(port) {
            if st.all_distinct_keys
                && ew.has_distinct_keys_proof
                && let Some(k) = ew.key_id
            {
                if let Some(&(prev_op, prev_arg)) = seen_keys.get(&(port, k)) {
                    if prev_op != ew.port_op.as_str() || prev_arg != ew.arg_digest {
                        return Err(RewindRejectReason::NonIdempotentExecutedPrefix {
                            port_op: ew.port_op.clone(),
                        });
                    }
                } else {
                    seen_keys.insert((port, k), (ew.port_op.as_str(), ew.arg_digest));
                    st.multiple_distinct = true;
                }
            } else if st.multiple_distinct
                || st.first_op != ew.port_op.as_str()
                || st.first_key != ew.key_id
                || st.first_arg != ew.arg_digest
            {
                return Err(RewindRejectReason::NonIdempotentExecutedPrefix {
                    port_op: ew.port_op.clone(),
                });
            }
        } else {
            let dk = ew.has_distinct_keys_proof && ew.key_id.is_some();
            if dk && let Some(k) = ew.key_id {
                seen_keys.insert((port, k), (ew.port_op.as_str(), ew.arg_digest));
            }
            op_state.insert(
                port,
                PrefixOpState {
                    all_distinct_keys: dk,
                    first_op: ew.port_op.as_str(),
                    first_key: ew.key_id,
                    first_arg: ew.arg_digest,
                    multiple_distinct: false,
                },
            );
        }
    }
    Ok(())
}

/// Tier-2 live-patch rewind eligibility oracle (`design/05-09 §4.3`) in `O(|exec| + |new|)`.
///
/// Promotes from Tier 3 -> Tier 2 **iff**:
/// 1. `executed_writes` itself is composite-idempotent (single write, identical
///    duplicates, distinct ports, or statically disjoint keys under
///    `has_distinct_keys_proof`), AND
/// 2. `new_version_writes[..executed_writes.len()]` matches `executed_writes`
///    as an **exact strict prefix** with identical `(port_op, arg_digest)` and
///    `idempotent_write == true` (zero newly inserted or reordered writes
///    before/between already-executed writes).
#[must_use]
pub fn can_promote_idempotent_rewind(
    executed_writes: &[FrameWriteRecord],
    new_version_writes: &[FrameWriteRecord],
) -> LivePatchTierDecision {
    if let Err(reason) = check_executed_prefix_idempotent(executed_writes) {
        return LivePatchTierDecision::Tier3EffectBoundaryDefer { reason };
    }
    let mut new_by_op: FastHashMap<&str, FastHashSet<[u8; 32]>> = FastHashMap::default();
    let mut new_non_idemp_ops: FastHashSet<&str> = FastHashSet::default();
    for nw in new_version_writes {
        if nw.idempotent_write {
            new_by_op
                .entry(nw.port_op.as_str())
                .or_default()
                .insert(nw.arg_digest);
        } else {
            new_non_idemp_ops.insert(nw.port_op.as_str());
        }
    }
    for (idx, ew) in executed_writes.iter().enumerate() {
        let exact_match = new_version_writes.get(idx).is_some_and(|nw| {
            nw.idempotent_write && nw.port_op == ew.port_op && nw.arg_digest == ew.arg_digest
        });
        if exact_match {
            continue;
        }
        let reason = match new_by_op.get(ew.port_op.as_str()) {
            Some(digests) if digests.contains(&ew.arg_digest) => {
                RewindRejectReason::WriteOrderChanged {
                    port_op: ew.port_op.clone(),
                }
            }
            Some(_) => RewindRejectReason::ArgumentsChanged {
                port_op: ew.port_op.clone(),
            },
            None if new_non_idemp_ops.contains(ew.port_op.as_str()) => {
                RewindRejectReason::NonIdempotentWriteExecuted {
                    port_op: ew.port_op.clone(),
                }
            }
            None => RewindRejectReason::ExecutedIdempotentWriteDeleted {
                port_op: ew.port_op.clone(),
            },
        };
        return LivePatchTierDecision::Tier3EffectBoundaryDefer { reason };
    }
    LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
        replayed_idempotent_writes: executed_writes.len(),
    }
}

/// One step in a linear sequence audited for adjacent duplicate write coalescing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoalesceStep {
    /// Underlying effect operation descriptor.
    pub op: EffectOpNode,
    /// Deterministic argument digest for equality comparison.
    pub arg_digest: [u8; 32],
    /// `true` iff this step acts as an external synchronization barrier.
    pub is_barrier: bool,
}

/// Result of [`plan_adjacent_write_coalescing`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoalescePlan {
    /// Indices of steps preserved in the coalesced schedule.
    pub kept_indices: Vec<usize>,
    /// Indices of redundant duplicate idempotent writes removed (`1 == 2`).
    pub coalesced_indices: Vec<usize>,
}

/// Linear `O(N)` planner collapsing adjacent identical idempotent writes
/// `w(x); w(x)` -> `w(x)` when arguments are deterministic and no intervening
/// barrier, order-dependent read, or conflicting write separates them
/// (`design/05-09 §4.7`). Never drops the first execution (`1 != 0`).
#[must_use]
pub fn plan_adjacent_write_coalescing(steps: &[CoalesceStep]) -> CoalescePlan {
    let mut kept_indices = Vec::with_capacity(steps.len());
    let mut coalesced_indices = Vec::new();
    let mut last_write: Option<(u64, &str, Option<u64>, [u8; 32])> = None;

    for (idx, step) in steps.iter().enumerate() {
        if step.is_barrier || (step.op.is_read && !step.op.is_order_independent_read) {
            last_write = None;
            kept_indices.push(idx);
            continue;
        }
        if !step.op.is_write {
            kept_indices.push(idx);
            continue;
        }
        let eligible = step.op.op_idempotent_write
            && step.op.args_deterministic
            && !step.op.args_depend_on_prior_read;
        if !eligible {
            last_write = None;
            kept_indices.push(idx);
            continue;
        }
        let sig = (
            step.op.port_id,
            step.op.op_name.as_str(),
            step.op.key_expr_id,
            step.arg_digest,
        );
        if last_write == Some(sig) {
            coalesced_indices.push(idx);
        } else {
            last_write = Some(sig);
            kept_indices.push(idx);
        }
    }

    CoalescePlan {
        kept_indices,
        coalesced_indices,
    }
}

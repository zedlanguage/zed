#![forbid(unsafe_code)]
//! Non-vacuous soundness regression tests for the Tier-2 live-patch rewind oracle
//! (`can_promote_idempotent_rewind`), proving that operations sharing a port prefix
//! (`kv.put` vs `kv.upsert`, `fs.writeAtomic` vs `fs.removeIfExists`, and unqualified
//! operation names without a port qualifier) are never treated as disjoint stores.

use zed_check::{
    FrameWriteRecord, LivePatchTierDecision, RewindRejectReason, can_promote_idempotent_rewind,
};

fn rec(op: &str, byte: u8, key: Option<u64>, distinct_proof: bool) -> FrameWriteRecord {
    FrameWriteRecord {
        port_op: op.to_owned(),
        arg_digest: [byte; 32],
        idempotent_write: true,
        key_id: key,
        has_distinct_keys_proof: distinct_proof,
    }
}

#[test]
fn rewind_oracle_rejects_different_ops_on_same_port() {
    let kv_conflict = vec![
        rec("kv.put", 1, Some(7), false),
        rec("kv.upsert", 2, Some(7), false),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&kv_conflict, &kv_conflict),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "kv.upsert".to_owned(),
            },
        }
    );

    let fs_conflict = vec![
        rec("fs.writeAtomic", 3, Some(1), false),
        rec("fs.removeIfExists", 4, Some(1), false),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&fs_conflict, &fs_conflict),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "fs.removeIfExists".to_owned(),
            },
        }
    );

    // Even with a distinct-keys proof and identical digest on the same key,
    // two distinct operations on the same port must fail closed.
    let same_key_diff_op = vec![
        rec("kv.put", 5, Some(7), true),
        rec("kv.upsert", 5, Some(7), true),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&same_key_diff_op, &same_key_diff_op),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "kv.upsert".to_owned(),
            },
        }
    );

    // Unqualified operation names without a `.` port qualifier map to the shared port `""`.
    let unqualified = vec![
        rec("put", 9, Some(1), false),
        rec("upsert", 9, Some(1), false),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&unqualified, &unqualified),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "upsert".to_owned(),
            },
        }
    );
}

#[test]
fn rewind_oracle_admits_distinct_ports_and_proven_distinct_keys() {
    let distinct_ports = vec![
        rec("kv.put", 1, Some(7), false),
        rec("fs.writeAtomic", 2, Some(7), false),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&distinct_ports, &distinct_ports),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 2,
        }
    );

    let distinct_keys_same_port = vec![
        rec("kv.put", 1, Some(1), true),
        rec("kv.upsert", 2, Some(2), true),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&distinct_keys_same_port, &distinct_keys_same_port),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 2,
        }
    );

    let identical_dup_same_port = vec![
        rec("kv.put", 7, Some(3), false),
        rec("kv.put", 7, Some(3), false),
    ];
    assert_eq!(
        can_promote_idempotent_rewind(&identical_dup_same_port, &identical_dup_same_port),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 2,
        }
    );
}

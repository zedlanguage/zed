#![forbid(unsafe_code)]
//! Comprehensive verification of first-class `idempotentWrite` effect inference,
//! fail-closed composition (Normative Rule 2), mandatory `0 != 1` rejections
//! (§3), sound `1 == 2` exploitations (§4), and live Zed AST integration
//! (`design/05-09 §§2–4`).

use zed_check::{
    CoalesceStep, Commutes, ConcurrentWriteSite, DceDecision, E_DEAD_EFFECTLESS_BLOCK,
    E_IDEMPOTENT_CONCURRENT_CONFLICT, E_IDEMPOTENT_SPECULATION, E_IDEMPOTENT_ZERO_TRIP_HOIST,
    E_NON_IDEMPOTENT_HEDGE, E_NON_IDEMPOTENT_RETRY, EffectOpNode, EffectTable, ExternalEffects,
    FrameWriteRecord, IdempotencyReason, IdempotentWriteSummary, LivePatchTierDecision,
    LoopWritePlan, ResiliencePolicyKind, RewindRejectReason, SpeculationKind, WriteIdempotency,
    can_promote_idempotent_rewind, certify_recovery_or_cleanup_sequence,
    check_concurrent_idempotent_writes, check_dce_cannot_elide_idempotent_write,
    check_loop_hoist_eligibility, check_module_source, check_retry_or_hedge_idempotency,
    check_speculation_rejects_idempotent_write, check_top_level_indexed_defs_unit, check_unit,
    compose_effect_sequence, is_builtin_idempotent_write_name, is_known_non_idempotent_write_name,
    plan_adjacent_write_coalescing,
};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::{BytePos, FileId, Span};

fn s() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(10))
}

fn digest(tag: u8) -> [u8; 32] {
    [tag; 32]
}

#[test]
fn normative_rule2_composition_accepts_and_fail_closed_counterexamples() {
    // 1. Pure sequence -> vacuously idempotent.
    let pure_sum = compose_effect_sequence(&[
        EffectOpNode::pure("add", s()),
        EffectOpNode::read("cfg.get", 1, true, s()),
    ]);
    assert!(!pure_sum.writes_external);
    assert!(pure_sum.idempotent_write);
    assert_eq!(pure_sum.classify(), WriteIdempotency::Pure);
    assert_eq!(pure_sum.reason, IdempotencyReason::PureVacuous);
    assert!(
        pure_sum
            .remark_line("pure_fn")
            .contains("idempotentWrite=true")
    );

    // 2. Single idempotent call with deterministic args -> idempotent_write = true.
    let single = compose_effect_sequence(&[EffectOpNode::write("kv.put", 1, Some(10), true, s())]);
    assert!(single.writes_external && single.idempotent_write);
    assert_eq!(single.classify(), WriteIdempotency::IdempotentWrite);
    assert_eq!(single.reason, IdempotencyReason::SingleIdempotentCall);

    // 3. ResourceSpec::close default -> idempotent_write = true.
    let close = compose_effect_sequence(&[EffectOpNode::resource_close(9, Some(1), s())]);
    assert!(close.writes_external && close.idempotent_write);
    assert_eq!(close.reason, IdempotencyReason::ResourceCloseDefault);

    // 4. Multiple idempotent writes on statically #distinctKeys -> idempotent_write = true.
    let mut w1 = EffectOpNode::write("kv.put", 1, Some(1), true, s());
    w1.has_distinct_keys_proof = true;
    w1.arg_digest = Some(digest(1));
    let mut w2 = EffectOpNode::write("kv.put", 1, Some(2), true, s());
    w2.has_distinct_keys_proof = true;
    w2.arg_digest = Some(digest(2));
    let disjoint = compose_effect_sequence(&[w1.clone(), w2.clone()]);
    assert!(disjoint.writes_external && disjoint.idempotent_write);
    assert_eq!(
        disjoint.reason,
        IdempotencyReason::DisjointKeyIdempotentWrites
    );

    // 4b. Identical duplicate write on same key (`w(x); w(x)`) -> still idempotent.
    let dup_ok = compose_effect_sequence(&[w1.clone(), w1.clone()]);
    assert!(dup_ok.idempotent_write);

    // 4c. Explicit verified `@idempotent` port contract on ALL writes -> idempotent.
    let mut wc1 = EffectOpNode::write("kv.put", 1, Some(1), true, s());
    wc1.has_verified_idempotent_contract = true;
    let mut wc2 = EffectOpNode::write("kv.put", 1, Some(2), true, s());
    wc2.has_verified_idempotent_contract = true;
    let contract_ok = compose_effect_sequence(&[wc1.clone(), wc2]);
    assert!(contract_ok.idempotent_write);
    assert_eq!(
        contract_ok.reason,
        IdempotencyReason::ExplicitIdempotentContract
    );

    // 4d. Partial contract (only one write certified) on overlapping keys -> FAILS CLOSED!
    let wc2_unverified = EffectOpNode::write("kv.put", 1, Some(2), true, s());
    let partial_contract = compose_effect_sequence(&[wc1, wc2_unverified]);
    assert!(!partial_contract.idempotent_write);
    assert!(matches!(
        partial_contract.reason,
        IdempotencyReason::OverlappingWriteOrderConflict { .. }
    ));

    // 5. Counterexample A: read-modify-write (`x = get(k); put(k, x + 1)`) -> FALSE!
    let mut rmw_put = EffectOpNode::write("kv.put", 1, Some(10), true, s());
    rmw_put.args_depend_on_prior_read = true;
    let rmw = compose_effect_sequence(&[EffectOpNode::read("kv.get", 1, false, s()), rmw_put]);
    assert!(rmw.writes_external && !rmw.idempotent_write);
    assert_eq!(rmw.classify(), WriteIdempotency::NonIdempotentWrite);
    assert!(matches!(
        rmw.reason,
        IdempotencyReason::ReadModifyWriteSelfInterference { .. }
    ));

    // 5b. Order-dependent read before write on SAME port (even without direct arg dep) -> FALSE!
    let same_port_rw = compose_effect_sequence(&[
        EffectOpNode::read("kv.get", 1, false, s()),
        EffectOpNode::write("kv.put", 1, Some(10), true, s()),
    ]);
    assert!(!same_port_rw.idempotent_write);
    assert!(matches!(
        same_port_rw.reason,
        IdempotencyReason::ReadModifyWriteSelfInterference { .. }
    ));
    // Order-independent read OR disjoint port read before idempotent write -> STILL TRUE!
    let oi_read_write = compose_effect_sequence(&[
        EffectOpNode::read("cfg.get", 1, true, s()),
        EffectOpNode::read("other.get", 2, false, s()),
        EffectOpNode::write("kv.put", 1, Some(10), true, s()),
    ]);
    assert!(oi_read_write.writes_external && oi_read_write.idempotent_write);

    // 6. Counterexample B: non-disjoint conflicting writes (`put(k, 1); put(k, 2)`) -> FALSE!
    let mut c1 = EffectOpNode::write("kv.put", 1, Some(10), true, s());
    c1.has_distinct_keys_proof = true;
    c1.arg_digest = Some(digest(1));
    let mut c2 = EffectOpNode::write("kv.put", 1, Some(10), true, s());
    c2.has_distinct_keys_proof = true;
    c2.arg_digest = Some(digest(2));
    let conflict = compose_effect_sequence(&[c1, c2]);
    assert!(conflict.writes_external && !conflict.idempotent_write);
    assert!(matches!(
        conflict.reason,
        IdempotencyReason::OverlappingWriteOrderConflict { .. }
    ));

    // 6b. Unproved multi-write on same port without `#distinctKeys` -> FALSE!
    let unproved = compose_effect_sequence(&[
        EffectOpNode::write("kv.put", 1, Some(1), true, s()),
        EffectOpNode::write("kv.put", 1, Some(2), true, s()),
    ]);
    assert!(!unproved.idempotent_write);
    assert!(matches!(
        unproved.reason,
        IdempotencyReason::OverlappingWriteOrderConflict { .. }
    ));

    // 7. Counterexample C: non-idempotent writes (`log.append`, `tcp.send`, `ledger.debit`) -> FALSE!
    for bad_op in ["log.append", "tcp.send", "ledger.debit"] {
        let non_idemp =
            compose_effect_sequence(&[EffectOpNode::write(bad_op, 2, None, false, s())]);
        assert!(non_idemp.writes_external && !non_idemp.idempotent_write);
        assert_eq!(
            non_idemp.reason,
            IdempotencyReason::NonIdempotentWriteCall {
                op_name: bad_op.to_owned()
            }
        );
    }

    // 8. Counterexample D: non-deterministic arguments -> FALSE!
    let mut nondet = EffectOpNode::write("kv.put", 1, Some(1), true, s());
    nondet.args_deterministic = false;
    let nd_res = compose_effect_sequence(&[nondet]);
    assert!(!nd_res.idempotent_write);
    assert!(matches!(
        nd_res.reason,
        IdempotencyReason::NonDeterministicArguments { .. }
    ));

    assert!(is_builtin_idempotent_write_name("close"));
    assert!(is_builtin_idempotent_write_name("writeAtomic"));
    assert!(is_known_non_idempotent_write_name("append"));
    assert!(is_known_non_idempotent_write_name("debit"));
    assert_eq!(
        IdempotentWriteSummary::default(),
        IdempotentWriteSummary::pure()
    );
}

#[test]
fn section3_mandatory_rejections_where_zero_not_equal_one() {
    let pure = IdempotentWriteSummary::pure();
    let idemp = IdempotentWriteSummary::single_idempotent();
    let non_idemp = IdempotentWriteSummary::non_idempotent("log.append");

    // 1. Speculation (`SpeculativeSelect`, `ParForkSpeculative`, `&&&`, `|||`)
    //    MUST REJECT idempotent writes (`0 != 1`), while admitting pure ops.
    for kind in [
        SpeculationKind::SpeculativeSelect,
        SpeculationKind::ParForkSpeculative,
        SpeculationKind::ParAnd,
        SpeculationKind::ParOr,
    ] {
        assert!(check_speculation_rejects_idempotent_write(&pure, kind, "pure_fn", s()).is_ok());
        let err_idemp = check_speculation_rejects_idempotent_write(&idemp, kind, "kv.put", s());
        assert!(err_idemp.is_err());
        if let Err(doc) = err_idemp {
            assert_eq!(doc.code, E_IDEMPOTENT_SPECULATION);
            assert!(doc.headline.contains(kind.label()));
        }
        let err_non =
            check_speculation_rejects_idempotent_write(&non_idemp, kind, "log.append", s());
        assert!(err_non.is_err());
    }
    assert!(pure.allows_speculation());
    assert!(!idemp.allows_speculation());

    // 2. DCE & Form-0 `E_DEAD_EFFECTLESS_BLOCK` MUST NOT treat idempotent writes as dead (`1 != 0`).
    assert_eq!(
        check_dce_cannot_elide_idempotent_write(&pure),
        DceDecision::ElidePure
    );
    assert_eq!(
        check_dce_cannot_elide_idempotent_write(&idemp),
        DceDecision::KeepEffectful
    );
    assert_eq!(
        check_dce_cannot_elide_idempotent_write(&non_idemp),
        DceDecision::KeepEffectful
    );
    assert!(!idemp.is_dead_effectless());

    // 3. Unguarded hoisting out of potentially 0-trip `Theta` (`t_min == 0`) MUST REJECT (`0 != 1`).
    assert!(pure.allows_zero_trip_hoist());
    assert!(!idemp.allows_zero_trip_hoist());
    assert_eq!(
        check_loop_hoist_eligibility(&pure, 0, true, false, true, "pure_fn", s()),
        Ok(LoopWritePlan::PureInvariant)
    );
    let zero_trip_err = check_loop_hoist_eligibility(&idemp, 0, true, false, true, "kv.put", s());
    assert!(zero_trip_err.is_err());
    if let Err(doc) = zero_trip_err {
        assert_eq!(doc.code, E_IDEMPOTENT_ZERO_TRIP_HOIST);
    }
    assert_eq!(
        check_loop_hoist_eligibility(&idemp, 0, true, false, false, "kv.put", s()),
        Ok(LoopWritePlan::KeepInLoop)
    );

    // Proven non-empty `t_min >= 1` loop with invariant idempotent write -> CoalesceToSingleWrite!
    assert_eq!(
        check_loop_hoist_eligibility(&idemp, 1, true, false, false, "kv.put", s()),
        Ok(LoopWritePlan::CoalesceToSingleWrite)
    );
    // Variant args, intervening conflict, or non-idempotent write -> KeepInLoop.
    assert_eq!(
        check_loop_hoist_eligibility(&idemp, 4, false, false, false, "kv.put", s()),
        Ok(LoopWritePlan::KeepInLoop)
    );
    assert_eq!(
        check_loop_hoist_eligibility(&idemp, 4, true, true, false, "kv.put", s()),
        Ok(LoopWritePlan::KeepInLoop)
    );
    assert_eq!(
        check_loop_hoist_eligibility(&non_idemp, 4, true, false, false, "log.append", s()),
        Ok(LoopWritePlan::KeepInLoop)
    );

    // 4. Concurrent writes on overlapping keys STILL REJECT even when both are idempotent!
    let site_a = ConcurrentWriteSite {
        op_name: "kv.put(k, 1)".to_owned(),
        port_id: 1,
        key_expr_id: Some(7),
        commutes: Commutes::None,
        idempotent_write: true,
    };
    let site_b = ConcurrentWriteSite {
        op_name: "kv.put(k, 2)".to_owned(),
        port_id: 1,
        key_expr_id: Some(7),
        commutes: Commutes::None,
        idempotent_write: true,
    };
    let conc_err = check_concurrent_idempotent_writes(&site_a, &site_b, s());
    assert!(conc_err.is_err());
    if let Err(doc) = conc_err {
        assert_eq!(doc.code, E_IDEMPOTENT_CONCURRENT_CONFLICT);
    }

    // Distinct keys with `#distinctKeys`, or `#all`, or distinct ports -> ADMITTED.
    let dk_a = ConcurrentWriteSite {
        commutes: Commutes::DistinctKeys,
        key_expr_id: Some(1),
        ..site_a.clone()
    };
    let dk_b = ConcurrentWriteSite {
        commutes: Commutes::DistinctKeys,
        key_expr_id: Some(2),
        ..site_b.clone()
    };
    assert!(check_concurrent_idempotent_writes(&dk_a, &dk_b, s()).is_ok());
    let comm_a = ConcurrentWriteSite {
        commutes: Commutes::All,
        ..site_a.clone()
    };
    let comm_b = ConcurrentWriteSite {
        commutes: Commutes::Keypath,
        ..site_b.clone()
    };
    assert!(check_concurrent_idempotent_writes(&comm_a, &comm_b, s()).is_ok());
    let other_port = ConcurrentWriteSite {
        port_id: 99,
        ..site_b
    };
    assert!(check_concurrent_idempotent_writes(&site_a, &other_port, s()).is_ok());
}

#[test]
fn section4_sound_exploitations_retry_recovery_rewind_and_coalescing() {
    let pure = IdempotentWriteSummary::pure();
    let idemp = IdempotentWriteSummary::single_idempotent();
    let close_sum = IdempotentWriteSummary::resource_close();
    let non_idemp = IdempotentWriteSummary::non_idempotent("ledger.debit");

    // 1. Retry & Hedge policy checks.
    assert!(
        check_retry_or_hedge_idempotency(&pure, ResiliencePolicyKind::Retry, false, "p", s())
            .is_ok()
    );
    assert!(
        check_retry_or_hedge_idempotency(&idemp, ResiliencePolicyKind::Retry, false, "kv.put", s())
            .is_ok()
    );
    assert!(
        check_retry_or_hedge_idempotency(
            &close_sum,
            ResiliencePolicyKind::Hedge,
            false,
            "close",
            s()
        )
        .is_ok()
    );
    assert!(
        check_retry_or_hedge_idempotency(
            &non_idemp,
            ResiliencePolicyKind::Retry,
            true,
            "ledger.debit",
            s()
        )
        .is_ok()
    );

    let r_err = check_retry_or_hedge_idempotency(
        &non_idemp,
        ResiliencePolicyKind::Retry,
        false,
        "ledger.debit",
        s(),
    );
    assert!(
        matches!(r_err, Err(ref d) if d.code == E_NON_IDEMPOTENT_RETRY && !d.repairs.is_empty())
    );
    let h_err = check_retry_or_hedge_idempotency(
        &non_idemp,
        ResiliencePolicyKind::Hedge,
        false,
        "ledger.debit",
        s(),
    );
    assert!(matches!(h_err, Err(ref d) if d.code == E_NON_IDEMPOTENT_HEDGE));

    // 2. Recovery & duplicate cleanup certification (`op(x) else #timeout -> op(x)`, `onError + close`).
    let mut put_op = EffectOpNode::write("kv.put", 1, Some(1), true, s());
    put_op.arg_digest = Some(digest(1));
    let cert_retry = certify_recovery_or_cleanup_sequence(&put_op, &put_op, s());
    assert!(matches!(cert_retry, Ok(ref c) if !c.via_close_latch));
    let close_op = EffectOpNode::resource_close(1, Some(1), s());
    let cert_close = certify_recovery_or_cleanup_sequence(&close_op, &close_op, s());
    assert!(matches!(cert_close, Ok(ref c) if c.via_close_latch));
    // Disjoint-port cleanup (`put` on port 1 + `close` on port 2) -> certified!
    let close_p2 = EffectOpNode::resource_close(2, Some(1), s());
    assert!(matches!(
        certify_recovery_or_cleanup_sequence(&put_op, &close_p2, s()),
        Ok(ref c) if c.via_close_latch
    ));

    let debit_op = EffectOpNode::write("ledger.debit", 2, None, false, s());
    assert!(certify_recovery_or_cleanup_sequence(&debit_op, &put_op, s()).is_err());
    assert!(certify_recovery_or_cleanup_sequence(&put_op, &debit_op, s()).is_err());
    let mut rmw_op = put_op.clone();
    rmw_op.args_depend_on_prior_read = true;
    assert!(certify_recovery_or_cleanup_sequence(&rmw_op, &put_op, s()).is_err());
    // Round-2 P0-3 regressions: non-deterministic args, same-port read + write, conflicting writes!
    let mut nondet_put = put_op.clone();
    nondet_put.args_deterministic = false;
    assert!(certify_recovery_or_cleanup_sequence(&nondet_put, &put_op, s()).is_err());
    assert!(certify_recovery_or_cleanup_sequence(&put_op, &nondet_put, s()).is_err());
    let same_port_get = EffectOpNode::read("kv.get", 1, false, s());
    assert!(certify_recovery_or_cleanup_sequence(&same_port_get, &put_op, s()).is_err());
    let mut put_op_val2 = put_op.clone();
    put_op_val2.arg_digest = Some(digest(2));
    assert!(certify_recovery_or_cleanup_sequence(&put_op, &put_op_val2, s()).is_err());

    // 3. Tier-2 live-patch rewind eligibility oracle (`can_promote_idempotent_rewind`).
    let w_k1 = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: digest(1),
        idempotent_write: true,
        key_id: Some(1),
        has_distinct_keys_proof: true,
    };
    let w_k2 = FrameWriteRecord {
        port_op: "fs.writeAtomic".to_owned(),
        arg_digest: digest(2),
        idempotent_write: true,
        key_id: Some(2),
        has_distinct_keys_proof: true,
    };
    let w_k1_changed = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: digest(9),
        idempotent_write: true,
        key_id: Some(1),
        has_distinct_keys_proof: true,
    };
    let w_k2_same_op = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: digest(4),
        idempotent_write: true,
        key_id: Some(2),
        has_distinct_keys_proof: true,
    };
    let w_non = FrameWriteRecord {
        port_op: "log.append".to_owned(),
        arg_digest: digest(3),
        idempotent_write: false,
        key_id: None,
        has_distinct_keys_proof: false,
    };
    let w_k1_downgraded = FrameWriteRecord {
        port_op: "kv.put".to_owned(),
        arg_digest: digest(1),
        idempotent_write: false,
        key_id: Some(1),
        has_distinct_keys_proof: true,
    };

    assert_eq!(
        can_promote_idempotent_rewind(std::slice::from_ref(&w_k1), &[w_k1.clone(), w_k2.clone()]),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 1
        }
    );
    // Multi-write executed prefix with #distinctKeys matching strict prefix -> Tier 2!
    assert_eq!(
        can_promote_idempotent_rewind(
            &[w_k1.clone(), w_k2_same_op.clone()],
            &[w_k1.clone(), w_k2_same_op.clone(), w_k2.clone()]
        ),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 2
        }
    );
    // Identical duplicate executed prefix -> Tier 2!
    assert_eq!(
        can_promote_idempotent_rewind(&[w_k1.clone(), w_k1.clone()], &[w_k1.clone(), w_k1.clone()]),
        LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
            replayed_idempotent_writes: 2
        }
    );
    assert_eq!(
        can_promote_idempotent_rewind(std::slice::from_ref(&w_non), std::slice::from_ref(&w_non)),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentWriteExecuted {
                port_op: "log.append".to_owned()
            }
        }
    );
    assert_eq!(
        can_promote_idempotent_rewind(std::slice::from_ref(&w_k1), std::slice::from_ref(&w_k2)),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::ExecutedIdempotentWriteDeleted {
                port_op: "kv.put".to_owned()
            }
        }
    );
    assert_eq!(
        can_promote_idempotent_rewind(
            std::slice::from_ref(&w_k1),
            std::slice::from_ref(&w_k1_changed)
        ),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::ArgumentsChanged {
                port_op: "kv.put".to_owned()
            }
        }
    );
    assert_eq!(
        can_promote_idempotent_rewind(
            std::slice::from_ref(&w_k1),
            std::slice::from_ref(&w_k1_downgraded)
        ),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentWriteExecuted {
                port_op: "kv.put".to_owned()
            }
        }
    );
    // Round-2 P0-2(a): inserted non-idempotent or conflicting write BEFORE executed write -> Tier 3!
    assert_eq!(
        can_promote_idempotent_rewind(std::slice::from_ref(&w_k1), &[w_non.clone(), w_k1.clone()]),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::WriteOrderChanged {
                port_op: "kv.put".to_owned()
            }
        }
    );
    assert_eq!(
        can_promote_idempotent_rewind(
            std::slice::from_ref(&w_k1),
            &[w_k1_changed.clone(), w_k1.clone()]
        ),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::WriteOrderChanged {
                port_op: "kv.put".to_owned()
            }
        }
    );
    // Reordered writes (`[w_k1, w_k2]` executed vs `[w_k2, w_k1]` in new version) -> Tier 3 defer!
    assert_eq!(
        can_promote_idempotent_rewind(&[w_k1.clone(), w_k2.clone()], &[w_k2, w_k1.clone()]),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::WriteOrderChanged {
                port_op: "kv.put".to_owned()
            }
        }
    );
    // Round-2 P0-2(b): conflicting executed prefix (`put(k,1); put(k,2)` on same key or without proof) -> Tier 3!
    assert_eq!(
        can_promote_idempotent_rewind(
            &[w_k1.clone(), w_k1_changed.clone()],
            &[w_k1.clone(), w_k1_changed]
        ),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "kv.put".to_owned()
            }
        }
    );
    let w_unproved_a = FrameWriteRecord {
        has_distinct_keys_proof: false,
        ..w_k1
    };
    let w_unproved_b = FrameWriteRecord {
        has_distinct_keys_proof: false,
        ..w_k2_same_op
    };
    assert_eq!(
        can_promote_idempotent_rewind(
            &[w_unproved_a.clone(), w_unproved_b.clone()],
            &[w_unproved_a, w_unproved_b]
        ),
        LivePatchTierDecision::Tier3EffectBoundaryDefer {
            reason: RewindRejectReason::NonIdempotentExecutedPrefix {
                port_op: "kv.put".to_owned()
            }
        }
    );

    // 4. Adjacent duplicate write coalescing planner (`w(x); w(x) -> w(x)`).
    let steps = vec![
        CoalesceStep {
            op: put_op.clone(),
            arg_digest: digest(1),
            is_barrier: false,
        },
        CoalesceStep {
            op: put_op.clone(),
            arg_digest: digest(1),
            is_barrier: false,
        },
        CoalesceStep {
            op: EffectOpNode::pure("noop", s()),
            arg_digest: digest(0),
            is_barrier: false,
        },
        CoalesceStep {
            op: put_op.clone(),
            arg_digest: digest(1),
            is_barrier: false,
        },
        CoalesceStep {
            op: EffectOpNode::read("kv.get", 1, false, s()),
            arg_digest: digest(0),
            is_barrier: false,
        },
        CoalesceStep {
            op: put_op.clone(),
            arg_digest: digest(1),
            is_barrier: false,
        },
        CoalesceStep {
            op: debit_op.clone(),
            arg_digest: digest(5),
            is_barrier: false,
        },
        CoalesceStep {
            op: debit_op,
            arg_digest: digest(5),
            is_barrier: false,
        },
    ];
    let plan = plan_adjacent_write_coalescing(&steps);
    // Indices 1 and 3 coalesce into index 0; index 5 kept after read at 4; non-idempotent 6 & 7 both kept!
    assert_eq!(plan.coalesced_indices, vec![1, 3]);
    assert_eq!(plan.kept_indices, vec![0, 2, 4, 5, 6, 7]);
}

#[test]
fn live_zed_ast_idempotent_inference_speculation_and_form0_block_preservation() {
    let src = r#"
@idempotent
@foreign(writesExternal: true)
kv_put(k: int, v: int) -> int;

@foreign(writesExternal: true, idempotentWrite: true)
kv_upsert(k: int, v: int) -> int;

@foreign(writesExternal: true)
close(h: int) -> int;

@foreign(writesExternal: true)
log_append(x: int) -> int;

@foreign(readsExternal: true, writesExternal: false)
kv_get(k: int) -> int;

pure_add(a: int, b: int) -> int = a + b;

single_idemp(k: int, v: int) -> int = {
    kv_put(k, v)
};

close_direct(h: int) -> int = {
    close(h)
};

close_method(h: int) -> int = {
    h.close()
};

rmw_not_idemp(k: int) -> int = {
    cur = kv_get(k);
    kv_put(k, cur + 1)
};

non_idemp_call(x: int) -> int = {
    log_append(x)
};

nested_non_idemp_arg(k: int, x: int) -> int = {
    kv_put(k, log_append(x))
};

put(k: int, v: int) -> int = {
    log_append(k + v)
};

shadowed_put_call(k: int, v: int) -> int = {
    put(k, v)
};

bad_return(x: int) -> int = {
    return log_append(x);
};

bad_mixed_return(x: int) -> int = {
    _ = kv_put(1, 2);
    return log_append(x);
};

loop_initial_bad(n: int) -> int = loop {
    initial acc = log_append(n);
    while acc < 0;
    acc' = acc + 1;
};

loop_write_not_idemp(n: int) -> int = loop {
    initial i = 0;
    while i < n;
    _ = kv_put(1, i);
    i' = i + 1;
};

for_write_not_idemp(n: int) = for i in 0..<n, j in 0..<n where i >= 0 {
    _ = kv_put(i, j);
};

annotated_decl_rmw(m: { stdout: int with outStream }, k: int) -> int = {
    @erased local cur = kv_get(k);
    @erased m.stdout <- cur;
    kv_put(k, cur + 1)
};

typed_init_and_lambda(k: int) -> int = {
    f = (z: int) -> z + 1;
    loop {
        initial acc: int = kv_get(k);
        initial prev = kv_get(k);
        while acc < 0;
        acc' = kv_put(k, f(acc + prev));
        prev' = prev + 1;
    }
};

keyed_push_write(m: { kv: int with outStream }, k: int, x: int) = {
    m.kv[k] <- x;
};

check_then_set(k: int) -> int = if kv_get(k) == 0 {
    kv_put(k, 1)
} else {
    0
};

bin_read_then_write(k: int) -> int = kv_get(k) + kv_put(k, 1);

struct MyLog {
    id: int,
}

MyLog.put(x: int) -> int = log_append(x);

@idempotent
MyLog.upsert(x: int) -> int = kv_put(this.id, x);

shadowed_method_bad(m: MyLog, x: int) -> int = m.put(x);

idemp_method_ok(m: MyLog, x: int) -> int = m.upsert(x);

mut_method_bad(m: MyLog, x: int) -> int = m*.put(x);

push_stmt_write(m: { stdout: int with outStream }, x: int) = {
    m.stdout <- x;
};

form0_idemp_write() = {
    _ = kv_put(1, 2);
};

form0_pure_dead() = {
    local x = 1 + 2;
};

spec_par_bool_idemp() -> bool = (kv_put(1, 2) > 0) &&& (pure_add(1, 2) > 0);
"#;

    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    let mut direct_typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    check_top_level_indexed_defs_unit(
        &mut direct_typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );

    let def_by_name = |name: &str| {
        resolved
            .defs
            .iter_enumerated()
            .find(|(_, d)| interner.resolve(d.name) == Some(name))
            .map(|(id, _)| id)
    };

    let pure_id = def_by_name("pure_add");
    let kv_put_id = def_by_name("kv_put");
    let kv_upsert_id = def_by_name("kv_upsert");
    let single_id = def_by_name("single_idemp");
    let close_dir_id = def_by_name("close_direct");
    let close_meth_id = def_by_name("close_method");
    let rmw_id = def_by_name("rmw_not_idemp");
    let non_id = def_by_name("non_idemp_call");
    let nested_bad_id = def_by_name("nested_non_idemp_arg");
    let shadowed_put_id = def_by_name("shadowed_put_call");
    let push_id = def_by_name("push_stmt_write");
    assert!(
        pure_id.is_some()
            && kv_put_id.is_some()
            && kv_upsert_id.is_some()
            && single_id.is_some()
            && close_dir_id.is_some()
            && close_meth_id.is_some()
            && rmw_id.is_some()
            && non_id.is_some()
            && nested_bad_id.is_some()
            && shadowed_put_id.is_some()
            && push_id.is_some()
    );

    if let Some(d) = pure_id {
        assert!(!typed.def_writes_external(d));
        assert!(typed.def_idempotent_write(d));
    }
    if let Some(d) = kv_put_id {
        assert!(typed.def_writes_external(d));
        assert!(typed.def_idempotent_write(d));
        assert_eq!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::ExplicitIdempotentContract
        );
    }
    if let Some(d) = kv_upsert_id {
        assert!(typed.def_writes_external(d));
        assert!(typed.def_idempotent_write(d));
    }
    if let Some(d) = single_id {
        assert!(typed.def_writes_external(d));
        assert!(typed.def_idempotent_write(d));
    }
    if let Some(d) = close_dir_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
        assert_eq!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::NonIdempotentWriteCall {
                op_name: "close".to_owned(),
            }
        );
    }
    if let Some(d) = close_meth_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
        assert_eq!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::NonIdempotentWriteCall {
                op_name: "close".to_owned(),
            }
        );
    }
    if let Some(d) = rmw_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
        assert!(matches!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::ReadModifyWriteSelfInterference { .. }
        ));
    }
    if let Some(d) = non_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
    }
    if let Some(d) = nested_bad_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
    }
    if let Some(d) = shadowed_put_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
    }
    if let Some(d) = push_id {
        assert!(typed.def_writes_external(d));
        assert!(!typed.def_idempotent_write(d));
    }

    // Round-2 P0-1(a..e) live AST regressions:
    for bad_name in [
        "bad_return",
        "bad_mixed_return",
        "loop_initial_bad",
        "loop_write_not_idemp",
        "for_write_not_idemp",
        "annotated_decl_rmw",
        "typed_init_and_lambda",
        "keyed_push_write",
        "check_then_set",
        "bin_read_then_write",
        "shadowed_method_bad",
        "mut_method_bad",
    ] {
        let def = def_by_name(bad_name);
        assert!(def.is_some(), "missing def `{bad_name}`");
        if let Some(d) = def {
            assert!(
                typed.def_writes_external(d),
                "`{bad_name}` should be writesExternal"
            );
            assert!(
                !typed.def_idempotent_write(d),
                "`{bad_name}` must fail closed to idempotentWrite=false, got {:?}",
                typed.def_idempotency_summary(d)
            );
        }
    }
    if let Some(d) = def_by_name("check_then_set") {
        assert!(matches!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::ReadModifyWriteSelfInterference { .. }
        ));
    }
    if let Some(d) = def_by_name("bin_read_then_write") {
        assert!(matches!(
            typed.def_idempotency_summary(d).reason,
            IdempotencyReason::ReadModifyWriteSelfInterference { .. }
        ));
    }
    if let Some(d) = def_by_name("idemp_method_ok") {
        assert!(typed.def_writes_external(d));
        assert!(typed.def_idempotent_write(d));
    }

    // Round-2 P0-1(e): absent `DefId` in `EffectTable::def_idempotency` must fail closed
    // when `def_effects(def).writes_external == true` (and stay pure when false).
    let mut manual_tbl = EffectTable::new();
    let ext_def = DefId(998);
    let pure_def = DefId(999);
    manual_tbl
        .def_effects
        .insert(ext_def, ExternalEffects::WRITES);
    let ext_sum = manual_tbl.def_idempotency_summary(ext_def);
    assert!(ext_sum.writes_external && !ext_sum.idempotent_write);
    assert_eq!(
        ext_sum.reason,
        IdempotencyReason::UnknownConservativeDefault
    );
    let absent_pure = manual_tbl.def_idempotency_summary(pure_def);
    assert!(!absent_pure.writes_external && absent_pure.idempotent_write);

    // Live Form-0 check: `form0_pure_dead` triggers E_DEAD_EFFECTLESS_BLOCK,
    // while `form0_idemp_write` does NOT (idempotent write is genuinely effectful: 1 != 0)!
    let dead_diags: Vec<_> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_DEAD_EFFECTLESS_BLOCK)
        .collect();
    assert_eq!(
        dead_diags.len(),
        1,
        "expected exactly 1 E_DEAD_EFFECTLESS_BLOCK (only on pure block), got: {:?}",
        dead_diags
    );

    // Live `&&&` speculation check: `spec_par_bool_idemp` MUST STILL reject `kv_put`
    // with `E_PAR_BOOL_WRITES_EXTERNAL` even though `kv_put` is `@idempotent` (`0 != 1`)!
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == "E_PAR_BOOL_WRITES_EXTERNAL"),
        "expected E_PAR_BOOL_WRITES_EXTERNAL on &&& with @idempotent write, got: {:?}",
        typed.diags
    );
}

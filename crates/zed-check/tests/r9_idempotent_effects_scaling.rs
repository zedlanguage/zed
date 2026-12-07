#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for `idempotentWrite` effect composition, adjacent write coalescing, and
//! Tier-2 live-patch rewind eligibility (`design/05-09`).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{
    CoalesceStep, EffectOpNode, FrameWriteRecord, IdempotencyReason, IdempotentWriteSummary,
    LivePatchTierDecision, analyze_unit_effects, analyze_unit_idempotent_writes,
    can_promote_idempotent_rewind, compose_effect_sequence, plan_adjacent_write_coalescing,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_rep(rep: &ScalingReport) {
    println!(
        "[r9_idempotent_effects_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

#[test]
fn r9_idempotent_composition_coalesce_rewind_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_idemp_compose_coalesce_rewind_256_to_2048",
        256,
        7,
        |n| {
            let mut ops = Vec::with_capacity(n);
            let mut steps = Vec::with_capacity(n * 2);
            let mut exec_writes = Vec::with_capacity(n);
            for i in 0..n as u64 {
                let mut d = [0u8; 32];
                d[..8].copy_from_slice(&i.to_le_bytes());
                let mut op = EffectOpNode::write("kv.put", 1, Some(i), true, Span::synthetic());
                op.has_distinct_keys_proof = true;
                op.arg_digest = Some(d);
                ops.push(op.clone());
                steps.push(CoalesceStep {
                    op: op.clone(),
                    arg_digest: d,
                    is_barrier: false,
                });
                steps.push(CoalesceStep {
                    op,
                    arg_digest: d,
                    is_barrier: false,
                });
                exec_writes.push(FrameWriteRecord {
                    port_op: "kv.put".to_owned(),
                    arg_digest: d,
                    idempotent_write: true,
                    key_id: Some(i),
                    has_distinct_keys_proof: true,
                });
            }
            (ops, steps, exec_writes)
        },
        |(ops, steps, exec_writes)| {
            let comp = compose_effect_sequence(ops);
            assert!(comp.writes_external && comp.idempotent_write);
            let plan = plan_adjacent_write_coalescing(steps);
            assert_eq!(plan.kept_indices.len(), ops.len());
            assert_eq!(plan.coalesced_indices.len(), ops.len());
            let tier = can_promote_idempotent_rewind(exec_writes, exec_writes);
            assert_eq!(
                tier,
                LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
                    replayed_idempotent_writes: ops.len()
                }
            );
            black_box(plan.kept_indices.len() + plan.coalesced_indices.len())
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                br
            );
        }
    }
    Ok(())
}

#[test]
fn r9_ast_tainted_nested_calls_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_idemp_ast_tainted_nested_calls_32_to_256",
        32,
        7,
        |n| {
            let mut body = String::from("cur");
            for _ in 0..n {
                body = format!("kv_put(k, {body})");
            }
            let src = format!(
                "@idempotent\n@foreign(writesExternal: true)\nkv_put(k: int, v: int) -> int = 0;\n\
                 @foreign(readsExternal: true, writesExternal: false)\nkv_get(k: int) -> int = 0;\n\
                 deep_rmw(k: int) -> int = {{\n    cur = kv_get(k);\n    {body}\n}};\n"
            );
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(
                parsed.errors.is_empty(),
                "parse errors: {:?}",
                parsed.errors
            );
            let prelude = PreludeConfig::default();
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let effects =
                analyze_unit_effects(&parsed.arena, &parsed.top_decls, &resolved, &mut interner);
            let target_def = resolved
                .defs
                .iter_enumerated()
                .find(|(_, d)| interner.resolve(d.name) == Some("deep_rmw"))
                .map(|(id, _)| id);
            assert!(target_def.is_some());
            (parsed, resolved, effects, interner, target_def)
        },
        |(parsed, resolved, effects, interner, target_def)| {
            let out = analyze_unit_idempotent_writes(
                black_box(&parsed.arena),
                black_box(&parsed.top_decls),
                black_box(resolved),
                black_box(effects),
                black_box(interner),
            );
            let mut found = false;
            if let Some(def_id) = *target_def
                && let Some(sum) = out.get(def_id)
            {
                assert!(sum.writes_external && !sum.idempotent_write);
                assert!(matches!(
                    sum.reason,
                    IdempotencyReason::ReadModifyWriteSelfInterference { .. }
                ));
                found = true;
            }
            assert!(found, "deep_rmw summary missing");
            black_box(out.len())
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                br
            );
        }
    }
    Ok(())
}

#[test]
fn r9_rewind_oracle_port_prefix_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_rewind_oracle_distinct_ports_256_to_2048",
        256,
        7,
        |n| {
            let mut exec = Vec::with_capacity(n);
            for i in 0..n as u64 {
                let mut d = [0u8; 32];
                d[..8].copy_from_slice(&i.to_le_bytes());
                exec.push(FrameWriteRecord {
                    port_op: format!("p{i}.put"),
                    arg_digest: d,
                    idempotent_write: true,
                    key_id: Some(i),
                    has_distinct_keys_proof: false,
                });
            }
            let mut new_ver = exec.clone();
            new_ver.push(FrameWriteRecord {
                port_op: "extra.put".to_owned(),
                arg_digest: [0xee; 32],
                idempotent_write: true,
                key_id: None,
                has_distinct_keys_proof: false,
            });
            (exec, new_ver)
        },
        |(exec, new_ver)| {
            let tier = can_promote_idempotent_rewind(
                black_box(exec.as_slice()),
                black_box(new_ver.as_slice()),
            );
            assert_eq!(
                tier,
                LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
                    replayed_idempotent_writes: exec.len(),
                }
            );
            black_box(exec.len())
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                br
            );
        }
    }
    Ok(())
}

#[test]
fn r9_rewind_oracle_port_conflict_reject_o1_pmu_scaling() -> TestRes {
    let reject_rep = check_scaling(
        "r9_rewind_oracle_conflict_reject_o1_256_to_2048",
        256,
        7,
        |n| {
            let mut exec = Vec::with_capacity(n);
            for i in 0..n as u64 {
                let mut d = [0u8; 32];
                d[..8].copy_from_slice(&i.to_le_bytes());
                exec.push(FrameWriteRecord {
                    port_op: if i % 2 == 0 {
                        "kv.put".to_owned()
                    } else {
                        "kv.upsert".to_owned()
                    },
                    arg_digest: d,
                    idempotent_write: true,
                    key_id: Some(7),
                    has_distinct_keys_proof: false,
                });
            }
            let new_ver = exec.clone();
            (exec, new_ver)
        },
        |(exec, new_ver)| {
            let tier = can_promote_idempotent_rewind(
                black_box(exec.as_slice()),
                black_box(new_ver.as_slice()),
            );
            assert!(matches!(
                tier,
                LivePatchTierDecision::Tier3EffectBoundaryDefer { .. }
            ));
            black_box(tier)
        },
    )?;
    log_rep(&reject_rep);
    reject_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_idempotent_policy_checks_o1_expect_zero_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "r9_idemp_policy_classify_o1_256_to_2048",
        256,
        9,
        |n| {
            let mut summaries = Vec::with_capacity(n);
            for i in 0..n {
                summaries.push(if i % 2 == 0 {
                    IdempotentWriteSummary::single_idempotent()
                } else {
                    IdempotentWriteSummary::resource_close()
                });
            }
            summaries
        },
        |summaries| {
            let idx = black_box(summaries.len() - 1);
            let s = black_box(&summaries[idx]);
            let mut acc = 0u64;
            for _ in 0..128 {
                let cur = black_box(s);
                let c = cur.classify() as u64;
                let r = u64::from(cur.allows_retry_or_hedge(false));
                let sp = u64::from(!cur.allows_speculation());
                let dce = u64::from(!cur.is_dead_effectless());
                let h = u64::from(!cur.allows_zero_trip_hoist());
                acc = acc.wrapping_add(c + r + sp + dce + h);
            }
            black_box(acc)
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_idempotent_effects_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_idemp_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_idemp_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_idemp_neg_sublinear",
        1024,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 1u64;
            for &x in xs {
                acc = acc.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

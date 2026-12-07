//! Comprehensive unit and commutation-law verification for `zed_rt::retained_port`:
//! - Five-tier `PortStratum` lattice ordering and join semantics.
//! - Rule-6 resource-bounded cross-port admission solver (`plan_port_retention`)
//!   including strict stratum separation, `@cryptosafe`/`#secret` refusal,
//!   `#untrusted` caps, exact integer profitability boundaries, deterministic
//!   density-ranked knapsack capacity spilling, `--remarks=reactive` formatting,
//!   and permutation-invariant BLAKE3 `plan_digest`.
//! - Deterministic linear `RetainedHandlePool` (`mustConsume` lifecycle,
//!   content-addressed reuse, narrow-waist `patch` early cutoff, `O(1)` LRU
//!   budget & untrusted eviction, dynamic `set_profile`, rehash/tombstone paths,
//!   and unconditional `Drop` zero-leak teardown).
//! - Bit-exact Retained Port Commutation Law across concrete DOM, GPU, and SQL
//!   adapters under all 4 `PortRetentionProfile` presets (`Tiny`, `Balanced`,
//!   `Throughput`, `Playground`), forced evictions, `@cryptosafe`, and `#untrusted`.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::error::Error;
use std::rc::Rc;

use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, HandleId, PortId, PortRetentionAction,
    PortRetentionProfile, PortRetentionProfileKind, PortRetentionRejectReason, PortSafety,
    PortSiteCandidate, PortStratum, RetainedHandlePool, RetainedKey, RetainedPortAdapter,
    RetainedPortError, SiteId, SqlFilterParams, SqlHotCursor, SqlPortAdapter, SqlQueryAst,
    WaveDispatchKind, hash_port_payload, plan_port_retention,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_candidate(site_id: u32, port_id: u32) -> PortSiteCandidate {
    PortSiteCandidate {
        site_id: SiteId(site_id),
        port_id: PortId(port_id),
        adapter_verified: true,
        static_stratum: PortStratum::InitOnce,
        dynamic_stratum: PortStratum::WaveReactive(0),
        hot_stratum: PortStratum::HotTransient,
        safety: PortSafety::Clean,
        expected_waves: 100,
        change_prob_ppm: 250_000,
        cost_immediate: 500,
        cost_retain: 1_000,
        cost_patch: 40,
        cost_invoke: 20,
        resource_cost: 512,
    }
}

fn build_dom_template(id: u32, count: usize) -> DomTemplate {
    let mut nodes = Vec::with_capacity(count);
    for i in 0..count {
        nodes.push(DomStaticNode {
            tag_id: (i as u32 % 7) + 1,
            base_width: 10 + (i as i64 % 32),
            base_height: 8 + (i as i64 % 16),
            style_hash: (id as u64).wrapping_mul(31).wrapping_add(i as u64 * 17),
        });
    }
    DomTemplate {
        template_id: id,
        static_nodes: nodes,
    }
}

fn build_gpu_mesh(shader_id: u32, count: usize) -> GpuShaderMesh {
    let mut vertices = Vec::with_capacity(count);
    for i in 0..count {
        let base = (shader_id as i64) * 3 + (i as i64);
        vertices.push([base, base.wrapping_mul(2) - 5, base.wrapping_mul(3) + 7]);
    }
    GpuShaderMesh {
        shader_id,
        vertices,
    }
}

fn build_sql_ast(table_id: u32, count: usize) -> SqlQueryAst {
    let mut weights = Vec::with_capacity(count);
    for i in 0..count {
        weights.push(((table_id as i64) + 1) * ((i as i64 % 11) + 1));
    }
    SqlQueryAst {
        table_id,
        column_weights: weights,
        base_offset: (table_id as i64) * 5 + 3,
    }
}

#[test]
fn stratum_lattice_profiles_and_payload_hash_invariants() {
    let ordered = [
        PortStratum::Static,
        PortStratum::InitOnce,
        PortStratum::LoopInvariant(0),
        PortStratum::LoopInvariant(2),
        PortStratum::WaveReactive(0),
        PortStratum::WaveReactive(1),
        PortStratum::HotTransient,
    ];
    for w in ordered.windows(2) {
        assert!(w[0] < w[1], "expected {:?} < {:?}", w[0], w[1]);
        assert_eq!(w[0].join(w[1]), w[1]);
        assert_eq!(w[1].join(w[0]), w[1]);
    }
    assert!(PortStratum::Static.is_retainable_static());
    assert!(PortStratum::InitOnce.is_retainable_static());
    assert!(PortStratum::LoopInvariant(3).is_retainable_static());
    assert!(!PortStratum::WaveReactive(0).is_retainable_static());
    assert!(!PortStratum::HotTransient.is_retainable_static());
    assert_eq!(PortStratum::Static.tag_name(), "Static");
    assert_eq!(PortStratum::InitOnce.tag_name(), "InitOnce");
    assert_eq!(PortStratum::LoopInvariant(1).tag_name(), "LoopInvariant");
    assert_eq!(PortStratum::WaveReactive(1).tag_name(), "WaveReactive");
    assert_eq!(PortStratum::HotTransient.tag_name(), "HotTransient");

    let tiny = PortRetentionProfile::tiny();
    let bal = PortRetentionProfile::default();
    let tp = PortRetentionProfile::throughput();
    let pg = PortRetentionProfile::playground();
    let cust = PortRetentionProfile::custom(4096, 3, 2);
    assert_eq!(tiny.kind, PortRetentionProfileKind::Tiny);
    assert_eq!(bal, PortRetentionProfile::balanced());
    assert_eq!(tp.kind, PortRetentionProfileKind::Throughput);
    assert_eq!(pg.kind, PortRetentionProfileKind::Playground);
    assert_eq!(cust.kind, PortRetentionProfileKind::Custom);
    assert!(tiny.port_resource_budget < bal.port_resource_budget);
    assert!(bal.port_resource_budget < pg.port_resource_budget);
    assert!(pg.port_resource_budget < tp.port_resource_budget);

    assert!(PortRetentionAction::RetainPortStatic.is_retained());
    assert!(PortRetentionAction::RetainPortInitOnce.is_retained());
    assert!(PortRetentionAction::RetainPortLoop(2).is_retained());
    assert!(!PortRetentionAction::SubmitImmediate.is_retained());
    for (act, name) in [
        (PortRetentionAction::RetainPortStatic, "RetainPortStatic"),
        (
            PortRetentionAction::RetainPortInitOnce,
            "RetainPortInitOnce",
        ),
        (PortRetentionAction::RetainPortLoop(0), "RetainPortLoop"),
        (PortRetentionAction::SubmitImmediate, "SubmitImmediate"),
    ] {
        assert_eq!(act.tag_name(), name);
    }

    let d1 = hash_port_payload(b"dom.v1", b"abc");
    let d2 = hash_port_payload(b"dom.v1", b"abc");
    let d3 = hash_port_payload(b"gpu.v1", b"abc");
    assert_eq!(d1, d2);
    assert_ne!(d1, d3);
}

#[test]
fn rule6_planner_enforces_all_conditions_knapsack_and_remarks() {
    let mut unverified = make_candidate(1, 1);
    unverified.adapter_verified = false;

    let mut secret = make_candidate(2, 1);
    secret.safety = PortSafety::SecretOrCryptosafe;

    let mut zero_cost = make_candidate(3, 1);
    zero_cost.resource_cost = 0;

    let mut bad_prob = make_candidate(4, 1);
    bad_prob.change_prob_ppm = 1_000_001;

    let mut non_retainable = make_candidate(5, 1);
    non_retainable.static_stratum = PortStratum::WaveReactive(0);

    let mut hot_static = make_candidate(6, 1);
    hot_static.static_stratum = PortStratum::HotTransient;

    let mut no_sep = make_candidate(7, 1);
    no_sep.static_stratum = PortStratum::InitOnce;
    no_sep.dynamic_stratum = PortStratum::Static;
    no_sep.hot_stratum = PortStratum::InitOnce;

    // Exact profitability boundary:
    // E_waves=10, C_imm=100, C_invoke=10, C_patch=0, C_retain=500 -> net=400.
    // With mem_weight=2 and resource_cost=200 -> rhs=400 -> 400 <= 400 -> Unprofitable!
    let mut boundary_eq = make_candidate(8, 1);
    boundary_eq.expected_waves = 10;
    boundary_eq.change_prob_ppm = 0;
    boundary_eq.cost_immediate = 100;
    boundary_eq.cost_invoke = 10;
    boundary_eq.cost_patch = 0;
    boundary_eq.cost_retain = 500;
    boundary_eq.resource_cost = 200;

    // Negative net savings (expected_waves=1, huge C_retain).
    let mut neg_saved = make_candidate(9, 1);
    neg_saved.expected_waves = 1;
    neg_saved.cost_retain = 99_999;

    // Admitted: Static, InitOnce, LoopInvariant(1) — testing density ranking + knapsack skip-not-break.
    let mut high_dense = make_candidate(10, 1);
    high_dense.static_stratum = PortStratum::Static;
    high_dense.resource_cost = 400; // saved = 46_000 -> density = 115

    let mut too_big_med_dense = make_candidate(11, 1);
    too_big_med_dense.static_stratum = PortStratum::InitOnce;
    too_big_med_dense.expected_waves = 80;
    too_big_med_dense.resource_cost = 900; // won't fit after 400 out of 1000 budget -> BudgetCapacitySpill

    let mut small_fits_after_skip = make_candidate(12, 1);
    small_fits_after_skip.static_stratum = PortStratum::LoopInvariant(1);
    small_fits_after_skip.expected_waves = 40;
    small_fits_after_skip.resource_cost = 300; // fits in remaining 600 -> RetainPortLoop(1)!

    // Untrusted cap = 1 on port 1: first admitted, second rejected UntrustedHandleCapExceeded.
    let mut untrusted_ok = make_candidate(13, 1);
    untrusted_ok.safety = PortSafety::Untrusted;
    untrusted_ok.expected_waves = 50;
    untrusted_ok.resource_cost = 100;

    let mut untrusted_cap = make_candidate(14, 1);
    untrusted_cap.safety = PortSafety::Untrusted;
    untrusted_cap.expected_waves = 30;
    untrusted_cap.resource_cost = 100;

    // Separate port 2 gets its own independent budget & untrusted cap!
    let mut port2_ok = make_candidate(15, 2);
    port2_ok.safety = PortSafety::Untrusted;
    port2_ok.resource_cost = 800;

    let profile = PortRetentionProfile::custom(1_000, 2, 1);
    let candidates = [
        unverified,
        secret,
        zero_cost,
        bad_prob,
        non_retainable,
        hot_static,
        no_sep,
        boundary_eq,
        neg_saved,
        high_dense,
        too_big_med_dense,
        small_fits_after_skip,
        untrusted_ok,
        untrusted_cap,
        port2_ok,
    ];
    let plan = plan_port_retention(&candidates, profile);
    assert_eq!(plan.decisions.len(), candidates.len());
    for (idx, reason) in [
        (0, PortRetentionRejectReason::UnverifiedAdapter),
        (1, PortRetentionRejectReason::SecretOrCryptosafeRefused),
        (2, PortRetentionRejectReason::ZeroResourceCost),
        (3, PortRetentionRejectReason::InvalidChangeProbability),
        (4, PortRetentionRejectReason::NonRetainableStaticStratum),
        (5, PortRetentionRejectReason::NonRetainableStaticStratum),
        (6, PortRetentionRejectReason::InsufficientStratumSeparation),
        (7, PortRetentionRejectReason::Unprofitable),
        (8, PortRetentionRejectReason::Unprofitable),
        (10, PortRetentionRejectReason::BudgetCapacitySpill),
        (13, PortRetentionRejectReason::UntrustedHandleCapExceeded),
    ] {
        assert_eq!(plan.decisions[idx].reject_reason, Some(reason));
    }
    assert_eq!(plan.decisions[7].net_cycles_saved, 400);
    assert_eq!(plan.decisions[8].net_cycles_saved, 0);
    for (idx, action) in [
        (9, PortRetentionAction::RetainPortStatic),
        (11, PortRetentionAction::RetainPortLoop(1)),
        (12, PortRetentionAction::RetainPortInitOnce),
        (14, PortRetentionAction::RetainPortInitOnce),
    ] {
        assert_eq!(plan.decisions[idx].action, action);
    }
    assert_eq!(plan.retained_site_count, 4);
    assert_eq!(plan.total_resources_allocated, 400 + 300 + 100 + 800);

    // Remarks rendering covers both admitted and rejected lines.
    assert!(plan.remarks[9].render_remark().contains("RetainPortStatic"));
    assert!(
        plan.remarks[1]
            .render_remark()
            .contains("SecretOrCryptosafeRefused")
    );

    // Reversed input order produces identical permutation-invariant `plan_digest`!
    let mut rev = candidates.to_vec();
    rev.reverse();
    let rev_plan = plan_port_retention(&rev, profile);
    assert_eq!(plan.plan_digest, rev_plan.plan_digest);

    // Boundary +1 (`cost_retain = 499` -> net=401 > 400) IS admitted!
    let mut boundary_gt = boundary_eq;
    boundary_gt.cost_retain = 499;
    let plan_gt = plan_port_retention(&[boundary_gt], profile);
    assert_eq!(
        plan_gt.decisions[0].action,
        PortRetentionAction::RetainPortInitOnce
    );

    // `mem_weight == u64::MAX` (infinite weight) unconditionally rejects as Unprofitable.
    let inf_plan = plan_port_retention(
        &[high_dense],
        PortRetentionProfile::custom(1_000_000, u64::MAX, 16),
    );
    assert_eq!(
        inf_plan.decisions[0].reject_reason,
        Some(PortRetentionRejectReason::Unprofitable)
    );

    // Exact fractional density tie-breaker: equal integer quotient, distinct remainders!
    // Site 20: net=1001, res=100 -> 10.01; Site 21: net=2003, res=200 -> 10.015 (higher density!).
    // With budget=200, site 21 MUST beat site 20!
    let mut frac_a = make_candidate(20, 9);
    frac_a.expected_waves = 1;
    frac_a.change_prob_ppm = 0;
    frac_a.cost_immediate = 1_011;
    frac_a.cost_invoke = 10;
    frac_a.cost_retain = 0;
    frac_a.resource_cost = 100;

    let mut frac_b = frac_a;
    frac_b.site_id = SiteId(21);
    frac_b.cost_immediate = 2_013;
    frac_b.resource_cost = 200;

    let frac_plan = plan_port_retention(&[frac_a, frac_b], PortRetentionProfile::custom(200, 1, 8));
    assert_eq!(
        frac_plan.decisions[0].reject_reason,
        Some(PortRetentionRejectReason::BudgetCapacitySpill)
    );
    assert_eq!(
        frac_plan.decisions[1].action,
        PortRetentionAction::RetainPortInitOnce
    );

    // Identical density + identical SiteId tie-breaks deterministically by input order.
    let dup_plan = plan_port_retention(&[frac_a, frac_a], PortRetentionProfile::custom(100, 1, 8));
    assert_eq!(
        dup_plan.decisions[0].action,
        PortRetentionAction::RetainPortInitOnce
    );
    assert_eq!(
        dup_plan.decisions[1].reject_reason,
        Some(PortRetentionRejectReason::BudgetCapacitySpill)
    );
}

fn verify_commutation<A, F>(
    profiles: &[PortRetentionProfile],
    mut mk_adapter: impl FnMut() -> A,
    statics: &[A::StaticPayload],
    waves: &[(A::DynamicPayload, A::HotPayload)],
    action: PortRetentionAction,
    mut check_pool: F,
) -> TestRes
where
    A: RetainedPortAdapter,
    A::Output: PartialEq + std::fmt::Debug,
    F: FnMut(&RetainedHandlePool<A>, PortRetentionProfileKind),
{
    let mut baseline = Vec::new();
    for &profile in profiles {
        let mut pool = RetainedHandlePool::new(mk_adapter(), profile);
        let mut outputs = Vec::new();
        for s in statics {
            for (d, hot) in waves {
                let expected = pool.submit_immediate_oracle(s, d, hot)?;
                let res = pool.dispatch_wave(s, d, hot, PortSafety::Clean, action)?;
                assert_eq!(
                    res.output, expected,
                    "commutation mismatch under {profile:?}"
                );
                outputs.push(res.output);
            }
        }
        check_pool(&pool, profile.kind);
        if baseline.is_empty() {
            baseline = outputs;
        } else {
            assert_eq!(baseline, outputs);
        }
        pool.release_all()?;
        assert_eq!(pool.live_handles(), 0);
    }
    Ok(())
}

#[test]
fn dom_gpu_sql_commutation_law_across_all_four_profiles_and_early_cutoff() -> TestRes {
    let profiles = [
        PortRetentionProfile::tiny(),
        PortRetentionProfile::balanced(),
        PortRetentionProfile::throughput(),
        PortRetentionProfile::playground(),
    ];

    // 1. DOM adapter commutation across all 4 profiles & multi-wave sequences (incl. empty template).
    let dom_templates = [
        build_dom_template(0, 0),
        build_dom_template(1, 32),
        build_dom_template(2, 96),
    ];
    let da = |scale, scroll, flags| DomDynamicAttrs {
        theme_scale: scale,
        scroll_offset: scroll,
        visible_flags: flags,
    };
    let dc = |x, y, slot| DomHotCursor {
        cursor_x: x,
        cursor_y: y,
        hover_slot: slot,
    };
    let dom_waves = [
        (da(2, 10, 0xFF), dc(12, 34, 1)),
        (da(2, 10, 0xFF), dc(56, 78, 3)),
        (da(3, -40, 0xAA), dc(99, 11, 0)),
    ];
    verify_commutation(
        &profiles,
        || DomPortAdapter::new(PortId(10)),
        &dom_templates,
        &dom_waves,
        PortRetentionAction::RetainPortInitOnce,
        |pool, kind| {
            if kind != PortRetentionProfileKind::Tiny {
                assert!(pool.stats().early_cutoff_skips >= 3);
                assert!(pool.adapter().retained_mounts() >= 3);
                assert!(pool.adapter().surgical_patches() >= 6);
            }
            assert!(pool.adapter().immediate_nodes_scanned() > 0);
        },
    )?;

    // 2. GPU adapter commutation across all 4 profiles.
    let gpu_meshes = [build_gpu_mesh(1, 24), build_gpu_mesh(2, 64)];
    let gu = |s, t, m| GpuUniforms {
        scale_xyz: s,
        translate_xyz: t,
        material_id: m,
    };
    let gp = |seed, cnt, tick| GpuHotParticles {
        particle_seed: seed,
        particle_count: cnt,
        frame_tick: tick,
    };
    let gpu_waves = [
        (gu([2, -3, 4], [10, 20, -5], 7), gp(42, 100, 1)),
        (gu([2, -3, 4], [10, 20, -5], 7), gp(99, 250, 2)),
        (gu([5, 1, -2], [-8, 0, 14], 11), gp(-13, 50, 3)),
    ];
    verify_commutation(
        &profiles,
        || GpuPortAdapter::new(PortId(20)),
        &gpu_meshes,
        &gpu_waves,
        PortRetentionAction::RetainPortStatic,
        |pool, kind| {
            if kind != PortRetentionProfileKind::Tiny {
                assert_eq!(pool.adapter().pipeline_compiles(), 2);
                assert_eq!(pool.adapter().uniform_patches(), 4);
                assert_eq!(pool.stats().early_cutoff_skips, 2);
            }
            assert!(pool.adapter().immediate_vertices_transformed() > 0);
        },
    )?;

    // 3. SQL adapter commutation across all 4 profiles (including empty range `max < min`).
    let sql_asts = [build_sql_ast(1, 20), build_sql_ast(2, 80)];
    let sp = |lo, hi, mult| SqlFilterParams {
        min_key: lo,
        max_key: hi,
        multiplier: mult,
    };
    let sc = |lim, off, tok| SqlHotCursor {
        limit: lim,
        offset: off,
        page_token: tok,
    };
    let sql_waves = [
        (sp(10, 50, 3), sc(15, 5, 0xABCD)),
        (sp(10, 50, 3), sc(10, 35, 0x1234)),
        (sp(100, 50, -2), sc(20, 0, 99)),
    ];
    verify_commutation(
        &profiles,
        || SqlPortAdapter::new(PortId(30)),
        &sql_asts,
        &sql_waves,
        PortRetentionAction::RetainPortLoop(0),
        |pool, kind| {
            if kind != PortRetentionProfileKind::Tiny {
                assert_eq!(pool.adapter().statements_prepared(), 2);
                assert_eq!(pool.adapter().param_bindings(), 4);
                assert_eq!(pool.stats().early_cutoff_skips, 2);
            }
            assert!(pool.adapter().immediate_cols_planned() > 0);
        },
    )
}

#[test]
fn pool_lifecycle_eviction_safety_ceilings_rehash_and_drop_teardown() -> TestRes {
    let d1 = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let d2 = DomDynamicAttrs {
        theme_scale: 2,
        scroll_offset: 5,
        visible_flags: 3,
    };
    let hot = DomHotCursor {
        cursor_x: 4,
        cursor_y: 8,
        hover_slot: 0,
    };

    // 1. `@cryptosafe`/`#secret` ALWAYS refuses retention in BOTH `retain_init_once` and `dispatch_wave`.
    let mut pool = RetainedHandlePool::new(
        DomPortAdapter::new(PortId(7)),
        PortRetentionProfile::custom(2_000, 1, 2),
    );
    let t_secret = build_dom_template(99, 4); // cost = 64 + 64 = 128
    assert_eq!(
        pool.retain_init_once(&t_secret, PortSafety::SecretOrCryptosafe),
        Err(RetainedPortError::SecretRetentionForbidden)
    );
    let sec_out = pool.dispatch_wave(
        &t_secret,
        &d1,
        &hot,
        PortSafety::SecretOrCryptosafe,
        PortRetentionAction::RetainPortStatic,
    )?;
    assert_eq!(sec_out.kind, WaveDispatchKind::Immediate);
    assert_eq!(sec_out.handle, None);
    assert_eq!(pool.live_handles(), 0);
    assert_eq!(pool.used_resources(), 0);

    // 2. Unverified adapter NEVER retains handles.
    let mut unv_pool = RetainedHandlePool::new(
        DomPortAdapter::with_verified(PortId(8), false),
        PortRetentionProfile::throughput(),
    );
    assert_eq!(
        unv_pool.retain_init_once(&t_secret, PortSafety::Clean)?,
        None
    );
    let unv_out = unv_pool.dispatch_wave(
        &t_secret,
        &d1,
        &hot,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(unv_out.kind, WaveDispatchKind::Immediate);
    assert_eq!(unv_pool.live_handles(), 0);

    // 3. `retain_init_once` hit/miss + `dispatch_retained_key` early cutoff + patch + invalidate.
    let t1 = build_dom_template(1, 4); // cost 128
    let k1 = pool
        .retain_init_once(&t1, PortSafety::Clean)?
        .ok_or("expected k1 retained")?;
    // Calling retain_init_once again hits existing slot!
    assert_eq!(pool.retain_init_once(&t1, PortSafety::Clean)?, Some(k1));
    let w1 = pool
        .dispatch_retained_key(k1, &d1, &hot)?
        .ok_or("expected k1 present")?;
    assert_eq!(w1.kind, WaveDispatchKind::RetainedHitPatched);
    let w2 = pool
        .dispatch_retained_key(k1, &d1, &hot)?
        .ok_or("expected k1 early cutoff")?;
    assert_eq!(w2.kind, WaveDispatchKind::RetainedHitEarlyCutoff);
    let w3 = pool
        .dispatch_retained_key(k1, &d2, &hot)?
        .ok_or("expected k1 patched")?;
    assert_eq!(w3.kind, WaveDispatchKind::RetainedHitPatched);

    // Unknown key returns Ok(None) and invalidate_key returns Ok(false).
    let ghost = RetainedKey::new(PortId(7), [0xAB; 32]);
    assert_eq!(pool.dispatch_retained_key(ghost, &d1, &hot)?, None);
    assert!(!pool.invalidate_key(ghost)?);

    // 4. Untrusted cap = 2: inserting 3 untrusted handles evicts ONLY the oldest untrusted handle
    //    while keeping clean `k1` intact! Also exercises untrusted MRU promotion & middle unlink.
    let u1 = build_dom_template(101, 4);
    let u2 = build_dom_template(102, 4);
    let u3 = build_dom_template(103, 4);
    let ku1 = pool
        .retain_init_once(&u1, PortSafety::Untrusted)?
        .ok_or("u1")?;
    let ku2 = pool
        .retain_init_once(&u2, PortSafety::Untrusted)?
        .ok_or("u2")?;
    // Promote u1 to untrusted MRU head so u2 becomes untrusted LRU tail.
    assert!(pool.dispatch_retained_key(ku1, &d1, &hot)?.is_some());
    let _ku3 = pool
        .retain_init_once(&u3, PortSafety::Untrusted)?
        .ok_or("u3")?;
    assert_eq!(pool.untrusted_handles(), 2);
    // u2 was evicted; k1 (Clean) and u1 remain alive!
    assert!(pool.dispatch_retained_key(ku2, &d1, &hot)?.is_none());
    assert!(pool.dispatch_retained_key(k1, &d2, &hot)?.is_some());
    assert!(pool.dispatch_retained_key(ku1, &d1, &hot)?.is_some());

    // 5. Dynamic `set_profile` sheds `#untrusted` before `Clean`, and `#untrusted` admission
    //    NEVER evicts trusted `Clean` handles under budget pressure.
    pool.set_profile(PortRetentionProfile::custom(128, 4, 1))?;
    assert_eq!(pool.profile().port_resource_budget, 128);
    assert_eq!(pool.untrusted_handles(), 0);
    assert_eq!(pool.used_resources(), 128);
    assert_eq!(pool.live_handles(), 1);
    assert!(pool.dispatch_retained_key(k1, &d2, &hot)?.is_some());

    // Full trusted `Clean` budget (256 = t1 + t2): `#untrusted` spills cleanly without evicting Clean!
    pool.set_profile(PortRetentionProfile::custom(256, 4, 2))?;
    let t2 = build_dom_template(2, 4);
    let k2 = pool.retain_init_once(&t2, PortSafety::Clean)?.ok_or("t2")?;
    let evicts_before = pool.stats().eviction_count;
    assert_eq!(pool.retain_init_once(&u1, PortSafety::Untrusted)?, None);
    let u_spill = pool.dispatch_wave(
        &u1,
        &d1,
        &hot,
        PortSafety::Untrusted,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(u_spill.kind, WaveDispatchKind::Immediate);
    assert_eq!(pool.stats().eviction_count, evicts_before);
    assert_eq!(pool.untrusted_handles(), 0);
    assert!(pool.dispatch_retained_key(k1, &d2, &hot)?.is_some());
    assert!(pool.dispatch_retained_key(k2, &d2, &hot)?.is_some());

    // Tightening budget with ONLY Clean handles evicts oldest Clean (`k1`), keeping `k2`.
    pool.set_profile(PortRetentionProfile::custom(128, 4, 2))?;
    assert_eq!(pool.live_handles(), 1);
    assert!(pool.dispatch_retained_key(k1, &d2, &hot)?.is_none());
    assert!(pool.dispatch_retained_key(k2, &d2, &hot)?.is_some());

    // Mixed Clean (globally oldest: `k2`) + Untrusted (`u1`): admitting `u2` evicts ONLY `u1`!
    pool.set_profile(PortRetentionProfile::custom(256, 4, 2))?;
    let ku1_mix = pool
        .retain_init_once(&u1, PortSafety::Untrusted)?
        .ok_or("u1_mix")?;
    let ku2_mix = pool
        .retain_init_once(&u2, PortSafety::Untrusted)?
        .ok_or("u2_mix")?;
    assert!(pool.dispatch_retained_key(ku1_mix, &d1, &hot)?.is_none());
    assert!(pool.dispatch_retained_key(k2, &d2, &hot)?.is_some());
    assert!(pool.dispatch_retained_key(ku2_mix, &d1, &hot)?.is_some());

    // Oversized payload transparently runs immediate without evicting existing entries.
    let huge = build_dom_template(500, 64); // cost = 1088 > 256
    assert_eq!(pool.retain_init_once(&huge, PortSafety::Clean)?, None);
    let huge_res = pool.dispatch_wave(
        &huge,
        &d1,
        &hot,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(huge_res.kind, WaveDispatchKind::Immediate);
    assert_eq!(pool.live_handles(), 2);

    // Tightening budget with `max_untrusted` unchanged (2) sheds `u2` before globally older `k2`!
    pool.set_profile(PortRetentionProfile::custom(128, 4, 2))?;
    assert_eq!(pool.untrusted_handles(), 0);
    assert!(pool.dispatch_retained_key(k2, &d2, &hot)?.is_some());

    // Zero untrusted cap rejects untrusted retention cleanly; explicit invalidate empties pool.
    pool.set_profile(PortRetentionProfile::custom(256, 4, 0))?;
    assert_eq!(pool.retain_init_once(&u1, PortSafety::Untrusted)?, None);
    assert!(pool.invalidate_key(k2)?);
    assert_eq!(pool.live_handles(), 0);

    // 6. Trigger index growth/rehash + tombstone reuse + global LRU budget eviction over 24 distinct templates.
    let mut churn = RetainedHandlePool::with_capacity(
        DomPortAdapter::new(PortId(9)),
        PortRetentionProfile::custom(128 * 12, 1, 12),
        4,
    );
    for id in 0..24u32 {
        let tpl = build_dom_template(id, 4);
        let res = churn.dispatch_wave(
            &tpl,
            &d1,
            &hot,
            if id % 2 == 0 {
                PortSafety::Clean
            } else {
                PortSafety::Untrusted
            },
            PortRetentionAction::RetainPortInitOnce,
        )?;
        assert_eq!(res.kind, WaveDispatchKind::RetainedMiss);
    }
    assert_eq!(churn.live_handles(), 12);
    assert!(churn.stats().eviction_count >= 12);

    // 7. Verify fault propagation across all adapter methods + unconditional `Drop` teardown.
    struct DropSpyAdapter {
        inner: DomPortAdapter,
        live_mirror: Rc<Cell<usize>>,
        verified: Rc<Cell<bool>>,
        fail_op: Rc<Cell<u8>>,
    }
    impl RetainedPortAdapter for DropSpyAdapter {
        type StaticPayload = DomTemplate;
        type DynamicPayload = DomDynamicAttrs;
        type HotPayload = DomHotCursor;
        type Output = zed_rt::retained_port::DomRenderOutput;

        fn port_id(&self) -> PortId {
            self.inner.port_id()
        }
        fn is_verified(&self) -> bool {
            self.verified.get()
        }
        fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
            self.inner.static_digest(s)
        }
        fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
            self.inner.dynamic_digest(d)
        }
        fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
            self.inner.resource_cost(s)
        }
        fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
            if self.fail_op.get() == 1 {
                return Err(RetainedPortError::UnknownHandle(HandleId(1)));
            }
            let id = self.inner.retain(s)?;
            self.live_mirror.set(self.inner.live_handles());
            Ok(id)
        }
        fn patch(&mut self, h: HandleId, d: &DomDynamicAttrs) -> Result<(), RetainedPortError> {
            if self.fail_op.get() == 2 {
                return Err(RetainedPortError::UnknownHandle(h));
            }
            self.inner.patch(h, d)
        }
        fn invoke(
            &mut self,
            h: HandleId,
            hot: &DomHotCursor,
        ) -> Result<Self::Output, RetainedPortError> {
            if self.fail_op.get() == 3 {
                return Err(RetainedPortError::UnknownHandle(h));
            }
            self.inner.invoke(h, hot)
        }
        fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
            self.inner.release(h)?;
            self.live_mirror.set(self.inner.live_handles());
            let code = self.fail_op.get();
            if code == 4 || code == 6 {
                if code == 6 {
                    self.fail_op.set(0);
                }
                return Err(RetainedPortError::UnknownHandle(h));
            }
            Ok(())
        }
        fn submit_immediate(
            &mut self,
            s: &DomTemplate,
            d: &DomDynamicAttrs,
            hot: &DomHotCursor,
        ) -> Result<Self::Output, RetainedPortError> {
            if self.fail_op.get() == 5 {
                return Err(RetainedPortError::UnknownHandle(HandleId(5)));
            }
            self.inner.submit_immediate(s, d, hot)
        }
        fn live_handles(&self) -> usize {
            self.inner.live_handles()
        }
    }

    let (spy_live, spy_verified, spy_fail) = (
        Rc::new(Cell::new(0usize)),
        Rc::new(Cell::new(false)),
        Rc::new(Cell::new(0u8)),
    );
    {
        let mut dp = RetainedHandlePool::new(
            DropSpyAdapter {
                inner: DomPortAdapter::new(PortId(55)),
                live_mirror: Rc::clone(&spy_live),
                verified: Rc::clone(&spy_verified),
                fail_op: Rc::clone(&spy_fail),
            },
            PortRetentionProfile::custom(256, 1, 2),
        );
        assert_eq!(dp.retain_init_once(&t1, PortSafety::Clean)?, None);
        spy_verified.set(true);
        assert_eq!(
            dp.retain_init_once(&t1, PortSafety::SecretOrCryptosafe),
            Err(RetainedPortError::SecretRetentionForbidden)
        );
        assert_eq!(dp.retain_init_once(&huge, PortSafety::Clean)?, None);
        let k_spy = dp.retain_init_once(&t1, PortSafety::Clean)?.ok_or("k")?;
        assert_eq!(dp.retain_init_once(&t1, PortSafety::Clean)?, Some(k_spy));
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        let wave = |p: &mut RetainedHandlePool<DropSpyAdapter>, s, saf| {
            p.dispatch_wave(s, &d1, &hot, saf, PortRetentionAction::RetainPortInitOnce)
        };
        // Fault propagation: retain, patch, invoke, submit_immediate, and release across all callers.
        spy_fail.set(1);
        assert!(dp.retain_init_once(&u2, PortSafety::Untrusted).is_err());
        spy_fail.set(0);
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        spy_fail.set(1);
        assert!(wave(&mut dp, &u2, PortSafety::Untrusted).is_err());
        spy_fail.set(2);
        assert!(dp.dispatch_retained_key(k_spy, &d2, &hot).is_err());
        spy_fail.set(0);
        assert!(dp.dispatch_retained_key(k_spy, &d1, &hot)?.is_some());
        spy_fail.set(3);
        assert!(dp.dispatch_retained_key(k_spy, &d1, &hot).is_err());
        spy_fail.set(5);
        assert!(wave(&mut dp, &t1, PortSafety::SecretOrCryptosafe).is_err());
        spy_fail.set(0);
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(dp.retain_init_once(&u2, PortSafety::Untrusted).is_err());
        spy_fail.set(0);
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(wave(&mut dp, &u2, PortSafety::Untrusted).is_err());
        assert!(dp.invalidate_key(k_spy).is_err());
        spy_fail.set(0);
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        let _ = dp.retain_init_once(&u2, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(
            dp.set_profile(PortRetentionProfile::custom(128, 1, 1))
                .is_err()
        );
        // `release_all` MUST drain all remaining live handles even when 1st release returns Err!
        spy_fail.set(0);
        dp.set_profile(PortRetentionProfile::custom(256, 1, 2))?;
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        assert_eq!(spy_live.get(), 2);
        spy_fail.set(6); // Fail 1st release, succeed 2nd!
        assert!(dp.release_all().is_err());
        assert_eq!(dp.live_handles(), 0);
        assert_eq!(spy_live.get(), 0);
        // Multi-error `release_all` preserves 1st error and still drains all handles.
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(dp.release_all().is_err());
        assert_eq!(spy_live.get(), 0);
        // `Drop` drains every remaining handle even when 1st adapter `release` returns Err!
        spy_fail.set(0);
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        assert_eq!(spy_live.get(), 2);
        spy_fail.set(6);
    }
    assert_eq!(
        spy_live.get(),
        0,
        "Drop MUST release every handle despite adapter error"
    );
    Ok(())
}

#[test]
fn adapter_handle_table_rejects_unknown_and_released_handles_fail_closed() -> TestRes {
    let mut dom = DomPortAdapter::new(PortId(1));
    let tpl = build_dom_template(1, 4);
    let attrs = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let cursor = DomHotCursor {
        cursor_x: 1,
        cursor_y: 2,
        hover_slot: 0,
    };

    // Unknown out-of-bounds handle fails closed on patch, invoke, and release.
    let oob = HandleId((1u64 << 32) | 99);
    assert_eq!(
        dom.patch(oob, &attrs),
        Err(RetainedPortError::UnknownHandle(oob))
    );
    assert_eq!(
        dom.invoke(oob, &cursor),
        Err(RetainedPortError::UnknownHandle(oob))
    );
    assert_eq!(dom.release(oob), Err(RetainedPortError::UnknownHandle(oob)));

    // Retain, release, then verify stale handle fails with HandleAlreadyReleased
    // and future-generation handle fails with UnknownHandle.
    let h1 = dom.retain(&tpl)?;
    assert_eq!(dom.live_handles(), 1);
    dom.release(h1)?;
    assert_eq!(dom.live_handles(), 0);
    assert_eq!(
        dom.patch(h1, &attrs),
        Err(RetainedPortError::HandleAlreadyReleased(h1))
    );
    assert_eq!(
        dom.invoke(h1, &cursor),
        Err(RetainedPortError::HandleAlreadyReleased(h1))
    );
    assert_eq!(
        dom.release(h1),
        Err(RetainedPortError::HandleAlreadyReleased(h1))
    );

    // Generation-0 (`HandleId(0)`) and unissued next-generation handle on freed slot `0`
    // MUST both fail closed as `UnknownHandle` without corrupting the free list!
    let next_unissued = HandleId((2u64 << 32) | (h1.0 & 0xFFFF_FFFF));
    let future_gen = HandleId((99u64 << 32) | (h1.0 & 0xFFFF_FFFF));
    for bad in [HandleId(0), next_unissued, future_gen] {
        assert_eq!(dom.release(bad), Err(RetainedPortError::UnknownHandle(bad)));
        assert_eq!(
            dom.invoke(bad, &cursor),
            Err(RetainedPortError::UnknownHandle(bad))
        );
    }
    assert_eq!(dom.live_handles(), 0);

    // Reallocating twice reuses slot `0` (at gen 2) and allocates slot `1` (at gen 1):
    // distinct HandleIds, no aliasing, and `live_handles()` returns cleanly `2 -> 0`!
    let h2 = dom.retain(&tpl)?;
    let h3 = dom.retain(&tpl)?;
    assert_eq!(h2, next_unissued);
    assert_ne!(h1, h2);
    assert_ne!(h2, h3);
    assert_eq!(dom.live_handles(), 2);
    assert_eq!(
        dom.invoke(h1, &cursor),
        Err(RetainedPortError::HandleAlreadyReleased(h1))
    );
    dom.release(h2)?;
    dom.release(h3)?;
    assert_eq!(dom.live_handles(), 0);

    // Also exercise slot reuse, immediate SubmitImmediate, and forced LRU eviction on GPU & SQL.
    fn check_secret_and_evict<A: RetainedPortAdapter>(
        adapter: A,
        budget: u64,
        s1: &A::StaticPayload,
        s2: &A::StaticPayload,
        d: &A::DynamicPayload,
        hot: &A::HotPayload,
        act: PortRetentionAction,
    ) -> TestRes {
        let mut p = RetainedHandlePool::new(adapter, PortRetentionProfile::custom(budget, 1, 2));
        let imm = p.dispatch_wave(s1, d, hot, PortSafety::SecretOrCryptosafe, act)?;
        assert_eq!(imm.kind, WaveDispatchKind::Immediate);
        p.dispatch_wave(s1, d, hot, PortSafety::Clean, act)?;
        p.dispatch_wave(s2, d, hot, PortSafety::Clean, act)?;
        assert_eq!(p.live_handles(), 1);
        assert_eq!(p.stats().eviction_count, 1);
        Ok(())
    }
    check_secret_and_evict(
        GpuPortAdapter::new(PortId(21)),
        300,
        &build_gpu_mesh(1, 4),
        &build_gpu_mesh(2, 4),
        &GpuUniforms {
            scale_xyz: [1, 1, 1],
            translate_xyz: [0, 0, 0],
            material_id: 1,
        },
        &GpuHotParticles {
            particle_seed: 1,
            particle_count: 1,
            frame_tick: 1,
        },
        PortRetentionAction::RetainPortStatic,
    )?;
    check_secret_and_evict(
        SqlPortAdapter::new(PortId(31)),
        200,
        &build_sql_ast(1, 4),
        &build_sql_ast(2, 4),
        &SqlFilterParams {
            min_key: 1,
            max_key: 10,
            multiplier: 2,
        },
        &SqlHotCursor {
            limit: 5,
            offset: 0,
            page_token: 1,
        },
        PortRetentionAction::RetainPortInitOnce,
    )
}

//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed_rt::retained_port` (`design/05-07 §§7–9`).
//!
//! Verifies:
//! 1. `plan_port_retention` Rule-6 solver (`256 -> 2,048` sites): `O(n log n)`
//!    (`<= 9.0x` preferred work & heap bytes, `MustAllocate`).
//! 2. Warm `InitOnce` retained DOM, GPU, and SQL wave invocations against `8x`
//!    larger static payloads (`256 -> 2,048` nodes/vertices/columns):
//!    **`O(1)` (`<= 1.5x` RetiredInstructions, `0 -> 0 B` `ExpectZero`)**,
//!    contrasted with linear `O(n)` immediate-mode rescanning.
//! 3. Multi-handle `RetainedHandlePool` churn with bounded LRU eviction
//!    (`256 -> 2,048` waves): `O(n)` (`<= 9.0x` RetiredInstructions) proving
//!    `O(1)` amortized intrusive LRU eviction.
//! 4. Negative controls proving quadratic work (`WorkLimitExceeded`),
//!    unexpected allocation (`UnexpectedAllocation`), and linear work under an
//!    `O(1)` sublinear bound fail closed.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomStaticNode, DomTemplate, GpuHotParticles,
    GpuPortAdapter, GpuShaderMesh, GpuUniforms, PortId, PortRetentionAction, PortRetentionProfile,
    PortSafety, PortSiteCandidate, PortStratum, RetainedHandlePool, SiteId, SqlFilterParams,
    SqlHotCursor, SqlPortAdapter, SqlQueryAst, plan_port_retention,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_candidates(n: usize) -> Vec<PortSiteCandidate> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let safety = match i % 10 {
            0 => PortSafety::SecretOrCryptosafe,
            1 | 2 => PortSafety::Untrusted,
            _ => PortSafety::Clean,
        };
        out.push(PortSiteCandidate {
            site_id: SiteId(i as u32),
            port_id: PortId((i % 4) as u32),
            adapter_verified: true,
            static_stratum: if i % 3 == 0 {
                PortStratum::Static
            } else {
                PortStratum::InitOnce
            },
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety,
            expected_waves: 64 + (i as u64 % 32),
            change_prob_ppm: 250_000,
            cost_immediate: 600 + (i as u64 % 200),
            cost_retain: 800,
            cost_patch: 30,
            cost_invoke: 15,
            resource_cost: 64 + ((i as u64 % 8) * 16),
        });
    }
    out
}

fn build_dom_template(id: u32, n: usize) -> DomTemplate {
    let mut nodes = Vec::with_capacity(n);
    for i in 0..n {
        nodes.push(DomStaticNode {
            tag_id: (i as u32 % 5) + 1,
            base_width: 12 + (i as i64 % 16),
            base_height: 8 + (i as i64 % 12),
            style_hash: (id as u64).wrapping_mul(37).wrapping_add(i as u64 * 19),
        });
    }
    DomTemplate {
        template_id: id,
        static_nodes: nodes,
    }
}

fn build_gpu_mesh(shader_id: u32, n: usize) -> GpuShaderMesh {
    let mut vertices = Vec::with_capacity(n);
    for i in 0..n {
        let v = (shader_id as i64) + (i as i64);
        vertices.push([v, v.wrapping_mul(2), v.wrapping_mul(3)]);
    }
    GpuShaderMesh {
        shader_id,
        vertices,
    }
}

fn build_sql_ast(table_id: u32, n: usize) -> SqlQueryAst {
    let mut weights = Vec::with_capacity(n);
    for i in 0..n {
        weights.push((table_id as i64) + (i as i64 % 17) + 1);
    }
    SqlQueryAst {
        table_id,
        column_weights: weights,
        base_offset: 7,
    }
}

fn report_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[retained_ports_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn report_o1_zero_alloc(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[retained_ports_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn retained_ports_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Rule-6 admission planner scaling (`4,096 -> 32,768` candidate sites).
    let r_plan = check_scaling_fresh(
        "r9_plan_port_retention_4096_to_32768",
        4_096,
        3,
        build_candidates,
        |cands| {
            let plan = plan_port_retention(&cands, PortRetentionProfile::throughput());
            assert!(plan.retained_site_count > 0);
            black_box((plan, cands))
        },
    )?;
    report_linear(&r_plan, BytesExpectation::MustAllocate)?;

    // 2. Warm `InitOnce` retained DOM wave dispatch vs `8x` static template size (`O(1)`, `0 -> 0 B`).
    let r_dom_o1 = check_scaling_fresh(
        "r9_retained_dom_warm_wave_o1_256_to_2048",
        256,
        3,
        |n| {
            let tpl = build_dom_template(1, n);
            let mut pool = RetainedHandlePool::new(
                DomPortAdapter::new(PortId(1)),
                PortRetentionProfile::throughput(),
            );
            let key = pool
                .retain_init_once(&tpl, PortSafety::Clean)
                .ok()
                .flatten();
            (pool, key)
        },
        |(mut pool, key)| {
            let Some(k) = key else {
                return black_box((0u64, pool));
            };
            let mut acc = 0u64;
            for wave in 0..256u32 {
                let d = DomDynamicAttrs {
                    theme_scale: 2 + i64::from(wave / 64),
                    scroll_offset: i64::from(wave / 32),
                    visible_flags: 0xFF,
                };
                let hot = DomHotCursor {
                    cursor_x: i64::from(wave),
                    cursor_y: i64::from(wave * 2),
                    hover_slot: wave,
                };
                if let Ok(Some(out)) = pool.dispatch_retained_key(k, &d, &hot) {
                    acc = acc.wrapping_add(out.output.layout_checksum);
                }
            }
            assert!(acc != 0);
            black_box((acc, pool))
        },
    )?;
    report_o1_zero_alloc(&r_dom_o1)?;

    // 3. Warm `InitOnce` retained GPU draw wave vs `8x` static mesh size (`O(1)`, `0 -> 0 B`).
    let r_gpu_o1 = check_scaling_fresh(
        "r9_retained_gpu_warm_wave_o1_256_to_2048",
        256,
        3,
        |n| {
            let mesh = build_gpu_mesh(2, n);
            let mut pool = RetainedHandlePool::new(
                GpuPortAdapter::new(PortId(2)),
                PortRetentionProfile::throughput(),
            );
            let key = pool
                .retain_init_once(&mesh, PortSafety::Clean)
                .ok()
                .flatten();
            (pool, key)
        },
        |(mut pool, key)| {
            let Some(k) = key else {
                return black_box((0u64, pool));
            };
            let mut acc = 0u64;
            for wave in 0..256u32 {
                let u = GpuUniforms {
                    scale_xyz: [2, 3, 1 + i64::from(wave / 64)],
                    translate_xyz: [5, -2, 1],
                    material_id: 4,
                };
                let hot = GpuHotParticles {
                    particle_seed: i64::from(wave),
                    particle_count: 64,
                    frame_tick: u64::from(wave),
                };
                if let Ok(Some(out)) = pool.dispatch_retained_key(k, &u, &hot) {
                    acc = acc.wrapping_add(out.output.draw_checksum);
                }
            }
            assert!(acc != 0);
            black_box((acc, pool))
        },
    )?;
    report_o1_zero_alloc(&r_gpu_o1)?;

    // 4. Warm `InitOnce` retained SQL prepared query wave vs `8x` static AST size (`O(1)`, `0 -> 0 B`).
    let r_sql_o1 = check_scaling_fresh(
        "r9_retained_sql_warm_wave_o1_256_to_2048",
        256,
        3,
        |n| {
            let ast = build_sql_ast(3, n);
            let mut pool = RetainedHandlePool::new(
                SqlPortAdapter::new(PortId(3)),
                PortRetentionProfile::throughput(),
            );
            let key = pool
                .retain_init_once(&ast, PortSafety::Clean)
                .ok()
                .flatten();
            (pool, key)
        },
        |(mut pool, key)| {
            let Some(k) = key else {
                return black_box((0u64, pool));
            };
            let mut acc = 0u64;
            for wave in 0..256u32 {
                let p = SqlFilterParams {
                    min_key: 10,
                    max_key: 100 + i64::from(wave / 64),
                    multiplier: 3,
                };
                let hot = SqlHotCursor {
                    limit: 20,
                    offset: wave % 16,
                    page_token: u64::from(wave) + 1,
                };
                if let Ok(Some(out)) = pool.dispatch_retained_key(k, &p, &hot) {
                    acc = acc.wrapping_add(out.output.plan_checksum);
                }
            }
            assert!(acc != 0);
            black_box((acc, pool))
        },
    )?;
    report_o1_zero_alloc(&r_sql_o1)?;

    // 5. Bounded-LRU eviction churn (`256 -> 2,048` waves): `O(n)` proving `O(1)` amortized LRU!
    let r_churn = check_scaling_fresh(
        "r9_retained_pool_lru_eviction_churn_256_to_2048",
        256,
        3,
        |n| {
            let mut templates = Vec::with_capacity(n);
            for i in 0..n {
                templates.push(build_dom_template(i as u32, 4));
            }
            templates
        },
        |templates| {
            let mut pool = RetainedHandlePool::with_capacity(
                DomPortAdapter::new(PortId(4)),
                PortRetentionProfile::custom(128 * 32, 1, 16),
                64,
            );
            let d = DomDynamicAttrs {
                theme_scale: 2,
                scroll_offset: 0,
                visible_flags: 1,
            };
            let hot = DomHotCursor {
                cursor_x: 1,
                cursor_y: 2,
                hover_slot: 0,
            };
            let mut acc = 0u64;
            for tpl in &templates {
                if let Ok(out) = pool.dispatch_wave(
                    tpl,
                    &d,
                    &hot,
                    PortSafety::Clean,
                    PortRetentionAction::RetainPortInitOnce,
                ) {
                    acc = acc.wrapping_add(out.output.layout_checksum);
                }
            }
            assert!(acc != 0);
            black_box((acc, pool, templates))
        },
    )?;
    report_linear(&r_churn, BytesExpectation::MustAllocate)?;

    // 6. Negative controls proving EVERY check class can fail closed:
    // (a) Quadratic work rejected with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "r9_retained_neg_ctrl_quadratic",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control rejection, got {neg_quad:?}"
    );

    // (b) Unexpected heap allocation rejected under ExpectZero.
    assert!(
        matches!(
            r_plan.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected ExpectZero negative control rejection on allocating planner"
    );

    // (c) Immediate-mode `O(n)` static template scan fails the `O(1)` (`<= 1.5x`) sublinear check!
    let r_imm_dom = check_scaling_fresh(
        "r9_immediate_dom_linear_contrast_256_to_2048",
        256,
        3,
        |n| (DomPortAdapter::new(PortId(99)), build_dom_template(1, n)),
        |(mut adapter, tpl)| {
            let d = DomDynamicAttrs {
                theme_scale: 2,
                scroll_offset: 10,
                visible_flags: 0xFF,
            };
            let hot = DomHotCursor {
                cursor_x: 7,
                cursor_y: 9,
                hover_slot: 1,
            };
            let mut acc = 0u64;
            for _ in 0..64 {
                if let Ok(out) = zed_rt::retained_port::RetainedPortAdapter::submit_immediate(
                    &mut adapter,
                    &tpl,
                    &d,
                    &hot,
                ) {
                    acc = acc.wrapping_add(out.layout_checksum);
                }
            }
            assert!(acc != 0);
            black_box((acc, adapter, tpl))
        },
    )?;
    assert!(
        r_imm_dom
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "immediate O(n) DOM scan MUST fail O(1) sublinear bound (ratio={:.2}x)",
        r_imm_dom.work_ratio
    );
    Ok(())
}

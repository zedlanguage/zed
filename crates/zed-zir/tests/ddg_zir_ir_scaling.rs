//! Hardware-PMU `1x -> 8x` scaling benchmarks and explicit negative controls for
//! `R5-03/ddg-zir-ir` (`F-13` `validate_module` with `ddg_ranks` + attached plans,
//! `F-16` `O(V + E)` scoped cyclic `StreamPlan` `Δ(C) > 0` Tarjan validator, and
//! `F-15` dynamic `PatchPlan` validation/hashing/codec).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, DdgEdgeRank, DynamicPatchSpec, EdgeFact, FuncId, ModuleBuilder, OrderTag, ParamSpec,
    PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp, StreamEffect, StreamMapOp,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ValueDdgRank, ValueId, VersionRank,
    WaveScopeDepth, ZirEdgeInvertibility, ZirModule, ZirType, compute_patch_plan_digest,
    compute_stage_alpha_digests, decode_patch_plan, encode_patch_plan, validate_module,
    validate_patch_plan, validate_stream_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn build_module_with_ddg_ranks(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fname = interner.intern("ddg_scale_fn");
    let mut b = ModuleBuilder::new();
    let (fid, reg, params) = b
        .begin_function(
            fname,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            true,
            sp,
        )
        .ok()
        .unwrap_or_else(|| unreachable!());
    let mut vals = Vec::with_capacity(n + 1);
    let mut consts = Vec::with_capacity(n);
    vals.push(params[0]);
    let mut cur = params[0];
    for i in 0..n {
        let (_, c) = b
            .emit_const(
                reg,
                ConstVal::Int(zed_num::Int::from((i as i64) + 1)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .ok()
            .unwrap_or_else(|| unreachable!());
        consts.push(c);
        let (_, nxt) = b
            .emit_prim(
                reg,
                PrimOp::Add,
                &[cur, c],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .ok()
            .unwrap_or_else(|| unreachable!());
        vals.push(nxt);
        cur = nxt;
    }
    assert!(b.set_region_results(reg, &[cur]).is_ok());
    b.set_entry(fid);
    let mut module = b.finish();
    for (ci, &c) in consts.iter().enumerate() {
        module.ddg_ranks.push(ValueDdgRank::new(
            c,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, ci as u64),
        ));
    }
    for (idx, &vid) in vals.iter().enumerate() {
        let src = if idx == 0 { None } else { Some(vals[idx - 1]) };
        let rank = match idx % 4 {
            0 => DdgEdgeRank::Tier1Static,
            1 => DdgEdgeRank::Tier2BranchInduced,
            2 => DdgEdgeRank::Tier2VersionedRead {
                ver_epoch: idx as u64,
            },
            _ => DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 4,
            },
        };
        module.ddg_ranks.push(ValueDdgRank::new(
            vid,
            src,
            rank,
            VersionRank::new((idx as u64) + 1, 1),
        ));
    }
    let dyn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![],
        None,
        sp,
        &interner,
    )
    .with_dynamic_delta(
        DynamicPatchSpec::new(vals[0])
            .with_version_edges(vals[1], vals[2])
            .with_update_lambda(FuncId(0)),
        &interner,
    );
    module.patch_plans.push(dyn_plan);
    module.stream_plans.push(build_scoped_cyclic_stream_plan(n));
    assert!(validate_module(&module).is_ok());
    (module, interner)
}

fn build_scoped_cyclic_stream_plan(n: usize) -> StreamPlan {
    // n repeating 6-stage blocks, each containing EnterScope -> NestedFixFeedback -> LeaveScope
    // plus an outer Delay feedback edge (`Δ(C) > 0` at both outer scope 0 and inner scope 1).
    let blocks = n.max(1);
    let mut stages = Vec::with_capacity(blocks * 6);
    let mut outputs = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let base = (b * 6) as u32;
        let mk = |off: u32, scope: u16, kind: StreamStageKind| StreamStage {
            id: StreamStageId(base + off),
            region_id: b as u32,
            scope: WaveScopeDepth(scope),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind,
        };
        stages.push(mk(
            0,
            0,
            StreamStageKind::Source {
                source_id: b as u32,
                initially_distinct: true,
            },
        ));
        stages.push(mk(
            1,
            0,
            StreamStageKind::Delay {
                input: StreamStageId(base + 5),
                depth: 1,
            },
        ));
        stages.push(mk(
            2,
            1,
            StreamStageKind::EnterScope {
                input: StreamStageId(base + 1),
                inner_scope: 1,
            },
        ));
        stages.push(mk(
            3,
            1,
            StreamStageKind::NestedFixFeedback {
                input: StreamStageId(base + 4),
                step_inc: 1,
            },
        ));
        stages.push(mk(
            4,
            1,
            StreamStageKind::StreamJoin {
                left: StreamStageId(base + 2),
                right: StreamStageId(base + 3),
                one_sided_left_ephemeral: false,
            },
        ));
        stages.push(mk(
            5,
            0,
            StreamStageKind::LeaveScope {
                input: StreamStageId(base + 4),
            },
        ));
        outputs.push(StreamStageId(base + 5));
    }
    let plan = StreamPlan { stages, outputs };
    assert!(validate_stream_plan(&plan).is_ok());
    plan
}

fn build_multi_depth_disjoint_cycles_plan(n: usize) -> StreamPlan {
    let depths = n.max(1);
    let mut stages = Vec::with_capacity(1 + depths * 4);
    let mut outputs = Vec::with_capacity(depths);
    let mk = |id: u32, scope: u16, kind: StreamStageKind| StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    };
    stages.push(mk(
        0,
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    ));
    let mut prev_spine = StreamStageId(0);
    for d in 1..=depths {
        let base = stages.len() as u32;
        let depth = d as u16;
        let spine_id = StreamStageId(base);
        let fb_id = StreamStageId(base + 1);
        let join_id = StreamStageId(base + 2);
        let leave_id = StreamStageId(base + 3);
        stages.push(mk(
            spine_id.0,
            depth,
            StreamStageKind::EnterScope {
                input: prev_spine,
                inner_scope: depth,
            },
        ));
        stages.push(mk(
            fb_id.0,
            depth,
            StreamStageKind::NestedFixFeedback {
                input: join_id,
                step_inc: 1,
            },
        ));
        stages.push(mk(
            join_id.0,
            depth,
            StreamStageKind::StreamJoin {
                left: spine_id,
                right: fb_id,
                one_sided_left_ephemeral: false,
            },
        ));
        stages.push(mk(
            leave_id.0,
            depth - 1,
            StreamStageKind::LeaveScope { input: join_id },
        ));
        prev_spine = spine_id;
        outputs.push(leave_id);
    }
    let plan = StreamPlan { stages, outputs };
    assert!(validate_stream_plan(&plan).is_ok());
    plan
}

fn build_dynamic_patch_plans(n: usize) -> (Vec<PatchPlan>, Interner) {
    let interner = Interner::new();
    let sp = Span::synthetic();
    let mut plans = Vec::with_capacity(n);
    for i in 0..n {
        let base_id = (i as u32) * 3;
        let mut spec = DynamicPatchSpec::new(ValueId(base_id))
            .with_version_edges(ValueId(base_id + 1), ValueId(base_id + 2));
        spec.max_dynamic_edits = Some((i as u64) + 1);
        spec.may_contain_update = true;
        spec.update_lambda = Some(FuncId(0));
        let plan = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: true,
                may_emit_oob: false,
            },
            vec![],
            None,
            sp,
            &interner,
        )
        .with_dynamic_delta(spec, &interner);
        assert!(validate_patch_plan(&plan).is_ok());
        plans.push(plan);
    }
    (plans, interner)
}

fn assert_report(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
) -> TestResult {
    eprintln!(
        "[ddg_zir_ir_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn ddg_zir_ir_hardware_pmu_scaling_suite() -> TestResult {
    // 1. validate_module with ddg_ranks + attached plans (128 -> 1,024)
    let r_mod = check_scaling(
        "ddg_validate_module_with_ranks_and_plans_128_to_1024",
        128,
        3,
        |n| build_module_with_ddg_ranks(n).0,
        |module| {
            let res = validate_module(module);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &r_mod,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2. Scoped cyclic StreamPlan Δ(C) > 0 Tarjan validator (128 -> 1,024 blocks)
    let r_stream = check_scaling(
        "ddg_scoped_cyclic_stream_tarjan_128_to_1024",
        128,
        3,
        build_scoped_cyclic_stream_plan,
        |plan| {
            let res = validate_stream_plan(plan);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &r_stream,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2b. Multi-depth disjoint cycles (128 -> 1,024 distinct depths, proving O(V+E) not O(D*V))
    let r_multi_depth = check_scaling(
        "ddg_multi_depth_disjoint_cycles_tarjan_128_to_1024",
        128,
        3,
        build_multi_depth_disjoint_cycles_plan,
        |plan| {
            let res = validate_stream_plan(plan);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_report(
        &r_multi_depth,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 2c. Cyclic SCC-canonical stage α-hashing (128 -> 1,024 blocks, proving O((V+E) log V))
    let r_cyclic_hash = check_scaling(
        "ddg_cyclic_stream_scc_alpha_hash_128_to_1024",
        128,
        3,
        build_scoped_cyclic_stream_plan,
        |plan| {
            let digests = compute_stage_alpha_digests(plan);
            black_box(digests)
        },
    )?;
    assert_report(
        &r_cyclic_hash,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 3. Dynamic PatchPlan validation + α-hashing + binary codec round-trip (128 -> 1,024)
    let r_patch = check_scaling_fresh(
        "ddg_dynamic_patch_validate_hash_codec_128_to_1024",
        128,
        3,
        |n| {
            let (plans, int) = build_dynamic_patch_plans(n);
            (plans, int, Interner::new())
        },
        |(plans, int, mut dec_int)| {
            let mut acc = 0usize;
            for p in &plans {
                assert!(validate_patch_plan(p).is_ok());
                let d = compute_patch_plan_digest(p, &int);
                let bytes = encode_patch_plan(p, &int);
                let dec = decode_patch_plan(&bytes, &mut dec_int);
                assert!(dec.is_ok());
                acc = acc.wrapping_add(d.as_bytes()[0] as usize + bytes.len());
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &r_patch,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 4. Zero-alloc check on pure dynamic PatchPlan validation (128 -> 1,024, ExpectZero)
    let r_zero = check_scaling(
        "ddg_dynamic_patch_validate_zero_alloc_128_to_1024",
        128,
        3,
        |n| build_dynamic_patch_plans(n).0,
        |plans| {
            for p in plans {
                assert!(validate_patch_plan(p).is_ok());
            }
            black_box(plans.len())
        },
    )?;
    assert_report(
        &r_zero,
        BytesExpectation::ExpectZero,
        WorkExpectation::Linear { min_ratio: 5.0 },
    )?;

    // 5. Explicit negative controls proving BOTH WorkExpectation AND BytesExpectation can fail!
    let neg_quad = check_scaling(
        "ddg_neg_ctrl_quadratic_stream_scan",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[ddg_zir_ir_scaling] quadratic negative control rejected at {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let rep_alloc = check_scaling(
        "ddg_neg_ctrl_expect_zero_rejects_alloc",
        64,
        3,
        |n| StreamStage {
            id: StreamStageId(0),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::AddConst(n as i64),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
        },
        |stage| {
            let mut v = Vec::with_capacity(64);
            v.push(stage.id.0);
            black_box(v)
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

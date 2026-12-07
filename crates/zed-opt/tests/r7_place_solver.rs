//! Exhaustive unit, soundness, adversarial, and Corpus-#30 tests for
//! `R7-02b/place-solver` (`crates/zed-opt/src/{placement, rpc_cut}`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::placement::{
    DeviceAssignment, ExecStrategy, MIN_TAU_FORK_US, PLACEMENT_PLAN_DOMAIN, PlacementConfig,
    PlacementError, PlacementProfile, PlacementReason, PlacementTargetKind, hash_placement_plan,
    plan_placement, plan_placement_bound, verify_placement_plan,
};
use zed_opt::rpc_cut::{
    AuthorityPin, CutDirection, MAX_RPC_EDGES, MAX_WIRE_COST, RPC_CUT_PLAN_DOMAIN,
    RPC_HANDSHAKE_DOMAIN, RpcCutError, RpcEdge, RpcGraph, RpcNodeId, RpcSide,
    build_rpc_graph_from_zir, check_contract_handshake, hash_cut_plan, hash_handshake,
    solve_rpc_cut, verify_rpc_cut,
};
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, HyperplaneWitness, TraceOrderCert,
};
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, EmptyLevelPolicy, FrameVarWindowSpec,
    FrameWindowPlan, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeId, NodeKind,
    NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, Purity, RegionId, RegionKind,
    RemapMoveKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, ValueKeyPath,
    VersionRank, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct DdgFixture {
    module: ZirModule,
    interner: Interner,
    region: RegionId,
    par_b_region: RegionId,
    v_root: ValueId,
    v_par_a: ValueId,
    v_par_b: ValueId,
    v_swiz: ValueId,
    v_f64_arr: ValueId,
    v_impure: ValueId,
    v_hp: ValueId,
    v_lag: ValueId,
    n_lag: NodeId,
}

fn dr(v: ValueId, s: Option<ValueId>, r: DdgEdgeRank, e: u64, st: u64) -> ValueDdgRank {
    ValueDdgRank::new(v, s, r, VersionRank::new(e, st))
}

fn emit_place_theta(
    b: &mut ModuleBuilder,
    region: RegionId,
    out_fact: EdgeFact,
    ranks: &mut Vec<ValueDdgRank>,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let body_fact = EdgeFact::typed(out_fact.ty.clone()).with_cost(CostHint::Constant(1));
    let init_v = b
        .emit_const(region, ConstVal::Int(Int::from(6)), body_fact.clone(), sp)?
        .1;
    ranks.push(dr(init_v, None, DdgEdgeRank::Tier1Static, 0, 1));
    let (body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            fact: body_fact,
            name: None,
        }],
    )?;
    let cond = b
        .emit_const(
            body,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Constant(1)),
            sp,
        )?
        .1;
    b.set_region_results(body, &[cond, bp[0]])?;
    let (node, outs) = b.emit_theta(region, body, &[init_v], &[out_fact], sp)?;
    ranks.extend([
        dr(bp[0], None, DdgEdgeRank::Tier1Static, 0, 2),
        dr(cond, None, DdgEdgeRank::Tier1Static, 0, 2),
    ]);
    Ok((node, outs[0]))
}

fn build_rich_ddg_fixture() -> Result<DdgFixture, Box<dyn Error>> {
    let (mut interner, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (region, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(10)),
            name: None,
        }],
    )?;
    let v_root = params[0];
    let mut ranks = vec![dr(v_root, None, DdgEdgeRank::Tier1Static, 0, 1)];
    let int_f = EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(1));
    let arr_f =
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))).with_cost(CostHint::Constant(1));
    let v_par_a = b
        .emit_const(
            region,
            ConstVal::Int(Int::from(1)),
            arr_f.clone().with_cost(CostHint::Bounded {
                work: 400,
                alloc_bytes: 8_192,
            }),
            sp,
        )?
        .1;
    let arr_init = b
        .emit_prim(region, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?
        .1;
    ranks.push(dr(arr_init, None, DdgEdgeRank::Tier1Static, 0, 0));
    let (par_b_region, pb_params) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            fact: arr_f.clone(),
            name: None,
        }],
    )?;
    let mut v_par_b = pb_params[0];
    ranks.push(dr(v_par_b, None, DdgEdgeRank::Tier1Static, 0, 1));
    let par_b_cost = CostHint::WorkSpan {
        work_lb: 300,
        work_ub: 400,
        depth_ub: 40,
        alloc_bytes_ub: 4_096,
        super_constant: true,
    };
    for k in 0..3u64 {
        let kv = b
            .emit_const(par_b_region, ConstVal::Int(Int::from(k)), int_f.clone(), sp)?
            .1;
        ranks.push(dr(kv, None, DdgEdgeRank::Tier1Static, 0, 1));
        let f = if k == 2 {
            arr_f.clone().with_cost(par_b_cost)
        } else {
            arr_f.clone()
        };
        v_par_b = b
            .emit_prim(par_b_region, PrimOp::ArraySet, &[v_par_b, kv, kv], f, sp)?
            .1;
        if k < 2 {
            ranks.push(dr(v_par_b, None, DdgEdgeRank::Tier1Static, 0, k + 2));
        }
    }
    let pb_cond = b
        .emit_const(
            par_b_region,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Constant(1)),
            sp,
        )?
        .1;
    b.set_region_results(par_b_region, &[pb_cond, v_par_b])?;
    b.emit_theta(region, par_b_region, &[arr_init], &[arr_f], sp)?;
    let (n_swiz, v_swiz) = b.emit_prim(
        region,
        PrimOp::Reindex,
        &[v_root, v_root],
        EdgeFact::typed(ZirType::Str).with_cost(CostHint::LinearLog),
        sp,
    )?;
    let f64_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Record(vec![(
            SymId(1),
            ZirType::Function {
                params: vec![ZirType::Range(Box::new(ZirType::F64))],
                results: vec![ZirType::Bool],
            },
        )])])),
    );
    let v_f64_arr = b
        .emit_const(
            region,
            ConstVal::Int(Int::from(4)),
            EdgeFact::typed(f64_ty).with_cost(CostHint::Linear),
            sp,
        )?
        .1;
    let v_impure = b
        .emit_const(
            region,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool)
                .with_purity(Purity::Impure)
                .with_cost(CostHint::Constant(500)),
            sp,
        )?
        .1;
    let (_, v_hp) = emit_place_theta(
        &mut b,
        region,
        EdgeFact::typed(ZirType::F32).with_cost(CostHint::Bounded {
            work: 2_000,
            alloc_bytes: 4_096,
        }),
        &mut ranks,
    )?;
    let (n_lag, v_lag) = emit_place_theta(
        &mut b,
        region,
        EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Unit]))
            .with_cost(CostHint::Unknown),
        &mut ranks,
    )?;
    b.set_region_results(region, &[v_lag])?;
    let fid = b.add_function(interner.intern("place_kernel"), region, true, sp)?;
    b.set_entry(fid);
    let mut module = b.finish();

    module.remaps.push(NodeRemapInfo {
        node: n_swiz,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 2,
                basis_masks: vec![0b01, 0b11],
                inverse_masks: vec![0b01, 0b11],
                outer_affine: None,
            },
            sub_witnesses: Vec::new(),
        }),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    ranks.extend([
        dr(v_par_a, Some(v_root), DdgEdgeRank::Tier1Static, 0, 2),
        dr(
            v_par_b,
            Some(v_root),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 1 },
            0,
            4,
        ),
        dr(v_swiz, Some(v_root), DdgEdgeRank::Tier1Static, 0, 5),
        dr(v_f64_arr, Some(v_root), DdgEdgeRank::Tier1Static, 0, 6),
        dr(v_impure, Some(v_root), DdgEdgeRank::Tier1Static, 0, 7),
        dr(
            v_hp,
            Some(v_par_a),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
            1,
            1,
        ),
        dr(
            v_lag,
            Some(v_hp),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 4,
            },
            2,
            1,
        ),
    ]);
    module.ddg_ranks = ranks;

    module.frame_plans.push(FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 4,
            retention: ThetaRetentionSpec::FixedRing(4),
            sentinel_depth: 4,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::ExactConst(16),
        demanded_bound: Some(4),
        has_break_checkpoints: false,
        access_sites: Vec::new(),
        digest: Digest::ZERO,
        span: Span::synthetic(),
    });

    Ok(DdgFixture {
        module,
        interner,
        region,
        par_b_region,
        v_root,
        v_par_a,
        v_par_b,
        v_swiz,
        v_f64_arr,
        v_impure,
        v_hp,
        v_lag,
        n_lag,
    })
}

fn make_cert(fix: &DdgFixture) -> Result<TraceOrderCert, Box<dyn Error>> {
    let hash = alpha_hash_module(&fix.module, &fix.interner)?;
    Ok(TraceOrderCert::new_with_bindings(
        hash,
        vec![DisjointWriteWitness {
            witness_id: 1,
            target_value: fix.v_par_b,
            region: fix.par_b_region,
            partition_keys: vec![0, 1, 2],
        }],
        vec![HyperplaneWitness {
            schedule_id: 7,
            target_value: fix.v_hp,
            region: fix.region,
            normal: vec![1, 1],
            deps: vec![vec![1, 0], vec![0, 1]],
        }],
        vec![GenLagWitness {
            target_value: fix.v_lag,
            theta_node: fix.n_lag,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        Vec::new(),
        Vec::new(),
    ))
}

#[test]
fn placement_profiles_targets_validation_and_empty_module() -> TestRes {
    assert!(!PLACEMENT_PLAN_DOMAIN.is_empty());
    assert_eq!(MIN_TAU_FORK_US, 30);
    let all_targets = [
        PlacementTargetKind::CpuMulticore,
        PlacementTargetKind::CpuSerial,
        PlacementTargetKind::GpuCuda,
        PlacementTargetKind::GpuRocm,
        PlacementTargetKind::GpuMetal,
        PlacementTargetKind::WasmCooperative,
        PlacementTargetKind::McuPreallocated,
        PlacementTargetKind::HdlClocked,
    ];
    let mut tags = FastHashSet::default();
    for t in all_targets {
        assert!(tags.insert(t.tag()));
    }
    assert!(PlacementTargetKind::GpuCuda.allows_parallel());
    assert!(PlacementTargetKind::GpuCuda.supports_gpu());
    assert!(!PlacementTargetKind::WasmCooperative.allows_parallel());
    assert!(!PlacementTargetKind::CpuMulticore.supports_gpu());

    // Fail-closed profile validation.
    let mut bad = PlacementProfile::multicore_cpu(0);
    assert!(matches!(
        bad.validate(),
        Err(PlacementError::InvalidProfile(_))
    ));
    bad = PlacementProfile::multicore_cpu(4);
    bad.tau_fork_us = 10;
    assert!(matches!(
        bad.validate(),
        Err(PlacementError::InvalidProfile(_))
    ));
    bad = PlacementProfile::multicore_cpu(4);
    bad.gpu_enabled = true;
    assert!(matches!(
        bad.validate(),
        Err(PlacementError::InvalidProfile(_))
    ));
    bad = PlacementProfile::hybrid_cpu_gpu(4, PlacementTargetKind::GpuCuda);
    bad.pcie_bandwidth_bytes_per_us = 0;
    assert!(matches!(
        bad.validate(),
        Err(PlacementError::InvalidProfile(_))
    ));
    bad = PlacementProfile::hybrid_cpu_gpu(4, PlacementTargetKind::GpuRocm);
    bad.gpu_speedup_x = 0;
    assert!(matches!(
        bad.validate(),
        Err(PlacementError::InvalidProfile(_))
    ));

    // Empty DDG module produces valid zero-level plan.
    let empty = ZirModule::new();
    let cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    let plan = plan_placement(&empty, None, &cfg)?;
    assert!(plan.levels.is_empty());
    assert_eq!(plan.brent_speedup_x100, 100);
    verify_placement_plan(&empty, &plan, &cfg)?;

    // Unknown secret ValueId rejected fail-closed.
    let mut bad_sec = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    bad_sec.secret_values.insert(ValueId(999));
    assert!(matches!(
        plan_placement(&empty, None, &bad_sec),
        Err(PlacementError::UnknownSecretValue {
            value: ValueId(999)
        })
    ));
    Ok(())
}

#[test]
fn placement_antichain_heft_gpu_hyperplane_metal_and_cryptosafe() -> TestRes {
    let fix = build_rich_ddg_fixture()?;
    let cert = make_cert(&fix)?;

    // 1. Multicore CPU HEFT antichain schedule (4 workers).
    let mut cpu_cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    cpu_cfg.work_overrides.insert(fix.v_f64_arr, (220, 4_096));
    let cpu_plan = plan_placement_bound(&fix.module, &cert, &fix.interner, &cpu_cfg)?;
    verify_placement_plan(&fix.module, &cpu_plan, &cpu_cfg)?;
    assert_eq!(cpu_plan.levels.len(), 4);
    assert!(cpu_plan.max_antichain_width >= 5);
    assert_eq!(cpu_plan.gpu_offloaded_count, 0);
    assert!(cpu_plan.cpu_parallel_count >= 3);
    assert!(cpu_plan.brent_speedup_x100 > 100);
    let p_root = cpu_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_root)
        .ok_or("missing v_root")?;
    assert_eq!(p_root.level, 0);
    let p_imp = cpu_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_impure)
        .ok_or("missing v_impure")?;
    assert_eq!(p_imp.device, DeviceAssignment::CpuSerial);
    assert_eq!(p_imp.reason, PlacementReason::ImpurePortPinnedCpu);
    let p_b = cpu_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_par_b)
        .ok_or("missing v_par_b")?;
    assert_eq!(p_b.strategy, ExecStrategy::KeypathPartition);
    let p_lag = cpu_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_lag)
        .ok_or("missing v_lag")?;
    assert_eq!(p_lag.reason, PlacementReason::BelowForkQuantumInline);

    // 2. Hybrid CPU + CUDA GPU: hyperplane wavefront + cost-crossing offload vs PCIe block.
    let mut cuda_cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    cuda_cfg.work_overrides.insert(fix.v_par_a, (1_500, 8_192));
    cuda_cfg
        .work_overrides
        .insert(fix.v_par_b, (200, 64_000_000)); // Huge PCIe transfer -> stays on CPU!
    cuda_cfg.work_overrides.insert(fix.v_f64_arr, (25, 16)); // Below tau_fork_us!
    let cuda_plan = plan_placement_bound(&fix.module, &cert, &fix.interner, &cuda_cfg)?;
    verify_placement_plan(&fix.module, &cuda_plan, &cuda_cfg)?;
    assert_eq!(cuda_plan.gpu_offloaded_count, 2);
    let p_a = cuda_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_par_a)
        .ok_or("missing v_par_a")?;
    assert_eq!(p_a.reason, PlacementReason::GpuCostCrossingMet);
    assert_eq!(p_a.strategy, ExecStrategy::GpuSegmentedFlattening);
    let p_hp = cuda_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_hp)
        .ok_or("missing v_hp")?;
    assert_eq!(p_hp.reason, PlacementReason::GpuHyperplaneWavefront);
    assert!(matches!(
        p_hp.device,
        DeviceAssignment::GpuKernel {
            wavefront_schedule_id: Some(7),
            ..
        }
    ));
    // Non-affine swizzle blocked from GPU; huge transfer blocked from GPU.
    let p_swiz = cuda_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_swiz)
        .ok_or("missing v_swiz")?;
    assert!(!matches!(p_swiz.device, DeviceAssignment::GpuKernel { .. }));

    // 3. Hybrid Metal GPU (allow_f64_on_gpu == false): f64 blocked, single CPU task stays serial.
    let mut metal_cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        1,
        PlacementTargetKind::GpuMetal,
    ));
    metal_cfg
        .work_overrides
        .insert(fix.v_f64_arr, (2_000, 1_024));
    metal_cfg
        .work_overrides
        .insert(fix.v_par_b, (100, 64_000_000));
    let metal_plan = plan_placement(&fix.module, Some(&cert), &metal_cfg)?;
    verify_placement_plan(&fix.module, &metal_plan, &metal_cfg)?;
    let p_f64 = metal_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_f64_arr)
        .ok_or("missing v_f64_arr")?;
    assert_eq!(p_f64.reason, PlacementReason::Float64DisallowedOnGpu);
    let p_b_m = metal_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_par_b)
        .ok_or("missing v_par_b")?;
    assert_eq!(p_b_m.reason, PlacementReason::GpuTransferExceedsGain);
    assert_eq!(p_b_m.strategy, ExecStrategy::CanonicalTreeSimd);
    let p_sw_m = metal_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_swiz)
        .ok_or("missing v_swiz")?;
    assert_eq!(p_sw_m.reason, PlacementReason::NonAffineBlockedGpu);

    // 4. Serial Wasm & MCU profiles disallow parallel workers.
    let wasm_cfg = PlacementConfig::new(PlacementProfile::wasm_cooperative());
    let wasm_plan = plan_placement(&fix.module, Some(&cert), &wasm_cfg)?;
    assert_eq!(wasm_plan.cpu_parallel_count, 0);
    assert_eq!(wasm_plan.gpu_offloaded_count, 0);
    let mcu_cfg = PlacementConfig::new(PlacementProfile::mcu_preallocated());
    let mcu_plan = plan_placement(&fix.module, Some(&cert), &mcu_cfg)?;
    assert_eq!(mcu_plan.cpu_parallel_count, 0);

    // 5. @cryptosafe / #secret taint propagates forward and pins descendants to CpuSerial!
    let mut sec_cfg = cuda_cfg.clone();
    sec_cfg.secret_values.insert(fix.v_par_a);
    let sec_plan = plan_placement(&fix.module, Some(&cert), &sec_cfg)?;
    verify_placement_plan(&fix.module, &sec_plan, &sec_cfg)?;
    // v_par_a -> v_hp -> v_lag all pinned to CpuSerial!
    assert_eq!(sec_plan.cryptosafe_pinned_count, 3);
    for v in [fix.v_par_a, fix.v_hp, fix.v_lag] {
        let p = sec_plan
            .placements
            .iter()
            .find(|x| x.value == v)
            .ok_or("missing secret node")?;
        assert_eq!(p.device, DeviceAssignment::CpuSerial);
        assert_eq!(p.reason, PlacementReason::CryptoSafePinnedCpu);
    }
    let mut full_sec = cuda_cfg.clone();
    full_sec.cryptosafe_mode = true;
    let full_sec_plan = plan_placement(&fix.module, Some(&cert), &full_sec)?;
    assert_eq!(
        full_sec_plan.cryptosafe_pinned_count,
        fix.module.ddg_ranks.len()
    );
    assert_eq!(full_sec_plan.gpu_offloaded_count, 0);

    // 6. HeartbeatWorkStealing strategy on parallel Tier-3 nodes + SingleTaskLevelSerial.
    let mut hb_cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(4));
    hb_cfg.work_overrides.insert(fix.v_hp, (200, 16));
    hb_cfg.work_overrides.insert(fix.v_lag, (200, 16));
    let hb_plan = plan_placement(&fix.module, Some(&cert), &hb_cfg)?;
    let p_hp_hb = hb_plan
        .placements
        .iter()
        .find(|p| p.value == fix.v_hp)
        .ok_or("missing v_hp")?;
    assert_eq!(p_hp_hb.reason, PlacementReason::SingleTaskLevelSerial);

    // Cross-module cert replay fails closed.
    let wrong_cert = TraceOrderCert::new(Digest::ZERO, Vec::new(), Vec::new(), Vec::new());
    assert!(plan_placement_bound(&fix.module, &wrong_cert, &fix.interner, &cpu_cfg).is_err());

    // Adversarial verify_placement_plan checks (all fail-closed invariant arms).
    let mut bad_digest = cpu_plan.clone();
    bad_digest.plan_digest[0] ^= 0xFF;
    assert!(verify_placement_plan(&fix.module, &bad_digest, &cpu_cfg).is_err());

    let mut bad_len = cpu_plan.clone();
    bad_len.placements.pop();
    assert!(verify_placement_plan(&fix.module, &bad_len, &cpu_cfg).is_err());

    // HeartbeatWorkStealing strategy on 2 parallel Tier-3 nodes + Tuple/Record transfer costs.
    let mut b3 = ModuleBuilder::new();
    let (r3, p3) = b3.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]))
                .with_cost(CostHint::Constant(50)),
            name: None,
        }],
    )?;
    let (_, a3) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Record(vec![(SymId(1), ZirType::Int)]))
            .with_cost(CostHint::Constant(200)),
        Span::synthetic(),
    )?;
    let (_, b3v) = b3.emit_const(
        r3,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(200)),
        Span::synthetic(),
    )?;
    b3.set_region_results(r3, &[b3v])?;
    let mut i3 = Interner::new();
    let _ = b3.add_function(i3.intern("t3"), r3, true, Span::synthetic())?;
    let mut m_t3 = b3.finish();
    let lag_rank = DdgEdgeRank::Tier3GenLag {
        min_lag: 1,
        max_window: 2,
    };
    m_t3.ddg_ranks = vec![
        dr(p3[0], None, DdgEdgeRank::Tier1Static, 0, 1),
        dr(a3, Some(p3[0]), lag_rank, 1, 1),
        dr(b3v, Some(p3[0]), lag_rank, 1, 2),
    ];
    let t3_cfg = PlacementConfig::new(PlacementProfile::multicore_cpu(2));
    let t3_plan = plan_placement(&m_t3, None, &t3_cfg)?;
    verify_placement_plan(&m_t3, &t3_plan, &t3_cfg)?;
    assert_eq!(t3_plan.cpu_parallel_count, 2);
    assert!(
        t3_plan
            .placements
            .iter()
            .any(|p| p.strategy == ExecStrategy::HeartbeatWorkStealing)
    );

    // Tamper tests with recomputed plan_digest: lane OOB, GPU disabled, impure/secret off CPU, dup, level.
    let rehash = |mut p: zed_opt::placement::PlacementPlan| {
        p.plan_digest = hash_placement_plan(&p);
        p
    };
    let mut bad_lane = cpu_plan.clone();
    bad_lane.placements[1].device = DeviceAssignment::CpuWorker { lane: 99 };
    assert!(verify_placement_plan(&fix.module, &rehash(bad_lane), &cpu_cfg).is_err());

    let mut bad_gpu = cpu_plan.clone();
    bad_gpu.placements[1].device = DeviceAssignment::GpuKernel {
        stream: 0,
        wavefront_schedule_id: None,
    };
    assert!(verify_placement_plan(&fix.module, &rehash(bad_gpu), &cpu_cfg).is_err());

    let mut bad_imp = cpu_plan.clone();
    for p in &mut bad_imp.placements {
        if p.value == fix.v_impure {
            p.device = DeviceAssignment::CpuWorker { lane: 0 };
        }
    }
    assert!(verify_placement_plan(&fix.module, &rehash(bad_imp), &cpu_cfg).is_err());

    let mut bad_sec_p = sec_plan.clone();
    for p in &mut bad_sec_p.placements {
        if p.value == fix.v_hp {
            p.device = DeviceAssignment::CpuWorker { lane: 0 };
        }
    }
    assert!(verify_placement_plan(&fix.module, &rehash(bad_sec_p), &sec_cfg).is_err());

    let mut bad_dup = cpu_plan.clone();
    bad_dup.placements[1].value = bad_dup.placements[0].value;
    assert!(verify_placement_plan(&fix.module, &rehash(bad_dup), &cpu_cfg).is_err());

    let mut bad_lvl = cpu_plan.clone();
    for p in &mut bad_lvl.placements {
        if p.value == fix.v_hp {
            p.level = 0;
        }
    }
    assert!(verify_placement_plan(&fix.module, &rehash(bad_lvl), &cpu_cfg).is_err());
    Ok(())
}

#[test]
fn rpc_cut_corpus_30_client_server_and_contract_handshake() -> TestRes {
    assert!(!RPC_HANDSHAKE_DOMAIN.is_empty());
    assert!(!RPC_CUT_PLAN_DOMAIN.is_empty());

    // Exact Corpus #30 (`30-client-server`) topology:
    // m.stdin (ClientOnly) -> parse -> answer <- prices (ServerOnly)
    // answer -> serialize -> m.stdout (ClientOnly)
    let mut g = RpcGraph::new();
    let n_stdin = g.add_node("m.stdin", AuthorityPin::ClientOnly, false, true);
    let n_parse = g.add_node("parse_req", AuthorityPin::Flexible, false, false);
    let n_prices = g.add_node("server.prices", AuthorityPin::ServerOnly, false, false);
    let n_quote = g.add_node("server.quote", AuthorityPin::Flexible, false, false);
    let n_answer = g.add_node("server.answer", AuthorityPin::Flexible, false, false);
    let n_ser = g.add_node("serialize_resp", AuthorityPin::Flexible, false, false);
    let n_stdout = g.add_node("m.stdout", AuthorityPin::ClientOnly, false, true);

    assert_eq!(format!("{n_stdin}"), "rpc0");

    // Raw text lines (cost 64) vs compact grammar-serialized api.Request/api.Response (cost 16)
    // vs large server price table lookup (cost 512).
    g.add_edge(RpcEdge {
        src: n_stdin,
        dst: n_parse,
        keypath: "stdin.line".to_owned(),
        schema_tag: "Utf8String".to_owned(),
        wire_cost: 64,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n_parse,
        dst: n_answer,
        keypath: "api.Request".to_owned(),
        schema_tag: "Get|Buy".to_owned(),
        wire_cost: 16,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n_prices,
        dst: n_quote,
        keypath: "server.prices".to_owned(),
        schema_tag: "Map<Str,Int>".to_owned(),
        wire_cost: 512,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n_quote,
        dst: n_answer,
        keypath: "server.quote_res".to_owned(),
        schema_tag: "Price|Missing".to_owned(),
        wire_cost: 128,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n_answer,
        dst: n_ser,
        keypath: "api.Response".to_owned(),
        schema_tag: "Price|Missing".to_owned(),
        wire_cost: 16,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: n_ser,
        dst: n_stdout,
        keypath: "stdout.line".to_owned(),
        schema_tag: "Utf8String".to_owned(),
        wire_cost: 64,
        grammar_serializable: true,
        secret_payload: false,
    });
    // Self-loop ignored safely.
    g.add_edge(RpcEdge {
        src: n_answer,
        dst: n_answer,
        keypath: "self.loop".to_owned(),
        schema_tag: "unit".to_owned(),
        wire_cost: 1,
        grammar_serializable: true,
        secret_payload: false,
    });

    let plan = solve_rpc_cut(&g)?;
    verify_rpc_cut(&g, &plan)?;
    assert_eq!(plan.total_wire_cost, 32);
    assert_eq!(plan.cut_edges.len(), 2);
    assert_eq!(plan.sides[n_stdin.0 as usize], RpcSide::Client);
    assert_eq!(plan.sides[n_parse.0 as usize], RpcSide::Client);
    assert_eq!(plan.sides[n_ser.0 as usize], RpcSide::Client);
    assert_eq!(plan.sides[n_stdout.0 as usize], RpcSide::Client);
    assert_eq!(plan.sides[n_prices.0 as usize], RpcSide::Server);
    assert_eq!(plan.sides[n_quote.0 as usize], RpcSide::Server);
    assert_eq!(plan.sides[n_answer.0 as usize], RpcSide::Server);
    assert_eq!(plan.cut_edges[0].direction, CutDirection::ClientToServer);
    assert_eq!(plan.cut_edges[0].keypath, "api.Request");
    assert_eq!(plan.cut_edges[1].direction, CutDirection::ServerToClient);
    assert_eq!(plan.cut_edges[1].keypath, "api.Response");

    // Contract handshake match & mismatch (`#contractMismatch`).
    check_contract_handshake(plan.handshake_digest, plan.handshake_digest)?;
    let mut stale = plan.handshake_digest;
    stale[0] ^= 1;
    assert!(matches!(
        check_contract_handshake(plan.handshake_digest, stale),
        Err(RpcCutError::ContractMismatch { .. })
    ));

    // Single-sided graphs produce zero cut edges.
    let mut only_client = RpcGraph::new();
    let c0 = only_client.add_node("c0", AuthorityPin::ClientOnly, false, false);
    let c1 = only_client.add_node("c1", AuthorityPin::Flexible, false, false);
    only_client.add_edge(RpcEdge {
        src: c0,
        dst: c1,
        keypath: "k".to_owned(),
        schema_tag: "int".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    let pc = solve_rpc_cut(&only_client)?;
    assert_eq!(pc.total_wire_cost, 0);
    assert_eq!(pc.client_count, 2);

    let mut only_server = RpcGraph::new();
    only_server.add_node("s0", AuthorityPin::ServerOnly, false, false);
    let ps = solve_rpc_cut(&only_server)?;
    assert_eq!(ps.total_wire_cost, 0);
    assert_eq!(ps.server_count, 1);
    Ok(())
}

#[test]
fn rpc_cut_fail_closed_security_capability_validation_and_zir_bridge() -> TestRes {
    // 1. Secret leak across ClientOnly -> ServerOnly fails closed.
    let mk_edge = |src, dst, kp: &str, tag: &str, w, ser, sec| RpcEdge {
        src,
        dst,
        keypath: kp.to_owned(),
        schema_tag: tag.to_owned(),
        wire_cost: w,
        grammar_serializable: ser,
        secret_payload: sec,
    };
    let mut g_sec = RpcGraph::new();
    let a = g_sec.add_node("client", AuthorityPin::ClientOnly, false, false);
    let b = g_sec.add_node("mid", AuthorityPin::Flexible, true, false);
    let c = g_sec.add_node("server", AuthorityPin::ServerOnly, false, false);
    g_sec.add_edge(mk_edge(a, b, "k1", "bytes", 8, true, true));
    g_sec.add_edge(mk_edge(b, c, "k2", "bytes", 8, true, false));
    assert!(matches!(
        solve_rpc_cut(&g_sec),
        Err(RpcCutError::SecretLeakAcrossBoundary { .. })
    ));

    // 2. Capability leak across ClientOnly -> ServerOnly fails closed.
    let mut g_cap = RpcGraph::new();
    let c0 = g_cap.add_node("c", AuthorityPin::ClientOnly, false, true);
    let s0 = g_cap.add_node("s", AuthorityPin::ServerOnly, false, false);
    g_cap.add_edge(mk_edge(c0, s0, "handle", "fd", 8, true, false));
    assert!(matches!(
        solve_rpc_cut(&g_cap),
        Err(RpcCutError::CapabilityLeakAcrossBoundary { edge_index: 0 })
    ));

    // 3. Non-grammar-serializable edge bridging ClientOnly -> ServerOnly fails closed.
    let mut g_ns = RpcGraph::new();
    let n0 = g_ns.add_node("c", AuthorityPin::ClientOnly, false, false);
    let n1 = g_ns.add_node("s", AuthorityPin::ServerOnly, false, false);
    g_ns.add_edge(mk_edge(n0, n1, "closure", "fn", 8, false, false));
    assert!(matches!(
        solve_rpc_cut(&g_ns),
        Err(RpcCutError::UncuttableGrammarBoundary { edge_index: 0 })
    ));

    // 4. Graph validation failures.
    let mut bad_idx = RpcGraph::new();
    bad_idx.add_node("ok", AuthorityPin::Flexible, false, false);
    bad_idx.nodes[0].id = RpcNodeId(5);
    assert!(matches!(
        bad_idx.validate(),
        Err(RpcCutError::MalformedNodeIndex { .. })
    ));
    let mut bad_ep = RpcGraph::new();
    bad_ep.add_node("ok", AuthorityPin::Flexible, false, false);
    bad_ep.add_edge(mk_edge(
        RpcNodeId(0),
        RpcNodeId(9),
        "x",
        "int",
        1,
        true,
        false,
    ));
    assert!(matches!(
        bad_ep.validate(),
        Err(RpcCutError::InvalidEdgeEndpoint { .. })
    ));
    bad_ep.edges[0].dst = RpcNodeId(0);
    bad_ep.edges[0].keypath.clear();
    assert!(matches!(
        bad_ep.validate(),
        Err(RpcCutError::EmptyKeypath { .. })
    ));
    bad_ep.edges[0].keypath = "x".to_owned();
    bad_ep.edges[0].wire_cost = MAX_WIRE_COST + 1;
    assert!(matches!(
        bad_ep.validate(),
        Err(RpcCutError::WireCostOverflow { .. })
    ));
    const {
        assert!(MAX_RPC_EDGES >= 1_000_000);
    }

    // 5. ZIR bridge covering all type wire classes + end-to-end cut + Dinic dead-end retreat.
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (reg, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::typed(None, ZirType::Str),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Tuple(vec![ZirType::Int])),
            ParamSpec::typed(None, ZirType::Bytes),
            ParamSpec::typed(
                None,
                ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
            ),
            ParamSpec::typed(None, ZirType::State(SymId(9))),
        ],
    )?;
    let (_, mid) = mb.emit_node(
        reg,
        NodeKind::Prim(PrimOp::Add),
        &ps,
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    mb.set_region_results(reg, &[mid[0]])?;
    let _ = mb.add_function(interner.intern("rpc_fn"), reg, true, Span::synthetic())?;
    let mut zmod = mb.finish();
    let field_sym = interner.intern("req");
    zmod.keypaths.push(ValueKeyPath::root(
        ps[0],
        KeyPath::from_steps(vec![KeyStep::Field(field_sym)]),
        OriginDescriptor::synthetic(),
    ));
    let mut c_pins = FastHashSet::default();
    let mut s_pins = FastHashSet::default();
    let sec = FastHashSet::default();
    c_pins.insert(ps[0]);
    c_pins.insert(ps[8]); // State stays on Client side so capability does not leak.
    s_pins.insert(ps[1]);
    let zg = build_rpc_graph_from_zir(&zmod, &interner, &c_pins, &s_pins, &sec)?;
    let zp = solve_rpc_cut(&zg)?;
    verify_rpc_cut(&zg, &zp)?;
    assert_eq!(zp.cut_edges.len(), 1);

    // Multi-path Dinic graph with dead-end branch exercising blocking-flow retreat.
    let mut gd = RpcGraph::new();
    let d_c = gd.add_node("c", AuthorityPin::ClientOnly, false, false);
    let d_a = gd.add_node("a", AuthorityPin::Flexible, false, false);
    let d_dead = gd.add_node("dead", AuthorityPin::Flexible, false, false);
    let d_b = gd.add_node("b", AuthorityPin::Flexible, false, false);
    let d_s = gd.add_node("s", AuthorityPin::ServerOnly, false, false);
    for (u, v, kp, w) in [
        (d_c, d_a, "ca", 10u64),
        (d_a, d_dead, "ad", 10),
        (d_a, d_b, "ab", 4),
        (d_c, d_b, "cb", 5),
        (d_b, d_s, "bs", 7),
    ] {
        gd.add_edge(mk_edge(u, v, kp, "t", w, true, false));
    }
    let pd = solve_rpc_cut(&gd)?;
    verify_rpc_cut(&gd, &pd)?;
    assert_eq!(pd.total_wire_cost, 7);

    // Direct authority conflict in ZIR bridge fails closed.
    s_pins.insert(ps[0]);
    assert!(matches!(
        build_rpc_graph_from_zir(&zmod, &interner, &c_pins, &s_pins, &sec),
        Err(RpcCutError::DirectAuthorityConflict { .. })
    ));

    // Tampered verify_rpc_cut checks covering all invariant arms.
    let tamper = |rehash: bool, f: fn(&mut zed_opt::rpc_cut::RpcCutPlan)| {
        let mut p = zp.clone();
        f(&mut p);
        if rehash {
            p.handshake_digest = hash_handshake(&p.cut_edges);
            p.plan_digest = hash_cut_plan(&p);
        }
        assert!(verify_rpc_cut(&zg, &p).is_err());
    };
    tamper(false, |p| p.handshake_digest[0] ^= 1);
    tamper(false, |p| p.plan_digest[0] ^= 1);
    tamper(false, |p| {
        p.sides.pop();
    });
    tamper(true, |p| p.sides[0] = RpcSide::Server);
    tamper(true, |p| p.total_wire_cost += 99);
    tamper(true, |p| p.cut_edges[0].keypath = "tampered".to_owned());
    tamper(true, |p| p.cut_edges[0].edge_index = 999);
    Ok(())
}

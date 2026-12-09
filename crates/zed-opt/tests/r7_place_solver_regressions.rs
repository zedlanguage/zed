//! Adversarial hardening & `NodeKind::ParBool` regression suite for
//! `R7-02b/place-solver` (`crates/zed-opt/src/{placement, rpc_cut}`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementError, PlacementProfile, PlacementReason,
    PlacementTargetKind, hash_placement_plan, plan_placement, verify_placement_plan,
};
use zed_opt::rpc_cut::{
    AuthorityPin, CutDirection, CutEdge, RpcCutError, RpcEdge, RpcGraph, build_rpc_graph_from_zir,
    hash_cut_plan, hash_handshake, solve_rpc_cut, verify_rpc_cut,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, DdgEdgeRank, EdgeFact, ElseArm, EmptyLevelPolicy,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, RemapMoveKind, ValueDdgRank, VersionRank, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
    ZirWitnessDetail,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn par_bool_placement_cryptosafe_full_scan_and_verifier_tamper_guards() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (reg, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Constant(40)),
            name: None,
        }],
    )?;
    let (br_a, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, ca) = b.emit_const(
        br_a,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(br_a, &[ca])?;
    let (br_b, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, cb) = b.emit_const(
        br_b,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(br_b, &[cb])?;
    let (_, v_pb_secret) = b.emit_par_bool(
        reg,
        ParBoolOp::And,
        true,
        &[],
        &[br_a, br_b],
        EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Bounded {
            work: 4_000,
            alloc_bytes: 16,
        }),
        Span::synthetic(),
    )?;
    let (_, v_pb_desc) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 4_000,
            alloc_bytes: 64,
        }),
        Span::synthetic(),
    )?;

    let (br_c, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, cc) = b.emit_const(
        br_c,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(br_c, &[cc])?;
    let (br_d, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, cd) = b.emit_const(
        br_d,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(br_d, &[cd])?;
    let (_, v_pb_cancel) = b.emit_par_bool(
        reg,
        ParBoolOp::Or,
        false,
        &[],
        &[br_c, br_d],
        EdgeFact::typed(ZirType::Bool).with_cost(CostHint::Bounded {
            work: 5_000,
            alloc_bytes: 16,
        }),
        Span::synthetic(),
    )?;
    let (n_swiz, v_swiz) = b.emit_prim(
        reg,
        PrimOp::Reindex,
        &[params[0], params[0]],
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
            work: 4_000,
            alloc_bytes: 64,
        }),
        Span::synthetic(),
    )?;
    let (_, v_f64) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(12)),
        EdgeFact::typed(ZirType::F64).with_cost(CostHint::Bounded {
            work: 4_000,
            alloc_bytes: 64,
        }),
        Span::synthetic(),
    )?;
    let (_, v_tiny) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(13)),
        EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(5)),
        Span::synthetic(),
    )?;
    b.set_region_results(reg, &[v_pb_desc])?;
    let fid = b.add_function(interner.intern("pb_place"), reg, true, Span::synthetic())?;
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
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(ca, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(cb, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(cc, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(cd, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            v_pb_secret,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            v_pb_desc,
            Some(v_pb_secret),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        ValueDdgRank::new(
            v_pb_cancel,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 4),
        ),
        ValueDdgRank::new(
            v_swiz,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 5),
        ),
        ValueDdgRank::new(
            v_f64,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 6),
        ),
        ValueDdgRank::new(
            v_tiny,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 7),
        ),
    ];

    let metal_cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuMetal,
    ));
    let plan = plan_placement(&module, None, &metal_cfg)?;
    verify_placement_plan(&module, &plan, &metal_cfg)?;

    // 1. ParBool full_scan == true + descendant automatically pinned to CpuSerial!
    for v in [v_pb_secret, v_pb_desc] {
        let p = plan
            .placements
            .iter()
            .find(|x| x.value == v)
            .ok_or("missing par_bool secret placement")?;
        assert_eq!(p.device, DeviceAssignment::CpuSerial);
        assert_eq!(p.reason, PlacementReason::CryptoSafePinnedCpu);
    }
    // 2. ParBool full_scan == false blocked from GPU offload.
    let p_cancel = plan
        .placements
        .iter()
        .find(|x| x.value == v_pb_cancel)
        .ok_or("missing par_bool cancel placement")?;
    assert!(!matches!(
        p_cancel.device,
        DeviceAssignment::GpuKernel { .. }
    ));

    // 3. Adversarial verify_placement_plan checks on every new fail-closed guard.
    let rehash = |mut p: zed_opt::placement::PlacementPlan| {
        p.plan_digest = hash_placement_plan(&p);
        p
    };
    let gpu_dev = DeviceAssignment::GpuKernel {
        stream: 0,
        wavefront_schedule_id: None,
    };

    // GPU below tau_fork_us rejected.
    let mut bad_tiny_gpu = plan.clone();
    for p in &mut bad_tiny_gpu.placements {
        if p.value == v_tiny {
            p.device = gpu_dev;
        }
    }
    assert!(matches!(
        verify_placement_plan(&module, &rehash(bad_tiny_gpu), &metal_cfg),
        Err(PlacementError::PlanInvariantViolation(_))
    ));

    // GPU on ParBool rejected.
    let mut bad_pb_gpu = plan.clone();
    for p in &mut bad_pb_gpu.placements {
        if p.value == v_pb_cancel {
            p.device = gpu_dev;
        }
    }
    assert!(matches!(
        verify_placement_plan(&module, &rehash(bad_pb_gpu), &metal_cfg),
        Err(PlacementError::PlanInvariantViolation(_))
    ));

    // GPU on non-affine swizzle rejected.
    let mut bad_swiz_gpu = plan.clone();
    for p in &mut bad_swiz_gpu.placements {
        if p.value == v_swiz {
            p.device = gpu_dev;
        }
    }
    assert!(matches!(
        verify_placement_plan(&module, &rehash(bad_swiz_gpu), &metal_cfg),
        Err(PlacementError::PlanInvariantViolation(_))
    ));

    // GPU on f64 with Metal (allow_f64_on_gpu == false) rejected.
    let mut bad_f64_gpu = plan.clone();
    for p in &mut bad_f64_gpu.placements {
        if p.value == v_f64 {
            p.device = gpu_dev;
        }
    }
    assert!(matches!(
        verify_placement_plan(&module, &rehash(bad_f64_gpu), &metal_cfg),
        Err(PlacementError::PlanInvariantViolation(_))
    ));

    // Invalid profile inside forged plan rejected.
    let mut bad_prof = plan.clone();
    bad_prof.profile.cpu_workers = 0;
    assert!(matches!(
        verify_placement_plan(&module, &rehash(bad_prof), &metal_cfg),
        Err(PlacementError::InvalidProfile(_))
    ));

    // Cyclic ddg_ranks rejected by verify_placement_plan.
    let mut cyclic_mod = module.clone();
    cyclic_mod.ddg_ranks[0].source = Some(v_pb_desc);
    assert!(matches!(
        verify_placement_plan(&cyclic_mod, &plan, &metal_cfg),
        Err(PlacementError::PlanInvariantViolation(_))
    ));

    // Tampered levels metadata / level mismatch / coverage / summary counts rejected.
    let mut bad_lvl_meta = plan.clone();
    bad_lvl_meta.levels[0].parallel_width = 99;
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_meta), &metal_cfg).is_err());

    let mut bad_lvl_val = plan.clone();
    bad_lvl_val.levels[0].values[0] = v_pb_desc;
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_val), &metal_cfg).is_err());

    let mut bad_lvl_missing = plan.clone();
    bad_lvl_missing.levels[0].values[0] = zed_zir::ValueId(999);
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_missing), &metal_cfg).is_err());

    let mut bad_lvl_cov = plan.clone();
    bad_lvl_cov.levels.pop();
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_cov), &metal_cfg).is_err());

    let mut bad_counts = plan.clone();
    bad_counts.gpu_offloaded_count += 1;
    assert!(verify_placement_plan(&module, &rehash(bad_counts), &metal_cfg).is_err());

    // Tampered digest, placement length, duplicate/missing ValueId, level order,
    // out-of-bounds CPU worker lane, and GPU placement with gpu_enabled == false.
    let mut bad_digest = plan.clone();
    bad_digest.plan_digest = [0u8; 32];
    assert!(verify_placement_plan(&module, &bad_digest, &metal_cfg).is_err());

    let mut bad_len = plan.clone();
    bad_len.placements.pop();
    assert!(verify_placement_plan(&module, &rehash(bad_len), &metal_cfg).is_err());

    let mut bad_dup = plan.clone();
    let v0 = bad_dup.placements[0].value;
    bad_dup.placements[1].value = v0;
    assert!(verify_placement_plan(&module, &rehash(bad_dup), &metal_cfg).is_err());

    let mut bad_missing = plan.clone();
    bad_missing.placements[0].value = zed_zir::ValueId(999);
    assert!(verify_placement_plan(&module, &rehash(bad_missing), &metal_cfg).is_err());

    let mut bad_order = plan.clone();
    for p in &mut bad_order.placements {
        p.level = 0;
    }
    assert!(verify_placement_plan(&module, &rehash(bad_order), &metal_cfg).is_err());

    let mut bad_lane = plan.clone();
    bad_lane.placements[0].device = DeviceAssignment::CpuWorker { lane: 99 };
    assert!(verify_placement_plan(&module, &rehash(bad_lane), &metal_cfg).is_err());

    let mut bad_no_gpu = plan.clone();
    bad_no_gpu.profile.gpu_enabled = false;
    bad_no_gpu.placements[0].device = gpu_dev;
    assert!(verify_placement_plan(&module, &rehash(bad_no_gpu), &metal_cfg).is_err());

    // P0-2: profile mismatch, untrusted metrics, CpuWorker below tau_fork_us, secret reason/count, & level tallies.
    let mut cuda_cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    cuda_cfg.profile.cryptosafe_lock_cpu = false;
    let cuda_plan = plan_placement(&module, None, &cuda_cfg)?;
    verify_placement_plan(&module, &cuda_plan, &cuda_cfg)?;
    assert!(verify_placement_plan(&module, &cuda_plan, &metal_cfg).is_err());
    let mcu_cfg = PlacementConfig::new(PlacementProfile::mcu_preallocated());
    assert!(verify_placement_plan(&module, &cuda_plan, &mcu_cfg).is_err());

    let mut bad_work = plan.clone();
    bad_work.placements[0].work_us += 100;
    assert!(verify_placement_plan(&module, &rehash(bad_work), &metal_cfg).is_err());

    let mut bad_cpu_q = plan.clone();
    for p in &mut bad_cpu_q.placements {
        if p.value == v_tiny {
            p.device = DeviceAssignment::CpuWorker { lane: 0 };
        }
    }
    assert!(verify_placement_plan(&module, &rehash(bad_cpu_q), &metal_cfg).is_err());

    let mut bad_sec_rsn = plan.clone();
    for p in &mut bad_sec_rsn.placements {
        if p.value == v_pb_secret {
            p.reason = PlacementReason::SingleTaskLevelSerial;
        }
    }
    assert!(verify_placement_plan(&module, &rehash(bad_sec_rsn), &metal_cfg).is_err());

    let mut bad_sec_cnt = plan.clone();
    bad_sec_cnt.cryptosafe_pinned_count += 1;
    assert_ne!(hash_placement_plan(&bad_sec_cnt), plan.plan_digest);
    assert!(verify_placement_plan(&module, &rehash(bad_sec_cnt), &metal_cfg).is_err());

    let mut bad_lvl_tally = plan.clone();
    bad_lvl_tally.levels[0].total_work_us += 1;
    assert_ne!(hash_placement_plan(&bad_lvl_tally), plan.plan_digest);
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_tally), &metal_cfg).is_err());

    let mut bad_lvl_unsorted = plan.clone();
    if let Some(lvl) = bad_lvl_unsorted
        .levels
        .iter_mut()
        .find(|l| l.values.len() >= 2)
    {
        lvl.values.swap(0, 1);
    } else {
        let dup_v = bad_lvl_unsorted.levels[0].values[0];
        bad_lvl_unsorted.levels[0].values.push(dup_v);
        bad_lvl_unsorted.levels[0].parallel_width += 1;
    }
    assert!(verify_placement_plan(&module, &rehash(bad_lvl_unsorted), &metal_cfg).is_err());
    Ok(())
}

#[test]
fn rpc_cut_nested_caps_par_bool_regions_zero_cost_and_verify_forgeries() -> TestRes {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (reg, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::State(SymId(1))])),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Record(vec![(
                    SymId(2),
                    ZirType::Function {
                        params: vec![ZirType::Int],
                        results: vec![ZirType::Int],
                    },
                )])),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Array(Box::new(ZirType::Map(
                    Box::new(ZirType::Set(Box::new(ZirType::Range(Box::new(
                        ZirType::Union(vec![ZirType::Int, ZirType::Unknown]),
                    ))))),
                    Box::new(ZirType::Int),
                )))),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Bool),
                name: None,
            },
        ],
    )?;

    // 1. Nested State in Tuple -> capability leak rejected when bridging Client -> Server.
    let (_, cap_out) = mb.emit_node(
        reg,
        NodeKind::Prim(PrimOp::Add),
        &[ps[0]],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    // 2. Nested Function in Record -> non-serializable rejected when bridging Client -> Server.
    let (_, fn_out) = mb.emit_node(
        reg,
        NodeKind::Prim(PrimOp::Add),
        &[ps[1]],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    // 3. Nested Unknown in Array<Map<Set<Range<Union>>>> -> non-serializable rejected.
    let (_, unk_out) = mb.emit_node(
        reg,
        NodeKind::Prim(PrimOp::Add),
        &[ps[2]],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;

    // 4. ParBool full_scan == true capturing outer ps[3] inside branch region!
    let (pb_r0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    mb.set_region_results(pb_r0, &[ps[3]])?;
    let (pb_r1, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb_c1) = mb.emit_const(
        pb_r1,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    mb.set_region_results(pb_r1, &[pb_c1])?;
    let (_, pb_out) = mb.emit_par_bool(
        reg,
        ParBoolOp::And,
        true,
        &[],
        &[pb_r0, pb_r1],
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;

    // 5. Gamma, Theta, Lambda, ElseHandle region result wiring.
    let (g_r0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_c0) = mb.emit_const(
        g_r0,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(g_r0, &[g_c0])?;
    let (g_r1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_c1) = mb.emit_const(
        g_r1,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(g_r1, &[g_c1])?;
    let (_, g_out) = mb.emit_gamma(
        reg,
        ps[3],
        &[],
        &[g_r0, g_r1],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;

    let (t_body, _) = mb.create_region(RegionKind::ThetaBody, &[])?;
    let (_, t_cond) = mb.emit_const(
        t_body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, t_val) = mb.emit_const(
        t_body,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(t_body, &[t_cond, t_val])?;
    let (_, _t_out) = mb.emit_theta(
        reg,
        t_body,
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;

    let (e_body, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, e_bv) = mb.emit_const(
        e_body,
        ConstVal::Int(Int::from(4)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(e_body, &[e_bv])?;
    let (e_h, _) = mb.create_region(RegionKind::ElseHandler, &[])?;
    let (_, e_hv) = mb.emit_const(
        e_h,
        ConstVal::Int(Int::from(5)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(e_h, &[e_hv])?;
    let (e_d, _) = mb.create_region(RegionKind::ElseHandler, &[])?;
    let (_, e_dv) = mb.emit_const(
        e_d,
        ConstVal::Int(Int::from(6)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    mb.set_region_results(e_d, &[e_dv])?;
    let (_, _e_out) = mb.emit_else_handle(
        reg,
        e_body,
        &[ElseArm {
            atom: SymId(4),
            handler: e_h,
        }],
        Some(e_d),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;

    mb.set_region_results(reg, &[g_out[0]])?;
    let _ = mb.add_function(interner.intern("rpc_regions"), reg, true, Span::synthetic())?;
    let zmod = mb.finish();

    let empty = FastHashSet::default();
    // Nested Tuple([Int, State]) crossing Client -> Server fails closed with CapabilityLeakAcrossBoundary!
    let mut c1 = FastHashSet::default();
    let mut s1 = FastHashSet::default();
    c1.insert(ps[0]);
    s1.insert(cap_out[0]);
    let g1 = build_rpc_graph_from_zir(&zmod, &interner, &c1, &s1, &empty)?;
    assert!(matches!(
        solve_rpc_cut(&g1),
        Err(RpcCutError::CapabilityLeakAcrossBoundary { .. })
    ));

    // Nested Record(Function) crossing Client -> Server fails closed with UncuttableGrammarBoundary!
    let mut c2 = FastHashSet::default();
    let mut s2 = FastHashSet::default();
    c2.insert(ps[1]);
    s2.insert(fn_out[0]);
    let g2 = build_rpc_graph_from_zir(&zmod, &interner, &c2, &s2, &empty)?;
    assert!(matches!(
        solve_rpc_cut(&g2),
        Err(RpcCutError::UncuttableGrammarBoundary { .. })
    ));

    // Nested Unknown inside Array<Map<Set<Range<Union>>>> fails closed with UncuttableGrammarBoundary!
    let mut c3 = FastHashSet::default();
    let mut s3 = FastHashSet::default();
    c3.insert(ps[2]);
    s3.insert(unk_out[0]);
    let g3 = build_rpc_graph_from_zir(&zmod, &interner, &c3, &s3, &empty)?;
    assert!(matches!(
        solve_rpc_cut(&g3),
        Err(RpcCutError::UncuttableGrammarBoundary { .. })
    ));

    // ParBool full_scan == true outer capture bridging Client -> Server fails closed as SecretLeakAcrossBoundary!
    let mut c4 = FastHashSet::default();
    let mut s4 = FastHashSet::default();
    c4.insert(ps[3]);
    s4.insert(pb_out);
    let g4 = build_rpc_graph_from_zir(&zmod, &interner, &c4, &s4, &empty)?;
    assert!(matches!(
        solve_rpc_cut(&g4),
        Err(RpcCutError::SecretLeakAcrossBoundary { .. })
    ));

    // 6. Reject zero-cost edges, then replay a unit-cost min-cut + forged non-crossing / unsorted / count-tampered cut_edges!
    let mut gz = RpcGraph::new();
    let n_c = gz.add_node("c", AuthorityPin::ClientOnly, false, false);
    let n_c2 = gz.add_node("c2", AuthorityPin::ClientOnly, false, false);
    let n_s = gz.add_node("s", AuthorityPin::ServerOnly, false, false);
    gz.add_edge(RpcEdge {
        src: n_c,
        dst: n_s,
        keypath: "k".to_owned(),
        schema_tag: "u".to_owned(),
        wire_cost: 0,
        grammar_serializable: true,
        secret_payload: false,
    });
    gz.add_edge(RpcEdge {
        src: n_c,
        dst: n_c2,
        keypath: "local".to_owned(),
        schema_tag: "u".to_owned(),
        wire_cost: 0,
        grammar_serializable: true,
        secret_payload: false,
    });
    assert!(matches!(
        solve_rpc_cut(&gz),
        Err(RpcCutError::WireCostOverflow { .. })
    ));
    for edge in &mut gz.edges {
        edge.wire_cost = 1;
    }
    let pz = solve_rpc_cut(&gz)?;
    verify_rpc_cut(&gz, &pz)?;
    assert_eq!(pz.total_wire_cost, 1);
    assert_eq!(pz.cut_edges.len(), 1);

    let rehash_rpc = |mut p: zed_opt::rpc_cut::RpcCutPlan| {
        p.handshake_digest = hash_handshake(&p.cut_edges);
        p.plan_digest = hash_cut_plan(&p);
        p
    };

    // Forged non-crossing edge substituted into cut_edges MUST fail verify_rpc_cut!
    let mut forged_non_cross = pz.clone();
    forged_non_cross.cut_edges = vec![CutEdge {
        edge_index: 1,
        src: n_c,
        dst: n_c2,
        direction: CutDirection::ClientToServer,
        keypath: "local".to_owned(),
        schema_tag: "u".to_owned(),
        wire_cost: 1,
    }];
    assert!(matches!(
        verify_rpc_cut(&gz, &rehash_rpc(forged_non_cross)),
        Err(RpcCutError::PlanInvariantViolation(_))
    ));

    // Forged client_count / server_count mismatch MUST fail verify_rpc_cut!
    let mut forged_cnt = pz.clone();
    forged_cnt.client_count = 99;
    assert!(matches!(
        verify_rpc_cut(&gz, &rehash_rpc(forged_cnt)),
        Err(RpcCutError::PlanInvariantViolation(_))
    ));

    // Tie-breaking canonical order & unsorted cut_edges rejection.
    let mut gt = RpcGraph::new();
    let tc0 = gt.add_node("c0", AuthorityPin::ClientOnly, false, false);
    let ts0 = gt.add_node("s0", AuthorityPin::ServerOnly, false, false);
    for _ in 0..2 {
        gt.add_edge(RpcEdge {
            src: tc0,
            dst: ts0,
            keypath: "same".to_owned(),
            schema_tag: "i".to_owned(),
            wire_cost: 4,
            grammar_serializable: true,
            secret_payload: false,
        });
    }
    let pt = solve_rpc_cut(&gt)?;
    verify_rpc_cut(&gt, &pt)?;
    assert_eq!(pt.cut_edges[0].edge_index, 0);
    assert_eq!(pt.cut_edges[1].edge_index, 1);

    let mut bad_order = pt.clone();
    bad_order.cut_edges.swap(0, 1);
    assert!(matches!(
        verify_rpc_cut(&gt, &rehash_rpc(bad_order)),
        Err(RpcCutError::PlanInvariantViolation(_))
    ));

    // Duplicate edge_index rejected (while preserving sortedness fails first or dup check).
    let mut bad_dup = pt.clone();
    bad_dup.cut_edges[1] = bad_dup.cut_edges[0].clone();
    assert!(matches!(
        verify_rpc_cut(&gt, &rehash_rpc(bad_dup)),
        Err(RpcCutError::PlanInvariantViolation(_))
    ));
    Ok(())
}

#[test]
fn rpc_cut_rvsdg_child_regions_theta_load_param_apply_direct_and_secret_taint() -> TestRes {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
    let sp = Span::synthetic();
    let p_int = ParamSpec {
        fact: int_f.clone(),
        name: None,
    };
    let p_bool = ParamSpec {
        fact: bool_f.clone(),
        name: None,
    };
    let p_st = ParamSpec {
        fact: st_f.clone(),
        name: None,
    };

    // Direct-call callee: [x: Int, cap: State] -> [x + 1, cap].
    let (r_cal, cal_ps) = mb.create_region(RegionKind::Function, &[p_int.clone(), p_st.clone()])?;
    let (_, cal_one) = mb.emit_const(r_cal, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, cal_add) = mb.emit_node(
        r_cal,
        NodeKind::Prim(PrimOp::Add),
        &[cal_ps[0], cal_one],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    mb.set_region_results(r_cal, &[cal_add[0], cal_ps[1]])?;
    let f_cal = mb.add_function(interner.intern("callee"), r_cal, false, sp)?;

    // Main region: [pred, g_in, pb_in, th_in, lam_cap, eh_in, call_cap].
    let (reg, ps) = mb.create_region(
        RegionKind::Function,
        &[
            p_bool,
            p_int.clone(),
            p_int.clone(),
            p_int.clone(),
            p_int.clone(),
            p_int.clone(),
            p_st,
        ],
    )?;

    // 1. Gamma: [pred, g_in] -> br.params[0] -> inner_add -> g_out.
    let (g_b0, g_p0) = mb.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_int))?;
    let (_, g_k) = mb.emit_const(g_b0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, g_inner) = mb.emit_node(
        g_b0,
        NodeKind::Prim(PrimOp::Add),
        &[g_p0[0], g_k],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    mb.set_region_results(g_b0, &[g_inner[0]])?;
    let (g_b1, g_p1) = mb.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_int))?;
    mb.set_region_results(g_b1, &[g_p1[0]])?;
    let (_, g_out) = mb.emit_gamma(
        reg,
        ps[0],
        &[ps[1]],
        &[g_b0, g_b1],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // 2. ParBool: [pb_in] -> br.params[0] -> inner_eq -> pb_out.
    let (pb_b0, pb_p0) =
        mb.create_region(RegionKind::ParBoolBranch, std::slice::from_ref(&p_int))?;
    let (_, pb_z) = mb.emit_const(pb_b0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, pb_eq) = mb.emit_node(
        pb_b0,
        NodeKind::Prim(PrimOp::Eq),
        &[pb_p0[0], pb_z],
        std::slice::from_ref(&bool_f),
        sp,
    )?;
    mb.set_region_results(pb_b0, &[pb_eq[0]])?;
    let (_, pb_out) = mb.emit_par_bool(
        reg,
        ParBoolOp::And,
        false,
        &[ps[2]],
        &[pb_b0],
        bool_f.clone(),
        sp,
    )?;

    // 3. Theta + LoadParam + back-edge: th_in -> body.params[0] -> LoadParam(0) -> next -> th_out.
    let (th_body, _th_ps) =
        mb.create_region(RegionKind::ThetaBody, std::slice::from_ref(&p_int))?;
    let (_, th_lp) = mb.emit_load_param(th_body, 0, int_f.clone(), sp)?;
    let (_, th_one) = mb.emit_const(th_body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, th_next) = mb.emit_node(
        th_body,
        NodeKind::Prim(PrimOp::Add),
        &[th_lp, th_one],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, th_cond) = mb.emit_const(th_body, ConstVal::Bool(false), bool_f, sp)?;
    mb.set_region_results(th_body, &[th_cond, th_next[0]])?;
    let (_, th_out) = mb.emit_theta(reg, th_body, &[ps[3]], std::slice::from_ref(&int_f), sp)?;

    // 4. Lambda: param_count=1, capture=[lam_cap] -> body.params[1] -> lam_add.
    let (lam_body, lam_ps) =
        mb.create_region(RegionKind::Lambda, &[p_int.clone(), p_int.clone()])?;
    let (_, lam_add) = mb.emit_node(
        lam_body,
        NodeKind::Prim(PrimOp::Add),
        &[lam_ps[0], lam_ps[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    mb.set_region_results(lam_body, &[lam_add[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let (_, _lam_out) =
        mb.emit_lambda(reg, lam_body, 1, 1, &[ps[4]], EdgeFact::typed(fn_ty), sp)?;

    // 5. ElseHandle: eh_in -> body.params[0] -> raised body.results[0] -> handler.params[0] & capture -> params[1].
    let (eh_body, eh_bps) = mb.create_region(RegionKind::ElseBody, std::slice::from_ref(&p_int))?;
    mb.set_region_results(eh_body, &[eh_bps[0]])?;
    let (eh_h, eh_hps) =
        mb.create_region(RegionKind::ElseHandler, &[p_int.clone(), p_int.clone()])?;
    let (_, eh_hadd) = mb.emit_node(
        eh_h,
        NodeKind::Prim(PrimOp::Add),
        &[eh_hps[0], eh_hps[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    mb.set_region_results(eh_h, &[eh_hadd[0]])?;
    let (eh_d, eh_dps) = mb.create_region(RegionKind::ElseHandler, &[p_int.clone(), p_int])?;
    mb.set_region_results(eh_d, &[eh_dps[0]])?;
    let (_, eh_out) = mb.emit_else_handle(
        reg,
        eh_body,
        &[ElseArm {
            atom: SymId(9),
            handler: eh_h,
        }],
        Some(eh_d),
        &[ps[5]],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // 6. Apply::Direct(f_cal): [ps[1], ps[6] (State)] -> call_out[0..2].
    let (_, call_out) = mb.emit_apply(
        reg,
        ApplyTarget::Direct(f_cal),
        &[ps[1], ps[6]],
        &[int_f, st_f],
        sp,
    )?;
    mb.set_region_results(reg, &[g_out[0], th_out[0], eh_out[0], call_out[0]])?;
    let _ = mb.add_function(interner.intern("rvsdg_main"), reg, true, sp)?;
    let zmod = mb.finish();

    // All 7 RVSDG edge classes block secret leaks across Client -> Server (even through flexible inner ops!).
    for (src, dst) in [
        (ps[1], g_inner[0]),
        (ps[2], pb_out),
        (ps[3], th_out[0]),
        (ps[4], lam_add[0]),
        (ps[5], eh_hadd[0]),
        (ps[5], eh_dps[0]),
        (ps[1], cal_add[0]),
    ] {
        let mut c = FastHashSet::default();
        let mut s = FastHashSet::default();
        let mut sec = FastHashSet::default();
        c.insert(src);
        sec.insert(src);
        s.insert(dst);
        let g = build_rpc_graph_from_zir(&zmod, &interner, &c, &s, &sec)?;
        assert!(matches!(
            solve_rpc_cut(&g),
            Err(RpcCutError::SecretLeakAcrossBoundary { .. })
        ));
    }

    // State capability forwarded through Apply::Direct into callee fails closed!
    let mut c_cap = FastHashSet::default();
    let mut s_cap = FastHashSet::default();
    c_cap.insert(ps[6]);
    s_cap.insert(cal_ps[1]);
    let g_cap =
        build_rpc_graph_from_zir(&zmod, &interner, &c_cap, &s_cap, &FastHashSet::default())?;
    assert!(matches!(
        solve_rpc_cut(&g_cap),
        Err(RpcCutError::CapabilityLeakAcrossBoundary { .. })
    ));

    // Clean serializable Int crossing Gamma / Theta / ElseHandle / Apply::Direct emits verified cut!
    for (src, dst) in [
        (ps[1], g_out[0]),
        (ps[3], th_out[0]),
        (ps[5], eh_out[0]),
        (ps[1], call_out[0]),
    ] {
        let mut c = FastHashSet::default();
        let mut s = FastHashSet::default();
        c.insert(src);
        s.insert(dst);
        let g = build_rpc_graph_from_zir(&zmod, &interner, &c, &s, &FastHashSet::default())?;
        let p = solve_rpc_cut(&g)?;
        verify_rpc_cut(&g, &p)?;
        assert!(!p.cut_edges.is_empty());
    }
    Ok(())
}

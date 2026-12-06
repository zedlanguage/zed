//! Adversarial soundness regressions for `R7-02b/simd-vec` (`crates/zed-opt/src/vectorize`):
//! - Nested child-region propagation (`Gamma` hiding `PortCall`, `Apply`, non-affine swizzle)
//! - Universal (`ALL`) `Theta` output certification (closing existential `Const(1)` bypass)
//! - `reg.params` purity and `ScalarOnly` target fail-closed rejection
//! - Non-topologically-ordered valid `ZirModule` Kahn SLP depth computation
//! - Exact interval-vs-`finite_set` intersection and inverted-interval dynamic bounds checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::vectorize::{
    BoundsCheckPlan, LoopVecRejectReason, SimdElemKind, SimdIsaKind, SimdTargetSpec, SlpPackOp,
    VecError, classify_bounds_check, classify_bounds_check_dynamic, plan_module_loop_vectorization,
    plan_module_slp_packs,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity,
    RegionKind, RemapMoveKind, ValueDdgRank, VersionRank, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

enum HiddenChildHazard {
    PortCall,
    IndirectApply,
    NonAffineSwizzle,
}

fn build_theta_with_nested_gamma(
    interner: &mut Interner,
    hazard: HiddenChildHazard,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let port = interner.intern("stdout");
    let has_port = matches!(hazard, HiddenChildHazard::PortCall);
    let p_int = ParamSpec {
        fact: EdgeFact::typed(ZirType::Int),
        name: None,
    };
    let mut fn_specs = vec![p_int.clone()];
    let mut body_specs = vec![p_int.clone()];
    if has_port {
        let p_st = ParamSpec {
            fact: EdgeFact::typed(ZirType::State(port)),
            name: None,
        };
        fn_specs.push(p_st.clone());
        body_specs.push(p_st);
    }
    let (fn_r, fn_p) = b.create_region(RegionKind::Function, &fn_specs)?;
    let (body, body_p) = b.create_region(RegionKind::ThetaBody, &body_specs)?;
    let (_, pred) = b.emit_const(
        body,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (g0, g0_p) = b.create_region(RegionKind::GammaBranch, &body_specs)?;
    let (g1, g1_p) = b.create_region(RegionKind::GammaBranch, &body_specs)?;
    let (_, g1_c1) = b.emit_const(
        g1,
        ConstVal::Int(Int::from(1i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let mut swizzle_node = None;
    let (g1_val, g1_st) = match hazard {
        HiddenChildHazard::PortCall => {
            let (_, po) = b.emit_node(
                g1,
                NodeKind::PortCall {
                    port,
                    op: PortOp::Push,
                },
                &[g1_p[1], g1_p[0]],
                &[EdgeFact::typed(ZirType::State(port)).with_purity(Purity::Impure)],
                Span::synthetic(),
            )?;
            (g1_p[0], Some(po[0]))
        }
        HiddenChildHazard::IndirectApply => {
            let (_, ao) = b.emit_node(
                g1,
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                },
                &[g1_p[0], g1_c1],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )?;
            (ao[0], None)
        }
        HiddenChildHazard::NonAffineSwizzle => {
            let (nid, ro) = b.emit_node(
                g1,
                NodeKind::Prim(PrimOp::Reindex),
                &[g1_p[0], g1_c1],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )?;
            swizzle_node = Some(nid);
            (ro[0], None)
        }
    };
    let (_, c_false) = b.emit_const(
        body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (g_outs, theta_outs) = if let Some(st_out) = g1_st {
        b.set_region_results(g0, &[g0_p[0], g0_p[1]])?;
        b.set_region_results(g1, &[g1_val, st_out])?;
        let (_, go) = b.emit_gamma(
            body,
            pred,
            &[body_p[0], body_p[1]],
            &[g0, g1],
            &[
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::State(port)),
            ],
            Span::synthetic(),
        )?;
        b.set_region_results(body, &[c_false, go[0], go[1]])?;
        let (_, to) = b.emit_theta(
            fn_r,
            body,
            &[fn_p[0], fn_p[1]],
            &[
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::State(port)),
            ],
            Span::synthetic(),
        )?;
        b.set_region_results(fn_r, &[to[0], to[1]])?;
        (go, to)
    } else {
        b.set_region_results(g0, &[g0_p[0]])?;
        b.set_region_results(g1, &[g1_val])?;
        let (_, go) = b.emit_gamma(
            body,
            pred,
            &[body_p[0]],
            &[g0, g1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(body, &[c_false, go[0]])?;
        let (_, to) = b.emit_theta(
            fn_r,
            body,
            &[fn_p[0]],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(fn_r, &[to[0]])?;
        (go, to)
    };
    let fid = b.add_function(
        interner.intern("nested_gamma"),
        fn_r,
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let mut m = b.finish();
    if let Some(nid) = swizzle_node {
        m.remaps.push(NodeRemapInfo {
            node: nid,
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
    }
    // Fully certify top-level theta_out + body results so ONLY the nested child hazard rejects it!
    m.ddg_ranks.extend([
        ValueDdgRank::new(
            fn_p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            body_p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(pred, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(c1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
        ValueDdgRank::new(
            c_false,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            g0_p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            g1_p[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            g1_c1,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            g_outs[0],
            Some(body_p[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 4),
        ),
        ValueDdgRank::new(
            theta_outs[0],
            Some(g_outs[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 5),
        ),
    ]);
    if g1_val != g1_p[0] {
        m.ddg_ranks.push(ValueDdgRank::new(
            g1_val,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ));
    }
    if has_port {
        m.ddg_ranks.extend([
            ValueDdgRank::new(
                fn_p[1],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 0),
            ),
            ValueDdgRank::new(
                body_p[1],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 1),
            ),
            ValueDdgRank::new(
                g0_p[1],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 2),
            ),
            ValueDdgRank::new(
                g1_p[1],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 2),
            ),
            ValueDdgRank::new(
                g1_st.unwrap_or(g1_p[1]),
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 3),
            ),
            ValueDdgRank::new(
                g_outs[1],
                Some(body_p[1]),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 4),
            ),
            ValueDdgRank::new(
                theta_outs[1],
                Some(g_outs[1]),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 5),
            ),
        ]);
    }
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn loop_vectorize_rejects_nested_gamma_hazards_existential_bypass_and_scalar_only() -> TestRes {
    let mut interner = Interner::new();
    let avx512 = SimdTargetSpec::avx512_evl();

    // P0-2A: hazards hidden inside a nested Gamma inside Theta MUST reject the Theta.
    let m_port = build_theta_with_nested_gamma(&mut interner, HiddenChildHazard::PortCall)?;
    let p_port = plan_module_loop_vectorization(&m_port, None, avx512, SimdElemKind::I64, false)?;
    assert!(p_port.vectorized_loops.is_empty());
    assert_eq!(
        p_port.rejected_loops[0].reason,
        LoopVecRejectReason::ImpureLoopBody
    );

    let m_app = build_theta_with_nested_gamma(&mut interner, HiddenChildHazard::IndirectApply)?;
    let p_app = plan_module_loop_vectorization(&m_app, None, avx512, SimdElemKind::I64, false)?;
    assert!(p_app.vectorized_loops.is_empty());
    assert_eq!(
        p_app.rejected_loops[0].reason,
        LoopVecRejectReason::UnsupportedControlOp
    );

    let m_sw = build_theta_with_nested_gamma(&mut interner, HiddenChildHazard::NonAffineSwizzle)?;
    let p_sw = plan_module_loop_vectorization(&m_sw, None, avx512, SimdElemKind::I64, false)?;
    assert!(p_sw.vectorized_loops.is_empty());
    assert_eq!(
        p_sw.rejected_loops[0].reason,
        LoopVecRejectReason::NonAffineSwizzleGuard
    );

    // P0-2B: existential Const(1) bypass closed — unranked, ungrounded Tier2, Tier3GenLag, and partial multi-output all reject!
    for case in 0..4u8 {
        let mut b = ModuleBuilder::new();
        let p_int = ParamSpec {
            fact: EdgeFact::typed(ZirType::Int),
            name: None,
        };
        let multi = case == 3;
        let specs = if multi {
            vec![p_int.clone(), p_int]
        } else {
            vec![p_int]
        };
        let (fn_r, fn_p) = b.create_region(RegionKind::Function, &specs)?;
        let (body, body_p) = b.create_region(RegionKind::ThetaBody, &specs)?;
        let (_, c1) = b.emit_const(
            body,
            ConstVal::Int(Int::from(1i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )?;
        let (_, add_o) = b.emit_node(
            body,
            NodeKind::Prim(PrimOp::Add),
            &[body_p[0], c1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        let (_, cf) = b.emit_const(
            body,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )?;
        let theta_outs = if multi {
            b.set_region_results(body, &[cf, add_o[0], body_p[1]])?;
            let (_, to) = b.emit_theta(
                fn_r,
                body,
                &[fn_p[0], fn_p[1]],
                &[EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )?;
            b.set_region_results(fn_r, &[to[0], to[1]])?;
            to
        } else {
            b.set_region_results(body, &[cf, add_o[0]])?;
            let (_, to) = b.emit_theta(
                fn_r,
                body,
                &[fn_p[0]],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )?;
            b.set_region_results(fn_r, &[to[0]])?;
            to
        };
        let fid = b.add_function(interner.intern("bypass"), fn_r, true, Span::synthetic())?;
        b.set_entry(fid);
        let mut m = b.finish();
        // Always certify c1 as Tier1Static (the old existential bypass trigger).
        m.ddg_ranks.push(ValueDdgRank::new(
            c1,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ));
        if case == 1 || case == 2 {
            let bad_rank = if case == 1 {
                DdgEdgeRank::Tier2DisjointWrite { witness_id: 42 }
            } else {
                DdgEdgeRank::Tier3GenLag {
                    min_lag: 2,
                    max_window: 4,
                }
            };
            m.ddg_ranks.extend([
                ValueDdgRank::new(
                    fn_p[0],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 0),
                ),
                ValueDdgRank::new(
                    body_p[0],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 1),
                ),
                ValueDdgRank::new(cf, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
                ValueDdgRank::new(
                    add_o[0],
                    Some(body_p[0]),
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 2),
                ),
                ValueDdgRank::new(
                    theta_outs[0],
                    Some(add_o[0]),
                    bad_rank,
                    VersionRank::new(0, 3),
                ),
            ]);
        } else if case == 3 {
            // Output 0 certified, output 1 unranked -> MUST fail closed!
            m.ddg_ranks.extend([
                ValueDdgRank::new(
                    fn_p[0],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 0),
                ),
                ValueDdgRank::new(
                    fn_p[1],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 0),
                ),
                ValueDdgRank::new(
                    body_p[0],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 1),
                ),
                ValueDdgRank::new(
                    body_p[1],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 1),
                ),
                ValueDdgRank::new(cf, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
                ValueDdgRank::new(
                    add_o[0],
                    Some(body_p[0]),
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 2),
                ),
                ValueDdgRank::new(
                    theta_outs[0],
                    Some(add_o[0]),
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 3),
                ),
            ]);
        }
        validate_module(&m)?;
        let plan = plan_module_loop_vectorization(&m, None, avx512, SimdElemKind::I64, false)?;
        assert!(
            plan.vectorized_loops.is_empty(),
            "case {case} falsely vectorized"
        );
        assert_eq!(
            plan.rejected_loops[0].reason,
            LoopVecRejectReason::UnprovenDependenceOrAlias,
            "case {case} unexpected reason"
        );
    }

    // P0-2C: impure body_region.params rejected + ScalarOnly fails closed with ScalarTargetUnsupported.
    let mut b = ModuleBuilder::new();
    let (fn_r, fn_p) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure),
            name: None,
        }],
    )?;
    let (body, body_p) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure),
            name: None,
        }],
    )?;
    let (_, cf) = b.emit_const(
        body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[cf, body_p[0]])?;
    let (_, to) = b.emit_theta(
        fn_r,
        body,
        &[fn_p[0]],
        &[EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure)],
        Span::synthetic(),
    )?;
    b.set_region_results(fn_r, &[to[0]])?;
    let fid = b.add_function(interner.intern("imp_param"), fn_r, true, Span::synthetic())?;
    b.set_entry(fid);
    let m_imp_p = b.finish();
    let p_imp_p = plan_module_loop_vectorization(&m_imp_p, None, avx512, SimdElemKind::I64, false)?;
    assert_eq!(
        p_imp_p.rejected_loops[0].reason,
        LoopVecRejectReason::ImpureLoopBody
    );

    assert_eq!(
        plan_module_loop_vectorization(
            &m_imp_p,
            None,
            SimdTargetSpec::scalar_only(),
            SimdElemKind::I64,
            false
        ),
        Err(VecError::ScalarTargetUnsupported {
            isa: SimdIsaKind::ScalarOnly
        })
    );
    Ok(())
}

#[test]
fn slp_kahn_handles_reversed_valid_zir_nodes_and_bounds_exact_intersections() -> TestRes {
    // P0-3: valid ZirModule with reversed reg.nodes = [n2, n1, n4, n3] where n2 depends on n1
    // and n4 depends on n3 -> must place {n1, n3} at depth 0 and {n2, n4} at depth 1 (zero intra-pack deps!).
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let p_f64 = ParamSpec {
        fact: EdgeFact::typed(ZirType::F64),
        name: None,
    };
    let (r, p) = b.create_region(
        RegionKind::Function,
        &[p_f64.clone(), p_f64.clone(), p_f64.clone(), p_f64],
    )?;
    let (n1, o1) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Add),
        &[p[0], p[1]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;
    let (n2, o2) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Add),
        &[o1[0], p[2]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;
    let (n3, o3) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Add),
        &[p[2], p[3]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;
    let (n4, o4) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Add),
        &[o3[0], p[0]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[o2[0], o4[0]])?;
    let fid = b.add_function(interner.intern("rev_slp"), r, true, Span::synthetic())?;
    b.set_entry(fid);
    let mut m = b.finish();
    // Reverse producer/consumer pairs inside reg.nodes (still acyclic and 100% valid ZIR).
    if let Some(reg) = m.regions.get_mut(r) {
        reg.nodes = vec![n2, n1, n4, n3];
    }
    validate_module(&m)?;

    let plan = plan_module_slp_packs(&m, SimdTargetSpec::avx2(), false)?;
    assert_eq!(plan.packs.len(), 2);
    assert_eq!(plan.packs[0].op, SlpPackOp::AddF64);
    assert_eq!(plan.packs[0].topo_depth, 0);
    assert_eq!(plan.packs[0].nodes, vec![n1, n3]);
    assert_eq!(plan.packs[1].op, SlpPackOp::AddF64);
    assert_eq!(plan.packs[1].topo_depth, 1);
    assert_eq!(plan.packs[1].nodes, vec![n2, n4]);

    // P1-1: exact interval ∩ finite_set empty intersection [5, 10] ∩ {1, 20} -> fail-closed.
    let empty_straddle = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(5i64), Int::from(10i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(1i64), Int::from(20i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check(Some(&empty_straddle), 32),
        BoundsCheckPlan::SingleUnsignedCmp {
            known_len: Some(32)
        }
    );

    // P1-1: classify_bounds_check_dynamic rejects inverted [100, 0] and contradictory finite_set on len_fact.
    let valid_idx = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0i64), Int::from(7i64)),
    ));
    let inverted_len = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(100i64), Int::from(0i64)),
    ));
    assert_eq!(
        classify_bounds_check_dynamic(Some(&valid_idx), Some(&inverted_len)),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: None }
    );
    let contradictory_len = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(16i64), Int::from(32i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(2i64), Int::from(50i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check_dynamic(Some(&valid_idx), Some(&contradictory_len)),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: None }
    );
    let finite_len = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(8i64), Int::from(32i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(16i64), Int::from(24i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check_dynamic(Some(&valid_idx), Some(&finite_len)),
        BoundsCheckPlan::ElidedByDomain {
            proven_lo: 0,
            proven_hi: 7,
            len: 16,
        }
    );
    Ok(())
}

//! Exhaustive unit, soundness, and fail-closed tests for `R7-02b/simd-vec`
//! (`crates/zed-opt/src/vectorize`: loop vectorizer, EVL predicated tails,
//! SLP pack planner, 3-region boundary-unswitched tiling, `FastDiv`,
//! single-branch unsigned bounds, and affine `ZirLayout` register tiling).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::simd::FastDivParams;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::vectorize::{
    BoundsCheckPlan, FastDivPlan, LoopVecRejectReason, REGISTER_TILE_DOMAIN, SLP_PLAN_DOMAIN,
    SimdElemKind, SimdIsaKind, SimdTargetSpec, SlpPackOp, TailMode, VECTORIZE_PLAN_DOMAIN,
    VecError, VecProofBasis, classify_bounds_check, classify_bounds_check_dynamic,
    plan_module_loop_vectorization, plan_module_slp_packs, plan_register_tile,
    tile_middle_unswitch_boundaries,
};
use zed_span::Span;
use zed_verify::{DisjointWriteWitness, HyperplaneWitness, TraceOrderCert};
use zed_zir::layout::{LayoutDim, LayoutSwizzle, SwizzleSpec, ZirLayout};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy,
    IntInterval, LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, ParamSpec, PortOp,
    PrimOp, Purity, RegionKind, RemapMoveKind, ValueDdgRank, VersionRank,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn target_specs_unswitched_tiling_bounds_and_register_tile() -> TestRes {
    const {
        assert!(!VECTORIZE_PLAN_DOMAIN.is_empty());
        assert!(!SLP_PLAN_DOMAIN.is_empty());
        assert!(!REGISTER_TILE_DOMAIN.is_empty());
    }
    assert_eq!(SimdIsaKind::ALL.len(), 6);
    assert_eq!(SimdElemKind::ALL.len(), 4);
    for (i, &isa) in SimdIsaKind::ALL.iter().enumerate() {
        assert_eq!(isa.tag(), (i + 1) as u8);
    }
    for (i, &elem) in SimdElemKind::ALL.iter().enumerate() {
        assert_eq!(elem.tag(), (i + 1) as u8);
        assert_eq!(elem.byte_width() * 8, usize::from(elem.bit_width()));
    }

    let avx2 = SimdTargetSpec::avx2();
    let avx512 = SimdTargetSpec::avx512_evl();
    let neon = SimdTargetSpec::neon();
    let sve = SimdTargetSpec::sve_evl();
    let wasm = SimdTargetSpec::wasm_simd128();
    let scalar = SimdTargetSpec::scalar_only();

    assert_eq!(avx2.lanes_for(SimdElemKind::F64), 4);
    assert_eq!(avx512.lanes_for(SimdElemKind::F64), 8);
    assert_eq!(avx512.lanes_for(SimdElemKind::F32), 16);
    assert_eq!(neon.lanes_for(SimdElemKind::I32), 4);
    assert_eq!(scalar.lanes_for(SimdElemKind::F64), 1);

    assert_eq!(avx512.preferred_tail_mode(), TailMode::EvlPredicated);
    assert_eq!(sve.preferred_tail_mode(), TailMode::EvlPredicated);
    assert_eq!(wasm.preferred_tail_mode(), TailMode::MaskedLoop);
    assert_eq!(avx2.preferred_tail_mode(), TailMode::ScalarEpilogue);
    assert_eq!(neon.preferred_tail_mode(), TailMode::ScalarEpilogue);
    assert_eq!(scalar.preferred_tail_mode(), TailMode::ScalarEpilogue);
    assert_eq!(TailMode::EvlPredicated.tag(), 1);
    assert_eq!(TailMode::MaskedLoop.tag(), 2);
    assert_eq!(TailMode::ScalarEpilogue.tag(), 3);

    // 3-region boundary-unswitched tiling exact disjointness & halo safety.
    assert_eq!(
        tile_middle_unswitch_boundaries(16, 1, 1, 0),
        Err(VecError::InvalidVectorWidth { vf: 0 })
    );
    for len in [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 65] {
        for (lh, rh) in [(0, 0), (1, 1), (2, 1), (1, 3), (5, 5)] {
            for vf in [1, 2, 4, 8] {
                let r = tile_middle_unswitch_boundaries(len, lh, rh, vf)?;
                assert!(r.interior_in_bounds_proved);
                assert_eq!(r.len, len);
                assert_eq!(r.left_boundary.0, 0);
                assert_eq!(r.left_boundary.1, r.interior_middle.0);
                assert!(r.interior_middle.0 <= r.interior_vec_end);
                assert!(r.interior_vec_end <= r.interior_middle.1);
                assert_eq!(r.interior_tail, (r.interior_vec_end, r.interior_middle.1));
                assert_eq!(r.interior_middle.1, r.right_boundary.0);
                assert_eq!(r.right_boundary.1, len);
                assert!(r.interior_tail_len() < vf);
                assert_eq!(
                    r.interior_vector_iters() * vf + r.interior_tail_len(),
                    r.interior_middle.1 - r.interior_middle.0
                );
                for i in r.interior_middle.0..r.interior_middle.1 {
                    assert!(i >= lh && i + rh < len);
                }
            }
        }
    }

    // Single-branch unsigned bounds classifier: elided strictly on proved 0 <= idx < len.
    let in_bounds_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0i64), Int::from(15i64)),
    ));
    assert_eq!(
        classify_bounds_check(Some(&in_bounds_fact), 16),
        BoundsCheckPlan::ElidedByDomain {
            proven_lo: 0,
            proven_hi: 15,
            len: 16,
        }
    );
    assert_eq!(
        classify_bounds_check(Some(&in_bounds_fact), 15),
        BoundsCheckPlan::SingleUnsignedCmp {
            known_len: Some(15)
        }
    );
    assert_eq!(
        classify_bounds_check(Some(&in_bounds_fact), 0),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(0) }
    );
    assert_eq!(
        classify_bounds_check(None, 16),
        BoundsCheckPlan::SingleUnsignedCmp {
            known_len: Some(16)
        }
    );

    let fin_ok = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(2i64), Int::from(7i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check(Some(&fin_ok), 8),
        BoundsCheckPlan::ElidedByDomain {
            proven_lo: 2,
            proven_hi: 7,
            len: 8,
        }
    );
    let combo_ok = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(10i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(3i64), Int::from(6i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check(Some(&combo_ok), 8),
        BoundsCheckPlan::ElidedByDomain {
            proven_lo: 3,
            proven_hi: 6,
            len: 8,
        }
    );
    let combo_disjoint = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(2i64))),
        congruence: None,
        finite_set: Some(vec![Int::from(5i64), Int::from(6i64)]),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check(Some(&combo_disjoint), 8),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(8) }
    );
    let fin_empty = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(Vec::new()),
        is_bottom: false,
    });
    assert_eq!(
        classify_bounds_check(Some(&fin_empty), 8),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(8) }
    );
    let bottom_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom());
    assert_eq!(
        classify_bounds_check(Some(&bottom_fact), 8),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(8) }
    );
    let inverted_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(5i64), Int::from(2i64)),
    ));
    assert_eq!(
        classify_bounds_check(Some(&inverted_fact), 8),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(8) }
    );
    let neg_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-1i64), Int::from(4i64)),
    ));
    assert_eq!(
        classify_bounds_check(Some(&neg_fact), 8),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(8) }
    );

    let len_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(32i64)),
    ));
    assert_eq!(
        classify_bounds_check_dynamic(Some(&in_bounds_fact), Some(&len_fact)),
        BoundsCheckPlan::ElidedByDomain {
            proven_lo: 0,
            proven_hi: 15,
            len: 32,
        }
    );
    assert_eq!(
        classify_bounds_check_dynamic(Some(&in_bounds_fact), None),
        BoundsCheckPlan::SingleUnsignedCmp { known_len: None }
    );

    // Register tiling planner admitted when layout.is_affine() == true.
    let dims = [
        LayoutDim::Static(Int::from(64i64)),
        LayoutDim::Static(Int::from(64i64)),
    ];
    let affine_layout = ZirLayout::row_major(&dims, &[None, None])?;
    for spec in [avx2, avx512, neon, sve, wasm] {
        let plan = plan_register_tile(&affine_layout, spec, SimdElemKind::F64)?;
        assert!(plan.mr >= 1 && plan.nr >= plan.vec_lanes && plan.ku >= 2);
        assert_eq!(plan.nr % plan.vec_lanes, 0);
        assert!(plan.accum_regs <= usize::from(spec.vector_regs));
        assert_ne!(plan.plan_digest, [0u8; 32]);
    }
    let mut small_regs = neon;
    small_regs.vector_regs = 6;
    let small_plan = plan_register_tile(&affine_layout, small_regs, SimdElemKind::I32)?;
    assert!(small_plan.mr >= 1 && small_plan.accum_regs <= 6);

    let swizzle = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let swizzled_layout = affine_layout.clone().with_swizzle(swizzle);
    assert_eq!(
        plan_register_tile(&swizzled_layout, avx2, SimdElemKind::F64),
        Err(VecError::NonAffineSwizzleBlocked)
    );
    assert_eq!(
        plan_register_tile(&affine_layout, scalar, SimdElemKind::I64),
        Err(VecError::ScalarTargetUnsupported {
            isa: SimdIsaKind::ScalarOnly
        })
    );
    let mut zero_regs = avx2;
    zero_regs.vector_regs = 0;
    assert_eq!(
        plan_register_tile(&affine_layout, zero_regs, SimdElemKind::I64),
        Err(VecError::InsufficientVectorRegisters {
            isa: SimdIsaKind::Avx2_256
        })
    );
    let mut ct_spec = avx2;
    ct_spec.is_cryptosafe_target = true;
    assert_eq!(
        plan_register_tile(&affine_layout, ct_spec, SimdElemKind::F64),
        Err(VecError::CryptosafeFloatForbidden {
            elem: SimdElemKind::F64
        })
    );
    let mut no_f64 = neon;
    no_f64.supports_f64 = false;
    assert_eq!(
        plan_register_tile(&affine_layout, no_f64, SimdElemKind::F64),
        Err(VecError::UnsupportedF64Target {
            isa: SimdIsaKind::Neon128
        })
    );
    Ok(())
}

#[test]
fn fastdiv_plan_exact_euclidean_across_all_boundaries() -> TestRes {
    for bad in [i64::MIN, -100, -1, 0] {
        assert_eq!(
            FastDivPlan::compute(bad),
            Err(VecError::NonPositiveFastDivisor { divisor: bad })
        );
    }

    let dividends: [i64; 31] = [
        i64::MIN,
        i64::MIN + 1,
        i64::MIN + 2,
        i64::MIN + 3,
        i64::MIN + 4,
        -1_000_004,
        -1_000_003,
        -1_000_002,
        -17,
        -16,
        -15,
        -7,
        -6,
        -5,
        -4,
        -3,
        -2,
        -1,
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        15,
        16,
        17,
        i64::MAX - 1,
        i64::MAX,
    ];
    let divisors: [i64; 22] = [
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        15,
        16,
        17,
        31,
        32,
        63,
        64,
        1_000_003,
        (1i64 << 62) - 1,
        1i64 << 62,
        (1i64 << 62) + 1,
        i64::MAX - 1,
        i64::MAX,
    ];

    for d in divisors {
        let opt_plan = FastDivPlan::compute(d)?;
        let cg_params = FastDivParams::compute(d)?;
        assert_eq!(opt_plan.divisor, cg_params.divisor);
        assert_eq!(opt_plan.is_power_of_two, cg_params.is_power_of_two);
        assert_eq!(opt_plan.pow2_shift, cg_params.pow2_shift);
        assert_eq!(opt_plan.magic_mul, cg_params.magic_mul);
        assert_eq!(opt_plan.post_shift, cg_params.post_shift);
        assert_eq!(opt_plan.bias_quot, cg_params.bias_quot);
        assert_eq!(opt_plan.bias_rem, cg_params.bias_rem);

        for a in dividends {
            let expected = (a.div_euclid(d), a.rem_euclid(d));
            assert_eq!(opt_plan.div_rem_euclid(a), expected, "a={a} d={d}");
            assert_eq!(cg_params.eval_ref(a), expected, "a={a} d={d}");
        }
    }
    Ok(())
}

fn build_theta_module(
    interner: &mut Interner,
    with_ddg: bool,
    hyperplane: bool,
    disjoint_witness: bool,
    non_affine_remap: bool,
    impure_port: bool,
    apply_in_body: bool,
) -> Result<(ZirModule, Option<TraceOrderCert>), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let fn_name = interner.intern("loop_fn");
    let port_name = interner.intern("stdout");
    let mut fn_param_specs = vec![ParamSpec {
        fact: EdgeFact::typed(ZirType::Int),
        name: Some(interner.intern("x")),
    }];
    let mut body_param_specs = vec![ParamSpec {
        fact: EdgeFact::typed(ZirType::Int),
        name: None,
    }];
    if impure_port {
        fn_param_specs.push(ParamSpec {
            fact: EdgeFact::typed(ZirType::State(port_name)),
            name: Some(interner.intern("st")),
        });
        body_param_specs.push(ParamSpec {
            fact: EdgeFact::typed(ZirType::State(port_name)),
            name: None,
        });
    }
    let (fn_reg, fn_params) = b.create_region(RegionKind::Function, &fn_param_specs)?;
    let init = fn_params[0];

    let (body, body_params) = b.create_region(RegionKind::ThetaBody, &body_param_specs)?;
    let p_cur = body_params[0];
    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, add_outs) = b.emit_node(
        body,
        NodeKind::Prim(PrimOp::Add),
        &[p_cur, c1],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let next_val = add_outs[0];
    let (extra_nid, extra_outs) = if impure_port {
        b.emit_node(
            body,
            NodeKind::PortCall {
                port: port_name,
                op: PortOp::Push,
            },
            &[body_params[1], next_val],
            &[EdgeFact::typed(ZirType::State(port_name)).with_purity(Purity::Impure)],
            Span::synthetic(),
        )?
    } else if apply_in_body {
        b.emit_node(
            body,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            },
            &[next_val, next_val],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?
    } else if non_affine_remap {
        b.emit_node(
            body,
            NodeKind::Prim(PrimOp::Reindex),
            &[next_val, c1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?
    } else {
        b.emit_node(
            body,
            NodeKind::Prim(PrimOp::Mul),
            &[next_val, c1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?
    };
    let (_, c_false) = b.emit_const(
        body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let theta_outs = if impure_port {
        b.set_region_results(body, &[c_false, next_val, extra_outs[0]])?;
        let (_, outs) = b.emit_node(
            fn_reg,
            NodeKind::Theta { body },
            &[init, fn_params[1]],
            &[
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::State(port_name)),
            ],
            Span::synthetic(),
        )?;
        b.set_region_results(fn_reg, &[outs[0], outs[1]])?;
        outs
    } else {
        b.set_region_results(body, &[c_false, extra_outs[0]])?;
        let (_, outs) = b.emit_node(
            fn_reg,
            NodeKind::Theta { body },
            &[init],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        )?;
        b.set_region_results(fn_reg, &[outs[0]])?;
        outs
    };
    let theta_out = theta_outs[0];
    let fid = b.add_function(fn_name, fn_reg, true, Span::synthetic())?;
    b.set_entry(fid);
    let mut m = b.finish();

    if non_affine_remap {
        m.remaps.push(NodeRemapInfo {
            node: extra_nid,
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

    let mut trace_cert = None;
    if with_ddg {
        m.ddg_ranks.extend([
            ValueDdgRank::new(init, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
            ValueDdgRank::new(
                p_cur,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 1),
            ),
            ValueDdgRank::new(c1, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 1)),
            ValueDdgRank::new(
                c_false,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 1),
            ),
            ValueDdgRank::new(
                next_val,
                Some(p_cur),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 2),
            ),
            ValueDdgRank::new(
                extra_outs[0],
                Some(next_val),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 3),
            ),
        ]);
        if impure_port {
            m.ddg_ranks.extend([
                ValueDdgRank::new(
                    fn_params[1],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 0),
                ),
                ValueDdgRank::new(
                    body_params[1],
                    None,
                    DdgEdgeRank::Tier1Static,
                    VersionRank::new(0, 1),
                ),
            ]);
        }
        if hyperplane {
            m.ddg_ranks.push(ValueDdgRank::new(
                theta_out,
                Some(extra_outs[0]),
                DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
                VersionRank::new(1, 0),
            ));
            let mod_hash = alpha_hash_module(&m, interner)?;
            trace_cert = Some(TraceOrderCert::new(
                mod_hash,
                Vec::new(),
                vec![HyperplaneWitness {
                    schedule_id: 7,
                    region: fn_reg,
                    target_value: theta_out,
                    normal: vec![1, 1],
                    deps: vec![vec![1, 0], vec![0, 1]],
                }],
                Vec::new(),
            ));
        } else if disjoint_witness {
            m.ddg_ranks.push(ValueDdgRank::new(
                theta_out,
                Some(extra_outs[0]),
                DdgEdgeRank::Tier2DisjointWrite { witness_id: 9 },
                VersionRank::new(0, 4),
            ));
            let mod_hash = alpha_hash_module(&m, interner)?;
            trace_cert = Some(TraceOrderCert::new(
                mod_hash,
                vec![DisjointWriteWitness {
                    witness_id: 9,
                    region: fn_reg,
                    target_value: theta_out,
                    partition_keys: vec![0, 1, 2],
                }],
                Vec::new(),
                Vec::new(),
            ));
        } else {
            m.ddg_ranks.push(ValueDdgRank::new(
                theta_out,
                Some(extra_outs[0]),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, 4),
            ));
        }
    }
    Ok((m, trace_cert))
}

#[test]
fn loop_vectorize_planner_ddg_hyperplane_swizzle_and_cryptosafe() -> TestRes {
    let mut interner = Interner::new();
    let avx512 = SimdTargetSpec::avx512_evl();

    let (m_ok, c_ok) = build_theta_module(&mut interner, true, false, false, false, false, false)?;
    let plan_f64 =
        plan_module_loop_vectorization(&m_ok, c_ok.as_ref(), avx512, SimdElemKind::F64, false)?;
    assert_eq!(plan_f64.vectorized_loops.len(), 1);
    assert!(plan_f64.rejected_loops.is_empty());
    assert_eq!(plan_f64.vectorized_loops[0].vector_factor, 8);
    assert_eq!(
        plan_f64.vectorized_loops[0].tail_mode,
        TailMode::EvlPredicated
    );
    assert!(plan_f64.vectorized_loops[0].canonical_tree_order_required);
    assert!(matches!(
        plan_f64.vectorized_loops[0].proof_basis,
        VecProofBasis::AliasFreeDdg(_)
    ));

    assert_eq!(
        plan_module_loop_vectorization(&m_ok, None, avx512, SimdElemKind::F64, true),
        Err(VecError::CryptosafeFloatForbidden {
            elem: SimdElemKind::F64
        })
    );
    let plan_ct_i64 = plan_module_loop_vectorization(&m_ok, None, avx512, SimdElemKind::I64, true)?;
    assert_eq!(plan_ct_i64.vectorized_loops.len(), 1);
    assert!(!plan_ct_i64.vectorized_loops[0].canonical_tree_order_required);
    assert_ne!(plan_f64.plan_digest, plan_ct_i64.plan_digest);

    let (m_hp, c_hp) = build_theta_module(&mut interner, true, true, false, false, false, false)?;
    let plan_hp =
        plan_module_loop_vectorization(&m_hp, c_hp.as_ref(), avx512, SimdElemKind::F64, false)?;
    assert_eq!(plan_hp.vectorized_loops.len(), 1);
    assert_eq!(
        plan_hp.vectorized_loops[0].proof_basis,
        VecProofBasis::HyperplaneWavefront {
            schedule_id: 7,
            min_wave_step: 1,
        }
    );

    let (m_dw, c_dw) = build_theta_module(&mut interner, true, false, true, false, false, false)?;
    let plan_dw =
        plan_module_loop_vectorization(&m_dw, c_dw.as_ref(), avx512, SimdElemKind::I64, false)?;
    assert_eq!(plan_dw.vectorized_loops.len(), 1);

    let (m_sw, _) = build_theta_module(&mut interner, true, false, false, true, false, false)?;
    let p_sw = plan_module_loop_vectorization(&m_sw, None, avx512, SimdElemKind::I64, false)?;
    assert!(p_sw.vectorized_loops.is_empty());
    assert_eq!(
        p_sw.rejected_loops[0].reason,
        LoopVecRejectReason::NonAffineSwizzleGuard
    );

    let (m_imp, _) = build_theta_module(&mut interner, true, false, false, false, true, false)?;
    let p_imp = plan_module_loop_vectorization(&m_imp, None, avx512, SimdElemKind::I64, false)?;
    assert_eq!(
        p_imp.rejected_loops[0].reason,
        LoopVecRejectReason::ImpureLoopBody
    );

    let (m_app, _) = build_theta_module(&mut interner, true, false, false, false, false, true)?;
    let p_app = plan_module_loop_vectorization(&m_app, None, avx512, SimdElemKind::I64, false)?;
    assert_eq!(
        p_app.rejected_loops[0].reason,
        LoopVecRejectReason::UnsupportedControlOp
    );

    let (m_unp, _) = build_theta_module(&mut interner, false, false, false, false, false, false)?;
    let p_unp = plan_module_loop_vectorization(&m_unp, None, avx512, SimdElemKind::I64, false)?;
    assert_eq!(
        p_unp.rejected_loops[0].reason,
        LoopVecRejectReason::UnprovenDependenceOrAlias
    );

    assert_eq!(
        plan_module_loop_vectorization(
            &m_ok,
            None,
            SimdTargetSpec::scalar_only(),
            SimdElemKind::F64,
            false
        ),
        Err(VecError::UnsupportedF64Target {
            isa: SimdIsaKind::ScalarOnly
        })
    );

    // Invalid ZIR and forged TraceOrderCert fail closed.
    let mut bad_mod = ModuleBuilder::new().finish();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    assert!(matches!(
        plan_module_loop_vectorization(&bad_mod, None, avx512, SimdElemKind::I64, false),
        Err(VecError::InvalidZir(_))
    ));
    let mut forged_cert = TraceOrderCert::new(Digest::ZERO, Vec::new(), Vec::new(), Vec::new());
    forged_cert.cert_digest = Digest::ZERO;
    assert!(matches!(
        plan_module_loop_vectorization(&m_hp, Some(&forged_cert), avx512, SimdElemKind::I64, false),
        Err(VecError::DdgUnlock(_))
    ));

    // Nested Gamma + ElseHandle traversal discovers inner Theta loops cleanly.
    let mut b = ModuleBuilder::new();
    let p_int = ParamSpec {
        fact: EdgeFact::typed(ZirType::Int),
        name: None,
    };
    let (fn_r, fn_p) = b.create_region(RegionKind::Function, std::slice::from_ref(&p_int))?;
    let (_, pred) = b.emit_const(
        fn_r,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    )?;
    let (g0, g0_p) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_int))?;
    b.set_region_results(g0, &[g0_p[0]])?;
    let (g1, g1_p) = b.create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_int))?;
    let (eb, eb_p) = b.create_region(RegionKind::ElseBody, std::slice::from_ref(&p_int))?;
    b.set_region_results(eb, &[eb_p[0]])?;
    let p_two = [p_int.clone(), p_int];
    let (eh, eh_p) = b.create_region(RegionKind::ElseHandler, &p_two)?;
    b.set_region_results(eh, &[eh_p[1]])?;
    let (ed, ed_p) = b.create_region(RegionKind::ElseHandler, &p_two)?;
    b.set_region_results(ed, &[ed_p[1]])?;
    let (_, eh_outs) = b.emit_else_handle(
        g1,
        eb,
        &[ElseArm {
            atom: interner.intern("err"),
            handler: eh,
        }],
        Some(ed),
        &[g1_p[0]],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(g1, &[eh_outs[0]])?;
    let (_, g_outs) = b.emit_gamma(
        fn_r,
        pred,
        &[fn_p[0]],
        &[g0, g1],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    b.set_region_results(fn_r, &[g_outs[0]])?;
    let fid = b.add_function(interner.intern("ctrl_fn"), fn_r, true, Span::synthetic())?;
    b.set_entry(fid);
    let ctrl_mod = b.finish();
    let ctrl_plan =
        plan_module_loop_vectorization(&ctrl_mod, None, avx512, SimdElemKind::I64, false)?;
    assert!(ctrl_plan.vectorized_loops.is_empty());
    assert!(ctrl_plan.rejected_loops.is_empty());
    Ok(())
}

#[test]
fn slp_pack_planner_packs_isomorphic_lanes_and_respects_guards() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut param_specs = Vec::new();
    for _ in 0..8 {
        param_specs.push(ParamSpec {
            fact: EdgeFact::typed(ZirType::F64),
            name: None,
        });
    }
    for _ in 0..16 {
        param_specs.push(ParamSpec {
            fact: EdgeFact::typed(ZirType::F32),
            name: None,
        });
    }
    let bounded_i64 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-1_000i64), Int::from(1_000i64)),
    ));
    let bounded_prod = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-2_000_000i64), Int::from(2_000_000i64)),
    ));
    for _ in 0..8 {
        param_specs.push(ParamSpec {
            fact: bounded_i64.clone(),
            name: None,
        });
    }
    let (r, params) = b.create_region(RegionKind::Function, &param_specs)?;

    let mut f64_adds = Vec::new();
    for i in 0..4 {
        let (_, outs) = b.emit_node(
            r,
            NodeKind::Prim(PrimOp::Add),
            &[params[2 * i], params[2 * i + 1]],
            &[EdgeFact::typed(ZirType::F64)],
            Span::synthetic(),
        )?;
        f64_adds.push(outs[0]);
    }
    let (_, d1_a) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Sub),
        &[f64_adds[0], f64_adds[1]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;
    let (_, d1_b) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Sub),
        &[f64_adds[2], f64_adds[3]],
        &[EdgeFact::typed(ZirType::F64)],
        Span::synthetic(),
    )?;

    let mut f32_muls = Vec::new();
    for i in 0..8 {
        let (_, outs) = b.emit_node(
            r,
            NodeKind::Prim(PrimOp::Mul),
            &[params[8 + 2 * i], params[8 + 2 * i + 1]],
            &[EdgeFact::typed(ZirType::F32)],
            Span::synthetic(),
        )?;
        f32_muls.push(outs[0]);
    }

    let mut i64_xors = Vec::new();
    for i in 0..4 {
        let (_, outs) = b.emit_node(
            r,
            NodeKind::Prim(PrimOp::BitXor),
            &[params[24 + 2 * i], params[24 + 2 * i + 1]],
            std::slice::from_ref(&bounded_i64),
            Span::synthetic(),
        )?;
        i64_xors.push(outs[0]);
    }
    let _ = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::BitAnd),
        &[i64_xors[0], i64_xors[1]],
        std::slice::from_ref(&bounded_i64),
        Span::synthetic(),
    )?;

    // Exercise all remaining SlpPackOp variants + non-packable ops (Const, Div, Reindex).
    for (op, fact, a, b_in) in [
        (
            PrimOp::Mul,
            EdgeFact::typed(ZirType::F64),
            params[0],
            params[1],
        ),
        (
            PrimOp::Add,
            EdgeFact::typed(ZirType::F32),
            params[8],
            params[9],
        ),
        (
            PrimOp::Sub,
            EdgeFact::typed(ZirType::F32),
            params[8],
            params[9],
        ),
        (PrimOp::Add, bounded_prod.clone(), params[24], params[25]),
        (PrimOp::Sub, bounded_prod.clone(), params[24], params[25]),
        (PrimOp::Mul, bounded_prod.clone(), params[24], params[25]),
        (PrimOp::BitAnd, bounded_i64.clone(), params[24], params[25]),
        (PrimOp::BitOr, bounded_i64.clone(), params[24], params[25]),
    ] {
        for _ in 0..2 {
            let _ = b.emit_node(
                r,
                NodeKind::Prim(op),
                &[a, b_in],
                std::slice::from_ref(&fact),
                Span::synthetic(),
            )?;
        }
    }
    let (_, c_div) = b.emit_const(
        r,
        ConstVal::Int(Int::from(3i64)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let _ = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Div),
        &[params[24], c_div],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let (sw_nid, _) = b.emit_node(
        r,
        NodeKind::Prim(PrimOp::Reindex),
        &[params[24], c_div],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;

    b.set_region_results(r, &[d1_a[0], d1_b[0], f32_muls[0], i64_xors[0]])?;
    let fid = b.add_function(interner.intern("slp_fn"), r, true, Span::synthetic())?;
    b.set_entry(fid);
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: sw_nid,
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

    let avx2 = SimdTargetSpec::avx2();
    let plan = plan_module_slp_packs(&m, avx2, false)?;
    assert_eq!(plan.packed_nodes, 4 + 2 + 8 + 4 + 16);
    assert_eq!(plan.skipped_nodes, 1);
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::AddF64 && p.lanes == 4 && p.topo_depth == 0)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::SubF64 && p.lanes == 2 && p.topo_depth == 1)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::MulF32 && p.lanes == 8 && p.topo_depth == 0)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpPackOp::BitXorI64 && p.lanes == 4 && p.topo_depth == 0)
    );

    let ct_plan = plan_module_slp_packs(&m, avx2, true)?;
    assert_eq!(ct_plan.packed_nodes, 4 + 10);
    assert!(ct_plan.packs.iter().all(|p| !p.op.elem().is_float()));
    assert_ne!(plan.plan_digest, ct_plan.plan_digest);

    let sc_plan = plan_module_slp_packs(&m, SimdTargetSpec::scalar_only(), false)?;
    assert_eq!(sc_plan.packed_nodes, 0);
    assert!(sc_plan.packs.is_empty());

    let mut bad_mod = ModuleBuilder::new().finish();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    assert!(matches!(
        plan_module_slp_packs(&bad_mod, avx2, false),
        Err(VecError::InvalidZir(_))
    ));
    Ok(())
}

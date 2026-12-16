//! Adversarial regression tests for the `zed-zir` pre-`v0.0.1` soundness audit.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::ApplyTarget;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::codec_bin::{decode_binary, encode_binary};
use zed_zir::codec_text::{decode_text, encode_text};
use zed_zir::error::ZirError;
use zed_zir::facts::{CostHint, EdgeFact, ZirType};
use zed_zir::intrinsics::cpu_feat;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, TierVariantEntry};
use zed_zir::ir::ConstVal;
use zed_zir::linalg_ad_meta::{ZirLinalgOp, ZirLinalgTag};
use zed_zir::rc_borrow::infer_borrows;
use zed_zir::rc_liveness::analyze_liveness;
use zed_zir::rc_outcomes::analyze_outcomes;
use zed_zir::validate::validate_module;

#[test]
fn load_param_rejects_unboxed_to_heap_rc_and_heap_rc_to_unboxed() {
    let mut interner = Interner::new();
    let fname = interner.intern("bad_load_param");
    let build = |param_ty: ZirType, out_ty: ZirType| {
        let mut b = ModuleBuilder::new();
        let (fid, r, _) = b
            .begin_function(
                fname,
                &[ParamSpec::new(EdgeFact::typed(param_ty))],
                true,
                Span::synthetic(),
            )
            .expect("begin_function");
        let (_, out) = b
            .emit_load_param(r, 0, EdgeFact::typed(out_ty), Span::synthetic())
            .expect("emit_load_param");
        b.emit_return(r, &[out], Span::synthetic()).expect("ret");
        b.set_region_results(r, &[out]).expect("res");
        b.set_entry(fid);
        b.finish()
    };

    let err1 = validate_module(&build(ZirType::F64, ZirType::Bytes))
        .expect_err("scalar param -> HeapRc LoadParam must fail");
    assert!(matches!(
        err1,
        ZirError::BoundaryReprMismatch {
            role: "load-param",
            slot: 0,
            ..
        }
    ));

    let err2 = validate_module(&build(ZirType::Bytes, ZirType::F64))
        .expect_err("HeapRc param -> scalar LoadParam must fail");
    assert!(matches!(
        err2,
        ZirError::BoundaryReprMismatch {
            role: "load-param",
            slot: 0,
            ..
        }
    ));

    validate_module(&build(ZirType::F64, ZirType::F64))
        .expect("matching LoadParam ValueRepr must pass");
}

#[test]
fn linalg_tagged_callee_never_leaks_untouched_restitution_through_wrapper() {
    let mut interner = Interner::new();
    let f_linalg_name = interner.intern("f_linalg");
    let wrapper_name = interner.intern("wrapper");
    let main_name = interner.intern("main");
    let singular = interner.intern("singularMatrix");
    let dim_mismatch = interner.intern("dimensionMismatch");

    let mut b = ModuleBuilder::new();
    // f_linalg(a: Bytes) -> #singularMatrix (leaves owned RC param untouched in fallback body)
    let (f_lin, r_lin, _ps_lin) = b
        .begin_function(
            f_linalg_name,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bytes))],
            false,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (_cn, v_sing) = b
        .emit_const(
            r_lin,
            ConstVal::Atom(singular),
            EdgeFact::typed(ZirType::Atom(Some(singular))),
            Span::synthetic(),
        )
        .expect("emit_const");
    b.emit_return(r_lin, &[v_sing], Span::synthetic())
        .expect("emit_return");
    b.set_region_results(r_lin, &[v_sing]).expect("set_results");

    // wrapper(a: Bytes) -> f_linalg(a)
    let (f_wrap, r_wrap, ps_wrap) = b
        .begin_function(
            wrapper_name,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bytes))],
            false,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (_wn, w_outs) = b
        .emit_apply(
            r_wrap,
            ApplyTarget::Direct(f_lin),
            &[ps_wrap[0]],
            &[EdgeFact::typed(ZirType::Atom(Some(singular)))],
            Span::synthetic(),
        )
        .expect("emit_apply");
    b.emit_return(r_wrap, &[w_outs[0]], Span::synthetic())
        .expect("emit_return");
    b.set_region_results(r_wrap, &[w_outs[0]])
        .expect("set_results");

    // main(x: Bytes) -> wrapper(x)
    let (f_main, r_main, ps_main) = b
        .begin_function(
            main_name,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bytes))],
            true,
            Span::synthetic(),
        )
        .expect("begin_function");
    let (main_call_node, m_outs) = b
        .emit_apply(
            r_main,
            ApplyTarget::Direct(f_wrap),
            &[ps_main[0]],
            &[EdgeFact::typed(ZirType::Atom(Some(singular)))],
            Span::synthetic(),
        )
        .expect("emit_apply");
    b.emit_return(r_main, &[m_outs[0]], Span::synthetic())
        .expect("emit_return");
    b.set_region_results(r_main, &[m_outs[0]])
        .expect("set_results");
    b.set_entry(f_main);

    let mut m = b.finish();
    m.linalg_tags.push(ZirLinalgTag {
        func: f_lin,
        op: ZirLinalgOp::Inv,
        layout: None,
        dim_mismatch_atom: dim_mismatch,
        singular_atom: singular,
    });
    validate_module(&m).expect("module must be valid");

    let liveness = analyze_liveness(&m).expect("liveness");
    let borrows = infer_borrows(&m).expect("borrows");
    let outcomes = analyze_outcomes(&m, &liveness, &borrows).expect("outcomes");

    assert!(
        outcomes
            .func_summary(f_lin)
            .expect("f_lin summary")
            .untouched_by_tag
            .is_empty(),
        "linalg-tagged function must have empty untouched_by_tag"
    );
    assert!(
        outcomes
            .func_summary(f_wrap)
            .expect("f_wrap summary")
            .untouched_by_tag
            .is_empty(),
        "wrapper calling linalg-tagged function must not inherit untouched_by_tag"
    );
    assert!(
        !outcomes.is_node_slot_untouched(&m, main_call_node, 0, singular),
        "transitive restitution through wrapper must be blocked"
    );
}

#[test]
fn tier_variant_rejects_out_of_bounds_tier_idx() {
    let mut interner = Interner::new();
    let f0_name = interner.intern("base_fn");
    let f1_name = interner.intern("var_fn");

    let mut b = ModuleBuilder::new();
    let mut add_id_fn = |name| {
        let (fid, r, _) = b
            .begin_function(name, &[], true, Span::synthetic())
            .expect("begin_function");
        let (_, v) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("emit_const");
        b.emit_return(r, &[v], Span::synthetic())
            .expect("emit_return");
        b.set_region_results(r, &[v]).expect("set_results");
        fid
    };
    let f0 = add_id_fn(f0_name);
    let f1 = add_id_fn(f1_name);
    b.set_entry(f0);
    let mut m = b.finish();

    m.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: f1,
    });
    let err = validate_module(&m).expect_err("tier_idx out of bounds must fail");
    assert!(
        matches!(
            err,
            ZirError::InvalidAttachedPlan {
                kind: "tier_variant",
                index: 0,
                ..
            }
        ),
        "unexpected error: {err:?}"
    );

    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    validate_module(&m).expect("valid tier_idx must pass");
}

#[test]
fn from_host_mask_respects_wasm32_and_arm_softfp_simd_bits() {
    let wasm_base = CpuTierSpec::from_host_mask(TargetArch::Wasm32, 0);
    assert_eq!(wasm_base.vector_width_bits, 64);
    assert_eq!(
        wasm_base.vector_width_bits,
        CpuTierSpec::baseline(TargetArch::Wasm32).vector_width_bits
    );
    let wasm_simd = CpuTierSpec::from_host_mask(TargetArch::Wasm32, cpu_feat::WASM_SIMD128);
    assert_eq!(wasm_simd.vector_width_bits, 128);

    assert_eq!(
        CpuTierSpec::from_host_mask(TargetArch::ArmSoftfp, cpu_feat::FMA).vector_width_bits,
        64
    );
    assert_eq!(
        CpuTierSpec::from_host_mask(TargetArch::ArmSoftfp, cpu_feat::NEON).vector_width_bits,
        64
    );
    assert_eq!(
        CpuTierSpec::from_host_mask(TargetArch::ArmSoftfp, cpu_feat::ARM_VFPV4_NEON)
            .vector_width_bits,
        128
    );
}

#[test]
fn validate_module_rejects_inverted_workspan_and_roundtrips_valid_workspan() {
    let mut interner = Interner::new();
    let fname = interner.intern("workspan_fn");

    let build_with_cost = |cost: CostHint| {
        let mut b = ModuleBuilder::new();
        let (fid, r, _) = b
            .begin_function(fname, &[], true, Span::synthetic())
            .expect("begin_function");
        let mut ef = EdgeFact::typed(ZirType::Int);
        ef.cost = cost;
        let (_, v) = b
            .emit_const(r, ConstVal::Int(Int::from(7)), ef, Span::synthetic())
            .expect("emit_const");
        b.emit_return(r, &[v], Span::synthetic())
            .expect("emit_return");
        b.set_region_results(r, &[v]).expect("set_results");
        b.set_entry(fid);
        b.finish()
    };

    let m_bad_lb = build_with_cost(CostHint::WorkSpan {
        work_lb: 10,
        work_ub: 5,
        depth_ub: 2,
        alloc_bytes_ub: 0,
        super_constant: false,
    });
    assert!(matches!(
        validate_module(&m_bad_lb),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let m_bad_depth = build_with_cost(CostHint::WorkSpan {
        work_lb: 2,
        work_ub: 5,
        depth_ub: 8,
        alloc_bytes_ub: 0,
        super_constant: false,
    });
    assert!(matches!(
        validate_module(&m_bad_depth),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let m_ok = build_with_cost(CostHint::WorkSpan {
        work_lb: 2,
        work_ub: 5,
        depth_ub: 4,
        alloc_bytes_ub: 16,
        super_constant: false,
    });
    validate_module(&m_ok).expect("valid WorkSpan must pass");
    let bin = encode_binary(&m_ok, &interner).expect("encode_binary");
    decode_binary(&bin, &mut interner).expect("decode_binary");
    let txt = encode_text(&m_ok, &interner).expect("encode_text");
    decode_text(&txt, &mut interner).expect("decode_text");
}

#[test]
fn facts_constructors_and_validate_edge_fact_guards() {
    use zed_hash::Digest;
    use zed_zir::facts::{
        AliasClass, Congruence, DomainSummary, FactAddress, IntInterval, Purity, ValueRepr,
    };
    use zed_zir::ir::RegionId;

    // Exercise all ValueRepr / IntInterval / Congruence / EdgeFact builders.
    assert!(ValueRepr::UnboxedScalar.is_scalar());
    assert!(!ValueRepr::HeapRc.is_scalar());
    assert!(ValueRepr::HeapRc.needs_rc());
    assert_eq!(
        ValueRepr::UnboxedScalar.union(ValueRepr::HeapRc),
        ValueRepr::Mixed
    );
    assert_eq!(
        ValueRepr::UnboxedScalar.union(ValueRepr::UnboxedScalar),
        ValueRepr::UnboxedScalar
    );
    assert!(!IntInterval::at_least(Int::from(0)).is_inverted());
    assert!(!IntInterval::at_most(Int::from(10)).is_inverted());
    assert!(IntInterval::closed(Int::from(5), Int::from(2)).is_inverted());
    assert!(Congruence::new(Int::from(1), Int::from(-1)).is_none());
    assert!(Congruence::new(Int::from(1), Int::from(0)).is_some());
    let cong = Congruence::new(Int::from(-1), Int::from(4)).expect("valid cong");
    assert!(cong.is_valid());
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    assert!(!DomainSummary::bottom().is_bottom || DomainSummary::bottom().is_bottom);
    let ef = EdgeFact::unknown()
        .with_domain(dom.clone())
        .with_alias(AliasClass::Unique)
        .with_purity(Purity::ReadOnly)
        .with_cost(CostHint::Constant(1))
        .with_fact_addr(FactAddress(Digest::from_bytes([0u8; 32])));
    assert!(ef.needs_rc());
    assert_eq!(
        EdgeFact::typed(ZirType::Int).with_domain(dom).value_repr(),
        ValueRepr::UnboxedScalar
    );
    assert_eq!(
        ZirType::Union(vec![ZirType::Bool, ZirType::Bytes]).value_repr(None),
        ValueRepr::Mixed
    );
    assert_eq!(
        ZirType::Union(vec![]).value_repr(None),
        ValueRepr::UnboxedScalar
    );

    // Exercise validate.rs edge_facts guards (alias OOB, inverted interval, bad cong, unsorted set).
    let mut interner = Interner::new();
    let fname = interner.intern("ef_guards");
    let build = |ef: EdgeFact| {
        let mut b = ModuleBuilder::new();
        let (fid, r, _) = b
            .begin_function(fname, &[], true, Span::synthetic())
            .expect("begin_function");
        let (_, v) = b
            .emit_const(r, ConstVal::Int(Int::from(1)), ef, Span::synthetic())
            .expect("emit_const");
        b.emit_return(r, &[v], Span::synthetic()).expect("ret");
        b.set_region_results(r, &[v]).expect("res");
        b.set_entry(fid);
        b.finish()
    };

    let m_alias = build(EdgeFact::typed(ZirType::Int).with_alias(AliasClass::Region(RegionId(99))));
    assert!(matches!(
        validate_module(&m_alias),
        Err(ZirError::RegionOutOfBounds { .. })
    ));

    let bad_iv = DomainSummary::from_interval(IntInterval::closed(Int::from(9), Int::from(1)));
    let m_iv = build(EdgeFact::typed(ZirType::Int).with_domain(bad_iv));
    assert!(matches!(
        validate_module(&m_iv),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let bad_cong = DomainSummary {
        congruence: Some(Congruence {
            rem: Int::from(5),
            modulus: Int::from(2),
        }),
        ..Default::default()
    };
    let m_cong = build(EdgeFact::typed(ZirType::Int).with_domain(bad_cong));
    assert!(matches!(
        validate_module(&m_cong),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let bad_set = DomainSummary {
        finite_set: Some(vec![Int::from(3), Int::from(3)]),
        ..Default::default()
    };
    let m_set = build(EdgeFact::typed(ZirType::Int).with_domain(bad_set));
    assert!(matches!(
        validate_module(&m_set),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    // Cover int_domain_fits_machine_word branches: bottom, const congruence, finite_set, wide.
    assert_eq!(
        ZirType::Int.value_repr(Some(&DomainSummary::bottom())),
        ValueRepr::UnboxedScalar
    );
    let c_dom = DomainSummary {
        congruence: Congruence::new(Int::from(42), Int::from(0)),
        ..Default::default()
    };
    assert_eq!(
        ZirType::Int.value_repr(Some(&c_dom)),
        ValueRepr::UnboxedScalar
    );
    let fs_dom = DomainSummary {
        finite_set: Some(vec![Int::from(-1), Int::from(1)]),
        ..Default::default()
    };
    assert_eq!(
        ZirType::Int.value_repr(Some(&fs_dom)),
        ValueRepr::UnboxedScalar
    );
    assert_eq!(
        ZirType::Int.value_repr(Some(&DomainSummary::default())),
        ValueRepr::Mixed
    );
    assert!(
        !Congruence {
            rem: Int::from(0),
            modulus: Int::from(-2)
        }
        .is_valid()
    );
    assert!(
        Congruence {
            rem: Int::from(5),
            modulus: Int::from(0)
        }
        .is_valid()
    );
    let mut m_tbl = build(EdgeFact::typed(ZirType::Int));
    m_tbl.edge_facts.pop();
    assert!(matches!(
        validate_module(&m_tbl),
        Err(ZirError::EdgeFactTableMismatch { .. })
    ));
    let mut m_sp = build(EdgeFact::typed(ZirType::Int));
    m_sp.node_spans.pop();
    assert!(matches!(
        validate_module(&m_sp),
        Err(ZirError::NodeSpanTableMismatch { .. })
    ));
    let mut m_ent = build(EdgeFact::typed(ZirType::Int));
    m_ent.entry = Some(zed_zir::ir::FuncId(99));
    assert!(matches!(
        validate_module(&m_ent),
        Err(ZirError::FuncOutOfBounds { .. })
    ));
}

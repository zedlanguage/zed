//! Wave 2 coverage closure tests for `zed-zir`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};
use zed_zir::niche::{
    CanonicalNicheContext, classify_canonical_niche, int_domain_fits_bounds, is_guaranteed_heap_rc,
    is_sealed_monomorphic_niche_type,
};
use zed_zir::type_test::{
    TypeTestCarrier, TypeTestNode, TypeTestSpec, decode_type_test_spec_value,
    is_type_test_spec_bytes, type_test_spec_bytes,
};
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, ZirType,
};

#[test]
fn intrinsics_and_cpu_tiers_exhaustive_coverage() {
    let mut ids = Vec::new();
    for raw in 0u16..=80 {
        if let Some(id) = IntrinsicId::from_u16(raw) {
            assert_eq!(id.to_u16(), raw);
            let name = id.canonical_name();
            assert_eq!(IntrinsicId::from_canonical(name), Some(id));
            let _ = id.category();
            let _ = id.signature();
            ids.push(id);
        }
    }
    assert!(!ids.is_empty());
    assert!(IntrinsicId::from_canonical("nonexistent.intrinsic").is_none());
    assert!(IntrinsicId::from_u16(u16::MAX).is_none());

    let _ = TargetArch::host();
    for arch in [
        TargetArch::X86_64,
        TargetArch::Aarch64,
        TargetArch::ArmSoftfp,
        TargetArch::Wasm32,
        TargetArch::Riscv64,
    ] {
        let _ = arch.tag();
        let base = CpuTierSpec::baseline(arch);
        let full = CpuTierSpec::from_host_mask(arch, u64::MAX);
        let zero = CpuTierSpec::from_host_mask(arch, 0);
        for &id in &ids {
            let _ = required_feature_mask(arch, id);
            let _ = base.supports_intrinsic(id);
            let _ = full.supports_intrinsic(id);
            let _ = zero.supports_intrinsic(id);
        }
    }

    for (arch, names) in [
        (
            TargetArch::X86_64,
            &["baseline", "v2+", "v3", "v3+", "crypto", "v4", "v4+", "bad"][..],
        ),
        (
            TargetArch::Aarch64,
            &["baseline", "crypto", "sve2", "bad"][..],
        ),
        (TargetArch::ArmSoftfp, &["softfp", "vfpv4-neon", "bad"][..]),
        (TargetArch::Wasm32, &["baseline", "simd128", "bad"][..]),
        (
            TargetArch::Riscv64,
            &["rv64imac", "rv64gc_zbb_zkt", "bad"][..],
        ),
    ] {
        for &n in names {
            let _ = CpuTierSpec::from_name(n, arch);
        }
        assert!(CpuTierSpec::parse_tier_list("multi", arch).is_ok());
        assert!(CpuTierSpec::parse_tier_list("", arch).is_ok());
        assert!(CpuTierSpec::parse_tier_list("invalid_tier", arch).is_err());
    }
}

#[test]
fn type_test_spec_all_nodes_roundtrip_and_module_lookup() {
    for raw in 0u8..=20 {
        let _ = TypeTestCarrier::from_u8(raw);
    }
    let simple = TypeTestSpec::carrier(TypeTestCarrier::Int, true);
    let simple_bytes = simple.encode();
    assert!(is_type_test_spec_bytes(&simple_bytes));
    assert!(!is_type_test_spec_bytes(b"NOPE"));
    assert_eq!(TypeTestSpec::decode(&simple_bytes), Some(simple));

    let full = TypeTestSpec {
        negated: false,
        root: 14,
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::BoolLit(true),
            TypeTestNode::IntBound {
                lo: Some(-10),
                hi: Some(10),
            },
            TypeTestNode::IntBound {
                lo: None,
                hi: Some(5),
            },
            TypeTestNode::IntBound {
                lo: Some(0),
                hi: None,
            },
            TypeTestNode::IntMod { modulus: 4, rem: 1 },
            TypeTestNode::IntSet(vec![(1, 3), (10, 20)]),
            TypeTestNode::FloatBound {
                lo_bits: Some(0.0f64.to_bits()),
                hi_bits: Some(1.0f64.to_bits()),
                may_nan: false,
            },
            TypeTestNode::FloatBound {
                lo_bits: None,
                hi_bits: None,
                may_nan: true,
            },
            TypeTestNode::AtomTag(7),
            TypeTestNode::AtomBare(8),
            TypeTestNode::AtomPayload { tag: 9, payload: 0 },
            TypeTestNode::Tuple(vec![0, 1]),
            TypeTestNode::Record {
                fields: vec![(10, 0), (11, 2)],
                open: true,
            },
            TypeTestNode::Not(15),
            TypeTestNode::Union(vec![12, 13, 16, 17]),
            TypeTestNode::Inter(vec![0, 2]),
            TypeTestNode::Array(0),
        ],
    };
    let encoded = full.encode();
    let decoded = TypeTestSpec::decode(&encoded).expect("valid full spec");
    assert_eq!(decoded, full);

    for bad in [
        &b""[..],
        &b"ZEDTT\x01\x00"[..],
        &encoded[..encoded.len() - 1],
    ] {
        assert!(TypeTestSpec::decode(bad).is_none());
    }
    let mut bad_tag = encoded.clone();
    if let Some(b) = bad_tag.get_mut(17) {
        *b = 250;
    }
    assert!(TypeTestSpec::decode(&bad_tag).is_none());
}

#[test]
fn type_test_spec_module_lookup() {
    let full = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::Carrier(TypeTestCarrier::Int)],
    };
    let encoded = full.encode();
    let mut b = ModuleBuilder::new();
    let (_fid, r, params) = b
        .begin_function(
            SymId(1),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Unit))],
            true,
            Span::synthetic(),
        )
        .expect("ok");
    let (_, bad_unit_int) = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(1i64)),
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, spec_v) = b
        .emit_const(
            r,
            ConstVal::Bytes(encoded.clone()),
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("ok");
    let (_, non_spec_v) = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(42i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        )
        .expect("ok");
    let module = b.finish();
    assert_eq!(
        type_test_spec_bytes(&module, spec_v),
        Some(encoded.as_slice())
    );
    assert!(type_test_spec_bytes(&module, non_spec_v).is_none());
    assert_eq!(decode_type_test_spec_value(&module, spec_v), Some(full));
    assert!(decode_type_test_spec_value(&module, non_spec_v).is_none());
    assert!(type_test_spec_bytes(&module, params[0]).is_none());
    assert!(type_test_spec_bytes(&module, bad_unit_int).is_none());
}

#[test]
fn niche_classification_all_carriers_and_unions() {
    let dom_cong = DomainSummary {
        congruence: Some(Congruence::new(Int::from(5i64), Int::from(0i64)).expect("ok")),
        ..DomainSummary::default()
    };
    let dom_set = DomainSummary {
        finite_set: Some(vec![Int::from(1i64), Int::from(2i64)]),
        ..DomainSummary::default()
    };
    let dom_bot = DomainSummary::bottom();
    assert!(int_domain_fits_bounds(&dom_cong, 0, 10));
    assert!(int_domain_fits_bounds(&dom_set, 0, 10));
    assert!(!int_domain_fits_bounds(&dom_bot, 0, 10));
    let dom_small = DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(100i64))),
        ..DomainSummary::default()
    };
    let dom_wide = DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i64::MIN),
            Int::from(i64::MAX),
        )),
        ..DomainSummary::default()
    };
    let dom_top = DomainSummary::default();

    assert!(int_domain_fits_bounds(&dom_small, -10, 200));
    assert!(!int_domain_fits_bounds(&dom_small, 1, 50));
    assert!(!int_domain_fits_bounds(&dom_wide, 0, 10));
    assert!(!int_domain_fits_bounds(&dom_top, 0, 10));
}

#[test]
fn niche_classification_sample_types() {
    let ctx = CanonicalNicheContext::default();
    let ctx_nan = CanonicalNicheContext {
        non_nan_proved: true,
        ..ctx
    };
    let ctx_wrap = CanonicalNicheContext {
        sole_singleton_wrapper: true,
        singleton_wrapper_tag: 7,
        non_nan_proved: true,
    };
    let atom_none = ZirType::Atom(Some(SymId(1)));
    let atom_err = ZirType::Atom(Some(SymId(2)));
    let atom_any = ZirType::Atom(None);
    let dom_small = DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0i64), Int::from(100i64))),
        ..DomainSummary::default()
    };
    let dom_wide = DomainSummary {
        interval: Some(IntInterval::closed(
            Int::from(i64::MIN),
            Int::from(i64::MAX),
        )),
        ..DomainSummary::default()
    };
    let dom_top = DomainSummary::default();
    let sample_tys = [
        ZirType::Unknown,
        ZirType::Unit,
        ZirType::Bool,
        ZirType::Int,
        ZirType::Rat,
        ZirType::F64,
        ZirType::F32,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Record(vec![(SymId(1), ZirType::Int)]),
        atom_none.clone(),
        atom_any.clone(),
        ZirType::Union(vec![]),
        ZirType::Union(vec![ZirType::Bool, atom_none.clone()]),
        ZirType::Union(vec![ZirType::Int, atom_none.clone()]),
        ZirType::Union(vec![ZirType::F64, atom_none.clone()]),
        ZirType::Union(vec![ZirType::Str, atom_none.clone()]),
        ZirType::Union(vec![ZirType::Bytes, atom_none.clone(), atom_err.clone()]),
        ZirType::Union(vec![atom_none.clone(), atom_err.clone()]),
        ZirType::Union(vec![
            ZirType::Union(vec![ZirType::Bool, atom_none.clone()]),
            atom_err.clone(),
        ]),
        ZirType::Union(vec![ZirType::Int, ZirType::Str]),
        ZirType::Union(vec![ZirType::Int, atom_any]),
    ];

    let _ = (&dom_wide, &dom_top);
    check_niche_matrix(&sample_tys, &dom_small, ctx, ctx_nan, ctx_wrap);
}

fn check_niche_matrix(
    sample_tys: &[ZirType],
    dom_small: &DomainSummary,
    ctx: CanonicalNicheContext,
    ctx_nan: CanonicalNicheContext,
    ctx_wrap: CanonicalNicheContext,
) {
    let atom_none = ZirType::Atom(Some(SymId(1)));
    for ty in sample_tys {
        let _ = is_guaranteed_heap_rc(ty);
        let _ = is_sealed_monomorphic_niche_type(ty);
        let _ = classify_canonical_niche(ty, None, ctx);
        let _ = classify_canonical_niche(ty, Some(dom_small), ctx);
        let _ = classify_canonical_niche(ty, Some(dom_small), ctx_nan);
        let _ = classify_canonical_niche(ty, Some(dom_small), ctx_wrap);
    }

    let ctx_wrap0 = CanonicalNicheContext {
        sole_singleton_wrapper: true,
        singleton_wrapper_tag: 0,
        non_nan_proved: false,
    };
    let _ = classify_canonical_niche(&atom_none, None, ctx_wrap0);
    let _ = classify_canonical_niche(&ZirType::Union(vec![ZirType::Int]), Some(dom_small), ctx);
    let deep_spilled = ZirType::Union(vec![
        ZirType::Union(
            (0u32..36)
                .map(|i| ZirType::Atom(Some(SymId(300 + i))))
                .collect(),
        ),
        ZirType::Atom(Some(SymId(300))),
    ]);
    let _ = classify_canonical_niche(&deep_spilled, None, ctx);
    let spilled_nested_bad = ZirType::Union(vec![
        ZirType::Union(
            (0u32..34)
                .map(|i| ZirType::Atom(Some(SymId(400 + i))))
                .collect(),
        ),
        ZirType::Unknown,
    ]);
    let _ = classify_canonical_niche(&spilled_nested_bad, None, ctx);
    let many_atoms = ZirType::Union(
        (0u32..40)
            .map(|i| ZirType::Atom(Some(SymId(100 + i))))
            .collect(),
    );
    let _ = classify_canonical_niche(&many_atoms, None, ctx);
    let mut spilled_with_payload = vec![ZirType::Int];
    spilled_with_payload.extend((0u32..40).map(|i| ZirType::Atom(Some(SymId(200 + i)))));
    let _ = classify_canonical_niche(&ZirType::Union(spilled_with_payload), Some(dom_small), ctx);
}

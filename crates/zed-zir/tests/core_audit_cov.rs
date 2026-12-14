//! Coverage and adversarial regression tests for `zed-zir` niche classification,
//! runtime type-test codec, intrinsics, and `PrimOp::arity`.

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::niche::{
    CanonicalNicheContext, CanonicalNicheKind, classify_canonical_niche, int_domain_fits_bounds,
    is_guaranteed_heap_rc, is_sealed_monomorphic_niche_type,
};
use zed_zir::type_test::{
    TYPE_TEST_SPEC_MAGIC, TypeTestCarrier, TypeTestNode, TypeTestSpec, decode_type_test_spec_value,
    is_type_test_spec_bytes, type_test_spec_bytes,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder, PrimArity, PrimOp,
    ZirType,
};

#[test]
fn niche_classifier_covers_scalars_ptrs_inline_and_spilled_unions() {
    let default_ctx = CanonicalNicheContext::default();
    let non_nan_ctx = CanonicalNicheContext {
        non_nan_proved: true,
        ..default_ctx
    };
    let singleton_ctx = CanonicalNicheContext {
        sole_singleton_wrapper: true,
        singleton_wrapper_tag: 7,
        ..default_ctx
    };

    assert!(is_guaranteed_heap_rc(&ZirType::Array(Box::new(
        ZirType::Int
    ))));
    assert!(!is_guaranteed_heap_rc(&ZirType::Int));
    assert!(!is_sealed_monomorphic_niche_type(&ZirType::Unknown));
    assert!(is_sealed_monomorphic_niche_type(&ZirType::Int));

    let dom_small = DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(0i64)),
        hi: Some(Int::from(100i64)),
    });
    assert!(int_domain_fits_bounds(&dom_small, 0, 255));
    assert!(!int_domain_fits_bounds(&dom_small, 1, 100));

    // Non-union scalars and singletons
    assert_eq!(
        classify_canonical_niche(&ZirType::Int, Some(&dom_small), default_ctx).kind,
        CanonicalNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_canonical_niche(&ZirType::Bool, None, default_ctx).kind,
        CanonicalNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_canonical_niche(&ZirType::F64, None, non_nan_ctx).kind,
        CanonicalNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_canonical_niche(&ZirType::Atom(Some(SymId(1))), None, singleton_ctx).kind,
        CanonicalNicheKind::UnboxedSingleton
    );
    assert_eq!(
        classify_canonical_niche(&ZirType::Union(vec![]), None, default_ctx).kind,
        CanonicalNicheKind::StandardWord
    );

    // Pointer + bare atom niche (`[int] | #none`)
    let ptr_union = ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(SymId(1))),
    ]);
    assert!(is_sealed_monomorphic_niche_type(&ptr_union));
    let ptr_plan = classify_canonical_niche(&ptr_union, None, default_ctx);
    assert_eq!(
        ptr_plan.kind,
        CanonicalNicheKind::NichedPtr { bare_atom_count: 1 }
    );

    // Float + bare atom with non-NaN proved -> NichedF64
    let f64_union = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(SymId(2)))]);
    assert_eq!(
        classify_canonical_niche(&f64_union, None, non_nan_ctx).kind,
        CanonicalNicheKind::NichedF64
    );
    assert_eq!(
        classify_canonical_niche(&f64_union, None, default_ctx).kind,
        CanonicalNicheKind::StandardWord
    );

    // Bounded non-negative int + bare atom -> NichedI64
    let int_union = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(3)))]);
    let int_plan = classify_canonical_niche(&int_union, Some(&dom_small), default_ctx);
    assert_eq!(
        int_plan.kind,
        CanonicalNicheKind::NichedI64 { bare_atom_count: 1 }
    );

    // Spilled > 32 bare atoms -> UnboxedScalar
    let many_atoms: Vec<ZirType> = (1..=40).map(|i| ZirType::Atom(Some(SymId(i)))).collect();
    let spilled = classify_canonical_niche(&ZirType::Union(many_atoms), None, default_ctx);
    assert_eq!(spilled.kind, CanonicalNicheKind::UnboxedScalar);
    assert_eq!(spilled.total_bare_atom_count, 40);

    // Spilled > 32 atoms + payload -> StandardWord
    let mut many_plus_ptr: Vec<ZirType> = (1..=40).map(|i| ZirType::Atom(Some(SymId(i)))).collect();
    many_plus_ptr.push(ZirType::Array(Box::new(ZirType::Int)));
    assert_eq!(
        classify_canonical_niche(&ZirType::Union(many_plus_ptr), None, default_ctx).kind,
        CanonicalNicheKind::StandardWord
    );
}

#[test]
fn type_test_spec_roundtrips_all_variants_and_rejects_corrupt_bytes() {
    for raw in 0u8..=20 {
        let _ = TypeTestCarrier::from_u8(raw);
    }
    let simple = TypeTestSpec::carrier(TypeTestCarrier::Int, false);
    let simple_bytes = simple.encode();
    assert!(is_type_test_spec_bytes(&simple_bytes));
    assert_eq!(TypeTestSpec::decode(&simple_bytes), Some(simple));

    let full = TypeTestSpec {
        negated: true,
        root: 14,
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Bool),
            TypeTestNode::BoolLit(true),
            TypeTestNode::IntBound {
                lo: Some(i64::MIN),
                hi: Some(i64::MAX),
            },
            TypeTestNode::IntMod { modulus: 7, rem: 3 },
            TypeTestNode::IntSet(vec![(-10, -5), (0, 100)]),
            TypeTestNode::FloatBound {
                lo_bits: Some((-1.0f64).to_bits()),
                hi_bits: Some(1.0f64.to_bits()),
                may_nan: false,
            },
            TypeTestNode::AtomTag(10),
            TypeTestNode::AtomBare(11),
            TypeTestNode::AtomPayload {
                tag: 12,
                payload: 0,
            },
            TypeTestNode::Tuple(vec![0, 1]),
            TypeTestNode::Record {
                fields: vec![(1, 2), (2, 3)],
                open: true,
            },
            TypeTestNode::Array(4),
            TypeTestNode::Union(vec![5, 6, 7]),
            TypeTestNode::Inter(vec![8, 9, 10, 11, 12]),
            TypeTestNode::Not(13),
        ],
    };
    let encoded = full.encode();
    assert_eq!(TypeTestSpec::decode(&encoded), Some(full.clone()));

    let mut b = ModuleBuilder::new();
    let (_fid, rid, _params) = b
        .begin_function(SymId(1), &[], false, Span::synthetic())
        .expect("begin_function");
    let (_nid, vid) = b
        .emit_const(
            rid,
            ConstVal::Bytes(encoded.clone()),
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("emit_const");
    b.set_region_results(rid, &[vid]).expect("results");
    let m = b.finish();
    assert_eq!(type_test_spec_bytes(&m, vid), Some(encoded.as_slice()));
    assert_eq!(decode_type_test_spec_value(&m, vid), Some(full));

    // Malformed decode rejections
    assert_eq!(TypeTestSpec::decode(&[]), None);
    assert_eq!(TypeTestSpec::decode(TYPE_TEST_SPEC_MAGIC), None);
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xFF;
    assert_eq!(TypeTestSpec::decode(&bad_magic), None);
    assert_eq!(TypeTestSpec::decode(&encoded[..encoded.len() - 1]), None);
    let mut extra = encoded;
    extra.push(0);
    assert_eq!(TypeTestSpec::decode(&extra), None);
}

#[test]
fn intrinsics_and_primop_arity_cover_known_and_unknown() {
    for name in [
        "bit.popcount",
        "bit.clz",
        "bit.ctz",
        "bit.bswap",
        "crypto.aes.enc",
        "crypto.sha256.rnds2",
        "crypto.clmul",
        "simd.fma",
    ] {
        let _ = IntrinsicId::from_canonical(name);
    }
    assert_eq!(IntrinsicId::from_canonical("not.an.intrinsic"), None);
    assert_eq!(PrimOp::Add.arity(), PrimArity::Exact(2));
    assert_eq!(PrimOp::Neg.arity(), PrimArity::Exact(1));
}

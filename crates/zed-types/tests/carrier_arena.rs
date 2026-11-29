//! Unit tests for `carrier`, `float_domain`, `arena`, `arena_ops`, and `atoms`.

use zed_domains::{
    Bound, Congruence, FiniteSet, FloatInterval16, FloatInterval64, FloatIntervalBf16, Interval,
};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_types::float_domain::{
    bf16_to_key, f16_to_key, f32_to_key, f64_to_key, float_unions_intersect, format_float_endpoint,
    key_to_bf16, key_to_f16, key_to_f32, key_to_f64,
};
use zed_types::{
    ALL_CARRIERS, CARRIER_COUNT, Carrier, CarrierMask, FloatDomain, FloatKind, SubtypeChecker,
    TypeArena, TypeId, TypeNode, ValueRepr, atom_tags, extract_atoms, float_diff_is_empty,
    has_atoms, merge_float_domains, without_atom_tag, without_atoms,
};

#[test]
fn carrier_mask_and_repr_cover_all_seventeen_carriers() {
    assert_eq!(ALL_CARRIERS.len(), CARRIER_COUNT);
    assert_eq!(CarrierMask::ALL.count() as usize, CARRIER_COUNT);
    assert!(CarrierMask::EMPTY.is_empty());
    assert!(CarrierMask::ALL.is_all());
    assert_eq!(CarrierMask::EMPTY.single(), None);
    assert_eq!(CarrierMask::ALL.single(), None);
    assert_eq!(Carrier::from_bit(99), None);

    let mut seen = CarrierMask::EMPTY;
    for (idx, c) in ALL_CARRIERS.iter().copied().enumerate() {
        assert_eq!(c.bit_index() as usize, idx);
        assert_eq!(Carrier::from_bit(idx as u32), Some(c));
        assert_eq!(c.rank() as usize, idx);
        assert!(!c.name().is_empty());
        assert_eq!(c.to_string(), c.name());
        let m = CarrierMask::from_carrier(c);
        assert_eq!(m.single(), Some(c));
        assert_eq!(m.bits(), 1u32 << idx);
        seen |= m;
    }
    assert_eq!(seen, CarrierMask::ALL);
    let collected: Vec<Carrier> = seen.iter().collect();
    assert_eq!(collected.as_slice(), &ALL_CARRIERS);
    assert_eq!(seen.iter().len(), CARRIER_COUNT);

    let f_mask =
        Carrier::F16.mask() | Carrier::Bf16.mask() | Carrier::F32.mask() | Carrier::F64.mask();
    assert_eq!(f_mask, CarrierMask::FLOATS);
    assert!(Carrier::F64.is_float());
    assert!(!Carrier::Int.is_float());
    assert!(Carrier::Tuple.is_compound());
    assert!(!Carrier::Bool.is_compound());

    let mut both = Carrier::Int.mask() | Carrier::Bool.mask();
    assert!(both.intersects(CarrierMask::NUMERIC));
    both &= CarrierMask::NUMERIC;
    assert_eq!(both, Carrier::Int.mask());
    assert_eq!(both.complement().inter(both), CarrierMask::EMPTY);
    assert_eq!(CarrierMask::ALL.diff(both), both.complement());

    assert_eq!(Carrier::Bool.repr(), ValueRepr::UnboxedScalar);
    assert_eq!(Carrier::Utf8String.repr(), ValueRepr::HeapRc);
    assert_eq!(Carrier::Int.repr(), ValueRepr::Mixed);
    assert_eq!(Carrier::Atom.repr(), ValueRepr::Mixed);
    assert_eq!(CarrierMask::EMPTY.repr(), ValueRepr::UnboxedScalar);
    assert_eq!(CarrierMask::ALWAYS_UNBOXED.repr(), ValueRepr::UnboxedScalar);
    assert_eq!(CarrierMask::ALWAYS_HEAP_RC.repr(), ValueRepr::HeapRc);
    assert_eq!(CarrierMask::NUMERIC.repr(), ValueRepr::Mixed);
    assert_eq!(
        ValueRepr::UnboxedScalar.union(ValueRepr::HeapRc),
        ValueRepr::Mixed
    );
    assert_eq!(
        ValueRepr::UnboxedScalar.union(ValueRepr::UnboxedScalar),
        ValueRepr::UnboxedScalar
    );
    assert_eq!(
        ValueRepr::HeapRc.union(ValueRepr::HeapRc),
        ValueRepr::HeapRc
    );
}

#[test]
fn float_domain_total_order_bijection_and_exact_ops() {
    assert_eq!(
        f64_to_key(CanonF64::new(-0.0)) + 1,
        f64_to_key(CanonF64::new(0.0))
    );
    for raw in [f64::NEG_INFINITY, -42.5, -0.0, 0.0, 1.25, f64::INFINITY] {
        let v = CanonF64::new(raw);
        assert_eq!(key_to_f64(f64_to_key(v)), v);
    }
    assert_eq!(
        f32_to_key(CanonF32::new(-0.0)) + 1,
        f32_to_key(CanonF32::new(0.0))
    );
    for raw in [f32::NEG_INFINITY, -3.5, -0.0, 0.0, 2.5, f32::INFINITY] {
        let v = CanonF32::new(raw);
        assert_eq!(key_to_f32(f32_to_key(v)), v);
    }
    assert_eq!(
        f16_to_key(CanonF16::from_bits(0x8000)) + 1,
        f16_to_key(CanonF16::from_bits(0x0000))
    );
    for bits in [0xfc00u16, 0xc000, 0x8000, 0x0000, 0x3c00, 0x7c00] {
        let v = CanonF16::from_bits(bits);
        assert_eq!(key_to_f16(f16_to_key(v)), v);
    }
    assert_eq!(
        bf16_to_key(CanonBf16::from_bits(0x8000)) + 1,
        bf16_to_key(CanonBf16::from_bits(0x0000))
    );
    for bits in [0xff80u16, 0xc000, 0x8000, 0x0000, 0x3f80, 0x7f80] {
        let v = CanonBf16::from_bits(bits);
        assert_eq!(key_to_bf16(bf16_to_key(v)), v);
    }

    let neg_half = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(-1.0),
        CanonF64::new(-0.0),
        false,
    ));
    let pos_half = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        true,
    ));
    let merged = merge_float_domains(FloatKind::F64, &[pos_half, neg_half]);
    assert_eq!(merged.len(), 1);
    assert_eq!(
        merged[0],
        FloatDomain::F64(FloatInterval64::closed(
            CanonF64::new(-1.0),
            CanonF64::new(1.0),
            true,
        ))
    );
    assert!(float_diff_is_empty(&[neg_half, pos_half], &merged));
    assert!(!float_diff_is_empty(&[pos_half], &[neg_half]));

    let nan_only = FloatDomain::from_key_range(FloatKind::F32, None, true);
    assert!(!nan_only.is_empty());
    assert!(nan_only.may_nan());
    assert_eq!(
        merge_float_domains(
            FloatKind::F32,
            &[FloatDomain::empty(FloatKind::F32), nan_only]
        ),
        vec![nan_only]
    );
    assert!(merge_float_domains(FloatKind::F16, &[FloatDomain::empty(FloatKind::F16)]).is_empty());
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F16, None, false),
        FloatDomain::empty(FloatKind::F16)
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::Bf16, None, true),
        FloatDomain::Bf16(FloatIntervalBf16::nan_only())
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F64, None, true),
        FloatDomain::F64(FloatInterval64::nan_only())
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F16, None, true),
        FloatDomain::F16(FloatInterval16::nan_only())
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::Bf16, None, false),
        FloatDomain::empty(FloatKind::Bf16)
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F32, None, false),
        FloatDomain::empty(FloatKind::F32)
    );
    assert_eq!(
        FloatDomain::from_key_range(FloatKind::F64, None, false),
        FloatDomain::empty(FloatKind::F64)
    );

    let f16_a = FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f64(0.0),
        CanonF16::from_f64(2.0),
        false,
    ));
    let f16_b = FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f64(1.0),
        CanonF16::from_f64(3.0),
        false,
    ));
    assert!(f16_a.meet(f16_b).is_some());
    assert!(f16_a.meet(pos_half).is_none());
    assert!(!f16_a.is_subset_of(pos_half));
    assert_eq!(
        float_unions_intersect(FloatKind::F16, &[f16_a], &[f16_b]).len(),
        1
    );
    assert_eq!(
        float_unions_intersect(FloatKind::F32, &[nan_only], &[nan_only]),
        vec![nan_only]
    );
    assert!(
        float_unions_intersect(
            FloatKind::F32,
            &[nan_only],
            &[FloatDomain::empty(FloatKind::F32)]
        )
        .is_empty()
    );

    assert_eq!(format_float_endpoint(CanonF64::new(-0.0)), "-0.0");
    assert_eq!(format_float_endpoint(CanonF64::new(0.0)), "0.0");
    assert_eq!(format_float_endpoint(CanonF64::new(1.0)), "1.0");
    assert_eq!(
        format_float_endpoint(CanonF64::new(f64::NEG_INFINITY)),
        "-inf"
    );
    assert_eq!(format_float_endpoint(CanonF64::new(f64::INFINITY)), "+inf");
    assert_eq!(format_float_endpoint(CanonF64::new(f64::NAN)), "NaN");
}

#[test]
fn arena_hash_consing_normalization_and_repr_classification() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::default();
    assert!(!arena.is_empty());
    assert!(arena.len() >= 15);
    assert_eq!(TypeId::from_u32(7).to_u32(), 7);
    assert_eq!(TypeId(7).to_string(), "t7");

    assert_eq!(arena.int_interval(Interval::Empty), arena.never);
    assert_eq!(arena.int_set(FiniteSet::empty()), arena.never);
    assert_eq!(arena.float(FloatDomain::empty(FloatKind::F64)), arena.never);
    assert_eq!(arena.float(FloatDomain::top(FloatKind::F16)), arena.f16_ty);
    assert_eq!(
        arena.float(FloatDomain::top(FloatKind::Bf16)),
        arena.bf16_ty
    );
    assert_eq!(arena.float(FloatDomain::top(FloatKind::F32)), arena.f32_ty);
    assert_eq!(arena.float(FloatDomain::top(FloatKind::F64)), arena.f64_ty);
    assert_eq!(arena.tuple([]), arena.unit);
    assert_eq!(arena.tuple([arena.int_ty, arena.never]), arena.never);
    let err_sym = interner.intern("err");
    assert_eq!(arena.atom_payload(err_sym, arena.never), arena.never);
    assert_eq!(arena.neg(arena.never), arena.any);
    assert_eq!(arena.neg(arena.any), arena.never);
    let not_int = arena.neg(arena.int_ty);
    assert_eq!(arena.neg(not_int), arena.int_ty);
    assert_eq!(arena.intern(TypeNode::Neg(not_int)), arena.int_ty);

    assert_eq!(arena.union([]), arena.never);
    assert_eq!(arena.union([arena.int_ty, arena.any]), arena.any);
    assert_eq!(arena.union([arena.int_ty, not_int]), arena.any);
    assert_eq!(
        arena.union([arena.bool_lit(true), arena.bool_lit(false)]),
        arena.bool_ty
    );
    let r1 = arena.int_interval(Interval::from_i64(0, 5));
    let r2 = arena.int_interval(Interval::from_i64(6, 10));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let r0_6 = arena.int_interval(Interval::from_i64(0, 6));
    assert_eq!(arena.union([r1, r2]), r0_10);
    assert_eq!(arena.union([r2, r1]), r0_10);
    let six = arena.int_singleton(Int::from(6));
    assert_eq!(arena.union([r1, six]), r0_6);
    let ten = arena.int_singleton(Int::from(10));
    let r1_with_ten = arena.union([r1, ten]);
    assert_ne!(r1_with_ten, r0_10);

    assert_eq!(arena.inter([]), arena.any);
    assert_eq!(arena.inter([arena.int_ty, arena.never]), arena.never);
    assert_eq!(arena.inter([arena.int_ty, not_int]), arena.never);
    assert_eq!(arena.inter([arena.int_ty, arena.bool_ty]), arena.never);
    let err = arena.atom(err_sym);
    let not_err = arena.neg(err);
    assert_eq!(arena.inter([arena.int_ty, not_err]), arena.int_ty);
    let not_true = arena.neg(arena.bool_true);
    assert_eq!(arena.inter([arena.bool_ty, not_true]), arena.bool_false);
    let p_a = arena.atom_payload(err_sym, r0_10);
    let p_b = arena.atom_payload(err_sym, r1);
    assert_eq!(arena.inter([p_a, p_b]), p_b);
    let other_sym = interner.intern("other");
    let other_atom = arena.atom(other_sym);
    assert_eq!(arena.inter([err, other_atom]), arena.never);
    assert_eq!(arena.inter([err, p_a]), arena.never);
    assert_eq!(arena.inter([arena.any_atom, err]), err);
    assert_eq!(arena.union([arena.any_atom, err, p_a]), arena.any_atom);

    assert_eq!(arena.diff(arena.int_ty, arena.int_ty), arena.never);
    assert_eq!(arena.diff(arena.int_ty, arena.never), arena.int_ty);
    assert_eq!(arena.diff(arena.any, arena.int_ty), not_int);
    assert_eq!(arena.diff(arena.int_ty, arena.bool_ty), arena.int_ty);
    assert_eq!(arena.diff(arena.bool_ty, arena.bool_true), arena.bool_false);
    let fs = arena.int_set(FiniteSet::from_elements([
        Int::from(1),
        Int::from(2),
        Int::from(3),
    ]));
    let two = arena.int_singleton(Int::from(2));
    let expected_fs = arena.int_set(FiniteSet::from_elements([Int::from(1), Int::from(3)]));
    assert_eq!(arena.diff(fs, two), expected_fs);
    assert_eq!(arena.diff(r1, r0_10), arena.never);

    let byte_ty = arena.int_interval(Interval::from_i64(0, 255));
    let u64_ty = arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(u64::MAX)),
    ));
    assert!(arena.is_unboxed_scalar(arena.unit));
    assert!(arena.is_unboxed_scalar(arena.bool_ty));
    assert!(arena.is_unboxed_scalar(arena.f64_ty));
    assert!(arena.is_unboxed_scalar(byte_ty));
    assert!(arena.is_unboxed_scalar(u64_ty));
    assert!(arena.is_unboxed_scalar(err));
    assert_eq!(arena.classify_repr(arena.int_ty), ValueRepr::Mixed);
    assert!(arena.is_heap_rc(arena.str_ty));
    assert!(arena.is_heap_rc(arena.bytes_ty));
    assert!(arena.is_heap_rc(arena.rat_ty));
    assert!(arena.is_heap_rc(p_a));
    let tup = arena.tuple([byte_ty, arena.bool_ty]);
    assert!(arena.is_heap_rc(tup));
    let mixed = arena.union([byte_ty, arena.str_ty]);
    assert_eq!(arena.classify_repr(mixed), ValueRepr::Mixed);
    assert_eq!(arena.classify_repr(TypeId(9999)), ValueRepr::Mixed);
}

#[test]
fn without_atoms_extract_atoms_and_tag_pruning_handle_payloads() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let div0 = interner.intern("divByZero");
    let bad = interner.intern("badInput");
    let nested = interner.intern("nested");

    let a_div0 = arena.atom(div0);
    let a_nested = arena.atom(nested);
    let inner_union = arena.union([arena.int_ty, a_nested]);
    let p_bad = arena.atom_payload(bad, inner_union);
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let combined = arena.union([r0_10, a_div0, p_bad]);

    assert!(has_atoms(&arena, combined));
    assert!(!has_atoms(&arena, r0_10));
    let mut expected_tags = vec![div0, bad];
    expected_tags.sort_unstable();
    assert_eq!(atom_tags(&arena, combined), expected_tags);

    let clean = without_atoms(&mut arena, combined);
    assert_eq!(clean, r0_10);
    assert!(!has_atoms(&arena, clean));

    let only_atoms = extract_atoms(&mut arena, combined);
    let expected_atoms = arena.union([a_div0, p_bad]);
    assert_eq!(only_atoms, expected_atoms);
    assert_eq!(without_atoms(&mut arena, only_atoms), arena.never);
    assert_eq!(extract_atoms(&mut arena, r0_10), arena.never);

    let bare_bad = arena.atom(bad);
    let with_both_bad = arena.union([r0_10, a_div0, bare_bad, p_bad]);
    let after_else = without_atom_tag(&mut arena, with_both_bad, bad);
    let expected_after_else = arena.union([r0_10, a_div0]);
    assert_eq!(after_else, expected_after_else);
    assert_eq!(without_atom_tag(&mut arena, r0_10, bad), r0_10);

    let recon = arena.union([clean, only_atoms]);
    let mut checker = SubtypeChecker::new(&arena);
    assert_eq!(checker.is_equiv(recon, combined), Ok(true));
    assert_eq!(checker.is_disjoint(clean, only_atoms), Ok(true));

    let any_ty = arena.any;
    let any_atom_ty = arena.any_atom;
    let any_no_atoms = without_atoms(&mut arena, any_ty);
    let any_only_atoms = extract_atoms(&mut arena, any_ty);
    let any_recon = arena.union([any_no_atoms, any_only_atoms]);
    let any_inter = arena.inter([any_no_atoms, any_only_atoms]);
    assert_eq!(arena.try_is_equiv(any_recon, arena.any), Ok(true));
    assert_eq!(arena.try_is_empty(any_inter), Ok(true));

    let not_int = arena.neg(arena.int_ty);
    let not_int_no_atoms = without_atoms(&mut arena, not_int);
    let not_int_atoms = extract_atoms(&mut arena, not_int);
    assert_eq!(arena.try_is_equiv(not_int_atoms, arena.any_atom), Ok(true));
    let recon_not_int = arena.union([not_int_no_atoms, not_int_atoms]);
    assert_eq!(arena.try_is_equiv(recon_not_int, not_int), Ok(true));

    let any_minus_bad = without_atom_tag(&mut arena, any_atom_ty, bad);
    assert_eq!(arena.try_is_subtype(bare_bad, any_minus_bad), Ok(false));
    assert_eq!(arena.try_is_subtype(p_bad, any_minus_bad), Ok(false));
    assert_eq!(arena.try_is_subtype(a_div0, any_minus_bad), Ok(true));

    let even = arena.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let even_or_div0 = arena.union([even, a_div0]);
    let diff_ty = arena.diff(even_or_div0, r0_10);
    let diff_clean = without_atoms(&mut arena, diff_ty);
    assert!(!has_atoms(&arena, diff_clean));
    let twelve = arena.int_singleton(Int::from(12));
    assert_eq!(arena.try_is_subtype(twelve, diff_clean), Ok(true));
}

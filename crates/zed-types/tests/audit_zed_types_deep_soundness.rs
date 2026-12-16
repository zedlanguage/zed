//! Deep adversarial soundness, algebraic-law, coinduction, and edge-case
//! verification suite for `crates/zed-types`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_domains::{Congruence, FloatInterval32, FloatInterval64, IntDomain, Interval};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_types::coll_rules::{is_finite_iterable, is_valid_key_type_declared_fields};
use zed_types::quant::{QuantScale, ScaleCarrier, ZeroPointMode};
use zed_types::{
    ALL_CARRIERS, CanonicalIntervalSet, Carrier, CarrierMask, ClosedInterval, FloatDomain,
    FloatKind, KeyValidity, LookupOutcome, MissAtomKind, MuError, RecursiveApp, RecursiveParamDef,
    TypeArena, TypeId, ValueRepr, classify_lookup, find_witness, find_witnesses, format_type,
    is_disjoint, is_empty, is_equiv, is_finite_collection, is_finite_type, is_subtype,
    is_valid_key_type, record_field_type, record_fields, record_with_field, record_with_fields,
    validate_mu, validate_regular_def, validate_regular_group,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_sub(a: &TypeArena, sub: TypeId, sup: TypeId, msg: &str) -> TestRes {
    assert!(is_subtype(a, sub, sup)?, "expected sub <: sup: {msg}");
    Ok(())
}

fn assert_not_sub(a: &TypeArena, sub: TypeId, sup: TypeId, msg: &str) -> TestRes {
    assert!(!is_subtype(a, sub, sup)?, "expected !(sub <: sup): {msg}");
    Ok(())
}

fn assert_eq_ty(a: &TypeArena, x: TypeId, y: TypeId, msg: &str) -> TestRes {
    assert!(is_equiv(a, x, y)?, "expected equiv(x, y): {msg}");
    Ok(())
}

#[test]
fn boolean_algebra_and_semantic_subtyping_laws_across_carriers() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let tag_ok = interner.intern("ok");
    let tag_err = interner.intern("err");
    let f_x = interner.intern("x");
    let f_y = interner.intern("y");

    let t_int_pos = a.int_interval(Interval::at_least(Int::one()));
    let t_int_even = a.int_congruence(Congruence::new(Int::zero(), Int::from(2i64)));
    let t_int_0_10 = a.int_interval(Interval::from_i64(0, 10));
    let t_f64_pos = a.float(FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(100.0),
        false,
    )));
    let t_atom_ok = a.atom(tag_ok);
    let t_atom_err = a.atom_payload(tag_err, a.str_ty);
    let t_rec_x = a.record([(f_x, a.int_ty)]);
    let t_rec_xy = a.closed_record([(f_x, t_int_0_10), (f_y, a.bool_ty)]);
    let t_tup = a.tuple([a.int_ty, a.bool_ty]);
    let t_arr = a.array(a.int_ty);
    let t_set = a.set(t_int_0_10);
    let t_map = a.map(t_atom_ok, a.int_ty);

    let samples = [
        a.never,
        a.any,
        a.unit,
        a.bool_ty,
        a.bool_true,
        a.bool_false,
        a.int_ty,
        t_int_pos,
        t_int_even,
        t_int_0_10,
        a.rat_ty,
        a.f64_ty,
        t_f64_pos,
        a.str_ty,
        a.bytes_ty,
        t_atom_ok,
        t_atom_err,
        t_rec_x,
        t_rec_xy,
        t_tup,
        t_arr,
        t_set,
        t_map,
    ];

    for &t in &samples {
        assert_sub(&a, t, t, "reflexivity")?;
        assert_sub(&a, a.never, t, "never <: T")?;
        assert_sub(&a, t, a.any, "T <: any")?;

        let not_t = a.neg(t);
        let not_not_t = a.neg(not_t);
        let inter_comp = a.inter([t, not_t]);
        let union_comp = a.union([t, not_t]);
        assert!(is_empty(&a, inter_comp)?, "T & !T == never");
        assert_eq_ty(&a, union_comp, a.any, "T | !T == any")?;
        assert_eq_ty(&a, not_not_t, t, "!!T == T")?;
    }

    let triples = [
        (t_int_0_10, t_int_pos, t_int_even),
        (a.bool_true, a.bool_ty, t_atom_ok),
        (t_rec_xy, t_rec_x, t_tup),
        (t_f64_pos, a.f64_ty, a.rat_ty),
        (t_atom_ok, t_atom_err, a.str_ty),
    ];
    for (x, y, z) in triples {
        // Subtype <-> empty(x \ y)
        let diff_xy = a.diff(x, y);
        assert_eq!(is_subtype(&a, x, y)?, is_empty(&a, diff_xy)?);

        // Diff == Inter(x, !y)
        let not_y = a.neg(y);
        let inter_x_ny = a.inter([x, not_y]);
        assert_eq_ty(&a, diff_xy, inter_x_ny, "x \\ y == x & !y")?;

        // De Morgan: !(x | y) == !x & !y and !(x & y) == !x | !y
        let not_x = a.neg(x);
        let u_xy = a.union([x, y]);
        let i_xy = a.inter([x, y]);
        let lhs_dm1 = a.neg(u_xy);
        let rhs_dm1 = a.inter([not_x, not_y]);
        assert_eq_ty(&a, lhs_dm1, rhs_dm1, "!(x | y) == !x & !y")?;
        let lhs_dm2 = a.neg(i_xy);
        let rhs_dm2 = a.union([not_x, not_y]);
        assert_eq_ty(&a, lhs_dm2, rhs_dm2, "!(x & y) == !x | !y")?;

        // Distributivity: x & (y | z) == (x & y) | (x & z)
        let u_yz = a.union([y, z]);
        let lhs_dist = a.inter([x, u_yz]);
        let i_xz = a.inter([x, z]);
        let rhs_dist = a.union([i_xy, i_xz]);
        assert_eq_ty(&a, lhs_dist, rhs_dist, "x & (y | z) == (x & y) | (x & z)")?;
    }

    // Transitivity across chains.
    assert_sub(&a, t_rec_xy, t_rec_x, "closed narrower <: open wider")?;
    assert_sub(&a, t_rec_x, a.any, "open record <: any")?;
    assert_sub(&a, t_rec_xy, a.any, "transitivity")?;
    Ok(())
}

#[test]
fn maps_arrays_functions_and_float_total_order_soundness() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let k1 = interner.intern("k1");
    let k2 = interner.intern("k2");
    let ka1 = a.atom(k1);
    let ka2 = a.atom(k2);
    let k12 = a.union([ka1, ka2]);

    let m_total_k1 = a.bounded_morphism(ka1, ka1, a.int_ty, true);
    let m_partial_k12 = a.map(k12, a.int_ty);
    let m_total_k12 = a.bounded_morphism(k12, k12, a.int_ty, true);
    assert_sub(&a, m_total_k1, m_partial_k12, "total k1 <: partial k1|k2")?;
    assert_not_sub(&a, m_partial_k12, m_total_k1, "partial !<: total")?;
    assert_not_sub(&a, m_total_k1, m_total_k12, "total k1 !<: total k1|k2")?;

    assert_eq!(
        classify_lookup(&mut a, m_total_k1, ka1),
        LookupOutcome::Total(a.int_ty)
    );
    assert_eq!(
        classify_lookup(&mut a, m_total_k1, ka2),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut a, m_partial_k12, ka1),
        LookupOutcome::Fallible {
            val: a.int_ty,
            miss: MissAtomKind::NotFound,
        }
    );

    let len0 = IntDomain::singleton(Int::zero());
    let len1 = IntDomain::singleton(Int::one());
    let len2_5 =
        IntDomain::reduce(Interval::from_i64(2, 5), Congruence::top(), None).ok_or("len2_5")?;
    let len_ge1 = IntDomain::reduce(Interval::at_least(Int::one()), Congruence::top(), None)
        .ok_or("len_ge1")?;
    let arr0 = a.array_len(a.int_ty, len0);
    let arr1 = a.array_len(a.int_ty, len1);
    let arr2_5 = a.array_len(a.int_ty, len2_5);
    let arr_ge1 = a.array_len(a.int_ty, len_ge1);
    let arr_any = a.array(a.int_ty);

    assert_sub(&a, arr1, arr_ge1, "[int; 1] <: [int; >=1]")?;
    assert_sub(&a, arr2_5, arr_ge1, "[int; 2..=5] <: [int; >=1]")?;
    assert_sub(&a, arr_ge1, arr_any, "[int; >=1] <: [int]")?;
    assert!(
        is_disjoint(&a, arr0, arr_ge1)?,
        "[int; 0] disjoint [int; >=1]"
    );

    // Array(T) with len >= 2 <: Fn(int[0..=1], T)
    let idx01 = a.int_interval(Interval::from_i64(0, 1));
    let fn_01 = a.func([idx01], a.int_ty);
    assert_sub(&a, arr2_5, fn_01, "[int; 2..=5] <: (0..=1) -> int")?;
    assert_not_sub(&a, arr1, fn_01, "[int; 1] !<: (0..=1) -> int")?;

    let nat = a.int_interval(Interval::at_least(Int::zero()));
    let f_int_nat = a.func([a.int_ty], nat);
    let f_nat_int = a.func([nat], a.int_ty);
    assert_sub(&a, f_int_nat, f_nat_int, "(int -> nat) <: (nat -> int)")?;
    assert_not_sub(&a, f_nat_int, f_int_nat, "(nat -> int) !<: (int -> nat)")?;

    let f_str_bool = a.func([a.str_ty], a.bool_ty);
    let ov_inter = a.inter([f_int_nat, f_str_bool]);
    let dom_u = a.union([nat, a.str_ty]);
    let ret_u = a.union([a.int_ty, a.bool_ty]);
    let f_union = a.func([dom_u], ret_u);
    assert_sub(&a, ov_inter, f_union, "overloaded inter <: union arrow")?;

    let f_never_true = a.func([a.never], a.bool_true);
    let f_never_bool = a.func([a.never], a.bool_ty);
    let f_never_str = a.func([a.never], a.str_ty);
    assert_sub(
        &a,
        f_never_true,
        f_never_bool,
        "(never -> true) <: (never -> bool)",
    )?;
    assert_not_sub(
        &a,
        f_never_bool,
        f_never_str,
        "(never -> bool) !<: (never -> str)",
    )?;

    let neg_zero = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        -0.0,
    ))));
    let pos_zero = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        0.0,
    ))));
    assert!(
        is_disjoint(&a, neg_zero, pos_zero)?,
        "-0.0 disjoint +0.0 under totalOrder"
    );
    let f32_no_nan = a.float(FloatDomain::F32(FloatInterval32::closed(
        CanonF32::new(-1.0),
        CanonF32::new(1.0),
        false,
    )));
    assert_eq!(is_valid_key_type(&a, f32_no_nan), KeyValidity::Valid);
    assert_eq!(
        is_valid_key_type(&a, a.f64_ty),
        KeyValidity::MayContainNan(FloatKind::F64)
    );
    assert_eq!(
        is_valid_key_type(&a, f_int_nat),
        KeyValidity::ContainsFunction
    );
    let open_rec = a.record([(k1, a.int_ty)]);
    assert_eq!(
        is_valid_key_type(&a, open_rec),
        KeyValidity::ContainsFunction
    );
    assert_eq!(
        is_valid_key_type_declared_fields(&a, open_rec),
        KeyValidity::Valid
    );
    Ok(())
}

#[test]
fn coinductive_mu_mutual_sccs_and_invalid_mu_refusals() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let nil = a.atom(interner.intern("nil"));
    let cons_sym = interner.intern("cons");
    let list_nat_name = interner.intern("ListNat");
    let list_int_name = interner.intern("ListInt");

    let nat = a.int_interval(Interval::at_least(Int::zero()));
    let v0 = a.mu_var(0);
    let pair_nat = a.tuple([nat, v0]);
    let cons_nat = a.atom_payload(cons_sym, pair_nat);
    let body_nat = a.union([nil, cons_nat]);
    let list_nat = a.mu(Some(list_nat_name), body_nat)?;

    let pair_int = a.tuple([a.int_ty, v0]);
    let cons_int = a.atom_payload(cons_sym, pair_int);
    let body_int = a.union([nil, cons_int]);
    let list_int = a.mu(Some(list_int_name), body_int)?;

    assert_sub(&a, list_nat, list_int, "List(nat) <: List(int)")?;
    assert_not_sub(&a, list_int, list_nat, "List(int) !<: List(nat)")?;

    let unfolded = a.unfolded_mu(list_nat).ok_or("expected unfolded mu")?;
    assert_eq_ty(&a, list_nat, unfolded, "mu X. F(X) == F(mu X. F(X))")?;

    let v1 = a.mu_var(1);
    let even_cons = a.tuple([a.int_ty, v1]);
    let even_body = a.union([nil, even_cons]);
    let odd_body = a.tuple([a.str_ty, v0]);
    let scc = a.mu_group(&[(None, even_body), (None, odd_body)])?;
    assert_eq!(scc.len(), 2);
    assert!(!is_empty(&a, scc[0])?);
    assert!(!is_empty(&a, scc[1])?);
    assert!(is_disjoint(&a, scc[0], scc[1])?);

    assert!(matches!(
        validate_mu(&a, v0),
        Err(MuError::NonContractive { .. })
    ));
    let non_contr = a.union([v0, a.int_ty]);
    assert!(matches!(
        a.mu(None, non_contr),
        Err(MuError::NonContractive { .. })
    ));

    let v5 = a.mu_var(5);
    let unbound_body = a.tuple([a.int_ty, v5]);
    assert!(matches!(
        a.mu_group(&[(None, unbound_body)]),
        Err(MuError::UnboundMuVar { .. })
    ));

    let pair_v0 = a.tuple([v0, v0]);
    let bad_reg = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![pair_v0],
        }],
    };
    assert!(matches!(
        validate_regular_def(&a, &bad_reg),
        Err(MuError::NonRegular { .. })
    ));
    let good_reg = RecursiveParamDef {
        name: None,
        param_count: 1,
        apps: vec![RecursiveApp {
            target: 0,
            args: vec![v0],
        }],
    };
    validate_regular_group(&a, &[good_reg])?;
    Ok(())
}

#[test]
fn adversarial_deep_dags_never_panic_or_overflow() -> TestRes {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");

    let mut cur = a.closed_record([(fx, a.int_ty), (fy, a.bool_ty)]);
    for i in 0..300 {
        let lit = a.int_singleton(Int::from(i as i64));
        let branch = a.closed_record([(fx, lit), (fy, a.bool_ty)]);
        cur = if i % 2 == 0 {
            a.union([cur, branch])
        } else {
            {
                let open_x = a.record([(fx, a.int_ty)]);
                a.inter([cur, open_x])
            }
        };
    }

    assert!(!is_empty(&a, cur)?);
    assert_sub(&a, cur, cur, "deep DAG reflexivity")?;
    assert!(record_field_type(&mut a, cur, fx).is_some());
    assert!(record_fields(&mut a, cur).is_some());
    let str_ty = a.str_ty;
    let updated = record_with_field(&mut a, cur, fx, str_ty);
    assert!(updated.is_some());
    let batch = record_with_fields(&mut a, cur, &[(fx, str_ty)]);
    assert!(batch.is_some());
    assert_eq!(
        is_valid_key_type_declared_fields(&a, cur),
        KeyValidity::Valid
    );
    assert!(is_finite_collection(&a, cur));
    assert!(is_finite_iterable(&a, cur));
    let _w = find_witness(&mut a, &interner, cur)?;
    let _ws = find_witnesses(&mut a, &interner, cur, 2)?;
    let _printed = format_type(&a, &interner, cur);
    Ok(())
}

#[test]
fn carrier_quant_interval_set_and_finiteness_edge_closure() -> TestRes {
    let mut mask = CarrierMask::EMPTY;
    mask |= Carrier::Int.mask();
    mask |= Carrier::Bool.mask();
    assert_eq!(mask.count(), 2);
    let mut iter = mask.iter();
    assert_eq!(iter.size_hint(), (2, Some(2)));
    assert_eq!(iter.next(), Some(Carrier::Bool));
    assert_eq!(iter.size_hint(), (1, Some(1)));
    assert_eq!(iter.next(), Some(Carrier::Int));
    assert_eq!(iter.size_hint(), (0, Some(0)));
    assert_eq!(iter.next(), None);

    let mut mask2 = CarrierMask::ALL;
    mask2 &= Carrier::Int.mask() | Carrier::Utf8String.mask();
    assert!(mask2.contains(Carrier::Int));
    assert_eq!(Carrier::from_bit(99), None);
    assert_eq!(
        ValueRepr::UnboxedScalar.union(ValueRepr::HeapRc),
        ValueRepr::Mixed
    );
    for c in ALL_CARRIERS {
        assert_eq!(Carrier::from_bit(c.bit_index()), Some(c));
        assert!(!c.name().is_empty());
    }

    let carriers = [
        ("f64", ScaleCarrier::F64, 64u8),
        ("f32", ScaleCarrier::F32, 32),
        ("f16", ScaleCarrier::F16, 16),
        ("bf16", ScaleCarrier::Bf16, 16),
        ("#e8m0", ScaleCarrier::E8M0, 8),
        ("#fp8_e4m3", ScaleCarrier::Fp8E4M3, 8),
        ("#fp8_e5m2", ScaleCarrier::Fp8E5M2, 8),
    ];
    for (s, sc, bits) in carriers {
        assert_eq!(ScaleCarrier::parse(s), Some(sc));
        assert_eq!(sc.bits(), bits);
        assert_eq!(sc.to_string(), s);
    }
    assert_eq!(ScaleCarrier::parse("bogus"), None);

    let scales = [
        QuantScale::None,
        QuantScale::PerTensor {
            scale_type: ScaleCarrier::F32,
            zero_point: ZeroPointMode::Symmetric,
        },
        QuantScale::PerChannel {
            axis: 1,
            scale_type: ScaleCarrier::F16,
            zero_point: ZeroPointMode::Asymmetric,
        },
        QuantScale::Group {
            size: 128,
            scale_type: ScaleCarrier::Bf16,
            zero_point: ZeroPointMode::Asymmetric,
        },
        QuantScale::Mx {
            block_size: 32,
            scale_type: ScaleCarrier::E8M0,
        },
        QuantScale::NvFp4 {
            block_size: 16,
            scale_type: ScaleCarrier::Fp8E4M3,
            outer_type: ScaleCarrier::F32,
        },
    ];
    let mut hashes = BTreeSet::new();
    for sc in scales {
        let mut h = Hasher::new(Domain::Type);
        sc.write_hash(&mut h);
        assert!(hashes.insert(h.finish()), "duplicate QuantScale hash");
        assert!(!sc.to_string().is_empty());
    }

    assert_eq!(ClosedInterval::from_half_open(i64::MIN, i64::MIN), None);
    let univ = CanonicalIntervalSet::universal();
    let min_only = CanonicalIntervalSet::from_singleton(i64::MIN);
    let max_only = CanonicalIntervalSet::from_singleton(i64::MAX);
    let diff_edges = univ.diff(&min_only).diff(&max_only);
    assert!(!diff_edges.contains(i64::MIN));
    assert!(!diff_edges.contains(i64::MAX));
    assert!(diff_edges.contains(0));

    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let fx = interner.intern("x");
    let small = a.int_interval(Interval::from_i64(0, 5));
    assert!(is_finite_type(&a, small));
    assert!(!is_finite_type(&a, a.int_ty));
    let open_rec = a.record([(fx, a.int_ty)]);
    let arr_open = a.array(open_rec);
    assert!(!is_finite_collection(&a, arr_open));
    assert!(is_finite_iterable(&a, arr_open));
    Ok(())
}

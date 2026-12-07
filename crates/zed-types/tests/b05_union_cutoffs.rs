//! Regression tests verifying removal of the 64-arm union narrowing cutoff and
//! exact unit-propagation witness synthesis over large uncoupled tuple covers.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{TypeArena, TypeNode, TypeWitness, find_witness, narrow_union_type};

#[test]
fn narrow_union_type_has_no_64_pair_cutoff() -> Result<(), Box<dyn std::error::Error>> {
    for p in [64usize, 65usize] {
        let mut a = TypeArena::new();
        let scrut = a.tuple([a.int_ty, a.int_ty]);
        let arms: Vec<_> = (0..p)
            .map(|i| {
                let v = (i as i64) * 2;
                let iv = a.int_interval(Interval::from_i64(v, v));
                a.tuple([iv, iv])
            })
            .collect();
        let pat = a.union(arms);
        assert!(matches!(a.get(pat), Some(TypeNode::Union(v)) if v.len() == p));
        let got = narrow_union_type(&mut a, scrut, pat)?;
        assert_eq!(got, pat, "narrowing degraded at p={p}");
    }
    Ok(())
}

#[test]
fn uncoupled_260_unit_box_tuple_cover_synthesizes_witness_without_refusal()
-> Result<(), Box<dyn std::error::Error>> {
    let interner = Interner::new();
    let mut a = TypeArena::new();
    let dom = a.int_interval(Interval::from_i64(0, 300));
    let base = a.tuple([dom, dom]);
    let mut boxes = Vec::with_capacity(261);
    for i in 0..260_i64 {
        let pt = a.int_singleton(Int::from(i));
        boxes.push(a.tuple([pt, dom]));
    }
    let zero = a.int_singleton(Int::zero());
    boxes.push(a.tuple([dom, zero]));
    let cover = a.union(boxes);
    let rem = a.diff(base, cover);

    let wit = find_witness(&mut a, &interner, rem)?;
    assert_eq!(
        wit,
        Some(TypeWitness::Tuple(vec![
            TypeWitness::Int(Int::from(260)),
            TypeWitness::Int(Int::from(1)),
        ]))
    );
    Ok(())
}

#[test]
fn narrow_union_type_buckets_atoms_tuples_wildcards_and_fallback()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let t_a = interner.intern("a");
    let t_b = interner.intern("b");
    let t_c = interner.intern("c");
    let atom_a = a.atom(t_a);
    let pay_b = a.atom_payload(t_b, a.int_ty);
    let pay_c = a.atom_payload(t_c, a.bool_ty);
    let tup2 = a.tuple([a.int_ty, a.bool_ty]);
    let tup3 = a.tuple([a.int_ty, a.bool_ty, a.str_ty]);
    let iv_small = a.int_interval(Interval::from_i64(0, 10));
    let iv_mid = a.int_interval(Interval::from_i64(5, 20));
    let iv_expected = a.int_interval(Interval::from_i64(5, 10));

    let scrut = a.union([atom_a, pay_b, tup2, iv_small]);
    let pat = a.union([atom_a, pay_b, pay_c, tup2, tup3, iv_mid]);
    let got = narrow_union_type(&mut a, scrut, pat)?;
    let expected = a.union([atom_a, pay_b, tup2, iv_expected]);
    assert_eq!(got, expected);
    Ok(())
}

#[test]
fn cascading_unit_box_cover_exhausts_domain_to_none() -> Result<(), Box<dyn std::error::Error>> {
    let interner = Interner::new();
    let mut a = TypeArena::new();
    let dom = a.int_interval(Interval::from_i64(0, 1));
    let zero = a.int_singleton(Int::from(0));
    let one = a.int_singleton(Int::from(1));
    let base = a.tuple([dom, dom]);
    let b0 = a.tuple([zero, dom]);
    let b1 = a.tuple([one, zero]);
    let b2 = a.tuple([one, one]);
    let cover = a.union([b0, b1, b2]);
    let rem = a.diff(base, cover);
    assert_eq!(find_witness(&mut a, &interner, rem)?, None);

    // Non-unit coupled boxes with a single falsifying axis (`2` outside `{0, 1}`).
    let dom3 = a.int_interval(Interval::from_i64(0, 2));
    let base3 = a.tuple([dom3, dom3]);
    let c0 = a.tuple([zero, zero]);
    let c1 = a.tuple([one, one]);
    let cov3 = a.union([c0, c1]);
    let rem3 = a.diff(base3, cov3);
    let wit3 = find_witness(&mut a, &interner, rem3)?;
    assert_eq!(
        wit3,
        Some(TypeWitness::Tuple(vec![
            TypeWitness::Int(Int::from(2)),
            TypeWitness::Int(Int::from(0)),
        ]))
    );
    Ok(())
}

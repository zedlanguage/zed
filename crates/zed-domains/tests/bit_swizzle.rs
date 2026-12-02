//! Comprehensive positive and negative tests for Catalog Entry 10
//! (`CatalogEntry::BitSwizzleAffine`): GF(2)-linear bit-swizzles, 64-bit full-rank
//! matrices, two-level affine+XOR bijections, `is_affine()` guards, rank-deficient
//! collision counterexamples, and width/replay refusals.

use std::error::Error;

use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, FiniteSet,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityWitness, IntDomain, Interval,
    KeyDomain, KeyExpr, WitnessDetail, WitnessVal, apply_gf2_masks, check_injective,
    eval_bit_swizzle_int, invert_bit_swizzle_int, is_diagonal_identity_basis, solve_gf2_stack,
    swizzle_basis_masks, verify_gf2_inverse, width_mask,
};
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

fn int_range(lo: i64, hi: i64) -> Result<KeyDomain, Box<dyn Error>> {
    let id = IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .ok_or("valid non-empty interval")?;
    Ok(KeyDomain::Int(id))
}

fn full_rank_64bit_basis() -> Vec<u64> {
    let mut cols = Vec::with_capacity(64);
    for j in 0..64usize {
        let rot = (j + 7) % 64;
        let mut m = 1u64 << rot;
        if j >= 32 {
            m ^= 1u64 << ((j - 32 + 3) % 32);
        }
        if j + 1 < 32 {
            m ^= 1u64 << ((j + 1 + 7) % 64);
        }
        cols.push(m);
    }
    cols
}

#[test]
fn swizzle_3_0_3_exhaustive_roundtrip_and_non_affine_guard() -> TestRes {
    let basis = swizzle_basis_masks(3, 0, 3, 6).ok_or("Swizzle(3, 0, 3) on 6 bits")?;
    assert_eq!(basis, vec![1, 2, 4, 9, 18, 36]);
    assert!(!is_diagonal_identity_basis(6, &basis));

    let expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 6,
        basis_masks: basis.clone(),
        outer_affine: None,
    };
    let out = check_injective(&expr, &[int_range(0, 63)?]);
    let InjectivityOutcome::Proven(w) = out else {
        return Err(format!("expected Proven for Swizzle(3, 0, 3), got {out:?}").into());
    };
    assert_eq!(w.catalog_version, INJECTIVITY_CATALOG_VERSION);
    assert_eq!(w.entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(w.entry.number(), 10);
    assert_eq!(w.invertibility, EdgeInvertibility::Bijective);
    assert!(
        !w.is_affine(),
        "non-diagonal XOR swizzle must set is_affine == false"
    );

    let WitnessDetail::BitSwizzle {
        width_bits,
        basis_masks,
        inverse_masks,
        outer_affine,
    } = &w.detail
    else {
        return Err("expected BitSwizzle detail".into());
    };
    assert_eq!(*width_bits, 6);
    assert_eq!(basis_masks, &basis);
    assert!(outer_affine.is_none());
    assert!(verify_gf2_inverse(6, basis_masks, inverse_masks));

    for x in 0..64u64 {
        let k = Int::from(x);
        let fwd = eval_bit_swizzle_int(&k, 6, basis_masks, None).ok_or("eval")?;
        assert_eq!(fwd, Int::from(x ^ ((x >> 3) & 7)));
        let inv = invert_bit_swizzle_int(&fwd, 6, inverse_masks, None).ok_or("invert")?;
        assert_eq!(inv, k);
    }
    assert!(invert_bit_swizzle_int(&Int::from(64), 6, inverse_masks, None).is_none());
    assert!(invert_bit_swizzle_int(&Int::from(-1), 6, inverse_masks, None).is_none());
    Ok(())
}

#[test]
fn full_rank_64bit_gf2_matrix_and_two_level_affine_swizzle_roundtrip() -> TestRes {
    let basis = full_rank_64bit_basis();
    let solved = solve_gf2_stack(64, &basis)?;
    assert!(solved.is_invertible());
    assert_eq!(solved.width_bits, 64);
    assert_eq!(solved.rank, 64);
    assert_eq!(solved.kernel_vec, 0);
    let inverse_cols = solved.inverse_slice().ok_or("64-bit inverse slice")?;
    assert!(verify_gf2_inverse(64, &basis, inverse_cols));

    let samples = [
        0u64,
        1,
        7,
        0xDEAD_BEEF_CAFE_BABEu64,
        0x8000_0000_0000_0000u64,
        u64::MAX,
        0x0123_4567_89AB_CDEFu64,
    ];
    for x in samples {
        let y = apply_gf2_masks(x, &basis);
        assert_eq!(apply_gf2_masks(y, inverse_cols), x);
        let xi = Int::from(x);
        let yi = eval_bit_swizzle_int(&xi, 64, &basis, None).ok_or("64-bit eval")?;
        assert_eq!(yi, Int::from(y));
        let back = invert_bit_swizzle_int(&yi, 64, inverse_cols, None).ok_or("64-bit invert")?;
        assert_eq!(back, xi);
    }

    let swiz6 = swizzle_basis_masks(3, 0, 3, 6).ok_or("swiz6")?;
    let cases = [
        (Int::from(64), Int::from(17), EdgeInvertibility::Bijective),
        (Int::from(128), Int::from(-9), EdgeInvertibility::Injective),
        (Int::from(-64), Int::from(5), EdgeInvertibility::Bijective),
    ];
    let unbounded = KeyDomain::Int(IntDomain::top());
    for (stride, offset, want_tier) in cases {
        let outer = (stride.clone(), offset.clone());
        let expr = KeyExpr::BitSwizzle {
            coord: 0,
            width_bits: 6,
            basis_masks: swiz6.clone(),
            outer_affine: Some(outer.clone()),
        };
        let InjectivityOutcome::Proven(w) =
            check_injective(&expr, std::slice::from_ref(&unbounded))
        else {
            return Err(format!("expected Proven for two-level stride {stride}").into());
        };
        assert_eq!(w.invertibility, want_tier);
        assert!(!w.is_affine());
        let WitnessDetail::BitSwizzle { inverse_masks, .. } = &w.detail else {
            return Err("expected BitSwizzle detail".into());
        };
        for k_i64 in -130..=195 {
            let k = Int::from(k_i64);
            let fwd = eval_bit_swizzle_int(&k, 6, &swiz6, Some(&outer)).ok_or("eval two-level")?;
            let back = invert_bit_swizzle_int(&fwd, 6, inverse_masks, Some(&outer))
                .ok_or("inv two-level")?;
            assert_eq!(back, k, "round-trip mismatch at k={k_i64} stride={stride}");
        }
    }
    let small_outer = (Int::from(32), Int::zero());
    assert!(invert_bit_swizzle_int(&Int::from(10), 6, &swiz6, Some(&small_outer)).is_none());
    let gapped_outer = (Int::from(128), Int::zero());
    assert!(invert_bit_swizzle_int(&Int::from(70), 6, &swiz6, Some(&gapped_outer)).is_none());
    Ok(())
}

#[test]
fn is_affine_guard_across_catalog_entries_and_diagonal_identity() -> TestRes {
    let id4 = vec![1, 2, 4, 8];
    assert!(is_diagonal_identity_basis(4, &id4));
    let id_expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 4,
        basis_masks: id4,
        outer_affine: None,
    };
    let InjectivityOutcome::Proven(w_id) = check_injective(&id_expr, &[int_range(0, 15)?]) else {
        return Err("expected diagonal Entry 10 Proven".into());
    };
    assert!(w_id.is_affine());

    // Two-level diagonal-identity Entry 10: ONLY exact `+2^W` stride is globally affine;
    // padded (`32 > 8`), negative (`-8`), and sub-tile (`4 < 8`) strides MUST return `is_affine() == false`.
    let id3 = vec![1, 2, 4];
    for (stride, offset, dom, want_tier, want_affine) in [
        (
            8i64,
            5i64,
            KeyDomain::Int(IntDomain::top()),
            EdgeInvertibility::Bijective,
            true,
        ),
        (
            32,
            0,
            KeyDomain::Int(IntDomain::top()),
            EdgeInvertibility::Injective,
            false,
        ),
        (
            -8,
            0,
            KeyDomain::Int(IntDomain::top()),
            EdgeInvertibility::Bijective,
            false,
        ),
        (4, 0, int_range(0, 7)?, EdgeInvertibility::Injective, false),
    ] {
        let two_id = KeyExpr::BitSwizzle {
            coord: 0,
            width_bits: 3,
            basis_masks: id3.clone(),
            outer_affine: Some((Int::from(stride), Int::from(offset))),
        };
        let InjectivityOutcome::Proven(w_two) = check_injective(&two_id, &[dom]) else {
            return Err(format!("expected Proven for diagonal two-level stride {stride}").into());
        };
        assert_eq!(w_two.invertibility, want_tier);
        assert_eq!(
            w_two.is_affine(),
            want_affine,
            "unexpected is_affine for diagonal stride={stride}"
        );
    }

    let swiz = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 6,
        basis_masks: swizzle_basis_masks(3, 0, 3, 6).ok_or("swiz")?,
        outer_affine: None,
    };
    let prod_expr = KeyExpr::Tuple(vec![swiz, KeyExpr::Coord(1)]);
    let InjectivityOutcome::Proven(w_prod) = check_injective(
        &prod_expr,
        &[int_range(0, 63)?, KeyDomain::Int(IntDomain::top())],
    ) else {
        return Err("expected ComponentProduct Proven".into());
    };
    assert_eq!(w_prod.entry, CatalogEntry::ComponentProduct);
    assert!(
        !w_prod.is_affine(),
        "product containing non-diagonal BitSwizzle must report is_affine == false"
    );

    let mk = |entry, detail, subs| InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: subs,
        detail,
    };
    let id_w = mk(CatalogEntry::Identity, WitnessDetail::Identity, Vec::new());
    assert!(id_w.is_affine());
    assert!(
        mk(
            CatalogEntry::TuplePermute,
            WitnessDetail::Permutation { order: vec![1, 0] },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::StrictMonotone,
            WitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::one()
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::StrictMonotone,
            WitnessDetail::MonotoneRatAffine {
                slope: Rat::one(),
                offset: Rat::zero()
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::StrictMonotone,
            WitnessDetail::MonotonePower { exp: 1 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::StrictMonotone,
            WitnessDetail::MonotonePower { exp: 3 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::StrictMonotone,
            WitnessDetail::PiecewiseMonotone { branch_count: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::ContiguousMod,
            WitnessDetail::ContiguousMod {
                modulus: Int::from(8)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::EuclideanPackUnpack,
            WitnessDetail::EuclideanStride {
                stride: Int::from(8)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::EuclideanPackUnpack,
            WitnessDetail::EuclideanUnpack {
                divisor: Int::from(8)
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::FullColumnRankAffine,
            WitnessDetail::AffineRank { rank: 2, rows: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        mk(
            CatalogEntry::ComponentProduct,
            WitnessDetail::ComponentProduct { groups: 2 },
            vec![id_w.clone(), id_w.clone()]
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::Identity,
            WitnessDetail::Tagged { tag_id: 1 },
            vec![id_w]
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::WideningResidue,
            WitnessDetail::Residue { output_arity: 2 },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::VerifiedFacet,
            WitnessDetail::VerifiedCall {
                target_id: 1,
                grade: FacetProofGrade::Proved
            },
            Vec::new()
        )
        .is_affine()
    );
    assert!(
        !mk(
            CatalogEntry::VerifiedFacet,
            WitnessDetail::UniqueField {
                field_id: 1,
                grade: FacetProofGrade::Proved,
                transactional: false
            },
            Vec::new()
        )
        .is_affine()
    );
    Ok(())
}

#[test]
fn negative_controls_rank_deficiency_widths_strides_and_corrupted_replay() -> TestRes {
    let singular = vec![0b0001, 0b0010, 0b0011, 0b1000];
    let expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 4,
        basis_masks: singular,
        outer_affine: None,
    };
    let InjectivityOutcome::Collision(col) = check_injective(&expr, &[int_range(0, 15)?]) else {
        return Err("rank-deficient matrix must emit CollisionCounterexample".into());
    };
    assert_eq!(col.nearest_entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(col.first_key, WitnessVal::Int(Int::zero()));
    assert_eq!(col.second_key, WitnessVal::Int(Int::from(7)));
    assert_eq!(col.shared_output, WitnessVal::Int(Int::zero()));

    let InjectivityOutcome::Collision(col_shift) = check_injective(&expr, &[int_range(8, 15)?])
    else {
        return Err("shifted rank-deficient domain must emit verified collision".into());
    };
    assert_ne!(col_shift.first_key, col_shift.second_key);

    let sparse = IntDomain::reduce(
        Interval::from_i64(0, 15),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(0), Int::from(1)])),
    )
    .ok_or("sparse")?;
    assert!(matches!(
        check_injective(&expr, &[KeyDomain::Int(sparse)]),
        InjectivityOutcome::Refused(_)
    ));

    assert_eq!(width_mask(0), 0);
    assert_eq!(width_mask(64), u64::MAX);
    assert!(swizzle_basis_masks(3, 0, 3, 0).is_none());
    assert!(swizzle_basis_masks(3, 0, 3, 65).is_none());
    assert!(swizzle_basis_masks(0, 0, 3, 6).is_none());
    assert!(swizzle_basis_masks(4, 3, 3, 6).is_none());
    for bad_w in [0u8, 65u8] {
        let bad_expr = KeyExpr::BitSwizzle {
            coord: 0,
            width_bits: bad_w,
            basis_masks: Vec::new(),
            outer_affine: None,
        };
        assert!(matches!(
            check_injective(&bad_expr, &[int_range(0, 15)?]),
            InjectivityOutcome::Refused(r) if r.nearest_entry == CatalogEntry::BitSwizzleAffine
        ));
    }

    let excess_expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 3,
        basis_masks: vec![1, 2, 0b1000],
        outer_affine: None,
    };
    assert!(matches!(
        check_injective(&excess_expr, &[int_range(0, 7)?]),
        InjectivityOutcome::Refused(_)
    ));
    let valid3 = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 3,
        basis_masks: vec![1, 2, 5],
        outer_affine: None,
    };
    assert!(matches!(
        check_injective(&valid3, &[KeyDomain::Unbounded]),
        InjectivityOutcome::Refused(_)
    ));
    assert!(matches!(
        check_injective(&valid3, &[int_range(0, 7)?, int_range(0, 7)?]),
        InjectivityOutcome::Collision(_)
    ));

    assert!(matches!(
        check_injective(&valid3, &[int_range(0, 8)?]),
        InjectivityOutcome::Collision(col) if col.nearest_entry == CatalogEntry::BitSwizzleAffine
    ));
    assert!(matches!(
        check_injective(&valid3, &[int_range(-3, 2)?]),
        InjectivityOutcome::Refused(_)
    ));

    for stride in [0i64, 4, -4] {
        let overlap = KeyExpr::BitSwizzle {
            coord: 0,
            width_bits: 3,
            basis_masks: vec![1, 2, 5],
            outer_affine: Some((Int::from(stride), Int::zero())),
        };
        assert!(matches!(
            check_injective(&overlap, &[KeyDomain::Int(IntDomain::top())]),
            InjectivityOutcome::Collision(c) if c.nearest_entry == CatalogEntry::BitSwizzleAffine
        ));
    }
    let single_tile_expr = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 3,
        basis_masks: vec![1, 2, 5],
        outer_affine: Some((Int::from(4), Int::zero())),
    };
    assert!(matches!(
        check_injective(&single_tile_expr, &[int_range(0, 7)?]),
        InjectivityOutcome::Proven(w) if w.invertibility == EdgeInvertibility::Injective
    ));
    assert!(matches!(
        check_injective(&single_tile_expr, &[int_range(7, 8)?]),
        InjectivityOutcome::Refused(_)
    ));

    let basis = swizzle_basis_masks(3, 0, 3, 6).ok_or("swiz")?;
    let mut bad_inv = basis.clone();
    bad_inv[3] ^= 1;
    assert!(!verify_gf2_inverse(6, &basis, &bad_inv));
    assert!(!verify_gf2_inverse(0, &[], &[]));
    assert!(!verify_gf2_inverse(6, &basis, &bad_inv[..5]));

    // 7. `int_to_u64` overflow (> u64::MAX), invalid-width eval/invert, and `eval.rs` edge legs.
    let huge = Int::from(2u64).pow(64);
    assert!(invert_bit_swizzle_int(&huge, 6, &basis, None).is_none());
    assert!(eval_bit_swizzle_int(&Int::zero(), 0, &[], None).is_none());
    assert!(invert_bit_swizzle_int(&Int::zero(), 0, &[], None).is_none());
    let singleton_rat = KeyDomain::Rat {
        singleton: Some(Rat::one()),
    };
    assert!(matches!(
        check_injective(
            &KeyExpr::ConstInt(Int::one()),
            &[KeyDomain::Tuple(vec![singleton_rat, KeyDomain::Finite(2)])]
        ),
        InjectivityOutcome::Collision(_)
    ));
    let two_elt_fin = IntDomain::reduce(
        Interval::from_i64(0, 10),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(1), Int::from(5)])),
    )
    .ok_or("two_elt")?;
    let mod_expr = KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(3),
    };
    assert!(matches!(
        check_injective(&mod_expr, &[KeyDomain::Int(two_elt_fin)]),
        InjectivityOutcome::Proven(_)
    ));
    let singleton_fin = IntDomain::reduce(
        Interval::from_i64(7, 7),
        Congruence::top(),
        Some(FiniteSet::from_elements([Int::from(7)])),
    )
    .ok_or("singleton_fin")?;
    assert!(matches!(
        check_injective(
            &KeyExpr::ConstInt(Int::zero()),
            &[KeyDomain::Tuple(vec![
                KeyDomain::Int(singleton_fin),
                KeyDomain::Finite(2),
            ])]
        ),
        InjectivityOutcome::Collision(_)
    ));
    assert!(matches!(
        check_injective(&mod_expr, &[KeyDomain::Rat { singleton: None }]),
        InjectivityOutcome::Refused(_)
    ));
    Ok(())
}

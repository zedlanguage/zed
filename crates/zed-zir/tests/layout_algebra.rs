//! Unit and integration tests for `zed_zir::layout`:
//! mixed static/dynamic `LayoutDim`, iterative `LayoutMode`, CuTe combinators,
//! GF(2) bit-swizzles, Witness Catalog Entries 1/2/7/8/10, and negative controls
//! (`R6-02a/layout-facet`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::layout::{
    LayoutDim, LayoutDimVar, LayoutError, LayoutMode, LayoutSwizzle, LayoutTransformKind,
    SwizzleSpec, ZirLayout, apply_gf2_masks, blocked_product, certify_layout, coalesce, complement,
    compose, distribute, eval_layout_linear_index, eval_layout_offset, flatten_leaves,
    logical_divide, remap_transpose, solve_layout_gf2_stack, tile, verify_grid_bijection_equiv,
    verify_grid_injective, width_mask, zipped_divide,
};
use zed_zir::remap::{ZirCatalogEntry, ZirWitnessDetail};

type TestRes = Result<(), Box<dyn Error>>;

fn d(n: usize) -> LayoutDim {
    LayoutDim::from_usize(n)
}

fn leaf(s: usize, st: usize) -> LayoutMode {
    LayoutMode::leaf(d(s), d(st))
}

fn empty_env() -> FastHashMap<LayoutDimVar, Int> {
    FastHashMap::default()
}

#[test]
fn layout_dim_arithmetic_dominance_eval_and_display() -> TestRes {
    let v0 = LayoutDimVar(0);
    let v1 = LayoutDimVar(1);
    assert_eq!(format!("{v0}"), "d0");

    assert!(LayoutDim::static_nonneg(Int::from(-1i64)).is_err());
    assert!(LayoutDim::monomial(Int::from(-2i64), vec![v0]).is_err());
    assert_eq!(
        LayoutDim::monomial(Int::zero(), vec![v0])?,
        LayoutDim::zero()
    );
    assert_eq!(LayoutDim::monomial(Int::from(7u64), vec![])?, d(7));

    let m = LayoutDim::var(v0);
    let n = LayoutDim::var(v1);
    let mn = LayoutDim::monomial(Int::from(1u64), vec![v1, v0])?;
    assert_eq!(m.mul(&n), mn);
    assert_eq!(format!("{mn}"), "d0*d1");
    assert_eq!(format!("{}", d(3).mul(&mn)), "3*d0*d1");
    assert_eq!(format!("{}", d(42)), "42");
    assert_eq!(m.mul(&LayoutDim::zero()), LayoutDim::zero());
    assert_eq!(LayoutDim::zero().mul(&m), LayoutDim::zero());
    assert_eq!(d(6).mul(&d(7)), d(42));
    assert_eq!(m.mul(&d(4)), d(4).mul(&m));

    // Exact division across all 4 static/symbolic combinations:
    assert_eq!(LayoutDim::zero().div_exact(&d(3)), Some(LayoutDim::zero()));
    assert_eq!(d(12).div_exact(&d(4)), Some(d(3)));
    assert_eq!(d(12).div_exact(&d(5)), None);
    assert_eq!(d(12).div_exact(&LayoutDim::zero()), None);
    assert_eq!(d(12).div_exact(&m), None);
    assert_eq!(d(12).mul(&mn).div_exact(&d(4)), Some(d(3).mul(&mn)));
    assert_eq!(d(12).mul(&mn).div_exact(&d(5)), None);
    assert_eq!(d(12).mul(&mn).div_exact(&d(4).mul(&m)), Some(d(3).mul(&n)));
    assert_eq!(d(12).mul(&mn).div_exact(&d(4).mul(&mn)), Some(d(3)));
    assert_eq!(d(12).mul(&m).div_exact(&d(4).mul(&mn)), None);
    assert_eq!(d(12).mul(&m).div_exact(&d(4).mul(&n)), None);
    assert_eq!(d(12).mul(&n).div_exact(&d(4).mul(&m)), None);
    assert_eq!(d(12).mul(&mn).div_exact(&d(5).mul(&m)), None);

    // Monomial dominance across all 4 combinations:
    assert!(d(5).dominates(&d(4)));
    assert!(!d(3).dominates(&d(4)));
    assert!(!d(100).dominates(&m));
    assert!(d(4).mul(&m).dominates(&d(3)));
    assert!(!d(2).mul(&m).dominates(&d(3)));
    assert!(d(4).mul(&mn).dominates(&d(3).mul(&n)));
    assert!(d(4).mul(&mn).dominates(&d(3).mul(&m)));
    assert!(!d(4).mul(&m).dominates(&d(3).mul(&n)));
    assert!(!d(4).mul(&n).dominates(&d(3).mul(&m)));
    assert!(!d(4).mul(&m).dominates(&d(3).mul(&mn)));
    assert!(!d(2).mul(&mn).dominates(&d(3).mul(&m)));

    // Concrete eval + negative controls:
    let mut env = empty_env();
    env.insert(v0, Int::from(5u64));
    env.insert(v1, Int::from(7u64));
    assert_eq!(d(9).eval(&env)?, Int::from(9u64));
    assert_eq!(d(2).mul(&mn).eval(&env)?, Int::from(70u64));
    assert!(matches!(
        LayoutDim::var(LayoutDimVar(9)).eval(&env),
        Err(LayoutError::UnboundDynamicVar {
            var: LayoutDimVar(9)
        })
    ));
    env.insert(v0, Int::from(-3i64));
    assert!(matches!(
        m.eval(&env),
        Err(LayoutError::NegativeDimension { .. })
    ));
    Ok(())
}

#[test]
fn iterative_deep_mode_clone_eq_drop_and_metadata() -> TestRes {
    let mut int = Interner::new();
    let s_a = int.intern("a");
    let s_b = int.intern("b");

    // Deeply nested mode tree (depth 2000) exercises strictly iterative Clone/Eq/Drop/flatten/digest:
    let mut cur = LayoutMode::named_leaf(s_a, d(4), d(1));
    assert_eq!(cur.name(), Some(s_a));
    for _ in 0..2000 {
        cur = LayoutMode::tuple(vec![cur]);
    }
    assert_eq!(cur.name(), None);
    let cloned = cur.clone();
    assert_eq!(cur, cloned);
    let mut other = LayoutMode::named_leaf(s_b, d(4), d(1));
    for _ in 0..2000 {
        other = LayoutMode::tuple(vec![other]);
    }
    assert_ne!(cur, other);
    assert_ne!(
        LayoutMode::leaf(d(2), d(1)),
        LayoutMode::tuple(vec![leaf(2, 1)])
    );
    assert_ne!(
        LayoutMode::tuple(vec![leaf(2, 1)]),
        LayoutMode::tuple(vec![leaf(2, 1), leaf(3, 2)])
    );

    let lay = ZirLayout::new(cur);
    assert_eq!(lay.rank(), 1);
    assert_eq!(lay.leaf_count(), 1);
    assert_eq!(lay.total_size(), d(4));
    assert_eq!(lay.cosize()?, d(4));
    assert!(lay.is_affine());
    let d1 = lay.digest();
    let d2 = lay.clone().with_offset(d(8)).digest();
    assert_ne!(d1, d2);
    assert_eq!(format!("{lay}"), "(4):(1)");
    let multi = ZirLayout::new(LayoutMode::tuple(vec![leaf(2, 1), leaf(3, 2)]));
    assert_eq!(format!("{multi}"), "(2, 3):(1, 2)");
    Ok(())
}

#[test]
fn axis_orders_row_col_nhwc_nchw_and_negative_controls() -> TestRes {
    let mut int = Interner::new();
    let names = [
        Some(int.intern("n")),
        Some(int.intern("h")),
        Some(int.intern("w")),
        Some(int.intern("c")),
    ];
    let dims = [LayoutDim::var(LayoutDimVar(0)), d(224), d(224), d(3)];

    let nhwc = ZirLayout::row_major(&dims, &names)?;
    let nchw = ZirLayout::from_axis_order(&dims, &names, &[0, 3, 1, 2])?;
    let col = ZirLayout::col_major(&[d(4), d(8)], &[None, None])?;
    let single = ZirLayout::row_major(&[d(16)], &[names[0]])?;

    assert_eq!(single.rank(), 1);
    assert_eq!(nhwc.rank(), 4);
    assert_eq!(nchw.rank(), 4);
    nhwc.validate()?;
    nchw.validate()?;
    col.validate()?;

    let nhwc_leaves = flatten_leaves(&nhwc.mode);
    assert_eq!(nhwc_leaves[3].stride, d(1));
    assert_eq!(nhwc_leaves[2].stride, d(3));
    assert_eq!(nhwc_leaves[1].stride, d(672));
    assert_eq!(nhwc_leaves[0].stride, d(150_528));

    let nchw_leaves = flatten_leaves(&nchw.mode);
    assert_eq!(nchw_leaves[2].stride, d(1));
    assert_eq!(nchw_leaves[1].stride, d(224));
    assert_eq!(nchw_leaves[3].stride, d(50_176));
    assert_eq!(nchw_leaves[0].stride, d(150_528));

    // Concrete NHWC vs NCHW equivalence over the exact same address set:
    let mut env = empty_env();
    env.insert(LayoutDimVar(0), Int::from(2u64));
    let small_dims = [LayoutDim::var(LayoutDimVar(0)), d(3), d(4), d(2)];
    let s_nhwc = ZirLayout::row_major(&small_dims, &names)?;
    let s_nchw = ZirLayout::from_axis_order(&small_dims, &names, &[0, 3, 1, 2])?;
    verify_grid_bijection_equiv(&s_nhwc, &s_nchw, &env, 128, false)?;
    assert_eq!(
        s_nhwc.cosize()?,
        d(24).mul(&LayoutDim::var(LayoutDimVar(0)))
    );
    assert_eq!(
        s_nchw.cosize()?,
        d(24).mul(&LayoutDim::var(LayoutDimVar(0)))
    );

    // Negative controls on from_axis_order:
    assert!(matches!(
        ZirLayout::from_axis_order(&[], &[], &[]),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        ZirLayout::from_axis_order(&[d(2), d(3)], &[None], &[0, 1]),
        Err(LayoutError::RankMismatch { .. })
    ));
    assert!(matches!(
        ZirLayout::from_axis_order(&[d(2), d(3)], &[None, None], &[0]),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    assert!(matches!(
        ZirLayout::from_axis_order(&[d(2), d(3)], &[None, None], &[0, 0]),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    assert!(matches!(
        ZirLayout::from_axis_order(&[d(2), d(3)], &[None, None], &[0, 5]),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    Ok(())
}

#[test]
fn cute_combinators_coalesce_compose_complement_divide_product_transpose() -> TestRes {
    let env = empty_env();

    // 1. coalesce:
    let raw = ZirLayout::new(LayoutMode::tuple(vec![
        leaf(2, 1),
        leaf(1, 99),
        leaf(4, 2),
        leaf(3, 16),
    ]));
    let coal = coalesce(&raw)?;
    verify_grid_bijection_equiv(&raw, &coal, &env, 64, true)?;
    assert_eq!(coal.leaf_count(), 2);

    let all_ones = ZirLayout::new(LayoutMode::tuple(vec![leaf(1, 5), leaf(1, 9)]));
    assert_eq!(coalesce(&all_ones)?.mode, leaf(1, 0));

    // 2. compose: A = ((4, 3):(1, 8)) ∘ B = ((2, 6):(1, 2))
    let a = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(3, 8)]));
    let b = ZirLayout::new(LayoutMode::tuple(vec![leaf(2, 1), leaf(6, 2)]));
    let ab = compose(&a, &b)?;
    for idx in 0..12u64 {
        let i = Int::from(idx);
        let b_out = eval_layout_linear_index(&b, &i, &env)?;
        let a_b_out = eval_layout_linear_index(&a, &b_out, &env)?;
        let ab_out = eval_layout_linear_index(&ab, &i, &env)?;
        assert_eq!(ab_out, a_b_out, "compose mismatch at idx {idx}");
    }
    // Compose with unit/zero inner leaf and symbolic dims:
    let m = LayoutDim::var(LayoutDimVar(0));
    let sym_outer = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(d(4), d(1)),
        LayoutMode::leaf(m.clone(), d(4)),
    ]));
    let sym_inner = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(d(2), d(2)),
        LayoutMode::leaf(m.clone(), d(4)),
        LayoutMode::leaf(d(1), d(0)),
    ]));
    let sym_comp = compose(&sym_outer, &sym_inner)?;
    assert_eq!(sym_comp.leaf_count(), 3);

    // 3. complement + logical_divide (both gap+tail and gap-only tail==1):
    let tiler = ZirLayout::new(leaf(4, 2));
    let comp = complement(&tiler, &d(16))?;
    assert_eq!(comp.total_size(), d(4));
    let comp_exact_tail = complement(&tiler, &d(8))?;
    assert_eq!(comp_exact_tail.total_size(), d(2));
    let base16 = ZirLayout::new(leaf(16, 1));
    let div1 = logical_divide(&base16, &tiler)?;
    verify_grid_bijection_equiv(&base16, &div1, &env, 32, false)?;
    // Compose named single-piece leaf + zipped_divide single-mode error propagation:
    let mut int = Interner::new();
    let s_k = int.intern("k");
    let named_b = ZirLayout::new(LayoutMode::named_leaf(s_k, d(4), d(1)));
    let named_ab = compose(&base16, &named_b)?;
    assert_eq!(named_ab.mode.name(), Some(s_k));
    assert!(zipped_divide(&base16, &[ZirLayout::new(leaf(3, 1))]).is_err());
    assert!(logical_divide(&base16, &ZirLayout::new(leaf(3, 1))).is_err());

    // Symbolic complement with degree-first topological sorting (`N` before `M*N`):
    let n = LayoutDim::var(LayoutDimVar(1));
    let sym_tiler = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(d(2), m.mul(&n)),
        LayoutMode::leaf(m.clone(), n.clone()),
    ]));
    let sym_comp = complement(&sym_tiler, &d(4).mul(&m).mul(&n))?;
    assert_eq!(sym_comp.total_size(), d(2).mul(&n));

    // 4. zipped_divide, tile, distribute:
    let mat = ZirLayout::new(LayoutMode::tuple(vec![leaf(8, 1), leaf(12, 8)]));
    let tiled = tile(&mat, &[d(2), d(4)])?;
    verify_grid_bijection_equiv(&mat, &tiled, &env, 128, false)?;
    let dist = distribute(&mat, &[d(4), d(3)])?;
    verify_grid_bijection_equiv(&mat, &dist, &env, 128, false)?;
    let zd = zipped_divide(
        &mat,
        &[ZirLayout::new(leaf(2, 1)), ZirLayout::new(leaf(4, 1))],
    )?;
    assert_eq!(zd, tiled);

    // 5. blocked_product (affine + aligned swizzled tile):
    let tile_2x4 = ZirLayout::new(LayoutMode::tuple(vec![leaf(2, 1), leaf(4, 2)]));
    let grid_3x2 = ZirLayout::new(LayoutMode::tuple(vec![leaf(3, 1), leaf(2, 3)]));
    let bp = blocked_product(&tile_2x4, &grid_3x2)?;
    assert_eq!(bp.total_size(), d(48));
    assert_eq!(verify_grid_injective(&bp, &env, 64)?.len(), 48);

    let sw3 = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let sw_tile = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(4, 4)])).with_swizzle(sw3);
    let sw_bp = blocked_product(&sw_tile, &grid_3x2)?;
    assert!(!sw_bp.is_affine());
    assert_eq!(verify_grid_injective(&sw_bp, &env, 128)?.len(), 96);

    // 6. zero-copy remap_transpose:
    let mat_rc = ZirLayout::row_major(&[d(4), d(6)], &[None, None])?;
    let mat_cr = remap_transpose(&mat_rc, &[1, 0])?;
    verify_grid_bijection_equiv(&mat_rc, &mat_cr, &env, 64, false)?;
    assert_eq!(
        eval_layout_offset(&mat_rc, &[Int::from(2u64), Int::from(5u64)], &env)?,
        eval_layout_offset(&mat_cr, &[Int::from(5u64), Int::from(2u64)], &env)?
    );
    Ok(())
}

#[test]
fn gf2_swizzles_and_witness_catalog_entries_1_2_7_8_10() -> TestRes {
    let env = empty_env();

    // Bank-conflict-free CuTe swizzle(bits=3, base=0, shift=3, width=6) over 8x8 tile:
    let spec6 = SwizzleSpec::new(3, 0, 3, 6)?;
    assert_eq!(
        format!("{spec6}"),
        "swizzle(bits=3, base=0, shift=3, width=6)"
    );
    let sw6 = LayoutSwizzle::from_spec(spec6)?;
    assert!(!sw6.is_affine());
    for x in 0..64u64 {
        let y = sw6.apply(x);
        assert_eq!(sw6.apply_inverse(y), x);
        // Involutive XOR swizzle:
        assert_eq!(sw6.apply(y), x);
    }
    // Verify high bits above width_bits pass through untouched:
    assert_eq!(sw6.apply(0x100 | 0b101_001), 0x100 | sw6.apply(0b101_001));
    assert_eq!(width_mask(0), 0);
    assert_eq!(width_mask(64), u64::MAX);

    let tile_8x8 = ZirLayout::new(LayoutMode::tuple(vec![leaf(8, 1), leaf(8, 8)]))
        .with_swizzle(sw6.clone())
        .with_offset(d(64));
    assert!(!tile_8x8.is_affine());
    assert!(format!("{tile_8x8}").contains("swizzle(bits=3"));
    let imgs = verify_grid_injective(&tile_8x8, &env, 128)?;
    assert_eq!(imgs.len(), 64);

    // Entry 10 certificate (with nonzero offset -> outer_affine populated):
    let cert10 = certify_layout(&tile_8x8, LayoutTransformKind::StorageLayout)?;
    assert_eq!(cert10.entry, ZirCatalogEntry::BitSwizzleAffine);
    assert!(!cert10.is_affine());
    assert!(cert10.verify_structure());
    assert!(matches!(
        cert10.detail,
        ZirWitnessDetail::BitSwizzle {
            outer_affine: Some(_),
            ..
        }
    ));

    // Arbitrary non-involutive full-rank 4-bit GF(2) matrix + diagonal identity:
    let cycle4 = LayoutSwizzle::from_gf2_masks(4, vec![0b0010, 0b0100, 0b1000, 0b0001])?;
    assert!(!cycle4.is_affine());
    for x in 0..16u64 {
        assert_eq!(cycle4.apply_inverse(cycle4.apply(x)), x);
    }
    let raw_sw_lay = ZirLayout::new(leaf(16, 1)).with_swizzle(cycle4);
    assert!(format!("{raw_sw_lay}").contains("gf2(w=4)"));
    assert_ne!(raw_sw_lay.digest(), ZirLayout::new(leaf(16, 1)).digest());

    let diag4 = LayoutSwizzle::from_gf2_masks(4, vec![1, 2, 4, 8])?;
    assert!(diag4.is_affine());

    // Entry 1 (Identity): trivial unit & 1D contiguous
    let c1_triv = certify_layout(
        &ZirLayout::new(leaf(1, 0)),
        LayoutTransformKind::StorageLayout,
    )?;
    assert_eq!(c1_triv.entry, ZirCatalogEntry::Identity);
    assert!(c1_triv.verify_structure());
    let c1_1d = certify_layout(
        &ZirLayout::new(leaf(8, 1)),
        LayoutTransformKind::StorageLayout,
    )?;
    assert_eq!(c1_1d.entry, ZirCatalogEntry::Identity);
    assert!(c1_1d.is_affine());

    // Entry 2 (TuplePermute): zero-copy remap transpose
    let mat = ZirLayout::row_major(&[d(4), d(8)], &[None, None])?;
    let c2 = certify_layout(&mat, LayoutTransformKind::AxisPermutation(vec![1, 0]))?;
    assert_eq!(c2.entry, ZirCatalogEntry::TuplePermute);
    assert!(c2.verify_structure());

    // Entry 7 (EuclideanPackUnpack): 1D strided and 2D affine
    let c7_1d = certify_layout(
        &ZirLayout::new(leaf(8, 4)),
        LayoutTransformKind::StorageLayout,
    )?;
    assert_eq!(c7_1d.entry, ZirCatalogEntry::EuclideanPackUnpack);
    assert!(c7_1d.verify_structure());
    let c7_2d = certify_layout(&mat, LayoutTransformKind::StorageLayout)?;
    assert_eq!(c7_2d.entry, ZirCatalogEntry::EuclideanPackUnpack);
    assert!(c7_2d.verify_structure());

    // Entry 8 (FullColumnRankAffine): 3D+ tensor layout
    let t3 = ZirLayout::row_major(&[d(2), d(3), d(4)], &[None, None, None])?;
    let c8 = certify_layout(&t3, LayoutTransformKind::HierarchicalCombinator)?;
    assert_eq!(c8.entry, ZirCatalogEntry::FullColumnRankAffine);
    assert!(c8.verify_structure());
    Ok(())
}

#[test]
fn layout_algebra_negative_controls_fail_closed() -> TestRes {
    let env = empty_env();
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let sw_lay = ZirLayout::new(leaf(16, 1)).with_swizzle(sw.clone());
    let plain = ZirLayout::new(leaf(16, 1));

    // Compose negative controls:
    assert!(matches!(
        compose(&plain, &sw_lay),
        Err(LayoutError::NonAffineComposition { .. })
    ));
    assert!(matches!(
        compose(&plain, &plain.clone().with_offset(d(1))),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        compose(&ZirLayout::new(leaf(6, 1)), &ZirLayout::new(leaf(2, 4))),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        compose(&ZirLayout::new(leaf(4, 1)), &ZirLayout::new(leaf(2, 8))),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        compose(&ZirLayout::new(leaf(4, 1)), &ZirLayout::new(leaf(8, 1))),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        compose(
            &ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(4, 8)])),
            &ZirLayout::new(leaf(6, 1))
        ),
        Err(LayoutError::IncompatibleComposition { .. })
    ));

    // Complement / zipped_divide / blocked_product / remap_transpose negative controls:
    assert!(matches!(
        complement(&sw_lay, &d(16)),
        Err(LayoutError::NonAffineComposition { .. })
    ));
    assert!(matches!(
        complement(&ZirLayout::new(leaf(4, 0)), &d(16)),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    assert!(matches!(
        complement(
            &ZirLayout::new(LayoutMode::tuple(vec![leaf(3, 1), leaf(2, 4)])),
            &d(16)
        ),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        complement(&ZirLayout::new(leaf(4, 1)), &d(10)),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        zipped_divide(&plain, &[plain.clone(), plain.clone()]),
        Err(LayoutError::RankMismatch { .. })
    ));
    assert!(matches!(
        blocked_product(&plain, &sw_lay),
        Err(LayoutError::NonAffineComposition { .. })
    ));
    assert!(matches!(
        blocked_product(
            &plain,
            &ZirLayout::new(LayoutMode::tuple(vec![leaf(2, 1), leaf(2, 2)]))
        ),
        Err(LayoutError::RankMismatch { .. })
    ));
    // Swizzled tile cosize=12 not divisible by 2^4=16:
    let unaligned_sw = ZirLayout::new(leaf(12, 1)).with_swizzle(sw);
    assert!(matches!(
        blocked_product(&unaligned_sw, &ZirLayout::new(leaf(2, 1))),
        Err(LayoutError::NonAffineComposition { .. })
    ));
    assert!(matches!(
        remap_transpose(&plain, &[0, 1]),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    assert!(matches!(
        remap_transpose(
            &ZirLayout::new(LayoutMode::tuple(vec![leaf(2, 1), leaf(2, 2)])),
            &[1, 1]
        ),
        Err(LayoutError::InvalidPermutation { .. })
    ));

    // SwizzleSpec & GF(2) negative controls:
    assert!(matches!(
        SwizzleSpec::new(1, 0, 1, 0),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(1, 0, 1, 65),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(0, 0, 1, 4),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(3, 2, 3, 4),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(3, 0, 2, 6),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(3, 1, 3, 6),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        solve_layout_gf2_stack(0, &[]),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        solve_layout_gf2_stack(4, &[1, 2]),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        solve_layout_gf2_stack(2, &[1, 0b100]),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    let singular = vec![0b0011, 0b0110, 0b0101, 0b1000];
    let err = LayoutSwizzle::from_gf2_masks(4, singular.clone());
    match err {
        Err(LayoutError::RankDeficientSwizzle {
            width_bits: 4,
            rank: 3,
            kernel_vec,
        }) => {
            assert_ne!(kernel_vec, 0);
            assert_eq!(apply_gf2_masks(kernel_vec, &singular), 0);
        }
        other => return Err(format!("expected RankDeficientSwizzle, got {other:?}").into()),
    }

    // Non-injective static/symbolic strides & bad permutation cert:
    let bcast = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 0), leaf(4, 1)]));
    assert!(matches!(
        bcast.validate(),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    let overlap = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(4, 2)]));
    assert!(matches!(
        overlap.validate(),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    let v0 = LayoutDimVar(0);
    let bad_sym = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::var(v0), d(1)),
        LayoutMode::leaf(d(4), d(2)),
    ]));
    assert!(matches!(
        bad_sym.validate(),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    assert!(matches!(
        bad_sym.cosize(),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        certify_layout(&plain, LayoutTransformKind::AxisPermutation(vec![0, 0])),
        Err(LayoutError::InvalidPermutation { .. })
    ));

    // Eval & grid verifier negative controls:
    assert!(matches!(
        eval_layout_offset(&plain, &[], &env),
        Err(LayoutError::CoordinateArityMismatch { .. })
    ));
    assert!(matches!(
        eval_layout_offset(&plain, &[Int::from(16u64)], &env),
        Err(LayoutError::CoordinateOutOfBounds { .. })
    ));
    assert!(matches!(
        eval_layout_linear_index(&plain, &Int::from(-1i64), &env),
        Err(LayoutError::CoordinateOutOfBounds { .. })
    ));
    assert!(matches!(
        eval_layout_linear_index(&plain, &Int::from(16u64), &env),
        Err(LayoutError::CoordinateOutOfBounds { .. })
    ));
    let empty_lay = ZirLayout::new(leaf(0, 1));
    assert_eq!(empty_lay.cosize()?, d(0));
    assert!(matches!(
        eval_layout_linear_index(&empty_lay, &Int::zero(), &env),
        Err(LayoutError::CoordinateOutOfBounds { .. })
    ));
    assert!(matches!(
        verify_grid_injective(&plain, &env, 4),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        verify_grid_injective(&overlap, &env, 32),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    assert!(matches!(
        verify_grid_bijection_equiv(&plain, &ZirLayout::new(leaf(8, 1)), &env, 32, false),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        verify_grid_bijection_equiv(&plain, &ZirLayout::new(leaf(16, 2)), &env, 32, false),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        verify_grid_bijection_equiv(
            &ZirLayout::row_major(&[d(2), d(3)], &[None, None])?,
            &ZirLayout::col_major(&[d(2), d(3)], &[None, None])?,
            &env,
            32,
            true
        ),
        Err(LayoutError::IncompatibleComposition { .. })
    ));

    // Unbound dynamic variable error propagation across offset, shape, stride, linear_index, grid checks:
    let u = LayoutDim::var(LayoutDimVar(99));
    let u_off = ZirLayout::new(leaf(4, 1)).with_offset(u.clone());
    assert!(matches!(
        eval_layout_offset(&u_off, &[Int::zero()], &env),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    let u_shape = ZirLayout::new(LayoutMode::leaf(u.clone(), d(1)));
    assert!(matches!(
        eval_layout_offset(&u_shape, &[Int::zero()], &env),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        eval_layout_linear_index(&u_shape, &Int::from(-1i64), &env),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        eval_layout_linear_index(&u_shape, &Int::zero(), &env),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        verify_grid_injective(&u_shape, &env, 16),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        verify_grid_bijection_equiv(&u_shape, &plain, &env, 16, false),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        verify_grid_bijection_equiv(&plain, &u_shape, &env, 16, false),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    let u_stride = ZirLayout::new(LayoutMode::leaf(d(4), u));
    assert!(matches!(
        eval_layout_offset(&u_stride, &[Int::zero()], &env),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));
    assert!(matches!(
        verify_grid_injective(&u_stride, &env, 16),
        Err(LayoutError::UnboundDynamicVar { .. })
    ));

    // Defect 1 regressions: compose overlapping/out-of-domain inner, broadcast inner, dropped offsets, symmetric symbolic cosize:
    let outer_4x4 = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(4, 10)]));
    let overlap_inner = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(2, 2)]));
    assert!(matches!(
        compose(&outer_4x4, &overlap_inner),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    let outer_4 = ZirLayout::new(leaf(4, 1));
    let overlap_same = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(4, 1)]));
    assert!(matches!(
        compose(&outer_4, &overlap_same),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    let oob_inner = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 1), leaf(2, 4)]));
    assert!(matches!(
        compose(&outer_4, &oob_inner),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    // Valid broadcast inner & pure-broadcast & empty-domain & multi-mode stride-advance compose:
    let stride_adv = compose(&outer_4x4, &ZirLayout::new(leaf(4, 4)))?;
    assert_eq!(
        eval_layout_offset(&stride_adv, &[Int::from(2u64)], &env)?,
        Int::from(20u64)
    );
    let bcast_inner = ZirLayout::new(LayoutMode::tuple(vec![leaf(4, 0), leaf(2, 1)]));
    let bcast_comp = compose(&outer_4, &bcast_inner)?;
    assert_eq!(
        eval_layout_offset(&bcast_comp, &[Int::from(3u64), Int::from(1u64)], &env)?,
        Int::from(1u64)
    );
    let pure_bcast = compose(&outer_4, &ZirLayout::new(leaf(4, 0)))?;
    assert_eq!(pure_bcast.leaf_count(), 1);
    let empty_comp = compose(&outer_4, &ZirLayout::new(leaf(0, 1)))?;
    assert_eq!(empty_comp.total_size(), d(0));

    // Nonzero offsets rejected fail-closed by complement, logical_divide, blocked_product:
    let off_tiler = ZirLayout::new(leaf(4, 1)).with_offset(d(2));
    assert!(matches!(
        complement(&off_tiler, &d(16)),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        logical_divide(&plain, &off_tiler),
        Err(LayoutError::IncompatibleComposition { .. })
    ));
    assert!(matches!(
        blocked_product(&plain, &off_tiler),
        Err(LayoutError::IncompatibleComposition { .. })
    ));

    // Symmetric symbolic cosize with zero-extent leaf regardless of ordering:
    let sym_zero_tail = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::var(v0), d(1)),
        leaf(0, 1),
    ]));
    let sym_zero_head = ZirLayout::new(LayoutMode::tuple(vec![
        leaf(0, 1),
        LayoutMode::leaf(LayoutDim::var(v0), d(1)),
    ]));
    assert_eq!(sym_zero_tail.cosize()?, d(0));
    assert_eq!(sym_zero_head.cosize()?, d(0));

    // Defect 2 regressions: negative/malformed LayoutDim, forged LayoutSwizzle, empty leaf-less Tuple, unchecked AxisPermutation:
    let neg_shape = ZirLayout::new(LayoutMode::leaf(LayoutDim::Static(Int::from(-4i64)), d(1)));
    assert!(matches!(
        neg_shape.validate(),
        Err(LayoutError::NegativeDimension { .. })
    ));
    assert!(matches!(
        certify_layout(&neg_shape, LayoutTransformKind::StorageLayout),
        Err(LayoutError::NegativeDimension { .. })
    ));
    let neg_stride = ZirLayout::new(LayoutMode::leaf(d(4), LayoutDim::Static(Int::from(-1i64))));
    assert!(matches!(
        neg_stride.validate(),
        Err(LayoutError::NegativeDimension { .. })
    ));
    let neg_off = ZirLayout::new(leaf(4, 1)).with_offset(LayoutDim::Static(Int::from(-2i64)));
    assert!(matches!(
        neg_off.validate(),
        Err(LayoutError::NegativeDimension { .. })
    ));

    let bad_sym_zero = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::Symbolic {
            coeff: Int::zero(),
            vars: vec![v0],
        },
        d(1),
    ));
    assert!(matches!(
        bad_sym_zero.validate(),
        Err(LayoutError::InvalidSpec { .. })
    ));
    let bad_sym_empty = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::Symbolic {
            coeff: Int::one(),
            vars: vec![],
        },
        d(1),
    ));
    assert!(matches!(
        bad_sym_empty.validate(),
        Err(LayoutError::InvalidSpec { .. })
    ));
    let bad_sym_unsorted = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::Symbolic {
            coeff: Int::one(),
            vars: vec![LayoutDimVar(2), LayoutDimVar(1)],
        },
        d(1),
    ));
    assert!(matches!(
        bad_sym_unsorted.validate(),
        Err(LayoutError::InvalidSpec { .. })
    ));

    // Empty leaf-less Tuple rejected by validate, certify_layout, coalesce, compose, complement, divide, blocked_product, remap_transpose:
    let empty_tup = ZirLayout::new(LayoutMode::tuple(vec![]));
    assert!(matches!(
        empty_tup.validate(),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        certify_layout(&empty_tup, LayoutTransformKind::StorageLayout),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        coalesce(&empty_tup),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        compose(&empty_tup, &plain),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        compose(&plain, &empty_tup),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        complement(&empty_tup, &d(4)),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        complement(&plain, &LayoutDim::Static(Int::from(-1i64))),
        Err(LayoutError::NegativeDimension { .. })
    ));
    assert!(matches!(
        logical_divide(&empty_tup, &plain),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        zipped_divide(&empty_tup, std::slice::from_ref(&plain)),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        blocked_product(&empty_tup, &plain),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        blocked_product(&plain, &empty_tup),
        Err(LayoutError::InvalidSpec { .. })
    ));
    assert!(matches!(
        remap_transpose(&empty_tup, &[]),
        Err(LayoutError::InvalidSpec { .. })
    ));

    // Swizzle `validate` bad spec/width + `apply_int` negative & >64-bit bounds:
    let bad_spec_sw = LayoutSwizzle {
        spec: Some(SwizzleSpec {
            bits: 0,
            base: 0,
            shift: 1,
            width_bits: 4,
        }),
        width_bits: 4,
        basis_masks: vec![1, 2, 4, 8],
        inverse_masks: vec![1, 2, 4, 8],
        is_identity: true,
    };
    assert!(matches!(
        bad_spec_sw.validate(),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    let bad_width_sw = LayoutSwizzle {
        spec: None,
        width_bits: 0,
        basis_masks: vec![],
        inverse_masks: vec![],
        is_identity: true,
    };
    assert!(matches!(
        bad_width_sw.validate(),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    let ok_sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    assert!(matches!(
        ok_sw.apply_int(&Int::from(-1i64)),
        Err(LayoutError::NegativeDimension { .. })
    ));
    assert!(matches!(
        ok_sw.apply_int(&Int::from(2u64).pow(70)),
        Err(LayoutError::InvalidSwizzle { .. })
    ));

    // Forged/tampered LayoutSwizzle rejected by validate() AND certify_layout():
    let mut forged_id = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    forged_id.is_identity = true;
    let forged_id_lay = plain.clone().with_swizzle(forged_id);
    assert!(matches!(
        forged_id_lay.validate(),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        certify_layout(&forged_id_lay, LayoutTransformKind::StorageLayout),
        Err(LayoutError::InvalidSwizzle { .. })
    ));

    let mut forged_inv = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    forged_inv.inverse_masks[0] ^= 0b1111;
    let forged_inv_lay = plain.clone().with_swizzle(forged_inv);
    assert!(matches!(
        forged_inv_lay.validate(),
        Err(LayoutError::InvalidSwizzle { .. })
    ));

    let mut forged_spec = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    forged_spec.basis_masks = vec![1, 2, 4, 8];
    forged_spec.inverse_masks = vec![1, 2, 4, 8];
    let forged_spec_lay = plain.clone().with_swizzle(forged_spec);
    assert!(matches!(
        forged_spec_lay.validate(),
        Err(LayoutError::InvalidSwizzle { .. })
    ));

    let forged_rank = LayoutSwizzle {
        spec: None,
        width_bits: 4,
        basis_masks: vec![0b0011, 0b0110, 0b0101, 0b1000],
        inverse_masks: vec![1, 2, 4, 8],
        is_identity: false,
    };
    let forged_rank_lay = plain.clone().with_swizzle(forged_rank);
    assert!(matches!(
        forged_rank_lay.validate(),
        Err(LayoutError::RankDeficientSwizzle { .. })
    ));

    // Unchecked AxisPermutation rejected BOTH with and without swizzle, and on rank mismatch:
    let rank4 = ZirLayout::row_major(&[d(2), d(2), d(2), d(2)], &[None, None, None, None])?;
    assert!(matches!(
        certify_layout(&rank4, LayoutTransformKind::AxisPermutation(vec![])),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    assert!(matches!(
        certify_layout(&rank4, LayoutTransformKind::AxisPermutation(vec![0])),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    let sw_rank4 = rank4.with_swizzle(LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?);
    assert!(matches!(
        certify_layout(
            &sw_rank4,
            LayoutTransformKind::AxisPermutation(vec![0, 0, 99])
        ),
        Err(LayoutError::InvalidPermutation { .. })
    ));
    Ok(())
}

#[test]
fn arbitrary_symbolic_stride_requires_a_nonzero_proof() -> TestRes {
    let var = LayoutDimVar(0);
    let layout = ZirLayout::new(LayoutMode::leaf(d(2), LayoutDim::var(var)));
    let mut env = empty_env();
    env.insert(var, Int::zero());
    assert!(verify_grid_injective(&layout, &env, 2).is_err());
    env.insert(var, Int::from(3));
    assert_eq!(
        verify_grid_injective(&layout, &env, 2)?,
        [Int::zero(), Int::from(3)]
    );
    assert!(matches!(
        certify_layout(&layout, LayoutTransformKind::StorageLayout),
        Err(LayoutError::NonInjectiveStride { .. })
    ));
    let correlated = ZirLayout::new(LayoutMode::leaf(LayoutDim::var(var), LayoutDim::var(var)));
    certify_layout(&correlated, LayoutTransformKind::StorageLayout)?;
    assert_eq!(verify_grid_injective(&correlated, &env, 3)?.len(), 3);
    env.insert(var, Int::zero());
    assert!(verify_grid_injective(&correlated, &env, 3)?.is_empty());
    Ok(())
}

#[test]
fn swizzle_accepts_unsigned_addresses() -> TestRes {
    let swizzle = LayoutSwizzle::from_gf2_masks(1, vec![1])?;
    for address in [1 << 63, u64::MAX] {
        assert_eq!(swizzle.apply_int(&Int::from(address))?, Int::from(address));
    }
    assert!(swizzle.apply_int(&Int::from(2).pow(64)).is_err());
    Ok(())
}

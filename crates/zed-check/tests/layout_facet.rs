//! Unit and integration tests for `zed_check::layout`:
//! `#hint layout(...)` prelude registration, `without layout` rejection,
//! flat axis permutations (NHWC/NCHW/row/col-major), hierarchical `(Shape, Stride)` +
//! GF(2) swizzles cross-checked with `zed-domains`, zero-copy remap transpose,
//! semantic-invariance / `is_affine` enforcement, and `O(|AST|)` AST bridge
//! (`R6-02a/layout-facet`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::layout::{
    E_LAYOUT_HINT_VIOLATION, E_LAYOUT_INVALID_AXIS, E_LAYOUT_INVALID_SPEC,
    E_LAYOUT_INVALID_SWIZZLE, E_LAYOUT_NON_AFFINE_PASS, E_LAYOUT_NON_INJECTIVE, LayoutDim,
    LayoutError, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout, check_ast_layouts,
    check_ffi_wire_layout_independent, check_flat_axis_layout, check_hierarchical_layout,
    check_layout_hint_registered, check_layout_without_rejected, check_linear_stride_pass_allowed,
    check_no_runtime_layout_branch, check_remap_transpose_zero_copy, check_standalone_layout,
    layout_error_to_diag, tensor_shape_to_layout_dims,
};
use zed_domains::shapes::{ShapeAxis, SizeExpr, SizeVarId, TensorShape};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetKind, FacetOrigin, FacetRegistry,
    FacetSet, FacetTarget, FiniteLattice, PrintedForm, TransferClass, TypeChangeKind,
};
use zed_zir::remap::ZirCatalogEntry;

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn prelude_hint_registration_without_rejection_and_guards() -> TestRes {
    let reg = FacetRegistry::with_prelude();
    let fid = check_layout_hint_registered(&reg, sp()).map_err(|d| format!("{d:?}"))?;
    let def = reg.get_by_id(fid).ok_or("missing layout def")?;
    assert_eq!(def.kind, FacetKind::Hint);
    assert!(!def.removable);
    assert!(!def.kind.enters_value_equality(false));

    // Attach `layout` to a FacetSet and verify `without layout` is normatively rejected:
    let mut fset = FacetSet::new();
    let arg = FacetArg::Str("nhwc".to_owned());
    fset.attach(
        &reg,
        FacetAttachment {
            facet_id: fid,
            arg: arg.clone(),
            origin: FacetOrigin::Written,
            site: None,
        },
        None,
    )?;
    check_layout_without_rejected(&reg, &mut fset, &arg, true, sp())
        .map_err(|d| format!("{d:?}"))?;

    // Empty registry fails registration and without checks:
    let empty_reg = FacetRegistry::empty();
    let err = check_layout_hint_registered(&empty_reg, sp())
        .err()
        .ok_or("expected missing layout error")?;
    assert_eq!(err.code.0, E_LAYOUT_HINT_VIOLATION);
    assert_eq!(
        check_layout_without_rejected(&empty_reg, &mut fset, &arg, true, sp())
            .err()
            .ok_or("expected missing layout err on without")?
            .code
            .0,
        E_LAYOUT_HINT_VIOLATION
    );

    // Removable/non-hint synthetic "layout" facet is rejected:
    let mut bad_reg = FacetRegistry::empty();
    let bad_def = FacetDef::new(FacetDefInput {
        name: "layout".to_owned(),
        kind: FacetKind::Semantic,
        transfer_class: TransferClass::Representation,
        lattice: FiniteLattice::trivial("top"),
        has_holds: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: true,
        repeatable: false,
    })?;
    bad_reg.register_facet(bad_def)?;
    let bad_err = check_layout_hint_registered(&bad_reg, sp())
        .err()
        .ok_or("expected non-hint rejection")?;
    assert_eq!(bad_err.code.0, E_LAYOUT_HINT_VIOLATION);

    // Semantic invariance & FFI wire-layout & linear-stride pass guards:
    check_no_runtime_layout_branch(false, sp()).map_err(|d| format!("{d:?}"))?;
    let br_err = check_no_runtime_layout_branch(true, sp())
        .err()
        .ok_or("expected runtime branch error")?;
    assert_eq!(br_err.code.0, E_LAYOUT_HINT_VIOLATION);

    check_ffi_wire_layout_independent(true, true, sp()).map_err(|d| format!("{d:?}"))?;
    let ffi_hint = check_ffi_wire_layout_independent(false, true, sp())
        .err()
        .ok_or("expected ffi hint error")?;
    assert_eq!(ffi_hint.code.0, E_LAYOUT_HINT_VIOLATION);
    let ffi_plain = check_ffi_wire_layout_independent(false, false, sp())
        .err()
        .ok_or("expected ffi plain error")?;
    assert_eq!(ffi_plain.code.0, E_LAYOUT_HINT_VIOLATION);

    let affine = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(16),
        LayoutDim::from_usize(1),
    ));
    check_linear_stride_pass_allowed(&affine, "simd_vectorize", sp())
        .map_err(|d| format!("{d:?}"))?;
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let non_affine = affine.with_swizzle(sw);
    let na_err = check_linear_stride_pass_allowed(&non_affine, "simd_vectorize", sp())
        .err()
        .ok_or("expected non-affine pass rejection")?;
    assert_eq!(na_err.code.0, E_LAYOUT_NON_AFFINE_PASS);
    Ok(())
}

#[test]
fn flat_axis_hierarchical_swizzle_and_remap_transpose_checking() -> TestRes {
    let mut int = Interner::new();
    let s_n = int.intern("n");
    let s_h = int.intern("h");
    let s_w = int.intern("w");
    let s_c = int.intern("c");
    let s_bad = int.intern("z");

    let shape = TensorShape::new(vec![
        ShapeAxis::named(s_n, SizeExpr::Wildcard(SizeVarId(0))),
        ShapeAxis::named(s_h, SizeExpr::from_usize(224)),
        ShapeAxis::named(s_w, SizeExpr::from_usize(224)),
        ShapeAxis::named(s_c, SizeExpr::from_usize(3)),
    ])?;

    let nhwc = check_flat_axis_layout(&shape, &[s_n, s_h, s_w, s_c], None, &int, sp())
        .map_err(|d| format!("{d:?}"))?;
    let nchw = check_flat_axis_layout(&shape, &[s_n, s_c, s_h, s_w], None, &int, sp())
        .map_err(|d| format!("{d:?}"))?;
    assert!(nhwc.is_affine);
    assert!(nchw.is_affine);
    assert_eq!(nhwc.facet_kind, FacetKind::Hint);
    assert!(!nhwc.enters_value_equality);
    assert_eq!(nhwc.cert.entry, ZirCatalogEntry::FullColumnRankAffine);
    assert_ne!(nhwc.layout.digest(), nchw.layout.digest());

    // Affine + monomial extent lowering:
    let k0 = SizeVarId(0);
    let affine_shape = TensorShape::new(vec![
        ShapeAxis::named(s_h, SizeExpr::var(k0).mul_expr(&SizeExpr::from_usize(2))),
        ShapeAxis::named(s_w, SizeExpr::var(k0).add_expr(&SizeExpr::from_usize(1))),
    ])?;
    let (ldims, _) =
        tensor_shape_to_layout_dims(&affine_shape, sp()).map_err(|d| format!("{d:?}"))?;
    assert_eq!(ldims.len(), 2);
    assert_ne!(ldims[0], ldims[1]);

    // Flat layout composed with Entry 10 GF(2) swizzle cross-checked via `zed-domains`:
    let sw6 = LayoutSwizzle::from_spec(SwizzleSpec::new(3, 0, 3, 6)?)?;
    let mat_shape = TensorShape::new(vec![
        ShapeAxis::named(s_h, SizeExpr::from_usize(8)),
        ShapeAxis::named(s_w, SizeExpr::from_usize(8)),
    ])?;
    let sw_info = check_flat_axis_layout(&mat_shape, &[s_h, s_w], Some(sw6.clone()), &int, sp())
        .map_err(|d| format!("{d:?}"))?;
    assert!(!sw_info.is_affine);
    assert_eq!(sw_info.cert.entry, ZirCatalogEntry::BitSwizzleAffine);
    assert!(!sw_info.cert.is_affine());

    // Hierarchical layout + zero-copy remap transpose:
    let hier = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::from_usize(1)),
        LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::from_usize(8)),
    ]))
    .with_swizzle(sw6);
    let h_info =
        check_hierarchical_layout(&mat_shape, &hier, sp()).map_err(|d| format!("{d:?}"))?;
    assert!(!h_info.is_affine);
    let tr_info = check_remap_transpose_zero_copy(&nhwc.layout, &[0, 3, 1, 2], sp())
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(tr_info.cert.entry, ZirCatalogEntry::TuplePermute);
    assert!(tr_info.is_affine);

    // Negative controls on flat, hierarchical, remap transpose, and 64-bit / tampered swizzles:
    assert_eq!(
        check_flat_axis_layout(&TensorShape::scalar(), &[s_n], None, &int, sp())
            .err()
            .ok_or("expected scalar flat err")?
            .code
            .0,
        E_LAYOUT_INVALID_SPEC
    );
    assert_eq!(
        check_hierarchical_layout(&TensorShape::scalar(), &hier, sp())
            .err()
            .ok_or("expected scalar hier err")?
            .code
            .0,
        E_LAYOUT_INVALID_SPEC
    );
    assert_eq!(
        check_remap_transpose_zero_copy(&nhwc.layout, &[0, 0, 1, 2], sp())
            .err()
            .ok_or("expected bad perm err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    let sw64 = LayoutSwizzle::from_spec(SwizzleSpec::new(4, 0, 4, 64)?)?;
    let sw64_lay = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(64),
        LayoutDim::from_usize(1),
    ))
    .with_swizzle(sw64);
    let sw64_info =
        check_hierarchical_layout(&mat_shape, &sw64_lay, sp()).map_err(|d| format!("{d:?}"))?;
    assert!(!sw64_info.is_affine);

    let mut fake_affine = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    fake_affine.is_identity = true;
    let fake_affine_lay = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(64),
        LayoutDim::from_usize(1),
    ))
    .with_swizzle(fake_affine);
    assert_eq!(
        check_hierarchical_layout(&mat_shape, &fake_affine_lay, sp())
            .err()
            .ok_or("expected is_affine divergence error")?
            .code
            .0,
        E_LAYOUT_INVALID_SWIZZLE
    );

    // Standalone layout helper emits StorageLayout cert (Entry 1/7/8/10), never fabricated TuplePermute:
    let st_info = check_standalone_layout(&hier, sp()).map_err(|d| format!("{d:?}"))?;
    assert_eq!(st_info.cert.entry, ZirCatalogEntry::BitSwizzleAffine);
    let plain_2d = ZirLayout::row_major(
        &[LayoutDim::from_usize(4), LayoutDim::from_usize(4)],
        &[None, None],
    )?;
    let st_plain = check_standalone_layout(&plain_2d, sp()).map_err(|d| format!("{d:?}"))?;
    assert_eq!(st_plain.cert.entry, ZirCatalogEntry::EuclideanPackUnpack);

    assert_eq!(
        tensor_shape_to_layout_dims(&TensorShape::scalar(), sp())
            .err()
            .ok_or("expected scalar err")?
            .code
            .0,
        E_LAYOUT_INVALID_SPEC
    );
    let nonlin_shape = TensorShape::new(vec![ShapeAxis::unnamed(
        SizeExpr::var(k0).mul_expr(&SizeExpr::var(SizeVarId(1))),
    )])?;
    assert_eq!(
        tensor_shape_to_layout_dims(&nonlin_shape, sp())
            .err()
            .ok_or("expected nonlin err")?
            .code
            .0,
        E_LAYOUT_INVALID_SPEC
    );
    let unnamed = TensorShape::new(vec![ShapeAxis::unnamed(SizeExpr::from_usize(4))])?;
    assert_eq!(
        check_flat_axis_layout(&unnamed, &[s_n], None, &int, sp())
            .err()
            .ok_or("expected unnamed err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    let dup_shape = TensorShape {
        axes: vec![
            ShapeAxis::named(s_h, SizeExpr::from_usize(4)),
            ShapeAxis::named(s_h, SizeExpr::from_usize(4)),
        ],
    };
    assert_eq!(
        check_flat_axis_layout(&dup_shape, &[s_h, s_h], None, &int, sp())
            .err()
            .ok_or("expected dup shape axis err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    assert_eq!(
        check_flat_axis_layout(&mat_shape, &[s_h, s_bad], None, &int, sp())
            .err()
            .ok_or("expected unknown axis err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    assert_eq!(
        check_flat_axis_layout(&mat_shape, &[s_h, s_h], None, &int, sp())
            .err()
            .ok_or("expected dup layout axis err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    assert_eq!(
        check_flat_axis_layout(&mat_shape, &[s_h], None, &int, sp())
            .err()
            .ok_or("expected missing axis err")?
            .code
            .0,
        E_LAYOUT_INVALID_AXIS
    );
    let wrong_size_hier = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(32),
        LayoutDim::from_usize(1),
    ));
    assert_eq!(
        check_hierarchical_layout(&mat_shape, &wrong_size_hier, sp())
            .err()
            .ok_or("expected size mismatch err")?
            .code
            .0,
        E_LAYOUT_INVALID_SPEC
    );

    // Tampered swizzle inverse fails `zed-domains::verify_gf2_inverse` cross-check:
    let mut bad_sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    bad_sw.inverse_masks[0] ^= 0b1111;
    let bad_sw_lay = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(64),
        LayoutDim::from_usize(1),
    ))
    .with_swizzle(bad_sw);
    assert_eq!(
        check_hierarchical_layout(&mat_shape, &bad_sw_lay, sp())
            .err()
            .ok_or("expected tampered inverse rejection")?
            .code
            .0,
        E_LAYOUT_NON_INJECTIVE
    );

    // Diagnostic code mapping across every LayoutError variant:
    assert_eq!(
        layout_error_to_diag(
            LayoutError::NegativeDimension {
                value: Int::from(-1i64)
            },
            sp()
        )
        .code
        .0,
        E_LAYOUT_INVALID_SPEC
    );
    assert_eq!(
        layout_error_to_diag(
            LayoutError::InvalidPermutation {
                reason: "x".to_owned()
            },
            sp()
        )
        .code
        .0,
        E_LAYOUT_INVALID_AXIS
    );
    assert_eq!(
        layout_error_to_diag(
            LayoutError::NonInjectiveStride {
                detail: "x".to_owned()
            },
            sp()
        )
        .code
        .0,
        E_LAYOUT_NON_INJECTIVE
    );
    assert_eq!(
        layout_error_to_diag(
            LayoutError::InvalidSwizzle {
                reason: "x".to_owned()
            },
            sp()
        )
        .code
        .0,
        E_LAYOUT_INVALID_SWIZZLE
    );
    assert_eq!(
        layout_error_to_diag(
            LayoutError::NonAffineComposition {
                reason: "x".to_owned()
            },
            sp()
        )
        .code
        .0,
        E_LAYOUT_NON_AFFINE_PASS
    );
    Ok(())
}

#[test]
fn ast_bridge_audits_valid_and_invalid_layout_facets_and_runtime_reads() -> TestRes {
    let mut int = Interner::new();
    let src = r#"
type Nhwc = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, h, w, c);
type Nchw = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, c, h, w);
type SwMat = [f32; r: 8, c: 8] with layout(r, c, swizzle(3, 0, 3, 6));
type SwOnly = [f32; 8, 8] with layout(swizzle(3, 0, 3));
type Hier = [f32; 8, 8] with layout(((2, 4, 8), (1, 2, 8)));
type HierSw = [f32; 8, 8] with layout(((8, 8), (1, 8)), swizzle(3, 0, 3, 6));
type HierOnDyn = [f32] with layout(((4, 4), (1, 4)));
type BadEmpty = [f32; r: 4, c: 4] with layout();
type BadMissingArg = [f32; r: 4, c: 4] with layout(a:);
type BadExpr = [f32; r: 4, c: 4] with layout(1 + 2);
type BadDupSw = [f32; r: 8, c: 8] with layout(r, c, swizzle(2, 0, 2, 4), swizzle(2, 0, 2, 4));
type BadTwoHier = [f32; 4, 4] with layout(((2, 2), (1, 2)), ((2, 2), (1, 2)));
type BadMix = [f32; r: 4, c: 4] with layout(r, ((4, 4), (1, 4)));
type BadCall = [f32; r: 4, c: 4] with layout(bogus(1, 2, 3));
type BadSwCallee = [f32; r: 8, c: 8] with layout((1 + 2)(1, 2, 3));
type BadSwArity = [f32; r: 8, c: 8] with layout(swizzle(1, 2));
type BadSwArg = [f32; r: 8, c: 8] with layout(swizzle(-1, 0, 2));
type BadSwInvalid = [f32; r: 8, c: 8] with layout(swizzle(3, 0, 2, 6));
type BadHierArity = [f32; 4, 4] with layout(((2, 2), (1, 2, 4)));
type BadHierShape = [f32; 4, 4] with layout((("x", 2), (1, 2)));
type BadHierStride = [f32; 4, 4] with layout(((2, 2), ("x", 2)));
type BadHierNeg = [f32; 4, 4] with layout(((-2, 2), (1, 2)));
type BadHierNegStride = [f32; 4, 4] with layout(((2, 2), (1, -2)));
type BadDynAxis = [f32] with layout(r, c);
type BadShapeDim = [f32; -2] with layout(((2, 1), (1, 2)));
type OtherFacet = [f32; 4] with units("m");
type Composed = List([f32; 2]) & (![f32; 2]) | ([f32; 2] \ [f32; 2]);
type Rec = { v: ([f32; 2], #ok([f32; 2])) };
type ArrFn = (x: [f32; 2]) -> [f32; 2];

struct Base { a: int }
struct Sub {
    import Base([f32; 2]),
    w: [f32; 2] = 0,
}
sig_x: [f32; 2];
top_b: [f32; 2] = 1;
top_arr[i in 0..<2] = i;
out_p[0] <- 1;
(1);

Vec.run(x: [f32; r: 4, c: 4] with layout(c, r) = 0) -> [f32; 2] = {
    inner(y: [f32; 2]) -> [f32; 2] = y;
    a: [f32; 2] = if true { -x + x.len() } else { x[0] };
    x*.touch(1);
    bad_read = x::layout;
    bad_expr_facet = x with layout();
    bad_expr_dup = x with layout(r, r);
    bad_expr_overlap = x with layout(((4, 4), (1, 2)));
    good_expr_hier = x with layout(((4, 4), (1, 4)));
    good_expr_sw = x with layout(swizzle(2, 0, 2, 4));
    good_expr_axes = x with layout(r, c);
    good_expr_facet = x with layout(r, c, swizzle(2, 0, 2, 4));
    b = (x.f, x?.f, x::len, x ~op~ 1, 0..<3, [1, 2], { k: 1 }, {}, { 1 }, { 1 -> 2 });
    c = "s=${1}" with tag(1);
    d = (x is [f32; 2]);
    e = (z: [f32; 2]) -> z;
    f = (1 else #err -> 0);
    g = match 1 { k where k > 0 -> k, _ -> 0 };
    h = x with { a = 1 };
    p = for i in 0..<2 where i > 0 { i };
    q = loop {
        initial s: [f32; 2] = 0;
        initial k = 0;
        local_a[i in 0..<2] = i;
        p_out[0] <- 1;
        while false;
        until true;
        break;
    };
    return a;
} test {
    1 -> 1,
}
"#;
    let parsed = parse_module(FileId(1), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_ast_layouts(&parsed.arena, &parsed.top_decls, &int);
    // 12 valid sites: Nhwc, Nchw, SwMat, SwOnly, Hier, HierSw, HierOnDyn, Vec.run param `x`,
    // plus expression-level `good_expr_hier`, `good_expr_sw`, `good_expr_axes`, and `good_expr_facet`:
    assert_eq!(
        rep.layouts.len(),
        12,
        "valid layouts: {:?}",
        rep.layouts.len()
    );
    // Standalone Hierarchical / SwizzleOnly / expression AxisOrder MUST NEVER fabricate Entry 2 TuplePermute:
    assert!(
        rep.layouts
            .iter()
            .all(|s| s.info.cert.entry != ZirCatalogEntry::TuplePermute),
        "standalone/expression layouts must not emit TuplePermute"
    );
    // Expression `x with layout(r, c, swizzle(2, 0, 2, 4))` MUST appear with `is_affine == false`:
    let non_affine_count = rep.layouts.iter().filter(|s| !s.info.is_affine).count();
    assert_eq!(
        non_affine_count, 5,
        "SwMat, SwOnly, HierSw, good_expr_sw, good_expr_facet"
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_NON_INJECTIVE),
        "overlapping expression layout must emit E_LAYOUT_NON_INJECTIVE"
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_HINT_VIOLATION),
        "x::layout must emit E_LAYOUT_HINT_VIOLATION"
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_INVALID_AXIS),
        "1 + 2 must emit E_LAYOUT_INVALID_AXIS"
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_INVALID_SWIZZLE),
        "swizzle errors must emit E_LAYOUT_INVALID_SWIZZLE"
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_INVALID_SPEC),
        "malformed layout specs must emit E_LAYOUT_INVALID_SPEC"
    );
    assert!(
        rep.diagnostics.len() >= 15,
        "expected >= 15 negative diagnostics, got {}",
        rep.diagnostics.len()
    );
    Ok(())
}

#[test]
fn ast_bridge_blocks_runtime_layout_reads_across_all_ast_positions() -> TestRes {
    let mut int = Interner::new();
    let src = r#"
@unit_tag(x::layout);
type RangeRead = int[0..<x::layout];
type ShapeRead = [f64; x::layout];
type BoundRead = T for T in int[0..<x::layout];
type ArrowUpperRead = int[0..<1] .. int[0..<x::layout] -> int;
top_idx[i in 0..<x::layout] = i with top_idx[x::layout] = x::layout;
top_push[x::layout] <- 1;

@ensure(x::layout > 0)
run_escapes(x: [f64; 4]) -> int = {
    q = loop {
        initial a[x::layout] = 0;
        initial w::frames[x::layout].p = 0;
        local_idx[i in 0..<x::layout] = i with local_idx[x::layout] = 0;
        local_push[x::layout] <- 1;
        break;
    };
    0
};
"#;
    let parsed = parse_module(FileId(2), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "escape regression parse errors: {:?}",
        parsed.errors
    );
    let rep = check_ast_layouts(&parsed.arena, &parsed.top_decls, &int);
    let hint_diags = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.0 == E_LAYOUT_HINT_VIOLATION)
        .count();
    // 15 distinct `x::layout` reads across UnitAnnot, Type::Range, ShapeDim, TypeBound,
    // arrow_domain_upper, Decl::IndexedDef (iter + boundary key + boundary val), Decl::Push,
    // Decl::Annotated, Stmt::Initial (Indexed + FrameBoundary), Stmt::IndexedDef (iter + boundary key),
    // and Stmt::Push:
    assert_eq!(
        hint_diags, 15,
        "every runtime `::layout` read across all AST positions must emit E_LAYOUT_HINT_VIOLATION: {:?}",
        rep.diagnostics
    );
    Ok(())
}

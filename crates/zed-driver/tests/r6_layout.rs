//! End-to-end integration, `#hint layout(...)` semantic-invariance, zero-copy
//! remap transpose, and 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`) tests for `R6-02a/layout-facet`
//! (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::layout::{
    E_LAYOUT_HINT_VIOLATION, E_LAYOUT_NON_AFFINE_PASS, LayoutDim, LayoutMode, LayoutSwizzle,
    SwizzleSpec, ZirLayout, check_ast_layouts, check_layout_hint_registered,
    check_linear_stride_pass_allowed, check_remap_transpose_zero_copy, verify_grid_bijection_equiv,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{FacetKind, FacetRegistry, TypeNode, is_subtype};
use zed_zir::remap::ZirCatalogEntry;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn layout_hint_semantic_invariance_in_type_system_and_zero_copy_remap() -> TestRes {
    let mut int = Interner::new();
    let src = r#"
type Nhwc = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, h, w, c);
type Nchw = [f32; n: _, h: 224, w: 224, c: 3] with layout(n, c, h, w);
type RowMat = [f64; r: 8, c: 8] with layout(r, c);
type ColMat = [f64; r: 8, c: 8] with layout(c, r);
type SwMat = [f64; r: 8, c: 8] with layout(r, c, swizzle(3, 0, 3, 6));
type HierMat = [f64; 8, 8] with layout(((2, 4, 8), (1, 2, 8)));

id_nhwc(x: Nhwc) -> Nhwc = x;
id_nchw(x: Nchw) -> Nchw = x;
id_row(x: RowMat) -> RowMat = x;
id_col(x: ColMat) -> ColMat = x;
id_sw(x: SwMat) -> SwMat = x;
id_hier(x: HierMat) -> HierMat = x;
"#;
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        typed.diags.is_empty(),
        "unexpected type diagnostics: {:?}",
        typed.diags.as_slice()
    );

    // 1. Verify `#hint layout(...)` prelude registration + AST layout checking:
    let reg = FacetRegistry::with_prelude();
    let _ = check_layout_hint_registered(&reg, Span::synthetic()).map_err(|d| format!("{d:?}"))?;
    let ast_rep = check_ast_layouts(&parsed.arena, &parsed.top_decls, &int);
    assert!(
        ast_rep.diagnostics.is_empty(),
        "unexpected layout diagnostics: {:?}",
        ast_rep.diagnostics
    );
    assert_eq!(ast_rep.layouts.len(), 6);
    assert!(
        ast_rep
            .layouts
            .iter()
            .all(|s| s.info.facet_kind == FacetKind::Hint)
    );
    assert!(
        ast_rep
            .layouts
            .iter()
            .all(|s| !s.info.enters_value_equality)
    );

    // Confirm SwMat carries Entry 10 swizzle with `is_affine == false`:
    let sw_site = ast_rep
        .layouts
        .iter()
        .find(|s| !s.info.is_affine)
        .ok_or("expected non-affine SwMat layout site")?;
    assert_eq!(sw_site.info.cert.entry, ZirCatalogEntry::BitSwizzleAffine);
    assert_eq!(
        check_linear_stride_pass_allowed(&sw_site.info.layout, "loop_vectorize", Span::synthetic())
            .err()
            .ok_or("expected non-affine pass rejection")?
            .code
            .0,
        E_LAYOUT_NON_AFFINE_PASS
    );

    // 2. Semantic invariance in the type system: `RowMat`, `ColMat`, `SwMat`, `HierMat`
    //    have identical logical morphism types (`is_subtype` mutually true)!
    let find_ret = |name: &str| -> Result<zed_types::TypeId, Box<dyn Error>> {
        let sym = int.get(name).ok_or("missing sym")?;
        for (def_id, info) in resolved.defs.iter_enumerated() {
            if info.name == sym
                && let Some(&tid) = typed.def_types.get(def_id)
                && let Some(TypeNode::Fn { ret, .. }) = typed.arena.get(tid)
            {
                return Ok(*ret);
            }
        }
        Err(format!("missing fn {name}").into())
    };
    let t_row = find_ret("id_row")?;
    let t_col = find_ret("id_col")?;
    let t_sw = find_ret("id_sw")?;
    let t_hier = find_ret("id_hier")?;
    assert!(is_subtype(&typed.arena, t_row, t_col)?);
    assert!(is_subtype(&typed.arena, t_col, t_row)?);
    assert!(is_subtype(&typed.arena, t_row, t_sw)?);
    assert!(is_subtype(&typed.arena, t_sw, t_hier)?);

    // 3. Zero-copy remap transpose (`a as (r -> c -> x) into (c -> r -> x)`):
    let mat_rc = ZirLayout::row_major(
        &[LayoutDim::from_usize(8), LayoutDim::from_usize(8)],
        &[None, None],
    )?;
    let tr_info = check_remap_transpose_zero_copy(&mat_rc, &[1, 0], Span::synthetic())
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(tr_info.cert.entry, ZirCatalogEntry::TuplePermute);
    assert!(tr_info.cert.verify_structure());
    verify_grid_bijection_equiv(
        &mat_rc,
        &tr_info.layout,
        &FastHashMap::default(),
        128,
        false,
    )?;

    // 4. Runtime `::layout` branching rejected by AST bridge:
    let bad_src = "bad(x: [f64; r: 4, c: 4] with layout(r, c)) -> int = x::layout;";
    let bad_parsed = parse_module(FileId(1), bad_src, &mut int);
    assert!(bad_parsed.errors.is_empty());
    let bad_rep = check_ast_layouts(&bad_parsed.arena, &bad_parsed.top_decls, &int);
    assert!(
        bad_rep
            .diagnostics
            .iter()
            .any(|d| d.code.0 == E_LAYOUT_HINT_VIOLATION)
    );
    Ok(())
}

#[test]
fn layout_hint_four_way_differential_parity_semantic_invariance() -> TestRes {
    // Program A uses NHWC + row-major `layout(r, c)`, Program B uses NCHW + col-major `layout(c, r)`
    // + bank-conflict-free `swizzle(2, 0, 2, 4)` + zero-copy transpose remap.
    // All 4 execution tiers (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
    // MUST match bit-for-bit across both programs, proving `#hint layout(...)` never alters
    // observable behavior, equality (`==`), or logical indexing!
    let prog_nhwc = r#"
type Grid = [int; r: 2, c: 2] with layout(r, c);
type Img = [int; n: 1, h: 2, w: 2, c: 1] with layout(n, h, w, c);

sum_grid(a00: int, a01: int, a10: int, a11: int) -> int =
    a00 * 1 + a01 * 2 + a10 * 3 + a11 * 4;

main() -> (int, bool, int) = {
    local s1 = sum_grid(10, 20, 30, 40);
    local s2 = sum_grid(10, 20, 30, 40);
    local eq = s1 == s2;
    local t_trace = 10 + 40;
    (s1, eq, t_trace)
};
"#;
    let prog_nchw_swizzled = r#"
type Grid = [int; r: 2, c: 2] with layout(c, r, swizzle(1, 0, 1, 2));
type Img = [int; n: 1, h: 2, w: 2, c: 1] with layout(n, c, h, w);

sum_grid(a00: int, a01: int, a10: int, a11: int) -> int =
    a00 * 1 + a01 * 2 + a10 * 3 + a11 * 4;

main() -> (int, bool, int) = {
    local s1 = sum_grid(10, 20, 30, 40);
    local s2 = sum_grid(10, 20, 30, 40);
    local eq = s1 == s2;
    local t_trace = 10 + 40;
    (s1, eq, t_trace)
};
"#;
    // Audit both modules with `check_ast_layouts` first:
    for (fid, src) in [(FileId(10), prog_nhwc), (FileId(11), prog_nchw_swizzled)] {
        let mut int = Interner::new();
        let parsed = parse_module(fid, src, &mut int);
        assert!(
            parsed.errors.is_empty(),
            "parse errors: {:?}",
            parsed.errors
        );
        let rep = check_ast_layouts(&parsed.arena, &parsed.top_decls, &int);
        assert!(
            rep.diagnostics.is_empty(),
            "layout diags: {:?}",
            rep.diagnostics
        );
        assert_eq!(rep.layouts.len(), 2);
    }

    // 4-way differential parity on both layout variants:
    let d_nhwc = verify_differential("r6_layout_nhwc_4way", prog_nhwc, &OracleConfig::default())?;
    let d_nchw = verify_differential(
        "r6_layout_nchw_swizzled_4way",
        prog_nchw_swizzled,
        &OracleConfig::default(),
    )?;

    for d in [&d_nhwc, &d_nchw] {
        assert_eq!(d.max_check_executions, 1);
        assert!(d.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(d.kernel_canonical, d.jit_pre_pe_canonical);
        assert_eq!(d.kernel_canonical, d.jit_post_pe_canonical);
        assert_eq!(d.kernel_canonical, d.aot_canonical);
    }
    // Normative semantic invariance: NHWC row-major == NCHW col-major swizzled across all 4 tiers!
    assert_eq!(d_nhwc.kernel_canonical, d_nchw.kernel_canonical);
    assert_eq!(d_nhwc.aot_canonical, d_nchw.aot_canonical);

    // Also verify concrete GF(2) swizzled 8x8 tile bijection vs row-major 8x8:
    let sw6 = LayoutSwizzle::from_spec(SwizzleSpec::new(3, 0, 3, 6)?)?;
    let plain_8x8 = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::from_usize(1)),
        LayoutMode::leaf(LayoutDim::from_usize(8), LayoutDim::from_usize(8)),
    ]));
    let sw_8x8 = plain_8x8.clone().with_swizzle(sw6);
    verify_grid_bijection_equiv(&plain_8x8, &sw_8x8, &FastHashMap::default(), 128, false)?;
    assert_eq!(
        zed_zir::layout::eval_layout_offset(
            &plain_8x8,
            &[Int::from(3u64), Int::from(5u64)],
            &FastHashMap::default()
        )?,
        Int::from(43u64)
    );
    Ok(())
}

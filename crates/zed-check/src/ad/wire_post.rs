//! Post-effect, physical-unit, affine-delta, tensor-shape, and linalg layout
//! harvest passes executed during `facet_wire::check_typed_unit_facets`
//! (`R6-02a` & `R6-02b`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{SizeExpr, TensorShape};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, TypeId as AstTypeId};
use zed_zir::ZirLayout;

use crate::env::TypedUnit;
use crate::layout::AstLayoutCheckReport;
use crate::linalg::AstLinalgCheckReport;
use crate::unit_check::{
    NumericKind, QuantityType, UnitCheckEnv, UnitOrigin, extract_single_str_arg,
};

use super::units::{JvpUnitMode, check_jvp_shapes, check_jvp_units};
use super::wire::{AdCallPlan, AdInvokeMode, AdSurfaceKind, AdTarget, LinalgCallSite};
use super::{AdShape, E_AD_IMPURE_CALLEE};

/// Records static `(m, k, n)` dimensions from [`AstLinalgCheckReport`] onto
/// `typed.linalg_ad.linalg_call_sites` for specialized `TiledGemm` lowering.
pub(crate) fn harvest_linalg_shapes(
    ast: &AstArena,
    report: &AstLinalgCheckReport,
    interner: &Interner,
    typed: &mut TypedUnit,
) {
    for &eid in report.dispatch_plans.keys() {
        let Some(Expr::Call { callee, args }) = ast.expr(eid) else {
            continue;
        };
        let is_matmul = matches!(
            ast.expr(*callee),
            Some(Expr::Name(s)) if interner.resolve(*s) == Some("matmul")
        );
        if !is_matmul || args.len() != 2 {
            continue;
        }
        let (Some(a_eid), Some(b_eid)) = (args[0].value, args[1].value) else {
            continue;
        };
        let (Some(at), Some(bt)) = (report.expr_types.get(&a_eid), report.expr_types.get(&b_eid))
        else {
            continue;
        };
        let (Some((m, k)), Some((bk, n))) = (
            static_2d_dims(&at.tensor.shape),
            static_2d_dims(&bt.tensor.shape),
        ) else {
            continue;
        };
        if k == bk {
            typed.linalg_ad.linalg_call_sites.insert(
                eid,
                LinalgCallSite {
                    m: Some(m),
                    k: Some(k),
                    n: Some(n),
                    layout: None,
                },
            );
        }
    }
}

fn static_2d_dims(shape: &TensorShape) -> Option<(usize, usize)> {
    if shape.rank() != 2 {
        return None;
    }
    let d0 = size_expr_const(&shape.axes[0].extent)?;
    let d1 = size_expr_const(&shape.axes[1].extent)?;
    Some((d0, d1))
}

fn size_expr_const(expr: &SizeExpr) -> Option<usize> {
    let i = expr.as_const()?;
    usize::try_from(i.to_i64()?).ok()
}

/// Attaches verified [`ZirLayout`] (including GF(2) XOR swizzles) from
/// [`AstLayoutCheckReport`] to `matmul` call sites on `typed.linalg_ad.linalg_call_sites`.
pub(crate) fn harvest_linalg_layouts(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    report: &AstLayoutCheckReport,
    interner: &Interner,
    typed: &mut TypedUnit,
) {
    if report.layouts.is_empty() {
        return;
    }
    let mut by_span: FastHashMap<Span, ZirLayout> = FastHashMap::default();
    for site in &report.layouts {
        by_span.insert(site.span, site.info.layout.clone());
    }
    let def_layouts = collect_def_layouts(ast, top_decls, resolved, &by_span);
    let param_map = index_decl_param_types(ast, top_decls, resolved);
    for i in 0..ast.expr_count() {
        let eid = ExprId(i as u32);
        let Some(Expr::Call { callee, args }) = ast.expr(eid) else {
            continue;
        };
        let is_matmul = matches!(
            ast.expr(*callee),
            Some(Expr::Name(s)) if interner.resolve(*s) == Some("matmul")
        );
        if !is_matmul || args.len() != 2 {
            continue;
        }
        let (Some(a_eid), Some(b_eid)) = (args[0].value, args[1].value) else {
            continue;
        };
        let a_lay = find_expr_layout(ast, resolved, a_eid, &by_span, &def_layouts);
        let b_lay = find_expr_layout(ast, resolved, b_eid, &by_span, &def_layouts);
        if let Some(lay) = a_lay {
            let a_dims = layout_2d_dims(&lay);
            let b_dims = b_lay.as_ref().and_then(layout_2d_dims).or_else(|| {
                let sh = extract_expr_shape(ast, resolved, &param_map, interner, b_eid)?;
                (sh.dims.len() == 2).then_some((sh.dims[0], sh.dims[1]))
            });
            let entry = typed
                .linalg_ad
                .linalg_call_sites
                .entry(eid)
                .or_insert(LinalgCallSite {
                    m: None,
                    k: None,
                    n: None,
                    layout: None,
                });
            if entry.m.is_none()
                && let Some((m, k)) = a_dims
            {
                entry.m = Some(m);
                entry.k = Some(k);
            }
            if entry.n.is_none()
                && let Some((_, n)) = b_dims
            {
                entry.n = Some(n);
            }
            entry.layout = Some(lay);
        }
    }
}

fn layout_2d_dims(layout: &ZirLayout) -> Option<(usize, usize)> {
    let leaves = zed_zir::flatten_leaves(&layout.mode);
    if leaves.len() != 2 {
        return None;
    }
    let d0 = leaves[0]
        .shape
        .as_static()
        .and_then(|v| usize::try_from(v.to_i64()?).ok())?;
    let d1 = leaves[1]
        .shape
        .as_static()
        .and_then(|v| usize::try_from(v.to_i64()?).ok())?;
    Some((d0, d1))
}

fn collect_def_layouts(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    by_span: &FastHashMap<Span, ZirLayout>,
) -> FastHashMap<DefId, ZirLayout> {
    let mut map = FastHashMap::default();
    let mut binder_idx: FastHashMap<(SymId, Span), DefId> = FastHashMap::default();
    for (did, info) in resolved.defs.iter_enumerated() {
        binder_idx.insert((info.name, info.span), did);
    }
    let mut alias_layouts: FastHashMap<SymId, ZirLayout> = FastHashMap::default();
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::TypeAlias { name, ty, .. }) = ast.decl(did)
            && let Some(lay) = find_type_layout(ast, *ty, by_span, &alias_layouts)
        {
            alias_layouts.insert(*name, lay);
        }
    }
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { params, .. } | Decl::Method { params, .. }) = ast.decl(did) {
            for p in params {
                if let Some(ty_id) = p.ty
                    && let Some(lay) = find_type_layout(ast, ty_id, by_span, &alias_layouts)
                    && let Some(&p_def) = binder_idx.get(&(p.name, p.span))
                {
                    map.insert(p_def, lay);
                }
            }
        }
    }
    map
}

fn find_type_layout(
    ast: &AstArena,
    tid: AstTypeId,
    by_span: &FastHashMap<Span, ZirLayout>,
    alias_layouts: &FastHashMap<SymId, ZirLayout>,
) -> Option<ZirLayout> {
    for f in ast.type_facets(tid).unwrap_or_default() {
        if let Some(lay) = by_span.get(&f.span) {
            return Some(lay.clone());
        }
    }
    if let Some(zed_syntax::ast::Type::Name(path)) = ast.ty(tid)
        && let [sym] = path.as_slice()
        && let Some(lay) = alias_layouts.get(sym)
    {
        return Some(lay.clone());
    }
    None
}

fn find_expr_layout(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    eid: ExprId,
    by_span: &FastHashMap<Span, ZirLayout>,
    def_layouts: &FastHashMap<DefId, ZirLayout>,
) -> Option<ZirLayout> {
    if let Some(sp) = ast.expr_span(eid)
        && let Some(lay) = by_span.get(&sp)
    {
        return Some(lay.clone());
    }
    if let Some(Expr::WithFacet { base, .. }) = ast.expr(eid)
        && let Some(lay) = find_expr_layout(ast, resolved, *base, by_span, def_layouts)
    {
        return Some(lay);
    }
    if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid) {
        return def_layouts.get(def_id).cloned();
    }
    None
}

/// Runs post-effect (`E_AD_IMPURE_CALLEE`), physical-unit & affine-delta
/// (`E_AD_UNIT_MISMATCH`), and tensor-shape (`E_AD_SHAPE_MISMATCH`) checks over
/// every recorded [`AdCallPlan`] in `typed`.
pub(crate) fn check_unit_ad_post_facets(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    mut unit_env: Option<&mut UnitCheckEnv>,
    interner: &mut Interner,
) {
    if typed.linalg_ad.ad_calls.is_empty() {
        return;
    }
    let not_diff_sym = interner.intern("notDifferentiable");
    typed.linalg_ad.not_diff_sym = Some(not_diff_sym);
    let plans: Vec<AdCallPlan> = typed.linalg_ad.ad_calls.values().cloned().collect();
    let param_map = index_decl_param_types(ast, top_decls, resolved);
    let mut new_diags: Vec<DiagDoc> = Vec::new();
    for plan in &plans {
        if let AdTarget::TopFunc(def_id) = plan.target {
            let eff = typed.effects.def_effects(def_id);
            if eff.reads_external || eff.writes_external {
                new_diags.push(DiagDoc::error(
                    E_AD_IMPURE_CALLEE,
                    plan.span,
                    format!(
                        "cannot apply `{}` to effectful function (readsExternal={}, writesExternal={})",
                        plan.kind.name(),
                        eff.reads_external,
                        eff.writes_external
                    ),
                ));
            }
        }
        if matches!(plan.kind, AdSurfaceKind::Jvp | AdSurfaceKind::Hvp)
            && plan.mode == AdInvokeMode::Applied
        {
            check_plan_units_and_shapes(
                ast,
                resolved,
                &param_map,
                unit_env.as_deref_mut(),
                interner,
                plan,
                &mut new_diags,
            );
        }
    }
    for d in new_diags {
        typed.diags.push(d);
    }
}

struct DeclParamTypes {
    params: Vec<Option<AstTypeId>>,
    ret: Option<AstTypeId>,
}

fn index_decl_param_types(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> FastHashMap<DefId, DeclParamTypes> {
    let mut map = FastHashMap::default();
    let mut binder_idx: FastHashMap<(SymId, Span), DefId> = FastHashMap::default();
    for (did, info) in resolved.defs.iter_enumerated() {
        binder_idx.insert((info.name, info.span), did);
    }
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { params, ret_ty, .. }) = ast.decl(did) {
            if let Some(fdef) = resolved.decl_def(did) {
                map.insert(
                    fdef,
                    DeclParamTypes {
                        params: params.iter().map(|p| p.ty).collect(),
                        ret: *ret_ty,
                    },
                );
            }
            for p in params {
                if let Some(&pdef) = binder_idx.get(&(p.name, p.span)) {
                    map.insert(
                        pdef,
                        DeclParamTypes {
                            params: Vec::new(),
                            ret: p.ty,
                        },
                    );
                }
            }
        }
    }
    map
}

fn check_plan_units_and_shapes(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    param_map: &FastHashMap<DefId, DeclParamTypes>,
    unit_env: Option<&mut UnitCheckEnv>,
    interner: &mut Interner,
    plan: &AdCallPlan,
    diags: &mut Vec<DiagDoc>,
) {
    let m = plan.param_tys.len();
    if plan.arg_exprs.len() != 2 * m {
        return;
    }
    let prim_exprs = &plan.arg_exprs[..m];
    let tan_exprs = &plan.arg_exprs[m..];
    if let Some(uenv) = unit_env {
        let mut p_units = Vec::with_capacity(m);
        let mut t_units = Vec::with_capacity(m);
        let target_params = match plan.target {
            AdTarget::TopFunc(fdef) => param_map.get(&fdef).map(|d| d.params.as_slice()),
            _ => None,
        };
        for (i, (&pe, &te)) in prim_exprs.iter().zip(tan_exprs.iter()).enumerate() {
            let p_q =
                extract_expr_qty(ast, resolved, param_map, uenv, interner, pe).or_else(|| {
                    target_params
                        .and_then(|ps| ps.get(i).copied().flatten())
                        .and_then(|tid| extract_type_qty(ast, uenv, interner, tid))
                });
            p_units.push(p_q);
            t_units.push(extract_expr_qty(
                ast, resolved, param_map, uenv, interner, te,
            ));
        }
        let ret_u = match plan.target {
            AdTarget::TopFunc(fdef) => param_map
                .get(&fdef)
                .and_then(|d| d.ret)
                .and_then(|tid| extract_type_qty(ast, uenv, interner, tid)),
            _ => None,
        };
        if let Err(diag) = check_jvp_units(
            uenv,
            interner,
            JvpUnitMode::StrictSameUnit,
            &p_units,
            &t_units,
            ret_u.as_ref(),
            plan.span,
        ) {
            diags.push(*diag);
        }
    }
    let mut p_shapes = Vec::with_capacity(m);
    let mut t_shapes = Vec::with_capacity(m);
    for (&pe, &te) in prim_exprs.iter().zip(tan_exprs.iter()) {
        p_shapes.push(extract_expr_shape(ast, resolved, param_map, interner, pe));
        t_shapes.push(extract_expr_shape(ast, resolved, param_map, interner, te));
    }
    if let Err(diag) = check_jvp_shapes(&p_shapes, &t_shapes, None, plan.span) {
        diags.push(*diag);
    }
}

fn extract_type_qty(
    ast: &AstArena,
    uenv: &mut UnitCheckEnv,
    interner: &mut Interner,
    tid: AstTypeId,
) -> Option<QuantityType> {
    let facets = ast.type_facets(tid)?;
    for f in facets {
        if matches!(interner.resolve(f.facet), Some("units" | "assumedUnits"))
            && let Some(text) = extract_single_str_arg(ast, &f.args, interner)
            && let Ok(unit) = uenv.resolve_unit_text(&text, interner, f.span)
        {
            return Some(QuantityType::strict(
                NumericKind::F64,
                unit,
                UnitOrigin::Written,
            ));
        }
    }
    None
}

fn extract_expr_qty(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    param_map: &FastHashMap<DefId, DeclParamTypes>,
    uenv: &mut UnitCheckEnv,
    interner: &mut Interner,
    eid: ExprId,
) -> Option<QuantityType> {
    if let Some(Expr::WithFacet { facet, args, .. }) = ast.expr(eid)
        && matches!(interner.resolve(*facet), Some("units" | "assumedUnits"))
        && let Some(text) = extract_single_str_arg(ast, args, interner)
        && let Ok(unit) = uenv.resolve_unit_text(&text, interner, Span::synthetic())
    {
        return Some(QuantityType::strict(
            NumericKind::F64,
            unit,
            UnitOrigin::Written,
        ));
    }
    if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
        && let Some(tid) = param_map.get(def_id).and_then(|d| d.ret)
    {
        return extract_type_qty(ast, uenv, interner, tid);
    }
    None
}

fn extract_expr_shape(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    param_map: &FastHashMap<DefId, DeclParamTypes>,
    interner: &Interner,
    eid: ExprId,
) -> Option<AdShape> {
    if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
        && let Some(tid) = param_map.get(def_id).and_then(|d| d.ret)
        && let Some(dims) = ast.array_type_dims(tid)
    {
        let mut out = Vec::with_capacity(dims.len());
        for d in dims {
            if let Some(ext) = d.extent
                && let Some(Expr::Int(sym)) = ast.expr(ext)
                && let Ok(n) = interner.resolve(*sym)?.replace('_', "").parse::<usize>()
            {
                out.push(n);
            } else {
                return None;
            }
        }
        return Some(AdShape::new(out));
    }
    if let Some(Expr::Array(elems)) = ast.expr(eid) {
        return Some(AdShape::new(vec![elems.len()]));
    }
    None
}

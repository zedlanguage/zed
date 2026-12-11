//! Elaboration tagging for prelude linear-algebra operations (`R6-02a/linalg-lower`)
//! and static-shape / GF(2)-swizzled `TiledGemm` call-site specialization.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, ParamSpec, RegionKind, ZirLinalgOp, ZirLinalgTag,
    ZirStructuredKind,
};

use crate::elab::lower_expr_step::ZirLowerer;

/// Tags trusted embedded-prelude linear-algebra functions (`matmul`, `matvec`,
/// `dot`, `outer`, `cross3`, `cross7`, `solve`, `inv`) with [`ZirLinalgTag`] so
/// `zed-codegen` lowers them through `crates/zed-codegen/src/linalg/`.
pub(crate) fn record_decl_linalg_tag(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    fid: FuncId,
    span: Span,
) {
    let Some(prelude_start) = ctx.typed.linalg_ad.trusted_prelude_start else {
        return;
    };
    if span.start.0 < prelude_start {
        return;
    }
    let Some(fn_name) = ctx.interner.resolve(name) else {
        return;
    };
    let Some(TypeNode::Fn { params, .. }) = ctx
        .typed
        .def_type(def_id)
        .and_then(|t| ctx.typed.arena.get(t))
    else {
        return;
    };
    let Some(op) = classify_prelude_linalg_op(ctx, fn_name, params) else {
        return;
    };
    let (dim_atom, sing_atom) = linalg_error_atoms(ctx);
    ctx.builder.record_linalg_tag(ZirLinalgTag {
        func: fid,
        op,
        layout: None,
        dim_mismatch_atom: dim_atom,
        singular_atom: sing_atom,
    });
}

fn linalg_error_atoms(ctx: &ZirLowerer<'_>) -> (SymId, SymId) {
    ctx.typed.linalg_ad.linalg_atoms.unwrap_or_else(|| {
        (
            ctx.interner.get("dimensionMismatch").unwrap_or(SymId(0)),
            ctx.interner.get("singularMatrix").unwrap_or(SymId(0)),
        )
    })
}

fn is_f64_vec(arena: &TypeArena, tid: TypeId) -> bool {
    matches!(
        arena.get(tid),
        Some(TypeNode::Array { elem, .. })
            if matches!(arena.get(*elem), Some(TypeNode::Float(fd)) if fd.kind() == zed_types::FloatKind::F64)
    )
}

fn is_f64_mat(arena: &TypeArena, tid: TypeId) -> bool {
    matches!(arena.get(tid), Some(TypeNode::Array { elem, .. }) if is_f64_vec(arena, *elem))
}

fn is_f64_batch_mat(arena: &TypeArena, tid: TypeId) -> bool {
    matches!(arena.get(tid), Some(TypeNode::Array { elem, .. }) if is_f64_mat(arena, *elem))
}

fn structured_kind_of(ctx: &ZirLowerer<'_>, tid: TypeId) -> Option<ZirStructuredKind> {
    let TypeNode::Record(rec) = ctx.typed.arena.get(tid)? else {
        return None;
    };
    for field in rec.fields.iter() {
        if ctx.interner.resolve(field.name) == Some("alg_tag")
            && let Some(TypeNode::Atom(sym)) = ctx.typed.arena.get(field.ty)
        {
            return match ctx.interner.resolve(*sym) {
                Some("diagonal") => Some(ZirStructuredKind::Diagonal),
                Some("upperTriangular") => Some(ZirStructuredKind::UpperTriangular),
                Some("lowerTriangular") => Some(ZirStructuredKind::LowerTriangular),
                Some("symmetric") => Some(ZirStructuredKind::Symmetric),
                _ => None,
            };
        }
    }
    None
}

fn classify_prelude_linalg_op(
    ctx: &ZirLowerer<'_>,
    fn_name: &str,
    params: &[TypeId],
) -> Option<ZirLinalgOp> {
    let a = &ctx.typed.arena;
    match (fn_name, params) {
        ("matmul", &[p0, p1]) if is_f64_mat(a, p0) && is_f64_mat(a, p1) => {
            Some(ZirLinalgOp::MatmulDense {
                m: None,
                k: None,
                n: None,
                swizzle: None,
            })
        }
        ("batched_matmul", &[p0, p1]) if is_f64_batch_mat(a, p0) && is_f64_batch_mat(a, p1) => {
            Some(ZirLinalgOp::MatmulBatched {
                batch: None,
                m: None,
                k: None,
                n: None,
            })
        }
        ("matmul", &[p0, p1]) if is_f64_mat(a, p1) => {
            let kind = structured_kind_of(ctx, p0)?;
            Some(ZirLinalgOp::MatmulStructured {
                kind,
                n: None,
                rhs_cols: None,
            })
        }
        ("matvec", &[p0, p1]) if is_f64_mat(a, p0) && is_f64_vec(a, p1) => {
            Some(ZirLinalgOp::MatvecDense { m: None, k: None })
        }
        ("matvec", &[p0, p1]) if is_f64_vec(a, p1) => {
            let kind = structured_kind_of(ctx, p0)?;
            Some(ZirLinalgOp::MatvecStructured { kind, n: None })
        }
        ("dot", &[p0, p1]) if is_f64_vec(a, p0) && is_f64_vec(a, p1) => {
            Some(ZirLinalgOp::Dot { k: None })
        }
        ("outer", &[p0, p1]) if is_f64_vec(a, p0) && is_f64_vec(a, p1) => {
            Some(ZirLinalgOp::Outer { m: None, n: None })
        }
        ("cross3", &[p0, p1]) if is_f64_vec(a, p0) && is_f64_vec(a, p1) => {
            Some(ZirLinalgOp::Cross3)
        }
        ("cross7", &[p0, p1]) if is_f64_vec(a, p0) && is_f64_vec(a, p1) => {
            Some(ZirLinalgOp::Cross7)
        }
        ("solve", &[p0, p1]) if is_f64_mat(a, p0) && is_f64_vec(a, p1) => Some(ZirLinalgOp::Solve),
        ("inv", &[p0]) if is_f64_mat(a, p0) => Some(ZirLinalgOp::Inv),
        _ => None,
    }
}

/// If `call_id` invokes a tagged dense `matmul` with static `(m, k, n)` dimensions
/// (and optional `with layout(...)` / GF(2) XOR swizzle), synthesizes a thin
/// specialized forwarding `FuncId` tagged with the exact static dimensions & layout
/// so `zed-codegen` lowers it directly through `plan_tiled_matmul` + `TiledGemm`.
pub(crate) fn maybe_specialize_linalg_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    fid: FuncId,
    ret_fact: &EdgeFact,
    span: Span,
) -> FuncId {
    let Some(site) = ctx.typed.linalg_ad.linalg_call_sites.get(&call_id).cloned() else {
        return fid;
    };
    let (Some(m), Some(k), Some(n)) = (site.m, site.k, site.n) else {
        return fid;
    };
    let Some(base_tag) = ctx.builder.module().linalg_tag_of(fid).cloned() else {
        return fid;
    };
    if !matches!(base_tag.op, ZirLinalgOp::MatmulDense { .. }) {
        return fid;
    }
    let Some(fdef) = ctx.builder.module().funcs.get(fid).copied() else {
        return fid;
    };
    let param_facts: Vec<EdgeFact> =
        ctx.builder
            .module()
            .regions
            .get(fdef.body)
            .map_or_else(Vec::new, |r| {
                r.params
                    .iter()
                    .map(|&v| {
                        ctx.builder
                            .module()
                            .edge_fact(v)
                            .cloned()
                            .unwrap_or_default()
                    })
                    .collect()
            });
    if param_facts.len() != 2 {
        return fid;
    }
    let specs: Vec<ParamSpec> = param_facts.into_iter().map(ParamSpec::new).collect();
    let (spec_body, p_vids) = ctx.create_region(RegionKind::Function, &specs);
    let call_res = ctx.emit_apply(spec_body, ApplyTarget::Direct(fid), &p_vids, ret_fact, span);
    ctx.set_region_results(spec_body, &[call_res]);
    let spec_fid = ctx.add_function(fdef.name, spec_body, false, span);
    let swizzle = site.layout.as_ref().and_then(|l| l.swizzle.clone());
    ctx.builder.record_linalg_tag(ZirLinalgTag {
        func: spec_fid,
        op: ZirLinalgOp::MatmulDense {
            m: Some(m),
            k: Some(k),
            n: Some(n),
            swizzle,
        },
        layout: site.layout,
        dim_mismatch_atom: base_tag.dim_mismatch_atom,
        singular_atom: base_tag.singular_atom,
    });
    spec_fid
}

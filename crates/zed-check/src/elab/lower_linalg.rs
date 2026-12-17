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
        layout: zed_zir::ZirLayout::row_major(
            &[
                zed_zir::LayoutDim::from_usize(2),
                zed_zir::LayoutDim::from_usize(2),
            ],
            &[None, None],
        )
        .ok(),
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

#[cfg(test)]
mod tests {
    use crate::{check_module_source, elaborate_module_source, elaborate_unit_checked};
    use zed_intern::Interner;
    use zed_span::FileId;

    fn must_elab(src: &str) {
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        let _ = crate::elab::lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
    }

    #[test]
    fn static_matmul_specialization_casts_puns_and_interp() {
        let mm_src = r#"
matmul(a: [[f64]], b: [[f64]]) -> [[f64]] = a;
dot(a: [f64], b: [f64]) -> f64 = 0.0;
call_static_mm() -> [[f64]] = {
    a = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]];
    b = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]];
    _d = dot([1.0, 2.0], [3.0, 4.0]);
    matmul(a, b)
};
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, mut typed) = check_module_source(FileId(0), mm_src, &mut interner);
        assert!(typed.diags.is_empty());
        typed.linalg_ad.trusted_prelude_start = Some(0);
        for idx in 0..512u32 {
            let eid = zed_syntax::ast::ExprId(idx);
            if matches!(
                parsed.arena.expr(eid),
                Some(zed_syntax::ast::Expr::Call { .. })
            ) {
                typed.linalg_ad.linalg_call_sites.insert(
                    eid,
                    crate::ad::wire::LinalgCallSite {
                        m: Some(2),
                        k: Some(3),
                        n: Some(2),
                        layout: zed_zir::ZirLayout::row_major(
                            &[
                                zed_zir::LayoutDim::from_usize(2),
                                zed_zir::LayoutDim::from_usize(2),
                            ],
                            &[None, None],
                        )
                        .ok(),
                    },
                );
            }
        }
        assert!(
            elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner
            )
            .is_ok()
        );

        must_elab(
            r#"
use_casts(x: f64, y: f32) -> Utf8String = {
    _a: f16 = f16(x);
    _b: bf16 = bf16(x);
    c = Utf8String(y);
    _d = "v=${y}";
    _e = "${x}";
    c
};
helper(x: int, y: int) -> int = x + y;
use_puns(x: int, y: int) -> int = {
    lx = x + 1;
    ly = y + 1;
    f = () -> {
        r = { x: lx, y: ly };
        r2 = { lx:, ly: };
        helper(x: lx, y: ly) + r.x + r2.lx
    };
    f()
};
"#,
        );
    }

    #[test]
    fn ad_fin_kinks_checkpoints_symbolic_and_nested_deriv() {
        must_elab(
            r#"
f(x: f64) -> f64 = x * x * x;
h(x: int) -> int = x * x + x;
g(a: bool, b: bool) -> bool = a && b;
ad_opts() -> f64 = {
    (a, _) = jvp(f, 2.0, 1.0, kinks: #zero);
    b = derivative(f, 2.0, checkpoints: 4);
    (_, vb) = vjp(f, 2.0, 1.0, checkpoints: 4);
    d1 = derivative(f);
    c1 = derivative(d1, 2.0);
    c2 = derivative(d1, 3.0);
    (k1, _) = jvp((x: f64) -> if x > 0.0 then x else -x, 0.0, 1.0, kinks: #zero);
    a + b + vb + c1 + c2 + k1
};
sym_ops() -> int = {
    _d = derivative(h);
    _s = simplify(h);
    _e = expand(h);
    _i = integral(h);
    _n = nnf(g);
    _a = anf(g);
    _df = dnf(g);
    _cf = cnf(g);
    _cl = collect(h);
    0
};
"#,
        );
    }

    #[test]
    fn batch3_reduce_for_frames_branch_annot_and_for_atom_iter() {
        for (name, src) in [
            (
                "reduce",
                r#"
reduce_non_par_bool_and_empty(xs: [bool | #flag]) -> (bool | #flag | #empty, bool | #flag | #empty, Utf8String | #empty) = (
    xs >< (&&),
    xs >< (||),
    [] >< (++)
);
"#,
            ),
            (
                "for_atom",
                r#"
for_broken_frames_and_atom_iter(xs: [int], maybe_xs: [int] | #none) -> int {
    w = for x in xs {
        if x < 0 { break; };
        x + 1
    };
    r = (for x in maybe_xs { x + 1 }) else #none -> [];
    _ = (w::frames[0] else #notFound -> 0);
    r.len
}
"#,
            ),
            (
                "branch",
                r#"
branch_annot_and_default_vals(flag: bool, flag2: bool) -> int = loop i {
    initial a = 0;
    if flag {
        @pure if flag2 {
            a' = a + 1;
        } else {
            a' = a + 2;
        };
    } else {
        a' = a + 3;
    };
    if i >= 2 { break; };
    a'
};
"#,
            ),
            (
                "loop_broken",
                r#"
loop_broken_bare_frames() {
    w = loop i {
        if i >= 2 { break; };
        i + 1
    };
    _ = (w::frames[0] else #notFound -> 0);
    w
}
"#,
            ),
            (
                "range_pat",
                r#"
range_summary_and_pat_bind(xs: [int], t: (int, { a: int, b: int })) -> int {
    _rs = [1, 2].rangeSummary(0..<2);
    m = match t {
        (1, { a:, b: _ }) -> a,
        _ -> 0
    };
    k = 10;
    even(n: int) -> int = if n <= 0 then k else odd(n - 1);
    odd(n: int) -> int = if n <= 0 then 0 else even(n - 1);
    m + even(2) + xs.len
}
"#,
            ),
            (
                "for_wave",
                r#"
int.inc_mut(d: int) -> int = this + d;
for_wave_mut_in_loop(arr0: [int]) -> int = loop i {
    initial arr = arr0;
    while i < 2;
    _ = for j in 0..<2 {
        _ = (arr[j]*.inc_mut(1)) else #outOfBounds -> 0;
        0
    };
    arr.len
};
"#,
            ),
        ] {
            let mut interner = zed_intern::Interner::new();
            let res = crate::elaborate_module_source(zed_span::FileId(0), src, &mut interner);
            assert!(res.is_ok(), "failed {name}: {:?}", res.err());
            if let Ok((p, r, t, _)) = res {
                let _ =
                    crate::elab::lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
            }
        }
    }
}

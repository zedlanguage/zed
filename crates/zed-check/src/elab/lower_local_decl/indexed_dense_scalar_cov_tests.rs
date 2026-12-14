//! Comprehensive branch and error-path unit tests for `indexed_dense_scalar`
//! and `indexed_dense_scalar_lower`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution};
use zed_span::{FileId, Span};
use zed_syntax::ast::{BoundaryItem, Expr, ExprId, IndexKey, Stmt, StmtId};
use zed_zir::{
    ConstVal, EdgeFact, NodeKind, PrimOp, RegionKind, ThetaRetentionSpec, ValueId, ZirType,
};

use super::super::indexed_dense_scalar_lower::{emit_scalar_ring_post_read, lower_scalar_ring_1d};
use super::super::indexed_dense_scan::HiSpec;
use super::{
    ScalarRing1DPlan, ScalarRingBase, classify_scalar_bases, scalar_ring_max_lag,
    try_plan_scalar_ring_1d,
};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::{ElabError, ElaboratedUnit};
use crate::gen_check::IndexedDefKey;
use crate::{check_module_source, elaborate_module_source};

fn elaborate(src: &str) -> (Interner, ElaboratedUnit) {
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        elaborate_module_source(FileId(0), src, &mut interner).expect("elaborate source");
    (interner, elab)
}

fn has_fixed_ring_ty(u: &ElaboratedUnit, k: u32, ty: &ZirType) -> bool {
    u.module.theta_plans.iter().any(|p| {
        p.gen_vars.first().is_some_and(|g| {
            g.retention == ThetaRetentionSpec::FixedRing(k) && g.max_lookback == k && &g.ty == ty
        })
    })
}

fn has_any_fixed_ring(u: &ElaboratedUnit) -> bool {
    u.module.theta_plans.iter().any(|p| {
        p.gen_vars
            .iter()
            .any(|g| matches!(g.retention, ThetaRetentionSpec::FixedRing(_)))
    })
}

#[test]
fn f32_and_open_lower_bound_half_open_families_lower_to_scalar_ring() {
    let src = "
f32_ring(n: int[0..=20], seed: f32) -> f32 {
  x[i in 1..=n] = x[i - 1] + seed with x[0] = seed;
  x[n] else #notFound -> seed
}

open_lo_below(n: int[_..=40]) -> int {
  f[i in 2..<n] = f[i - 1] + f[i - 2] with f[0] = 0, f[1] = 1;
  f[n - 1] else #notFound -> -1
}

main() -> int = open_lo_below(6) + open_lo_below(-2);
";
    let (_, u) = elaborate(src);
    assert!(has_fixed_ring_ty(&u, 1, &ZirType::F32));
    assert!(has_fixed_ring_ty(&u, 2, &ZirType::Int));
    let array_or_map = u.module.nodes.values().any(|n| {
        matches!(
            n.kind,
            NodeKind::Prim(
                PrimOp::ArrayMake
                    | PrimOp::ArraySet
                    | PrimOp::ArrayPush
                    | PrimOp::ArrayGet
                    | PrimOp::MapMake
                    | PrimOp::MapSet
                    | PrimOp::MapGet
            )
        )
    });
    assert!(!array_or_map, "expected zero array/map primitives");
}

#[test]
fn refused_source_shapes_fall_back_without_fixed_ring() {
    let src = "
local dyn_start(n: int[2..=10]) -> int {
  lo = 1;
  f[i in lo..=n] = i;
  f[n] else #notFound -> 0
}

local unbounded_hi(n: int) -> int {
  f[i in 1..=n] = f[i - 1] + 1 with f[0] = 0;
  f[n] else #notFound -> 0
}

local lhs_not_binder(n: int[2..=10]) -> int {
  f[i in 2..=n] = f[-1 + i] + 1 with f[1] = 1;
  f[n] else #notFound -> 0
}

local no_bases(n: int[1..=10]) -> int {
  f[i in 1..=n] = i;
  f[n] else #notFound -> 0
}

local nine_bases(n: int[9..=20]) -> int {
  f[i in 9..=n] = f[i - 1] + 1
    with f[0] = 0, f[1] = 1, f[2] = 2, f[3] = 3, f[4] = 4,
    f[5] = 5, f[6] = 6, f[7] = 7, f[8] = 8;
  f[n] else #notFound -> 0
}

local dyn_base_key(n: int[2..=10]) -> int {
  k = 0;
  f[i in 1..=n] = i with f[k * 0] = 1;
  f[n] else #notFound -> 0
}

local high_base_key(n: int[2..=10]) -> int {
  f[i in 1..=5] = i with f[12] = n;
  f[5] else #notFound -> 0
}

main() -> int = dyn_start(4) + unbounded_hi(4) + lhs_not_binder(4)
  + no_bases(4) + nine_bases(12) + dyn_base_key(4) + high_base_key(4);
";
    let (_, u) = elaborate(src);
    assert!(!has_any_fixed_ring(&u));
}

struct ExtractedFamily {
    def_id: DefId,
    name: SymId,
    key: IndexKey,
    i_sym: SymId,
    i_def: DefId,
    iter: ExprId,
    value: ExprId,
    boundaries: Vec<BoundaryItem>,
    bare_ref: ExprId,
}

const FIXTURE_SRC: &str = "
f(n: int[2..=10]) -> int {
  g[i in 2..=n] = g[i - 1] + g[i - 2] with g[0] = 0, g[1] = 1;
  escaped = g;
  escaped[0] else #notFound -> 0
}
";

fn extract_fixture(ctx: &ZirLowerer<'_>) -> ExtractedFamily {
    let mut found = None;
    for raw in 0..ctx.ast.stmt_count() {
        let sid = StmtId(u32::try_from(raw).expect("sid"));
        let sp = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        if let Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        }) = ctx.ast.stmt(sid)
            && let Some(&def_id) = ctx.binder_defs.get(&(*name, sp))
            && let IndexKey::Bound {
                name: i_sym,
                iter,
                span: i_span,
            } = keys[0]
            && let Some(&i_def) = ctx.binder_defs.get(&(i_sym, i_span))
        {
            found = Some((
                def_id,
                *name,
                keys[0],
                i_sym,
                i_def,
                iter,
                *value,
                boundaries.clone(),
            ));
            break;
        }
    }
    let (def_id, name, key, i_sym, i_def, iter, value, boundaries) = found.expect("indexed def");
    let bare_ref = (0..ctx.ast.expr_count())
        .map(|raw| ExprId(u32::try_from(raw).expect("eid")))
        .find(|&eid| {
            matches!(ctx.ast.expr(eid), Some(Expr::Name(s)) if *s == name)
                && ctx.resolved.expr_resolution(eid) == Some(&Resolution::Single(def_id))
                && !boundaries.iter().any(|b| b.value == eid)
        })
        .expect("bare ref");
    ExtractedFamily {
        def_id,
        name,
        key,
        i_sym,
        i_def,
        iter,
        value,
        boundaries,
        bare_ref,
    }
}

#[test]
fn direct_planner_edge_branches_fail_closed() {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), FIXTURE_SRC, &mut interner);
    let ctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
    let fam = extract_fixture(&ctx);
    let id = (fam.def_id, fam.name);

    // Non-bound main key, malformed post-read arity, missing binder span, and `bases.len() < lag`.
    let expr_key = fam.boundaries[0].keys[0];
    assert!(try_plan_scalar_ring_1d(&ctx, id, expr_key, fam.value, &fam.boundaries, &[]).is_none());
    assert!(
        try_plan_scalar_ring_1d(&ctx, id, fam.key, fam.value, &fam.boundaries, &[Vec::new()])
            .is_none()
    );
    let unmapped_key = IndexKey::Bound {
        name: fam.i_sym,
        iter: fam.iter,
        span: Span::synthetic(),
    };
    assert!(
        try_plan_scalar_ring_1d(&ctx, id, unmapped_key, fam.value, &fam.boundaries, &[]).is_none()
    );
    assert!(
        try_plan_scalar_ring_1d(&ctx, id, fam.key, fam.value, &fam.boundaries[1..], &[]).is_none()
    );

    // Unindexed family reference, base underflow, mismatched name, self-mentioning base, duplicate.
    assert!(scalar_ring_max_lag(&ctx, fam.def_id, (fam.i_sym, fam.i_def), fam.bare_ref).is_none());
    assert!(classify_scalar_bases(&ctx, id, &fam.boundaries, i64::MIN).is_none());
    let mut wrong_name = fam.boundaries[0].clone();
    wrong_name.name = fam.i_sym;
    assert!(classify_scalar_bases(&ctx, id, &[wrong_name], 1).is_none());
    let mut self_base = fam.boundaries[0].clone();
    self_base.value = fam.value;
    assert!(classify_scalar_bases(&ctx, id, &[self_base], 1).is_none());
    let dup = vec![fam.boundaries[0].clone(), fam.boundaries[0].clone()];
    assert!(classify_scalar_bases(&ctx, id, &dup, 2).is_none());
}

#[test]
fn direct_lowerer_error_paths_propagate_cleanly() {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), FIXTURE_SRC, &mut interner);
    let mut ctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
    ctx.cur_region = ctx.create_region(RegionKind::Function, &[]).0;
    let fam = extract_fixture(&ctx);
    let (sp, pkey, bad_expr) = (
        Span::synthetic(),
        IndexedDefKey::Stmt(StmtId(0)),
        ExprId(999_999),
    );
    let ok_val = fam.boundaries[0].value;
    let base_plan = ScalarRing1DPlan {
        i_sym: fam.i_sym,
        i_span: sp,
        main_lo: 2,
        hi_spec: HiSpec::Const(4),
        hi_expr: ok_val,
        hi_below: false,
        hi_min: Some(4),
        hi_max: 4,
        lag: 1,
        elem_ty: ZirType::Int,
        bases: vec![ScalarRingBase {
            index: 1,
            value: ok_val,
        }],
    };
    let meta = (pkey, fam.def_id, fam.name, ok_val, sp);

    let mut bad_hi = base_plan.clone();
    bad_hi.hi_spec = HiSpec::Def {
        def: fam.def_id,
        offset: 0,
    };
    bad_hi.hi_expr = bad_expr;
    assert!(matches!(
        lower_scalar_ring_1d(&mut ctx, meta, &bad_hi),
        Err(ElabError::MissingAstNode { .. })
    ));

    let mut bad_base = base_plan.clone();
    bad_base.bases[0].value = bad_expr;
    assert!(matches!(
        lower_scalar_ring_1d(&mut ctx, meta, &bad_base),
        Err(ElabError::MissingAstNode { .. })
    ));

    let mut no_reg = base_plan.clone();
    no_reg.bases.clear();
    assert!(matches!(
        lower_scalar_ring_1d(&mut ctx, meta, &no_reg),
        Err(ElabError::UnsupportedExpr {
            kind: "scalar ring register without base clause",
            ..
        })
    ));

    let bad_body_meta = (pkey, fam.def_id, fam.name, bad_expr, sp);
    assert!(matches!(
        lower_scalar_ring_1d(&mut ctx, bad_body_meta, &base_plan),
        Err(ElabError::MissingAstNode { .. })
    ));
}

#[test]
fn post_read_handles_fresh_interner_without_not_found() {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), FIXTURE_SRC, &mut interner);
    let empty_it = Interner::new();
    let mut fresh_ctx = ZirLowerer::new(&p.arena, &r, &t, &empty_it);
    let (rid, _) = fresh_ctx.create_region(RegionKind::Function, &[]);
    fresh_ctx.cur_region = rid;
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let z = fresh_ctx.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp);
    let out = emit_scalar_ring_post_read(&mut fresh_ctx, (z, 2, z), &[(0, z)], &int_f, sp);
    assert_ne!(out, ValueId(0));
}

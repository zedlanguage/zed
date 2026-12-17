//! `zed-kernel` oracle lowering for `Expr::MutMethodCall` (standalone expressions,
//! place-projected loop generation updates `x*.m`, `p.field*.m`, `grid[i]*.m`,
//! `(new_state, ret)` value-returning calls, and injective `for`-wave updates).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::gen_wire::peel_annot_expr;
use super::{PlaceStep, extract_mut_place_path, is_map_container, mut_call_return_info};
use crate::elab::ArgSource;
use crate::elab::ElabError;
use crate::elab::block_elab::kfor::enter_kfor_with_wave;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::KCollStep;
use crate::elab::kernel_bridge_flow::enter_kselected_call_with_recv;
use crate::elab::kernel_bridge_flow::gen_loop::{kprim, ktuple_get, kvar};
use crate::elab::kernel_bridge_flow::gen_loop_step_ops::{LoopDefs, wrap_klets};
use crate::elab::kernel_bridge_step::KStep;
use crate::elab::lower_expr_coll::args_to_sources;
use crate::elab::lower_gen_parse::{PrimedUpdateKind, PrimedUpdateStmt};

/// Schedules standalone expression-position `Expr::MutMethodCall` in [`KernelLowerer`].
pub(crate) fn enter_kmut_method_expr(
    ctx: &mut KernelLowerer<'_>,
    call_eid: ExprId,
    receiver: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let (_, _, _, returns_pair) = mut_call_return_info(ctx.typed, call_eid, receiver);
    if returns_pair {
        work.push(KStep::ProjectMutRet { span });
    }
    invoke_kmut_callee(ctx, call_eid, ArgSource::Expr(receiver), args, span, work)
}

/// Lowers `call_eid` as a place update, appending all intermediate `let`-bindings once
/// to `lets` and returning `(new_root_sym, ret_val_sym)`.
pub(crate) type KMutWalkSteps = (SymId, Vec<(SymId, Option<SymId>)>);
type KMutPlaceEval = (SymId, Vec<(SymId, TermId)>);

fn lower_kmut_method_update(
    ctx: &mut KernelLowerer<'_>,
    call_eid: ExprId,
    span: Span,
    lets: &mut Vec<(SymId, TermId)>,
) -> Result<(SymId, SymId), ElabError> {
    let cspan = ctx.ast.expr_span(call_eid).unwrap_or(span);
    let Some(Expr::MutMethodCall { receiver, args, .. }) = ctx.ast.expr(call_eid).cloned() else {
        return Err(ElabError::UnsupportedExpr {
            kind: "expected Expr::MutMethodCall",
            span: cspan,
        });
    };
    let path = extract_mut_place_path(ctx.ast, receiver);
    let (leaf_s, saved) = walk_kmut_place_steps(ctx, path.root_eid, &path.steps, cspan, lets)?;
    let recv_ty = ctx.typed.expr_type(receiver);
    let leaf_v = kvar(leaf_s, cspan, ctx);
    let raw_t = lower_kmut_callee_iter(
        ctx,
        call_eid,
        ArgSource::PreEvalKernel(leaf_v, recv_ty),
        &args,
        cspan,
    )?;
    let raw_s = ctx.fresh_sym();
    lets.push((raw_s, raw_t));

    let (_, _, _, returns_pair) = mut_call_return_info(ctx.typed, call_eid, receiver);
    let (new_leaf_s, ret_s) = if returns_pair {
        let nl = ctx.fresh_sym();
        let rv = ctx.fresh_sym();
        let p0 = ktuple_get(kvar(raw_s, cspan, ctx), 0, cspan, ctx);
        let p1 = ktuple_get(kvar(raw_s, cspan, ctx), 1, cspan, ctx);
        lets.push((nl, p0));
        lets.push((rv, p1));
        (nl, rv)
    } else {
        (raw_s, raw_s)
    };
    let upd_s = rebuild_kmut_place_steps(ctx, &path.steps, &saved, new_leaf_s, cspan, lets);
    Ok((upd_s, ret_s))
}

fn walk_kmut_place_steps(
    ctx: &mut KernelLowerer<'_>,
    root_eid: ExprId,
    steps: &[PlaceStep],
    cspan: Span,
    lets: &mut Vec<(SymId, TermId)>,
) -> Result<KMutWalkSteps, ElabError> {
    let root_t = ctx.lower_expr_iter(root_eid)?;
    let mut cur_s = ctx.fresh_sym();
    lets.push((cur_s, root_t));
    let mut saved = Vec::with_capacity(steps.len());
    for &step in steps {
        match step {
            PlaceStep::Field { field, .. } => {
                saved.push((cur_s, None));
                let next_s = ctx.fresh_sym();
                let rec_v = kvar(cur_s, cspan, ctx);
                let get_t = ctx.arena.alloc_spanned(
                    Term::Field {
                        target: rec_v,
                        field,
                    },
                    cspan,
                );
                lets.push((next_s, get_t));
                cur_s = next_s;
            }
            PlaceStep::Index {
                index_eid,
                container_eid,
                ..
            } => {
                let idx_t = ctx.lower_expr_iter(index_eid)?;
                let idx_s = ctx.fresh_sym();
                lets.push((idx_s, idx_t));
                saved.push((cur_s, Some(idx_s)));
                let op = if is_map_container(ctx.typed, container_eid) {
                    Prim::MapGet
                } else {
                    Prim::TupleGet
                };
                let next_s = ctx.fresh_sym();
                let get_t = kprim(
                    op,
                    vec![kvar(cur_s, cspan, ctx), kvar(idx_s, cspan, ctx)],
                    cspan,
                    ctx,
                );
                lets.push((next_s, get_t));
                cur_s = next_s;
            }
        }
    }
    Ok((cur_s, saved))
}

fn rebuild_kmut_place_steps(
    ctx: &mut KernelLowerer<'_>,
    steps: &[PlaceStep],
    saved: &[(SymId, Option<SymId>)],
    mut upd_s: SymId,
    cspan: Span,
    lets: &mut Vec<(SymId, TermId)>,
) -> SymId {
    for k in (0..steps.len()).rev() {
        let (parent_s, idx_opt) = saved[k];
        let next_u = ctx.fresh_sym();
        let rebuilt = match steps[k] {
            PlaceStep::Field { field, .. } => {
                let base = kvar(parent_s, cspan, ctx);
                let val = kvar(upd_s, cspan, ctx);
                ctx.arena.alloc_spanned(
                    Term::RecordWith {
                        target: base,
                        updates: vec![(field, val)],
                    },
                    cspan,
                )
            }
            PlaceStep::Index { container_eid, .. } => {
                let op = if is_map_container(ctx.typed, container_eid) {
                    Prim::MapSet
                } else {
                    Prim::ArraySet
                };
                let idx_s = idx_opt.unwrap_or(SymId(0));
                kprim(
                    op,
                    vec![
                        kvar(parent_s, cspan, ctx),
                        kvar(idx_s, cspan, ctx),
                        kvar(upd_s, cspan, ctx),
                    ],
                    cspan,
                    ctx,
                )
            }
        };
        lets.push((next_u, rebuilt));
        upd_s = next_u;
    }
    upd_s
}

/// Convenience wrapper returning only the updated root [`TermId`] wrapped in its `let`s.
pub(crate) fn lower_kmut_method_update_term(
    ctx: &mut KernelLowerer<'_>,
    call_eid: ExprId,
    span: Span,
) -> Result<TermId, ElabError> {
    let mut lets = Vec::new();
    let (upd_s, _) = lower_kmut_method_update(ctx, call_eid, span, &mut lets)?;
    let body = kvar(upd_s, span, ctx);
    Ok(wrap_klets(ctx, lets, body, span))
}

/// Lowers a Form-0 mutating `for` wave (`for j in 0..<n { grid[j]*.m(...); };`) into
/// the updated generation variable [`TermId`].
pub(crate) fn lower_kmut_for_wave(
    ctx: &mut KernelLowerer<'_>,
    for_eid: ExprId,
    call_eid: ExprId,
    gv_sym: SymId,
    gv_def: Option<DefId>,
    init_gv_sym: SymId,
    span: Span,
) -> Result<TermId, ElabError> {
    let Some(Expr::For { gens, guard, body }) = ctx.ast.expr(for_eid).cloned() else {
        return Err(ElabError::UnsupportedExpr {
            kind: "expected Expr::For for mutating wave",
            span,
        });
    };
    let frame_base = ctx.gen_state.frames.len();
    let mut work = Vec::new();
    let mut vals = Vec::new();
    enter_kfor_with_wave(
        ctx,
        &gens,
        guard,
        body,
        Some(init_gv_sym),
        Some((gv_sym, gv_def, call_eid)),
        span,
        &mut work,
        &mut vals,
    );
    ctx.drive_worklist(frame_base, &mut work, &mut vals)?;
    let raw = vals.pop().unwrap_or(TermId(0));
    Ok(ktuple_get(raw, 0, span, ctx))
}

/// Evaluates `PrimedUpdateKind::MutCall` or `MutFor` inside `eval_kstep_items`.
pub(crate) fn eval_kmut_primed_update(
    ctx: &mut KernelLowerer<'_>,
    upd: &PrimedUpdateStmt,
    loop_defs: &LoopDefs,
    init_gv_sym: SymId,
    shared_rhs: &mut FastHashMap<ExprId, SymId>,
    binds: &mut Vec<(SymId, TermId)>,
) -> Result<Option<TermId>, ElabError> {
    match upd.kind {
        PrimedUpdateKind::MutCall { call_eid } => {
            let (upd_s, ret_s) = lower_kmut_method_update(ctx, call_eid, upd.span, binds)?;
            shared_rhs.insert(call_eid, ret_s);
            Ok(Some(kvar(upd_s, upd.span, ctx)))
        }
        PrimedUpdateKind::MutFor { for_eid, call_eid } => {
            let gv_def = loop_defs
                .gen_vars
                .get(upd.gv_idx)
                .and_then(|v| v.first().copied());
            Ok(Some(lower_kmut_for_wave(
                ctx,
                for_eid,
                call_eid,
                upd.base_sym,
                gv_def,
                init_gv_sym,
                upd.span,
            )?))
        }
        _ => Ok(None),
    }
}

/// Handles a `for`-wave `Stmt::Expr(e)` inside `kfor::dispatch_kfor_stmt`.
pub(crate) fn try_lower_kfor_mut_wave_expr(
    ctx: &mut KernelLowerer<'_>,
    mut_wave: Option<(SymId, Option<DefId>, ExprId)>,
    e: ExprId,
    span: Span,
) -> Result<Option<KMutPlaceEval>, ElabError> {
    let Some((_, _, call_eid)) = mut_wave else {
        return Ok(None);
    };
    if peel_annot_expr(ctx.ast, e) != call_eid {
        return Ok(None);
    }
    let mut lets = Vec::new();
    let (upd_s, _) = lower_kmut_method_update(ctx, call_eid, span, &mut lets)?;
    Ok(Some((upd_s, lets)))
}

fn invoke_kmut_callee(
    ctx: &mut KernelLowerer<'_>,
    call_eid: ExprId,
    recv_src: ArgSource,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    if let Some(cop) = ctx.typed.coll_op(call_eid) {
        let mut sources = vec![recv_src];
        sources.extend(args_to_sources(args));
        work.push(KStep::Coll(KCollStep::Op {
            eid: call_eid,
            op: cop,
            count: sources.len(),
            span,
        }));
        work.push(KStep::PopNonTail);
        for src in sources.into_iter().rev() {
            work.push(KStep::EvalArg(src));
        }
        work.push(KStep::PushNonTail);
        return Ok(());
    }
    enter_kselected_call_with_recv(ctx, call_eid, Some(recv_src), args, span, work)
}

fn lower_kmut_callee_iter(
    ctx: &mut KernelLowerer<'_>,
    call_eid: ExprId,
    recv_src: ArgSource,
    args: &[CallArg],
    span: Span,
) -> Result<TermId, ElabError> {
    let frame_base = ctx.gen_state.frames.len();
    let mut work = Vec::new();
    let mut vals = Vec::new();
    invoke_kmut_callee(ctx, call_eid, recv_src, args, span, &mut work)?;
    ctx.drive_worklist(frame_base, &mut work, &mut vals)?;
    Ok(vals.pop().unwrap_or(TermId(0)))
}

#[cfg(test)]
mod tests {
    use crate::elab::lower_unit_to_kernel;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    fn must_elab(src: &str) {
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        assert!(lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner).is_ok());
    }

    #[test]
    fn nested_record_map_mut_methods_and_reduce_non_binop() {
        must_elab(
            r#"
int.bump(k: int) -> int = this + k;
int.take(k: int) -> (int, int) = (this + k, this * k);
struct Inner { v: int }
struct Outer { inn: Inner, mp: Map(int, int) }
mut_nested_rec_and_map(mp: Map(int, int)) -> int = {
    o = Outer(inn: Inner(v: 5), mp: mp);
    r1 = o.inn.v*.bump(2);
    r2 = o.mp[1]*.bump(3) else #notFound -> 0;
    r3 = o.inn.v*.take(2);
    r4 = o.mp[1]*.take(3) else #notFound -> 0;
    rec = { sub: { v: 5 }, mp: mp };
    r5 = rec.sub.v*.take(2);
    r6 = rec.mp[1]*.take(3) else #notFound -> 0;
    r1 + r2 + r3 + r4 + r5 + r6 + o.inn.v + rec.sub.v
};
may_set(c: bool, s: Set(int)) -> Set(int) | #bad = if c then s else #bad;
may_bools(c: bool, bs: [bool]) -> [bool] | #bad = if c then bs else #bad;
may_fn(c: bool) -> ((int, int) -> int) | #badFn =
    if c then ((a: int, b: int) -> a * 2 + b) else #badFn;
red_set_and_fallible(c: bool, s: Set(int), xs: [int], bs: [bool], bxs: [Bytes], def_b: Bytes) -> int = {
    a = s >< ((x: int, y: int) -> x * 2 + y) else #empty -> 0;
    b = (may_set(c, s) >< ((x: int, y: int) -> x * 2 + y)) else #empty -> 0, #bad -> -1;
    d = (xs >< may_fn(c)) else #empty -> 0, #badFn -> -2;
    e = ([] >< ((x: int, y: int) -> x + y)) else #empty -> 0;
    f = (xs >< (@pure ((x: int, y: int) -> x + y))) else #empty -> 0;
    g1 = (may_bools(c, bs) >< (&&)) else #empty -> false, #bad -> false;
    g2 = (may_bools(c, bs) >< (||)) else #empty -> false, #bad -> false;
    g3 = bxs >< (++) else #empty -> def_b;
    a + b + d + e + f + (if g1 then 1 else 0) + (if g2 then 2 else 0) + g3.len
};
closure_captures(s: Utf8String, r: { x: int }) -> Utf8String = {
    ls = s;
    lr = r;
    f = () -> "${ls}:${lr.x}:${ls.len}";
    f()
};
"#,
        );
    }
}

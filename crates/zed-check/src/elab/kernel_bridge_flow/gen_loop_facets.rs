//! Kernel self-lookback (`walk::frames[...]`), `with bound(k)`, and
//! `#outOfBounds` contiguous-interval `MapGet` emitters backing [`super::gen_loop`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{MatchArm as KMatchArm, Pattern as KPattern, Prim, Term, TermId, Value};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Expr, ExprId};
use zed_types::TypeNode;

use crate::coll_ops::CollectionOp;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_rec::wrap_z_combinator;
use crate::elab::kernel_bridge_step::KStep;
use crate::elab::lower_gen_break::{push_expr_children_for_scan, unwrap_tail_loop_expr};

use super::gen_loop::{KGenFrame, KGenFrameKind, kint, klet, kprim, kvar};

pub(super) fn find_kcallee_loop(
    ctx: &KernelLowerer<'_>,
    call_eid: ExprId,
) -> Option<(DefId, Option<ExprId>, Vec<CallArg>, ExprId)> {
    let (recv, args) = match ctx.ast.expr(call_eid)? {
        Expr::Call { args, .. } => (None, args.clone()),
        Expr::MethodCall { receiver, args, .. } => (Some(*receiver), args.clone()),
        _ => return None,
    };
    let callee_def = ctx.typed.selected_call(call_eid)?;
    let info = ctx.func_infos.get(&callee_def)?;
    let loop_eid = unwrap_fn_body_loop(ctx, info.body)?;
    Some((callee_def, recv, args, loop_eid))
}

fn unwrap_fn_body_loop(ctx: &KernelLowerer<'_>, body: ExprId) -> Option<ExprId> {
    if let Some(le) = unwrap_tail_loop_expr(ctx.ast, body) {
        return Some(le);
    }
    if let Some(Expr::Block {
        stmts,
        tail: Some(tail),
    }) = ctx.ast.expr(body)
        && let Some(Expr::Name(tname)) = ctx.ast.expr(*tail)
    {
        for &sid in stmts.iter().rev() {
            if let Some(zed_syntax::ast::Stmt::Bind { targets, value, .. }) = ctx.ast.stmt(sid)
                && let [BindTarget::Name(bname)] = targets.as_slice()
                && bname == tname
            {
                return unwrap_tail_loop_expr(ctx.ast, *value);
            }
        }
    }
    None
}

pub(crate) fn order_gen_callees_first(ctx: &mut KernelLowerer<'_>) {
    if ctx.func_order.len() <= 1 {
        return;
    }
    let mut deps: FastHashMap<DefId, Vec<DefId>> = FastHashMap::default();
    let known: FastHashSet<DefId> = ctx.func_order.iter().copied().collect();
    let mut sym_out = Vec::new();
    let mut sym_seen = FastHashSet::default();
    for &fdef in &ctx.func_order {
        let Some(info) = ctx.func_infos.get(&fdef) else {
            continue;
        };
        let mut stack = vec![info.body];
        stack.extend(info.params.iter().filter_map(|p| p.default));
        let mut fdeps = Vec::new();
        let mut fdeps_seen = FastHashSet::default();
        while let Some(eid) = stack.pop() {
            if let Some(cdef) = ctx.typed.selected_call(eid)
                && cdef != fdef
                && known.contains(&cdef)
                && fdeps_seen.insert(cdef)
            {
                fdeps.push(cdef);
            }
            if let Some(Resolution::Single(cdef)) = ctx.resolved.expr_resolution(eid)
                && *cdef != fdef
                && known.contains(cdef)
                && fdeps_seen.insert(*cdef)
            {
                fdeps.push(*cdef);
            }
            if let Some(expr) = ctx.ast.expr(eid) {
                sym_out.clear();
                sym_seen.clear();
                push_expr_children_for_scan(ctx.ast, expr, &mut stack, &mut sym_out, &mut sym_seen);
            }
        }
        deps.insert(fdef, fdeps);
    }
    let mut visited = FastHashSet::default();
    let mut ordered = Vec::with_capacity(ctx.func_order.len());
    for root in ctx.func_order.clone() {
        dfs_order_funcs(root, &deps, &mut visited, &mut ordered);
    }
    ctx.func_order = ordered;
}

fn dfs_order_funcs(
    cur: DefId,
    deps: &FastHashMap<DefId, Vec<DefId>>,
    visited: &mut FastHashSet<DefId>,
    out: &mut Vec<DefId>,
) {
    if !visited.insert(cur) {
        return;
    }
    if let Some(children) = deps.get(&cur) {
        for &c in children {
            dfs_order_funcs(c, deps, visited, out);
        }
    }
    out.push(cur);
}

pub(super) fn try_enter_klookback_or_oob_index(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> bool {
    if let Expr::Field { receiver, field } | Expr::SafeField { receiver, field } = *expr
        && let Some((loop_sym, idx_expr)) = match_active_self_frames(ctx, receiver)
        && let Some(gv_idx) = ctx
            .gen_state
            .active_loops
            .iter()
            .rev()
            .find(|a| a.loop_name == loop_sym)
            .and_then(|a| a.gen_var_idx.get(&field).copied())
    {
        let resume_at = work.len();
        ctx.gen_state.frames.push(KGenFrame {
            resume_at,
            kind: KGenFrameKind::SelfLookbackField {
                loop_name: loop_sym,
                gv_idx,
                field,
                span,
            },
        });
        work.push(KStep::PopNonTail);
        work.push(KStep::EnterExpr(idx_expr));
        work.push(KStep::PushNonTail);
        return true;
    }
    if let Expr::Index { receiver, index } = *expr {
        if let Some((loop_sym, idx_expr)) = match_active_self_frames(ctx, eid) {
            let resume_at = work.len();
            ctx.gen_state.frames.push(KGenFrame {
                resume_at,
                kind: KGenFrameKind::SelfLookbackFrame {
                    loop_name: loop_sym,
                    span,
                },
            });
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(idx_expr));
            work.push(KStep::PushNonTail);
            return true;
        }
        if is_koob_map_get(ctx, eid, receiver) {
            let resume_at = work.len();
            ctx.gen_state.frames.push(KGenFrame {
                resume_at,
                kind: KGenFrameKind::OobMapIndex { span },
            });
            work.push(KStep::PopNonTail);
            work.push(KStep::EnterExpr(index));
            work.push(KStep::EnterExpr(receiver));
            work.push(KStep::PushNonTail);
            return true;
        }
    }
    false
}

fn match_active_self_frames(ctx: &KernelLowerer<'_>, idx_eid: ExprId) -> Option<(SymId, ExprId)> {
    let frames_sym = ctx.interner.get("frames")?;
    let Expr::Index { receiver, index } = ctx.ast.expr(idx_eid)? else {
        return None;
    };
    let Expr::ReadFacet {
        receiver: base,
        facet,
    } = ctx.ast.expr(*receiver)?
    else {
        return None;
    };
    if *facet != frames_sym {
        return None;
    }
    let Expr::Name(sym) = ctx.ast.expr(*base)? else {
        return None;
    };
    ctx.gen_state
        .active_loops
        .iter()
        .any(|a| a.loop_name == *sym)
        .then_some((*sym, *index))
}

fn is_koob_map_get(ctx: &KernelLowerer<'_>, eid: ExprId, receiver: ExprId) -> bool {
    if ctx.typed.coll_op(eid) != Some(CollectionOp::MapGet) {
        return false;
    }
    let Some(oob_sym) = ctx.interner.get("outOfBounds") else {
        return false;
    };
    let nf_sym = ctx.interner.get("notFound");
    let Some(out_ty) = ctx.typed.expr_type(eid) else {
        return false;
    };
    let recv_has_oob = ctx
        .typed
        .expr_type(receiver)
        .is_some_and(|rt| type_has_atom(&ctx.typed.arena, rt, oob_sym));
    type_has_atom(&ctx.typed.arena, out_ty, oob_sym)
        && !recv_has_oob
        && nf_sym.is_none_or(|nf| !type_has_atom(&ctx.typed.arena, out_ty, nf))
}

fn type_has_atom(arena: &zed_types::TypeArena, ty: zed_types::TypeId, target: SymId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Atom(s)) => *s == target,
        Some(TypeNode::Union(xs)) => xs.iter().any(|&x| type_has_atom(arena, x, target)),
        _ => false,
    }
}

pub(super) fn emit_kbound_frames_map(
    ctx: &mut KernelLowerer<'_>,
    base_map: TermId,
    k_val: TermId,
    span: Span,
) -> TermId {
    let m_s = ctx.fresh_sym();
    let k_s = ctx.fresh_sym();
    let ks_s = ctx.fresh_sym();
    let trim_s = ctx.fresh_sym();
    let drop_s = ctx.fresh_sym();
    let fixed_trim = build_kbound_trim_fn(ctx, trim_s, ks_s, drop_s, span);
    let trim_c = kvar(trim_s, span, ctx);
    let z0 = kint(0, span, ctx);
    let m_v = kvar(m_s, span, ctx);
    let start_trim = ctx.arena.alloc_spanned(
        Term::App {
            callee: trim_c,
            args: vec![z0, m_v],
        },
        span,
    );
    let with_trim = klet(trim_s, fixed_trim, start_trim, span, ctx);
    let klen = kprim(Prim::ArrayLen, vec![kvar(ks_s, span, ctx)], span, ctx);
    let drop_cnt = kprim(Prim::Sub, vec![klen, kvar(k_s, span, ctx)], span, ctx);
    let with_drop = klet(drop_s, drop_cnt, with_trim, span, ctx);
    let le_zero = kprim(
        Prim::Le,
        vec![kvar(k_s, span, ctx), kint(0, span, ctx)],
        span,
        ctx,
    );
    let empty_m = kprim(Prim::MapMake, Vec::new(), span, ctx);
    let check_pos = ctx.arena.alloc_spanned(
        Term::If {
            cond: le_zero,
            then_br: empty_m,
            else_br: with_drop,
        },
        span,
    );
    let ks_val = kprim(Prim::MapKeys, vec![kvar(m_s, span, ctx)], span, ctx);
    let b2 = klet(ks_s, ks_val, check_pos, span, ctx);
    let b1 = klet(k_s, k_val, b2, span, ctx);
    klet(m_s, base_map, b1, span, ctx)
}

fn build_kbound_trim_fn(
    ctx: &mut KernelLowerer<'_>,
    trim_s: SymId,
    ks_s: SymId,
    drop_s: SymId,
    span: Span,
) -> TermId {
    let i_s = ctx.fresh_sym();
    let cur_s = ctx.fresh_sym();
    let done_cond = kprim(
        Prim::Ge,
        vec![kvar(i_s, span, ctx), kvar(drop_s, span, ctx)],
        span,
        ctx,
    );
    let key_i = kprim(
        Prim::TupleGet,
        vec![kvar(ks_s, span, ctx), kvar(i_s, span, ctx)],
        span,
        ctx,
    );
    let m_rem = kprim(
        Prim::MapRemove,
        vec![kvar(cur_s, span, ctx), key_i],
        span,
        ctx,
    );
    let i_next = kprim(
        Prim::Add,
        vec![kvar(i_s, span, ctx), kint(1, span, ctx)],
        span,
        ctx,
    );
    let trim_v = kvar(trim_s, span, ctx);
    let rec_call = ctx.arena.alloc_spanned(
        Term::App {
            callee: trim_v,
            args: vec![i_next, m_rem],
        },
        span,
    );
    let cur_v = kvar(cur_s, span, ctx);
    let trim_body = ctx.arena.alloc_spanned(
        Term::If {
            cond: done_cond,
            then_br: cur_v,
            else_br: rec_call,
        },
        span,
    );
    let trim_lam = ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![i_s, cur_s],
            body: trim_body,
        },
        span,
    );
    wrap_z_combinator(ctx, trim_s, trim_lam, 2, span)
}

pub(super) fn emit_koob_map_get(
    ctx: &mut KernelLowerer<'_>,
    map_v: TermId,
    idx_v: TermId,
    span: Span,
) -> TermId {
    let m_s = ctx.fresh_sym();
    let i_s = ctx.fresh_sym();
    let oob_sym = ctx.interner.get("outOfBounds").unwrap_or(SymId(0));
    let oob = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::atom(oob_sym)), span);
    let has = kprim(
        Prim::ContainsKey,
        vec![kvar(i_s, span, ctx), kvar(m_s, span, ctx)],
        span,
        ctx,
    );
    let get = kprim(
        Prim::MapGet,
        vec![kvar(m_s, span, ctx), kvar(i_s, span, ctx)],
        span,
        ctx,
    );
    let br = ctx.arena.alloc_spanned(
        Term::If {
            cond: has,
            then_br: get,
            else_br: oob,
        },
        span,
    );
    let m_err = kvar(m_s, span, ctx);
    let m_sc = kvar(m_s, span, ctx);
    let guarded = ctx.arena.alloc_spanned(
        Term::Match {
            scrutinee: m_sc,
            arms: vec![
                KMatchArm {
                    pattern: KPattern::AnyAtom(None),
                    body: m_err,
                },
                KMatchArm {
                    pattern: KPattern::Wildcard,
                    body: br,
                },
            ],
        },
        span,
    );
    let b1 = klet(i_s, idx_v, guarded, span, ctx);
    klet(m_s, map_v, b1, span, ctx)
}

#[cfg(test)]
mod d2_final_eight_tests {
    use crate::{CheckConfig, check_module_source_with_config};
    use zed_intern::Interner;
    use zed_span::FileId;

    fn run_both(src: &str, cfg: CheckConfig) {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        assert!(!t.diags.has_errors(), "type: {:?}", t.diags);
        crate::elab::lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner).expect("zir");
        crate::elab::lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner)
            .expect("kernel");
    }

    #[test]
    fn d2_close_final_eight() {
        let src = r#"
struct BaseA { x: int }
struct ChildA { import BaseA, x: int = 5, y: int = x + 1 }
fall(n: int) -> int | #bad = if n < 0 { #bad } else { n };
mk_bind_lp(n: int) { lp = loop i { initial .acc = 0; while i < n; .acc' = acc + i; }; lp }
post_div(c: bool) -> int { a = 1; if c { return 2; }; a }
push_annot(a: int) -> int { @after(a) m.stdout <- "hi"; a }
close_eight_fn(n: int) -> int | #bad {
  ch = ChildA();
  blp = mk_bind_lp(3);
  for k in [1, 2] { m.log <- "e"; };
  f1 = for k in [1, 2] { _ = fall(k); k };
  f2 = for k in [1, 2] { k; _ = fall(k); };
  lp_pt = loop i { initial acc = 0; while i < 2; acc' = acc + i; acc };
  lp_ann = loop i { initial .acc = 0; while i < 2; @after(i) m.stdout <- "l"; .acc' = acc + i; };
  lp_lb = loop i { initial .a = 0; initial .b = 1; while i < 3; prev = lp_lb::frames[i - 1] else #oob -> { .a = 0; .b = 0; }; .a' = prev.a + 1; .b' = prev.b + 1; };
  ch.y + blp.acc + blp::len + f1.len + f2.len + lp_pt + lp_ann.acc + lp_lb.a + post_div(true) + push_annot(n)
}
"#;
        run_both(src, CheckConfig::default());
        run_both(
            "f() -> int { lp = loop i { initial .acc = 0; while i < 3; if i == 0 { { p, q } = { .p = i; .q = i + 1; }; acc' = acc + p + q; } else { acc' = acc + 1; }; }; lp.acc }",
            CheckConfig::default(),
        );
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source_with_config(
            FileId(0),
            "fall(n: int) -> int | #bad = if n < 0 { #bad } else { n };\ng(c: bool) -> int | #bad { for k in [1, 2] { _ = k; }; f1 = for k in [1, 2] { fall(k); @after(k) fall(k); k }; for k in [1, 2] { fall(k) }; if c { a = 1; a; return 2; } else { f1.len } }",
            &mut interner,
            CheckConfig {
                enforce_uniform_blocks: false,
                dot_assign: false,
            },
        );
        assert!(!t.diags.has_errors(), "{:?}", t.diags);
        assert!(crate::elab::lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner).is_ok());
    }
}

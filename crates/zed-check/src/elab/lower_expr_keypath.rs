//! ZIR lowering for `R3-02a/keypaths` runtime keypath provenance queries
//! (`::keypath`, `::origin`, `origin.show`, `origin.keypath`, `::keypaths`,
//! `::names`, `keypaths(...)`, `keypath_shard(...)`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_zir::{
    ConstVal, EdgeFact, KeyPath, LineageTransform, OriginDescriptor, PrimOp, ValueId, ValueKeyPath,
    ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_remap::RemapStep;
use crate::keypath_check::{KeypathQuery, KeypathStepAst};

/// Completion frame for keypath provenance ZIR lowering.
pub(crate) struct KeypathZirStep {
    pub(crate) query: KeypathQuery,
    pub(crate) eval_count: usize,
    pub(crate) fact: EdgeFact,
    pub(crate) span: Span,
}

/// Schedules ZIR lowering for a checked [`KeypathQuery`] expression.
pub(crate) fn enter_zir_keypath(
    ctx: &mut ZirLowerer<'_>,
    query: KeypathQuery,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    _vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let exprs = collect_query_exprs(&query);
    let eval_count = exprs.len();
    work.push(LowerStep::Remap(Box::new(RemapStep::Keypath(
        KeypathZirStep {
            query,
            eval_count,
            fact,
            span,
        },
    ))));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for eid in exprs.into_iter().rev() {
        work.push(LowerStep::EnterExpr(eid));
    }
    Ok(())
}

/// Completes a [`KeypathZirStep`] frame and emits the corresponding `PrimOp::Keypath*`
/// (plus attaching `ValueKeyPath` metadata to `ZirModule::keypaths`).
pub(crate) fn run_zir_keypath_step(
    ctx: &mut ZirLowerer<'_>,
    step: KeypathZirStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let span = step.span;
    let out = match step.query {
        KeypathQuery::Show { steps, .. } => {
            let mut evals = drain_vals(vals, step.eval_count).into_iter();
            let target = evals.next().unwrap_or(ValueId(0));
            let mut args = Vec::with_capacity(1 + steps.len() * 2);
            args.push(target);
            push_step_args_zir(ctx, &steps, &mut evals, &mut args, span);
            ctx.emit_prim(ctx.cur_region, PrimOp::KeypathShow, &args, step.fact, span)
        }
        KeypathQuery::Origin {
            anchor,
            kind,
            steps,
            ..
        } => emit_zir_origin(ctx, vals, step.eval_count, anchor, kind, &steps, span),
        KeypathQuery::OriginShow(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::KeypathOriginShow,
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::OriginKeypath(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::TupleGet(1),
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::Entries(_) => {
            let recv = pop_val(vals);
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::KeypathEntries,
                &[recv],
                step.fact,
                span,
            )
        }
        KeypathQuery::LevelNames(names) => emit_level_names_tuple(ctx, &names, step.fact, span),
    };
    vals.push(out);
    Ok(())
}

fn emit_zir_origin(
    ctx: &mut ZirLowerer<'_>,
    vals: &mut Vec<ValueId>,
    eval_count: usize,
    anchor: String,
    kind: String,
    steps: &[KeypathStepAst],
    span: Span,
) -> ValueId {
    let mut evals = drain_vals(vals, eval_count).into_iter();
    let target = evals.next().unwrap_or(ValueId(0));
    let str_fact = EdgeFact::typed(ZirType::Str);
    let anchor_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Str(anchor),
        str_fact.clone(),
        span,
    );
    let kind_v = ctx.emit_const(ctx.cur_region, ConstVal::Str(kind), str_fact, span);
    let mut args = Vec::with_capacity(3 + steps.len() * 2);
    args.push(target);
    args.push(anchor_v);
    args.push(kind_v);
    push_step_args_zir(ctx, steps, &mut evals, &mut args, span);
    let origin_fact = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let out_v = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::KeypathOrigin,
        &args,
        origin_fact,
        span,
    );
    let vkp = ValueKeyPath::derived(
        out_v,
        target,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::with_span(span),
    );
    let _ = ctx.builder.attach_keypath(vkp);
    out_v
}

fn collect_query_exprs(query: &KeypathQuery) -> Vec<ExprId> {
    match query {
        KeypathQuery::Show { target, steps } | KeypathQuery::Origin { target, steps, .. } => {
            let mut out = Vec::with_capacity(1 + steps.len());
            out.push(*target);
            for s in steps {
                if let KeypathStepAst::Index(idx) = *s {
                    out.push(idx);
                }
            }
            out
        }
        KeypathQuery::OriginShow(e) | KeypathQuery::OriginKeypath(e) | KeypathQuery::Entries(e) => {
            vec![*e]
        }
        KeypathQuery::LevelNames(_) => Vec::new(),
    }
}

fn push_step_args_zir(
    ctx: &mut ZirLowerer<'_>,
    steps: &[KeypathStepAst],
    evals: &mut std::vec::IntoIter<ValueId>,
    args: &mut Vec<ValueId>,
    span: Span,
) {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let str_fact = EdgeFact::typed(ZirType::Str);
    for step in steps {
        match step {
            KeypathStepAst::Index(_) => {
                let k = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Int(Int::zero()),
                    int_fact.clone(),
                    span,
                );
                let v = evals.next().unwrap_or(ValueId(0));
                args.push(k);
                args.push(v);
            }
            KeypathStepAst::Field(name) => {
                let k = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Int(Int::from(2)),
                    int_fact.clone(),
                    span,
                );
                let v = ctx.emit_const(
                    ctx.cur_region,
                    ConstVal::Str(name.clone()),
                    str_fact.clone(),
                    span,
                );
                args.push(k);
                args.push(v);
            }
        }
    }
}

fn emit_level_names_tuple(
    ctx: &mut ZirLowerer<'_>,
    names: &[String],
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    if names.is_empty() {
        return ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        );
    }
    let str_fact = EdgeFact::typed(ZirType::Str);
    let items: Vec<ValueId> = names
        .iter()
        .map(|s| {
            ctx.emit_const(
                ctx.cur_region,
                ConstVal::Str(s.clone()),
                str_fact.clone(),
                span,
            )
        })
        .collect();
    ctx.emit_prim(ctx.cur_region, PrimOp::TupleMake, &items, fact, span)
}

/// Lowers `keypath_shard(kp, prefix_len, shard_count)` and `keypaths(coll)` prelude calls.
pub(crate) fn try_emit_keypath_prelude_call(
    ctx: &mut ZirLowerer<'_>,
    text: &str,
    args: &[ValueId],
    ret_fact: &EdgeFact,
    span: Span,
) -> Option<ValueId> {
    match (text, args) {
        ("keypath_shard", [_, _, _]) => Some(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::KeypathShard,
            args,
            ret_fact.clone(),
            span,
        )),
        ("keypaths", [x]) => Some(ctx.emit_prim(
            ctx.cur_region,
            PrimOp::KeypathEntries,
            &[*x],
            ret_fact.clone(),
            span,
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use crate::elab::lower_unit_to_kernel;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn keypath_level_names_and_remap_input_coord() {
        let src = r#"
main(c: bool) -> int = {
    m = Map((1, Map((2, 10))));
    labeled = m as r -> c -> v into row: r -> col: (c + 1) -> val: v;
    _id = m as r -> c -> v into c -> r -> v;
    _n1 = labeled::names;
    _n2 = (42)::names;
    _n3 = (if c then labeled else labeled)::names;
    _kp = keypaths(m);
    _sh = keypath_shard(m, 0, 2);
    1
};
"#;
        let mut interner = Interner::new();
        let (p, r, t, _) = elaborate_module_source(FileId(0), src, &mut interner).expect("elab");
        assert!(lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner).is_ok());
        assert!(
            super::collect_query_exprs(&crate::keypath_check::KeypathQuery::LevelNames(Vec::new()))
                .is_empty()
        );
    }
}

#[cfg(test)]
mod d1_cov_wave_a {
    use crate::coll_ops::CollectionOp;
    use crate::elab::kernel_bridge::KernelLowerer;
    use crate::elab::lower_expr_coll::enter_coll_op;
    use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
    use crate::elab::lower_expr_with::enter_must_consume_expr;
    use crate::elab::lower_gen::finish_ops::PostThetaBareFrame;
    use crate::elab::lower_gen::for_theta::maybe_append_broken_post_theta_frame;
    use crate::elab::lower_gen_for_ops::{classify_for_iter_fact, strip_union_atoms};
    use crate::elab::lower_gen_plan::attach_loop_plans_to_builder;
    use crate::elab::lower_local_decl::{
        enter_kernel_indexed_def, enter_kernel_local_decl, eval_kernel_loop_indexed_def,
        exec_zir_indexed_def, exec_zir_local_decl,
    };
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{Decl, DeclId, Expr, ExprId, PushTarget, Stmt};
    use zed_zir::{ConstVal, EdgeFact, RegionKind, ZirType};

    #[test]
    fn d1_wave_a_direct_defensive_branches() {
        let mut interner = Interner::new();
        let (mut parsed, resolved, typed, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym_out = interner.intern("out");
        let lit_e = parsed.arena.alloc_expr(Expr::Error, sp);
        let push_decl = parsed.arena.alloc_decl(
            Decl::Push {
                target: PushTarget {
                    path: vec![sym_out],
                    port: None,
                    keys: Vec::new(),
                },
                value: lit_e,
            },
            sp,
        );
        let err_stmt = parsed.arena.alloc_stmt(Stmt::Error, sp);

        let mut zctx = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let (reg, _) = zctx.create_region(RegionKind::Function, &[]);
        zctx.cur_region = reg;
        let mut work = Vec::new();
        let mut vals = Vec::new();

        // lower_expr_coll: invalid Map ctor & unsupported coll op
        assert!(
            enter_coll_op(
                &mut zctx,
                lit_e,
                CollectionOp::MapMake,
                Expr::Error,
                EdgeFact::unknown(),
                sp,
                &mut work,
            )
            .is_err()
        );
        assert!(
            enter_coll_op(
                &mut zctx,
                lit_e,
                CollectionOp::ArrayLen,
                Expr::Error,
                EdgeFact::unknown(),
                sp,
                &mut work,
            )
            .is_err()
        );

        // lower_gen/for_theta: maybe_append_broken_post_theta_frame (track_frames && has_barriers)
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let v_steps = zctx.emit_const(reg, ConstVal::Int(1.into()), int_f.clone(), sp);
        let v_map = zctx.emit_const(reg, ConstVal::Unit, EdgeFact::unknown(), sp);
        let v_broke = zctx.emit_const(reg, ConstVal::Bool(true), bool_f, sp);
        let v_bare = zctx.emit_const(reg, ConstVal::Int(2.into()), int_f.clone(), sp);
        let frame = PostThetaBareFrame {
            parent: reg,
            eval_reg: reg,
            guard_fail_atom: v_map,
            guard_gamma: None,
            steps: v_steps,
            frames_map: v_map,
            broke: v_broke,
            fallback_locals: None,
            track_frames: true,
            has_barriers: true,
            frame_bound: Some(4),
            frames_state_fact: EdgeFact::unknown(),
            bare_fact: int_f.clone(),
            out_fact: int_f,
            pre_val_len: 0,
            scope_mark: zctx.mark_scope(),
            span: sp,
        };
        let _ = maybe_append_broken_post_theta_frame(&mut zctx, &frame, v_bare);

        // lower_gen_for_ops: strip_union_atoms & classify_for_iter_fact
        let atom_ty = ZirType::Atom(Some(sym_out));
        assert!(strip_union_atoms(&atom_ty).1);
        assert!(strip_union_atoms(&ZirType::Unknown).1);
        let multi = ZirType::Union(vec![ZirType::Int, ZirType::Bool, atom_ty]);
        assert!(strip_union_atoms(&multi).1);
        let _ = classify_for_iter_fact(&EdgeFact::typed(ZirType::Int));

        // lower_gen_plan: missing gen_loop_plan early return
        attach_loop_plans_to_builder(&mut zctx, ExprId(u32::MAX));

        // lower_expr_with: non-R1 expression error
        assert!(enter_must_consume_expr(&zctx, lit_e, sp, &mut work).is_err());

        // lower_local_decl: missing DeclId & Decl::Push in ZIR + Kernel + missing indexed def
        assert!(exec_zir_local_decl(&mut zctx, DeclId(u32::MAX), sp, &mut work, &mut vals).is_ok());
        assert!(exec_zir_local_decl(&mut zctx, push_decl, sp, &mut work, &mut vals).is_ok());

        let mut kctx = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let mut items = Vec::new();
        let mut chunks = Vec::new();
        assert!(
            enter_kernel_local_decl(&mut kctx, DeclId(u32::MAX), sp, &mut items, &mut chunks)
                .is_ok()
        );
        assert!(enter_kernel_local_decl(&mut kctx, push_decl, sp, &mut items, &mut chunks).is_ok());
        assert!(eval_kernel_loop_indexed_def(&mut kctx, None, err_stmt, sym_out, sp).is_err());
        assert!(
            exec_zir_indexed_def(
                &mut zctx,
                (
                    crate::gen_check::IndexedDefKey::Decl(push_decl),
                    None,
                    sym_out,
                    sp
                ),
                (&[], lit_e, &[])
            )
            .is_err()
        );
        assert!(
            enter_kernel_indexed_def(
                &mut kctx,
                (None, sym_out, sp),
                (&[], lit_e, &[]),
                &mut items,
                &mut chunks
            )
            .is_err()
        );
        let idx_stmt = parsed.arena.alloc_stmt(
            Stmt::IndexedDef {
                name: sym_out,
                keys: Vec::new(),
                value: lit_e,
                boundaries: Vec::new(),
            },
            sp,
        );
        let mut kctx2 = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        assert!(eval_kernel_loop_indexed_def(&mut kctx2, None, idx_stmt, sym_out, sp).is_err());
        let _: Vec<LowerStep> = work;
    }
}

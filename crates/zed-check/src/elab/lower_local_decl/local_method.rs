//! Block-local `Decl::Method` elaboration for both [`ZirLowerer`] and [`KernelLowerer`].

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId, Param};
use zed_types::TypeNode;
use zed_zir::{EdgeFact, ParamSpec, RegionKind, ValueId};

use super::expr_refs_def;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_closure::{CaptureInputs, CaptureSet, compute_lambda_captures_for_expr};
use crate::elab::lower_expr_step::{LowerStep, SavedLambdaEnv, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;

/// Schedules ZIR lowering for a block-local `Decl::Method`.
pub(super) fn enter_zir_local_method(
    ctx: &mut ZirLowerer<'_>,
    decl_id: DeclId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .resolved
        .decl_def(decl_id)
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    if ctx.def_values.contains_key(&def_id) {
        return Ok(());
    }
    ctx.local_fn_params.insert(def_id, params.clone());
    ctx.local_method_defs.insert(def_id);
    let first = super::mutual_zir::CapturingRecMember {
        def_id,
        name,
        params: params.clone(),
        body,
        span,
    };
    if let Some(group) = super::mutual_zir::collect_capturing_rec_group(ctx, first, work) {
        return super::mutual_zir::lower_capturing_rec_zir_scc(ctx, group);
    }
    let fn_fact = ctx.def_fact(def_id);
    let cap_inputs = CaptureInputs {
        ast: ctx.ast,
        resolved: ctx.resolved,
        binder_defs: &ctx.binder_defs,
        outer_locals: &ctx.def_values,
        outer_scope_syms: &ctx.scope_syms,
        has_this: false,
    };
    let captures = compute_lambda_captures_for_expr(
        &cap_inputs,
        Some(ctx.typed),
        None,
        &params,
        body,
        &mut ctx.capture_scratch,
    );
    let (specs, cap_vids) = build_local_method_specs(ctx, def_id, &params, &captures);
    let (body_rid, body_params) = ctx.create_region(RegionKind::Lambda, &specs);
    let saved = swap_in_local_method_env(ctx, body_rid, &body_params, &params, &captures);
    let param_count = u32::try_from(1 + params.len()).unwrap_or(u32::MAX);
    work.push(LowerStep::BindLocalDef { def_id, name });
    work.push(LowerStep::FinishLambda {
        saved,
        body_rid,
        param_count,
        captures: cap_vids,
        fn_fact,
        span,
    });
    work.push(LowerStep::EnterExpr(body));
    Ok(())
}

fn method_receiver_fact(ctx: &ZirLowerer<'_>, def_id: DefId) -> EdgeFact {
    ctx.typed
        .def_type(def_id)
        .and_then(|fn_ty| match ctx.typed.arena.get(fn_ty) {
            Some(TypeNode::Fn { params, .. }) => params.first().copied(),
            _ => None,
        })
        .map_or_else(EdgeFact::unknown, |recv_ty| {
            lower_type_to_edge_fact(&ctx.typed.arena, recv_ty)
        })
}

fn build_local_method_specs(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    params: &[Param],
    captures: &CaptureSet,
) -> (Vec<ParamSpec>, Vec<ValueId>) {
    let mut cap_vids = Vec::with_capacity(captures.free_defs.len());
    let mut specs = Vec::with_capacity(1 + params.len() + captures.free_defs.len());
    specs.push(ParamSpec::new(method_receiver_fact(ctx, def_id)));
    for p in params {
        let p_fact = ctx
            .binder_defs
            .get(&(p.name, p.span))
            .and_then(|&d| ctx.typed.def_type(d))
            .map_or_else(EdgeFact::unknown, |t| {
                lower_type_to_edge_fact(&ctx.typed.arena, t)
            });
        specs.push(ParamSpec::named(p.name, p_fact));
    }
    for &cap_def in &captures.free_defs {
        if let Some(&outer_v) = ctx.def_values.get(&cap_def) {
            let cf = ctx
                .builder
                .module()
                .edge_fact(outer_v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            cap_vids.push(outer_v);
            specs.push(ParamSpec {
                name: ctx.resolved.def(cap_def).map(|info| info.name),
                fact: cf,
            });
        }
    }
    (specs, cap_vids)
}

fn swap_in_local_method_env(
    ctx: &mut ZirLowerer<'_>,
    body_rid: zed_zir::RegionId,
    body_params: &[ValueId],
    params: &[Param],
    captures: &CaptureSet,
) -> SavedLambdaEnv {
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };
    ctx.cur_region = body_rid;
    ctx.this_val = body_params.first().copied();
    for (i, p) in params.iter().enumerate() {
        if let (Some(&p_def), Some(&p_vid)) = (
            ctx.binder_defs.get(&(p.name, p.span)),
            body_params.get(i + 1),
        ) {
            ctx.def_values.insert(p_def, p_vid);
            ctx.scope_syms.insert(p.name, p_def);
        }
    }
    let mut cap_slot = 1 + params.len();
    for &cap_def in &captures.free_defs {
        if saved.def_values.contains_key(&cap_def)
            && let Some(&cv) = body_params.get(cap_slot)
        {
            ctx.def_values.insert(cap_def, cv);
            if let Some(info) = ctx.resolved.def(cap_def) {
                ctx.scope_syms.entry(info.name).or_insert(cap_def);
            }
            cap_slot += 1;
        }
    }
    saved
}

/// Schedules kernel-oracle lowering for a block-local `Decl::Method`.
#[expect(
    clippy::too_many_arguments,
    reason = "mirrors enter_kernel_local_fn signature"
)]
pub(super) fn enter_kernel_local_method(
    ctx: &mut KernelLowerer<'_>,
    decl_id: DeclId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .resolved
        .decl_def(decl_id)
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    ctx.func_infos.insert(
        def_id,
        KFuncInfo {
            name,
            params: params.clone(),
            is_method: true,
            body,
            span,
        },
    );
    let self_rec = expr_refs_def(ctx.ast, ctx.resolved, ctx.typed, body, def_id);
    let fn_sym = def_sym(def_id);
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name,
            synth: fn_sym,
        },
        KStep::PopNonTail,
        KStep::EnterKLambda {
            params,
            body,
            self_rec_sym: self_rec.then_some((name, fn_sym)),
            is_method: true,
            span,
        },
        KStep::PushNonTail,
    ]);
    items.push(KBlockItem::BindDef { sym: fn_sym, span });
    Ok(())
}

pub(super) fn build_rec_member_param_specs(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    params: &[Param],
    cap_facts: &[EdgeFact],
    cap_defs: &[DefId],
    cap_this: bool,
) -> (Vec<ParamSpec>, Vec<EdgeFact>, EdgeFact, bool) {
    let (fn_param_tys, ret_ty) = match ctx
        .typed
        .def_type(def_id)
        .and_then(|t| ctx.typed.arena.get(t).cloned())
    {
        Some(TypeNode::Fn { params: ps, ret }) => (ps.to_vec(), ret),
        _ => (Vec::new(), ctx.typed.arena.any),
    };
    let is_method = ctx.local_method_defs.contains(&def_id);
    let offset = usize::from(is_method);
    let mut specs = Vec::with_capacity(params.len() + offset + cap_facts.len());
    let mut param_facts = Vec::with_capacity(params.len() + offset);
    if is_method {
        let rty = fn_param_tys.first().copied().unwrap_or(ctx.typed.arena.any);
        let rf = lower_type_to_edge_fact(&ctx.typed.arena, rty);
        specs.push(ParamSpec::new(rf.clone()));
        param_facts.push(rf);
    }
    for (i, p) in params.iter().enumerate() {
        let pty = fn_param_tys
            .get(i + offset)
            .copied()
            .unwrap_or(ctx.typed.arena.any);
        let pf = lower_type_to_edge_fact(&ctx.typed.arena, pty);
        specs.push(ParamSpec::named(p.name, pf.clone()));
        param_facts.push(pf);
    }
    let cap_offset = usize::from(cap_this);
    if cap_this && let Some(tf) = cap_facts.first() {
        specs.push(ParamSpec::new(tf.clone()));
    }
    for (j, &d) in cap_defs.iter().enumerate() {
        let cf = cap_facts
            .get(j + cap_offset)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        specs.push(ParamSpec {
            name: ctx.resolved.def(d).map(|info| info.name),
            fact: cf,
        });
    }
    let ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, ret_ty);
    (specs, param_facts, ret_fact, is_method)
}

#[cfg(test)]
mod d1_cov_coll_and_closure {
    #[test]
    fn batch3_plan_coll_prim_exhaustive_and_untyped_interp_captures() {
        use crate::coll_ops::CollectionOp as O;
        use crate::elab::lower_coll_corpus::plan_coll_prim;
        for op in [
            O::ArrayGet,
            O::ArrayLen,
            O::ArrayPush,
            O::ArrayPop,
            O::ArraySet,
            O::ArraySlice,
            O::ArrayConcat,
            O::MapMake,
            O::MapGet,
            O::SetGet,
            O::MapSet,
            O::MapRemove,
            O::MapLen,
            O::MapContains,
            O::MapNotContains,
            O::MapKeys,
            O::MapValues,
            O::SetMake,
            O::SetInsert,
            O::SetRemove,
            O::SetLen,
            O::SetContains,
            O::SetNotContains,
            O::SetUnion,
            O::SetInter,
            O::SetDiff,
            O::BytesMake,
            O::BytesGet,
            O::BytesLen,
            O::BytesSlice,
            O::BytesConcat,
            O::StrLen,
            O::StrByteLen,
            O::StrCharAt,
            O::StrSlice,
            O::StrByteAt,
            O::StrBytes,
            O::StrCodepoints,
            O::StrSplit,
            O::StrLower,
            O::StrUpper,
            O::StrTrim,
            O::StrNfc,
            O::StrNfd,
            O::StrNfkc,
            O::StrNfkd,
            O::RangeGet,
            O::RangeLen,
            O::RangeContains,
            O::RangeNotContains,
            O::RangeSlice,
            O::SeqMake,
            O::SeqConcat,
            O::SeqRangeSummary,
        ] {
            let _ = plan_coll_prim(op);
        }
        // Exercise untyped compute_lambda_captures on StringInterp to cover record_interp_res_captures
        let src = r#"
outer(x: int) -> Utf8String {
    f = (k: int) -> "${x}";
    f(1)
}
"#;
        let mut interner = zed_intern::Interner::new();
        let parsed = zed_syntax::parse_module(zed_span::FileId(0), src, &mut interner);
        let prelude = crate::standard_prelude_with_collections(&mut interner);
        let resolved =
            zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut outer_locals = zed_hash::FastHashMap::default();
        let mut outer_scope_syms = zed_hash::FastHashMap::default();
        let mut binder_defs = zed_hash::FastHashMap::default();
        for raw in 0..resolved.defs.len() {
            let did = zed_resolve::DefId(raw as u32);
            outer_locals.insert(did, zed_zir::ValueId(raw as u32));
            if let Some(info) = resolved.def(did) {
                outer_scope_syms.insert(info.name, did);
                binder_defs.insert((info.name, info.span), did);
            }
        }
        let inputs = crate::elab::lower_closure::CaptureInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            binder_defs: &binder_defs,
            outer_locals: &outer_locals,
            outer_scope_syms: &outer_scope_syms,
            has_this: false,
        };
        let mut scratch =
            crate::elab::lower_closure::CaptureScratch::with_defs(resolved.defs.len());
        for raw in 0..parsed.arena.expr_count() {
            let eid = zed_syntax::ast::ExprId(raw as u32);
            if let Some(zed_syntax::ast::Expr::Lambda { params, body, .. }) = parsed.arena.expr(eid)
            {
                let _ = crate::elab::lower_closure::compute_lambda_captures(
                    &inputs,
                    params,
                    *body,
                    &mut scratch,
                );
            }
        }
    }
}

#[cfg(test)]
mod d1_cov_wave_e {
    use crate::elab::lower_expr_step::ZirLowerer;
    use crate::elab::lower_gen_branch::deps::TreeDepCache;
    use crate::elab::lower_gen_branch::{
        GenTreeState, TreeFrame, TreeMode, enter_tree_node, resume_gen_tree_stmt,
        resume_gen_tree_val, start_gen_tree,
    };
    use crate::elaborate_module_source;
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{BindTarget, Expr, ExprId, Stmt};
    use zed_zir::{ConstVal, EdgeFact, RegionKind, ZirType};

    #[test]
    fn d1_wave_e_gen_branch_and_deps_edges() {
        let mut interner = Interner::new();
        let (mut parsed, resolved, typed, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym_x = interner.intern("x");
        let e_err = parsed.arena.alloc_expr(Expr::Error, sp);
        let s_brk = parsed.arena.alloc_stmt(Stmt::Break, sp);
        let blk_brk = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s_brk],
                tail: None,
            },
            sp,
        );
        let if_active = parsed.arena.alloc_expr(
            Expr::If {
                cond: e_err,
                then_branch: blk_brk,
                else_branch: None,
            },
            sp,
        );
        let if_inactive = parsed.arena.alloc_expr(
            Expr::If {
                cond: e_err,
                then_branch: e_err,
                else_branch: None,
            },
            sp,
        );
        let s_bind_act = parsed.arena.alloc_stmt(
            Stmt::Bind {
                targets: vec![BindTarget::Name(sym_x)],
                value: if_active,
                local: false,
                ty: None,
            },
            sp,
        );
        let s_expr = parsed.arena.alloc_stmt(Stmt::Expr(e_err), sp);
        let blk_bind = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s_bind_act, s_expr],
                tail: None,
            },
            sp,
        );
        let blk_plain = parsed.arena.alloc_expr(
            Expr::Block {
                stmts: vec![s_expr],
                tail: None,
            },
            sp,
        );

        let mut brk_levels = FastHashMap::default();
        brk_levels.insert(s_brk, 0u32);
        let mode = TreeMode::Break {
            target_level: Some(0),
        };
        let mut deps = TreeDepCache::default();
        for b in [blk_bind, blk_plain] {
            let _ = deps.block_plan(&parsed.arena, &interner, &mode, &brk_levels, b);
        }
        for e in [if_inactive, ExprId(u32::MAX)] {
            let _ = deps.is_active(&parsed.arena, &interner, &mode, &brk_levels, e);
        }
        let mut zctx = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
        let (reg, _) = zctx.create_region(RegionKind::Function, &[]);
        zctx.cur_region = reg;
        let v0 = zctx.emit_const(
            reg,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        );

        let mut st = GenTreeState::new_break(Some(0), sp);
        let _ = enter_tree_node(&mut zctx, &mut st, ExprId(u32::MAX), &brk_levels);
        st.frames.push(TreeFrame::MutSlot(0));
        st.cur_vals.clear();
        let _ = resume_gen_tree_val(&mut zctx, &mut st, v0, &brk_levels);
        st.frames.push(TreeFrame::MutSlot(0));
        let _ = resume_gen_tree_stmt(&mut zctx, &mut st, &brk_levels);
        let _ = start_gen_tree(
            &mut zctx,
            &mut GenTreeState::new_break(Some(0), sp),
            blk_bind,
            &brk_levels,
        );
    }
}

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
    let fn_fact = ctx.def_fact(def_id);
    ctx.local_fn_params.insert(def_id, params.clone());
    ctx.local_method_defs.insert(def_id);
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
    let outer_defs = std::mem::take(&mut ctx.def_values);
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: outer_defs.clone(),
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
        if outer_defs.contains_key(&cap_def)
            && let Some(&cv) = body_params.get(cap_slot)
        {
            ctx.def_values.insert(cap_def, cv);
            if let Some(info) = ctx.resolved.def(cap_def) {
                ctx.scope_syms.insert(info.name, cap_def);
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

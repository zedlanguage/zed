//! Canonical `show(x) -> Utf8String` ZIR lowering (`R1-07b/lower-expr`)
//! driven by [`super::lower_show_plan::ShowPlan`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_types::TypeId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParamSpec, PrimOp, RegionId, RegionKind, TypeTestCarrier,
    TypeTestSpec, ValueId, ZirType,
};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_is::emit_zir_type_test;
use crate::elab::lower_show_plan::{ShowBranch, ShowPlan, classify_show_plan, dynamic_scalar_spec};
use crate::elab::lower_ty::lower_type_to_edge_fact;

/// Emits ZIR nodes formatting `arg` (of static type `arg_ty`) as a canonical `Utf8String`.
pub(crate) fn emit_zir_show(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    arg_ty: Option<TypeId>,
    span: Span,
) -> ValueId {
    emit_zir_show_depth(ctx, arg, arg_ty, 0, span)
}

fn emit_zir_show_depth(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    arg_ty: Option<TypeId>,
    depth: usize,
    span: Span,
) -> ValueId {
    let str_f = EdgeFact::typed(ZirType::Str);
    match classify_show_plan(&ctx.typed.arena, ctx.interner, arg_ty, depth) {
        ShowPlan::IdentityStr => arg,
        ShowPlan::CastToStr => {
            ctx.emit_prim(ctx.cur_region, PrimOp::CastToStr, &[arg], str_f, span)
        }
        ShowPlan::CastF32ToStr => {
            ctx.emit_prim(ctx.cur_region, PrimOp::CastF32ToStr, &[arg], str_f, span)
        }
        ShowPlan::ConstStr(s) => emit_str_const(ctx, s, span),
        ShowPlan::AtomPayload {
            tag: _,
            name,
            payload,
        } => {
            let pay_fact = lower_type_to_edge_fact(&ctx.typed.arena, payload);
            let pay_v = ctx.emit_prim(ctx.cur_region, PrimOp::AtomPayload, &[arg], pay_fact, span);
            let pay_s = emit_zir_show_depth(ctx, pay_v, Some(payload), depth + 1, span);
            let prefix = emit_str_const(ctx, format!("#{name}("), span);
            let close = emit_str_const(ctx, ")".to_owned(), span);
            let left = concat_zir_str(ctx, prefix, pay_s, span);
            concat_zir_str(ctx, left, close, span)
        }
        ShowPlan::Record(fields) => emit_zir_show_record(ctx, arg, &fields, depth, span),
        ShowPlan::Tuple(elems) => emit_zir_show_tuple(ctx, arg, &elems, depth, span),
        ShowPlan::Array(elem_ty) => emit_zir_show_array(ctx, arg, elem_ty, depth, span),
        ShowPlan::Union { branches, fallback } => {
            emit_zir_show_union(ctx, arg, &branches, &fallback, depth, span)
        }
        ShowPlan::DynamicAny => emit_zir_show_dynamic_any(ctx, arg, span),
    }
}

fn emit_zir_show_record(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    fields: &[(SymId, String, TypeId)],
    depth: usize,
    span: Span,
) -> ValueId {
    let mut acc = emit_str_const(ctx, "{ ".to_owned(), span);
    for (idx, (sym, name, fty)) in fields.iter().enumerate() {
        let prefix = if idx == 0 {
            format!("{name}: ")
        } else {
            format!(", {name}: ")
        };
        let p_v = emit_str_const(ctx, prefix, span);
        acc = concat_zir_str(ctx, acc, p_v, span);
        let f_fact = lower_type_to_edge_fact(&ctx.typed.arena, *fty);
        let fv = ctx.emit_prim(
            ctx.cur_region,
            PrimOp::RecordGet(*sym),
            &[arg],
            f_fact,
            span,
        );
        let fs = emit_zir_show_depth(ctx, fv, Some(*fty), depth + 1, span);
        acc = concat_zir_str(ctx, acc, fs, span);
    }
    let close = emit_str_const(ctx, " }".to_owned(), span);
    concat_zir_str(ctx, acc, close, span)
}

fn emit_zir_show_tuple(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    elems: &[TypeId],
    depth: usize,
    span: Span,
) -> ValueId {
    let mut acc = emit_str_const(ctx, "(".to_owned(), span);
    for (idx, &ety) in elems.iter().enumerate() {
        if idx > 0 {
            let sep = emit_str_const(ctx, ", ".to_owned(), span);
            acc = concat_zir_str(ctx, acc, sep, span);
        }
        let e_fact = lower_type_to_edge_fact(&ctx.typed.arena, ety);
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        let ev = ctx.emit_prim(ctx.cur_region, PrimOp::TupleGet(slot), &[arg], e_fact, span);
        let es = emit_zir_show_depth(ctx, ev, Some(ety), depth + 1, span);
        acc = concat_zir_str(ctx, acc, es, span);
    }
    let close = emit_str_const(ctx, ")".to_owned(), span);
    concat_zir_str(ctx, acc, close, span)
}

fn emit_zir_show_array(
    ctx: &mut ZirLowerer<'_>,
    arr: ValueId,
    elem_ty: TypeId,
    depth: usize,
    span: Span,
) -> ValueId {
    let parent = ctx.cur_region;
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let len = ctx.emit_prim(parent, PrimOp::ArrayLen, &[arr], int_f.clone(), span);
    let zero = ctx.emit_const(parent, ConstVal::Int(Int::zero()), int_f.clone(), span);
    let is_empty = ctx.emit_prim(parent, PrimOp::Eq, &[len, zero], bool_f.clone(), span);

    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = empty_rid;
    let empty_s = emit_str_const(ctx, "[]".to_owned(), span);
    ctx.set_region_results(empty_rid, &[empty_s]);

    let non_empty_rid = emit_zir_show_non_empty_array(
        ctx,
        (arr, len, zero, elem_ty),
        (&int_f, &bool_f, &str_f),
        depth,
        span,
    );
    ctx.cur_region = parent;
    ctx.emit_gamma(
        parent,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        &str_f,
        span,
    )
}

fn emit_zir_show_non_empty_array(
    ctx: &mut ZirLowerer<'_>,
    cfg: (ValueId, ValueId, ValueId, TypeId),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    depth: usize,
    span: Span,
) -> RegionId {
    let (arr, len, zero, elem_ty) = cfg;
    let (int_f, bool_f, str_f) = facts;
    let elem_f = lower_type_to_edge_fact(&ctx.typed.arena, elem_ty);
    let (non_empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = non_empty_rid;
    let first_el = ctx.emit_prim(
        non_empty_rid,
        PrimOp::ArrayGet,
        &[arr, zero],
        elem_f.clone(),
        span,
    );
    let first_s = emit_zir_show_depth(ctx, first_el, Some(elem_ty), depth + 1, span);
    let open_b = emit_str_const(ctx, "[".to_owned(), span);
    let init_acc = concat_zir_str(ctx, open_b, first_s, span);

    let one = ctx.emit_const(
        non_empty_rid,
        ConstVal::Int(Int::one()),
        int_f.clone(),
        span,
    );
    let has_more = ctx.emit_prim(non_empty_rid, PrimOp::Lt, &[one, len], bool_f.clone(), span);

    let (single_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(single_rid, &[init_acc]);

    let (loop_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let theta_rid = build_show_array_theta(
        ctx,
        (arr, len, one, elem_ty, elem_f),
        (int_f, bool_f, str_f),
        depth,
        span,
    );
    let theta_res = ctx.builder.emit_theta(
        loop_rid,
        theta_rid,
        &[one, init_acc],
        &[int_f.clone(), str_f.clone()],
        span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let final_acc = theta_outs.get(1).copied().unwrap_or(init_acc);
    ctx.set_region_results(loop_rid, &[final_acc]);

    ctx.cur_region = non_empty_rid;
    let body_s = ctx.emit_gamma(
        non_empty_rid,
        has_more,
        &[],
        &[single_rid, loop_rid],
        str_f,
        span,
    );
    let close_b = emit_str_const(ctx, "]".to_owned(), span);
    let full_s = concat_zir_str(ctx, body_s, close_b, span);
    ctx.set_region_results(non_empty_rid, &[full_s]);
    non_empty_rid
}

fn build_show_array_theta(
    ctx: &mut ZirLowerer<'_>,
    cfg: (ValueId, ValueId, ValueId, TypeId, EdgeFact),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    depth: usize,
    span: Span,
) -> RegionId {
    let (arr, len, one, elem_ty, elem_f) = cfg;
    let (int_f, bool_f, str_f) = facts;
    let saved = ctx.cur_region;
    let (theta_rid, t_params) = ctx.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
    );
    ctx.cur_region = theta_rid;
    let (idx, acc) = (t_params[0], t_params[1]);
    let el = ctx.emit_prim(theta_rid, PrimOp::ArrayGet, &[arr, idx], elem_f, span);
    let el_s = emit_zir_show_depth(ctx, el, Some(elem_ty), depth + 1, span);
    let sep = emit_str_const(ctx, ", ".to_owned(), span);
    let piece = concat_zir_str(ctx, sep, el_s, span);
    let next_acc = concat_zir_str(ctx, acc, piece, span);
    let next_idx = ctx.emit_prim(theta_rid, PrimOp::Add, &[idx, one], int_f.clone(), span);
    let cont = ctx.emit_prim(
        theta_rid,
        PrimOp::Lt,
        &[next_idx, len],
        bool_f.clone(),
        span,
    );
    ctx.set_region_results(theta_rid, &[cont, next_idx, next_acc]);
    ctx.cur_region = saved;
    theta_rid
}

fn emit_zir_show_branch(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    br: &ShowBranch,
    depth: usize,
    span: Span,
) -> ValueId {
    let str_f = EdgeFact::typed(ZirType::Str);
    match *br {
        ShowBranch::CastToStr => {
            ctx.emit_prim(ctx.cur_region, PrimOp::CastToStr, &[arg], str_f, span)
        }
        ShowBranch::CastF32ToStr => {
            ctx.emit_prim(ctx.cur_region, PrimOp::CastF32ToStr, &[arg], str_f, span)
        }
        ShowBranch::Typed(ty) => emit_zir_show_depth(ctx, arg, Some(ty), depth + 1, span),
    }
}

fn emit_zir_show_union(
    ctx: &mut ZirLowerer<'_>,
    arg: ValueId,
    branches: &[(TypeTestSpec, ShowBranch)],
    fallback: &ShowBranch,
    depth: usize,
    span: Span,
) -> ValueId {
    let saved = ctx.cur_region;
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut frames: Vec<(RegionId, ValueId, RegionId, RegionId)> =
        Vec::with_capacity(branches.len());

    for (spec, br) in branches {
        let parent = ctx.cur_region;
        let pred = emit_zir_type_test(ctx, spec, arg, span);
        let (hit_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.cur_region = hit_rid;
        let hit_val = emit_zir_show_branch(ctx, arg, br, depth, span);
        ctx.set_region_results(hit_rid, &[hit_val]);

        let (miss_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        frames.push((parent, pred, miss_rid, hit_rid));
        ctx.cur_region = miss_rid;
    }

    let mut cur_val = emit_zir_show_branch(ctx, arg, fallback, depth, span);
    while let Some((parent, pred, miss_rid, hit_rid)) = frames.pop() {
        ctx.set_region_results(miss_rid, &[cur_val]);
        ctx.cur_region = parent;
        cur_val = ctx.emit_gamma(parent, pred, &[], &[miss_rid, hit_rid], &str_f, span);
    }
    ctx.cur_region = saved;
    cur_val
}

fn emit_zir_show_dynamic_any(ctx: &mut ZirLowerer<'_>, arg: ValueId, span: Span) -> ValueId {
    let saved = ctx.cur_region;
    let str_f = EdgeFact::typed(ZirType::Str);
    let scalar_pred = emit_zir_type_test(ctx, &dynamic_scalar_spec(), arg, span);
    let (sc_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = sc_hit;
    let sc_val = ctx.emit_prim(sc_hit, PrimOp::CastToStr, &[arg], str_f.clone(), span);
    ctx.set_region_results(sc_hit, &[sc_val]);

    let (sc_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = sc_miss;
    let unit_pred = emit_zir_type_test(
        ctx,
        &TypeTestSpec::carrier(TypeTestCarrier::Unit, false),
        arg,
        span,
    );
    let (u_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = u_hit;
    let u_val = emit_str_const(ctx, "()".to_owned(), span);
    ctx.set_region_results(u_hit, &[u_val]);

    let (u_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = u_miss;
    let atom_pred = ctx.emit_prim(
        u_miss,
        PrimOp::IsAnyAtom,
        &[arg],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (a_hit, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = a_hit;
    let a_val = emit_str_const(ctx, "#atom".to_owned(), span);
    ctx.set_region_results(a_hit, &[a_val]);

    let (a_miss, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.cur_region = a_miss;
    let fb_val = emit_str_const(ctx, "<value>".to_owned(), span);
    ctx.set_region_results(a_miss, &[fb_val]);

    ctx.cur_region = u_miss;
    let m2 = ctx.emit_gamma(u_miss, atom_pred, &[], &[a_miss, a_hit], &str_f, span);
    ctx.set_region_results(u_miss, &[m2]);
    ctx.cur_region = sc_miss;
    let m1 = ctx.emit_gamma(sc_miss, unit_pred, &[], &[u_miss, u_hit], &str_f, span);
    ctx.set_region_results(sc_miss, &[m1]);
    ctx.cur_region = saved;
    ctx.emit_gamma(saved, scalar_pred, &[], &[sc_miss, sc_hit], &str_f, span)
}

fn emit_str_const(ctx: &mut ZirLowerer<'_>, s: String, span: Span) -> ValueId {
    ctx.emit_const(
        ctx.cur_region,
        ConstVal::Str(s),
        EdgeFact::typed(ZirType::Str),
        span,
    )
}

fn concat_zir_str(ctx: &mut ZirLowerer<'_>, a: ValueId, b: ValueId, span: Span) -> ValueId {
    ctx.emit_prim(
        ctx.cur_region,
        PrimOp::Add,
        &[a, b],
        EdgeFact::typed(ZirType::Str),
        span,
    )
}

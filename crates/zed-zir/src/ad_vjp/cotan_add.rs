//! Strictly iterative structural cotangent addition over scalars, `Tuple`s,
//! `Record`s, and arbitrarily nested persistent `Array`s (zero native recursion).
//!
//! Treats empty arrays `[]` as the additive zero identity (`[] + b = b`,
//! `a + [] = a`) so sparse structural cotangents produced by `TupleGet`,
//! `RecordGet`, and unused `Gamma` branches accumulate without shape loss.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;

use crate::ad_jvp::carrier::{join_scalar_tangent_ty, join_tangent_types, scalar_carrier_of};
use crate::ad_jvp::emit::JvpBuilder;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};

struct ArrayAddFinish {
    parent: RegionId,
    va: ValueId,
    vb: ValueId,
    len_a: ValueId,
    len_b: ValueId,
    a_pos: ValueId,
    br_a_empty: RegionId,
    br_a_pos: RegionId,
    ap_params: Vec<ValueId>,
    br_b_empty: RegionId,
    br_both: RegionId,
    both_params: Vec<ValueId>,
    theta_body: RegionId,
    tb_params: Vec<ValueId>,
    out_arr_ty: ZirType,
}

enum AddFrame {
    Enter(RegionId, ValueId, ZirType, ValueId, ZirType),
    MakeTuple(RegionId, usize, ZirType),
    MakeRecord(RegionId, Vec<SymId>, ZirType),
    FinishArray(Box<ArrayAddFinish>),
}

/// Strictly iterative structural cotangent addition over scalars, tuples,
/// records, and arbitrarily nested persistent arrays (zero native recursion).
#[expect(
    clippy::too_many_arguments,
    reason = "structural cotangent adder takes builder, region, operands, types, kink atom, span"
)]
pub(crate) fn emit_cotan_add(
    builder: &mut JvpBuilder,
    region: RegionId,
    a: ValueId,
    a_ty: &ZirType,
    b: ValueId,
    b_ty: &ZirType,
    not_diff_atom: Option<SymId>,
    span: Span,
) -> (ValueId, ZirType) {
    let out_ty = join_tangent_types(a_ty, b_ty, not_diff_atom);
    let mut frames = vec![AddFrame::Enter(region, a, a_ty.clone(), b, b_ty.clone())];
    let mut built: Vec<ValueId> = Vec::new();
    while let Some(frame) = frames.pop() {
        step_cotan_add(builder, frame, not_diff_atom, &mut frames, &mut built, span);
    }
    let val = built.pop().unwrap_or(a);
    (val, out_ty)
}

fn step_cotan_add(
    builder: &mut JvpBuilder,
    frame: AddFrame,
    not_diff_atom: Option<SymId>,
    frames: &mut Vec<AddFrame>,
    built: &mut Vec<ValueId>,
    span: Span,
) {
    match frame {
        AddFrame::Enter(reg, va, ta, vb, tb) => {
            enter_cotan_add(
                builder,
                reg,
                va,
                ta,
                vb,
                tb,
                not_diff_atom,
                frames,
                built,
                span,
            );
        }
        AddFrame::MakeTuple(reg, len, ty) => {
            let start = built.len().saturating_sub(len);
            let args = built.split_off(start);
            built.push(builder.emit_prim_ty(reg, PrimOp::TupleMake, &args, ty, span));
        }
        AddFrame::MakeRecord(reg, names, ty) => {
            let start = built.len().saturating_sub(names.len());
            let vals = built.split_off(start);
            let mut args = Vec::with_capacity(names.len() * 2);
            for (name, val) in names.into_iter().zip(vals) {
                let k = builder.emit_const_ty(
                    reg,
                    ConstVal::Atom(name),
                    ZirType::Atom(Some(name)),
                    span,
                );
                args.push(k);
                args.push(val);
            }
            built.push(builder.emit_prim_ty(reg, PrimOp::RecordMake, &args, ty, span));
        }
        AddFrame::FinishArray(fin) => {
            let elem_sum = built.pop().unwrap_or(ValueId(0));
            built.push(finish_array_add(builder, *fin, elem_sum, span));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative structural cotangent add dispatcher handles scalar/tuple/record/array"
)]
fn enter_cotan_add(
    builder: &mut JvpBuilder,
    reg: RegionId,
    va: ValueId,
    ta: ZirType,
    vb: ValueId,
    tb: ZirType,
    not_diff_atom: Option<SymId>,
    frames: &mut Vec<AddFrame>,
    built: &mut Vec<ValueId>,
    span: Span,
) {
    if let Some(carrier) = scalar_carrier_of(&ta).or_else(|| scalar_carrier_of(&tb)) {
        let sum_ty = join_scalar_tangent_ty(carrier, Some(&ta), Some(&tb), not_diff_atom);
        built.push(builder.emit_prim_ty(reg, PrimOp::Add, &[va, vb], sum_ty, span));
        return;
    }
    match (ta, tb) {
        (ZirType::Tuple(ea), ZirType::Tuple(eb)) if ea.len() == eb.len() => {
            let joined = join_tangent_types(
                &ZirType::Tuple(ea.clone()),
                &ZirType::Tuple(eb.clone()),
                not_diff_atom,
            );
            frames.push(AddFrame::MakeTuple(reg, ea.len(), joined));
            for (i, (fa, fb)) in ea.into_iter().zip(eb).enumerate().rev() {
                let ga =
                    builder.emit_prim_ty(reg, PrimOp::TupleGet(i as u32), &[va], fa.clone(), span);
                let gb =
                    builder.emit_prim_ty(reg, PrimOp::TupleGet(i as u32), &[vb], fb.clone(), span);
                frames.push(AddFrame::Enter(reg, ga, fa, gb, fb));
            }
        }
        (ZirType::Record(fa), ZirType::Record(fb)) if fa.len() == fb.len() => {
            let joined = join_tangent_types(
                &ZirType::Record(fa.clone()),
                &ZirType::Record(fb.clone()),
                not_diff_atom,
            );
            let names: Vec<SymId> = fa.iter().map(|(k, _)| *k).collect();
            frames.push(AddFrame::MakeRecord(reg, names, joined));
            for (name, tfa) in fa.into_iter().rev() {
                let tfb = fb
                    .iter()
                    .find(|(k, _)| *k == name)
                    .map_or(&tfa, |(_, t)| t)
                    .clone();
                let ga =
                    builder.emit_prim_ty(reg, PrimOp::RecordGet(name), &[va], tfa.clone(), span);
                let gb =
                    builder.emit_prim_ty(reg, PrimOp::RecordGet(name), &[vb], tfb.clone(), span);
                frames.push(AddFrame::Enter(reg, ga, tfa, gb, tfb));
            }
        }
        (ZirType::Array(ea), ZirType::Array(eb)) => {
            begin_array_add(builder, reg, va, *ea, vb, *eb, not_diff_atom, frames, span);
        }
        _ => {
            built.push(builder.emit_const_ty(reg, ConstVal::Unit, ZirType::Unit, span));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "array elementwise cotangent add setup with empty-array identity"
)]
fn begin_array_add(
    builder: &mut JvpBuilder,
    parent: RegionId,
    va: ValueId,
    ea: ZirType,
    vb: ValueId,
    eb: ZirType,
    not_diff_atom: Option<SymId>,
    frames: &mut Vec<AddFrame>,
    span: Span,
) {
    let elem_ty = join_tangent_types(&ea, &eb, not_diff_atom);
    let out_arr_ty = ZirType::Array(Box::new(elem_ty));
    let arr_a_ty = ZirType::Array(Box::new(ea.clone()));
    let arr_b_ty = ZirType::Array(Box::new(eb.clone()));
    let len_a = builder.emit_prim_ty(parent, PrimOp::ArrayLen, &[va], ZirType::Int, span);
    let len_b = builder.emit_prim_ty(parent, PrimOp::ArrayLen, &[vb], ZirType::Int, span);
    let z0 = builder.emit_const_ty(parent, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let a_pos = builder.emit_prim_ty(parent, PrimOp::Gt, &[len_a, z0], ZirType::Bool, span);

    let g_specs = [
        ParamSpec::typed(None, arr_a_ty.clone()),
        ParamSpec::typed(None, arr_b_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_a_empty, ae_p) = builder.create_region(RegionKind::GammaBranch, &g_specs);
    builder.set_region_results(br_a_empty, &[ae_p[1]]);

    let (br_a_pos, ap_params) = builder.create_region(RegionKind::GammaBranch, &g_specs);
    let (br_b_empty, be_p) = builder.create_region(RegionKind::GammaBranch, &g_specs[..3]);
    builder.set_region_results(br_b_empty, &[be_p[0]]);

    let (br_both, both_params) = builder.create_region(RegionKind::GammaBranch, &g_specs[..3]);
    let tb_specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, out_arr_ty.clone()),
        ParamSpec::typed(None, arr_a_ty),
        ParamSpec::typed(None, arr_b_ty),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (theta_body, tb_params) = builder.create_region(RegionKind::ThetaBody, &tb_specs);
    let idx = tb_params[0];
    let ga = builder.emit_prim_ty(
        theta_body,
        PrimOp::ArrayGet,
        &[tb_params[2], idx],
        ea.clone(),
        span,
    );
    let gb = builder.emit_prim_ty(
        theta_body,
        PrimOp::ArrayGet,
        &[tb_params[3], idx],
        eb.clone(),
        span,
    );

    frames.push(AddFrame::FinishArray(Box::new(ArrayAddFinish {
        parent,
        va,
        vb,
        len_a,
        len_b,
        a_pos,
        br_a_empty,
        br_a_pos,
        ap_params,
        br_b_empty,
        br_both,
        both_params,
        theta_body,
        tb_params,
        out_arr_ty,
    })));
    frames.push(AddFrame::Enter(theta_body, ga, ea, gb, eb));
}

fn finish_array_add(
    builder: &mut JvpBuilder,
    fin: ArrayAddFinish,
    elem_sum: ValueId,
    span: Span,
) -> ValueId {
    let res_arr = emit_array_add_theta(builder, &fin, elem_sum, span);
    builder.set_region_results(fin.br_both, &[res_arr]);

    let z_b = builder.emit_const_ty(fin.br_a_pos, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let b_pos = builder.emit_prim_ty(
        fin.br_a_pos,
        PrimOp::Gt,
        &[fin.ap_params[3], z_b],
        ZirType::Bool,
        span,
    );
    let inner_outs = builder.emit_gamma(
        fin.br_a_pos,
        b_pos,
        &[fin.ap_params[0], fin.ap_params[1], fin.ap_params[2]],
        &[fin.br_b_empty, fin.br_both],
        &[EdgeFact::typed(fin.out_arr_ty.clone())],
        span,
    );
    let inner_res = inner_outs.first().copied().unwrap_or(fin.ap_params[0]);
    builder.set_region_results(fin.br_a_pos, &[inner_res]);

    let g_outs = builder.emit_gamma(
        fin.parent,
        fin.a_pos,
        &[fin.va, fin.vb, fin.len_a, fin.len_b],
        &[fin.br_a_empty, fin.br_a_pos],
        &[EdgeFact::typed(fin.out_arr_ty)],
        span,
    );
    g_outs.first().copied().unwrap_or(fin.va)
}

fn emit_array_add_theta(
    builder: &mut JvpBuilder,
    fin: &ArrayAddFinish,
    elem_sum: ValueId,
    span: Span,
) -> ValueId {
    let (idx, acc, ta, tb, tlen) = (
        fin.tb_params[0],
        fin.tb_params[1],
        fin.tb_params[2],
        fin.tb_params[3],
        fin.tb_params[4],
    );
    let one = builder.emit_const_ty(
        fin.theta_body,
        ConstVal::Int(Int::one()),
        ZirType::Int,
        span,
    );
    let next_idx =
        builder.emit_prim_ty(fin.theta_body, PrimOp::Add, &[idx, one], ZirType::Int, span);
    let next_acc = builder.emit_prim_ty(
        fin.theta_body,
        PrimOp::ArrayPush,
        &[acc, elem_sum],
        fin.out_arr_ty.clone(),
        span,
    );
    let cont = builder.emit_prim_ty(
        fin.theta_body,
        PrimOp::Lt,
        &[next_idx, tlen],
        ZirType::Bool,
        span,
    );
    builder.set_region_results(fin.theta_body, &[cont, next_idx, next_acc, ta, tb, tlen]);

    let z0 = builder.emit_const_ty(fin.br_both, ConstVal::Int(Int::zero()), ZirType::Int, span);
    let init_acc = builder.emit_prim_ty(
        fin.br_both,
        PrimOp::ArrayMake,
        &[],
        fin.out_arr_ty.clone(),
        span,
    );
    let a_ty = builder
        .module()
        .edge_fact(fin.both_params[0])
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    let b_ty = builder
        .module()
        .edge_fact(fin.both_params[1])
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    let th_outs = builder.emit_theta(
        fin.br_both,
        fin.theta_body,
        &[
            z0,
            init_acc,
            fin.both_params[0],
            fin.both_params[1],
            fin.both_params[2],
        ],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(fin.out_arr_ty.clone()),
            EdgeFact::typed(a_ty),
            EdgeFact::typed(b_ty),
            EdgeFact::typed(ZirType::Int),
        ],
        span,
    );
    th_outs.get(1).copied().unwrap_or(init_acc)
}

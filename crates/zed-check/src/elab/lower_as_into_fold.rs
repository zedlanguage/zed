//! ZIR reduction lowering for truncated calculus-register `as`/`into` clauses
//! using structured `Theta`/`Gamma` map-level folds over existing `zed-zir` ops.

use zed_intern::{Interner, SymId};
use zed_kernel::Prim;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_types::{TypeArena, TypeId};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::group::CheckedAsInto;

/// Supported calculus-register `as`/`into` reduction operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReducerOp {
    Add,
    Mul,
    Concat,
    And,
    Or,
}

impl ReducerOp {
    /// Parses a surface reduction operator token into its typed [`ReducerOp`].
    pub(crate) fn parse(op: &str) -> Option<Self> {
        match op {
            "+" => Some(Self::Add),
            "*" => Some(Self::Mul),
            "++" => Some(Self::Concat),
            "&&" => Some(Self::And),
            "||" => Some(Self::Or),
            _ => None,
        }
    }

    /// Maps this reducer to its exact `zed-kernel` [`Prim`] operator.
    pub(crate) const fn to_kernel_prim(self) -> Prim {
        match self {
            Self::Add => Prim::Add,
            Self::Mul => Prim::Mul,
            Self::Concat => Prim::Concat,
            Self::And => Prim::And,
            Self::Or => Prim::Or,
        }
    }
}

/// Pre-interns helper function names required for a reduced `as`/`into` ZIR fold.
pub(crate) fn intern_fold_helper_syms(
    interner: &mut Interner,
    out_count: usize,
    in_count: usize,
) -> Vec<SymId> {
    let count: usize = if out_count < in_count {
        ((out_count + 1)..=in_count).sum()
    } else {
        1
    };
    (0..count)
        .map(|i| interner.intern(&format!("__as_into_fold_{i}")))
        .collect()
}

/// Collects the ordered key [`ZirType`]s for the intermediate `Reindex` map levels.
pub(crate) fn collect_reindex_level_key_tys(
    arena: &TypeArena,
    checked: &CheckedAsInto,
    in_key_tys: &[TypeId],
    out_count: usize,
) -> Vec<ZirType> {
    let mut keys: Vec<ZirType> = checked
        .out_key_tys
        .iter()
        .map(|&k| lower_type_to_edge_fact(arena, k).ty)
        .collect();
    if out_count < in_key_tys.len() {
        for &k in &in_key_tys[out_count..] {
            keys.push(lower_type_to_edge_fact(arena, k).ty);
        }
    }
    keys
}

/// Builds the nested `ZirType::Map` for an ordered sequence of level key types
/// terminating at `leaf`.
pub(crate) fn nested_map_zir_type(keys: &[ZirType], leaf: &ZirType) -> ZirType {
    let mut cur = leaf.clone();
    for k in keys.iter().rev() {
        cur = ZirType::Map(Box::new(k.clone()), Box::new(cur));
    }
    cur
}

/// Emits depth-indexed ZIR fold helper functions and applies them in order from
/// the innermost dropped level outward, returning the reduced collection value.
#[expect(
    clippy::too_many_arguments,
    reason = "nested fold emission threads lowerer, region, source value, level types, counts, leaf fact, reducer op, helper names, and span"
)]
pub(crate) fn emit_reduced_folds(
    ctx: &mut ZirLowerer<'_>,
    fn_rid: RegionId,
    mut cur_val: ValueId,
    level_key_tys: &[ZirType],
    out_count: usize,
    in_count: usize,
    leaf_fact: &EdgeFact,
    op: ReducerOp,
    fold_syms: &[SymId],
    span: Span,
) -> ValueId {
    let mut sym_idx = 0usize;
    let fold_depths = if out_count < in_count {
        (out_count + 1)..=in_count
    } else {
        1..=1
    };
    for depth in fold_depths.rev() {
        let leaf_key = &level_key_tys[depth - 1];
        let mut inner_fid = emit_fold_flat(ctx, fold_syms[sym_idx], leaf_key, leaf_fact, op, span);
        sym_idx += 1;
        let mut in_sub_ty =
            ZirType::Map(Box::new(leaf_key.clone()), Box::new(leaf_fact.ty.clone()));
        let mut out_sub_ty = leaf_fact.ty.clone();
        for lvl in (0..(depth - 1)).rev() {
            let k_ty = &level_key_tys[lvl];
            inner_fid = emit_fold_map_level(
                ctx,
                fold_syms[sym_idx],
                k_ty,
                &in_sub_ty,
                &out_sub_ty,
                inner_fid,
                span,
            );
            sym_idx += 1;
            in_sub_ty = ZirType::Map(Box::new(k_ty.clone()), Box::new(in_sub_ty));
            out_sub_ty = ZirType::Map(Box::new(k_ty.clone()), Box::new(out_sub_ty));
        }
        let step_fact = if depth == 1 {
            leaf_fact.clone()
        } else {
            EdgeFact::typed(out_sub_ty)
        };
        cur_val = ctx.emit_apply(
            fn_rid,
            ApplyTarget::Direct(inner_fid),
            &[cur_val],
            &step_fact,
            span,
        );
    }
    cur_val
}

fn emit_fold_flat(
    ctx: &mut ZirLowerer<'_>,
    fn_sym: SymId,
    key_ty: &ZirType,
    leaf_fact: &EdgeFact,
    op: ReducerOp,
    span: Span,
) -> FuncId {
    let map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(key_ty.clone()),
        Box::new(leaf_fact.ty.clone()),
    ));
    let arr_fact = EdgeFact::typed(ZirType::Array(Box::new(leaf_fact.ty.clone())));
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);

    let (rid, params) = ctx.create_region(RegionKind::Function, &[ParamSpec::new(map_fact)]);
    let vals = ctx.emit_prim(rid, PrimOp::MapValues, &[params[0]], arr_fact, span);
    let len = ctx.emit_prim(rid, PrimOp::ArrayLen, &[vals], int_fact.clone(), span);
    let zero = ctx.emit_const(rid, ConstVal::Int(Int::zero()), int_fact.clone(), span);
    let is_empty = ctx.emit_prim(rid, PrimOp::Eq, &[len, zero], bool_fact.clone(), span);

    let non_empty_rid = build_non_empty_flat_branch(
        ctx,
        (vals, len, zero),
        (&int_fact, &bool_fact, leaf_fact),
        op,
        span,
    );
    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let id_val = emit_reducer_identity(ctx, empty_rid, op, leaf_fact, span);
    ctx.set_region_results(empty_rid, &[id_val]);

    let out = ctx.emit_gamma(
        rid,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        leaf_fact,
        span,
    );
    ctx.set_region_results(rid, &[out]);
    ctx.add_function(fn_sym, rid, false, span)
}

fn build_non_empty_flat_branch(
    ctx: &mut ZirLowerer<'_>,
    base_vals: (ValueId, ValueId, ValueId),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    op: ReducerOp,
    span: Span,
) -> RegionId {
    let (vals, len, zero) = base_vals;
    let (int_fact, bool_fact, leaf_fact) = facts;
    let (non_empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let first = ctx.emit_prim(
        non_empty_rid,
        PrimOp::ArrayGet,
        &[vals, zero],
        leaf_fact.clone(),
        span,
    );
    let one = ctx.emit_const(
        non_empty_rid,
        ConstVal::Int(Int::one()),
        int_fact.clone(),
        span,
    );
    let has_more = ctx.emit_prim(
        non_empty_rid,
        PrimOp::Lt,
        &[one, len],
        bool_fact.clone(),
        span,
    );

    let (single_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(single_rid, &[first]);

    let (loop_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let theta_rid = build_flat_fold_theta(ctx, (vals, len, one), facts, op, span);
    let theta_res = ctx.builder.emit_theta(
        loop_rid,
        theta_rid,
        &[one, first],
        &[int_fact.clone(), leaf_fact.clone()],
        span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let final_acc = theta_outs.get(1).copied().unwrap_or(first);
    ctx.set_region_results(loop_rid, &[final_acc]);

    let non_empty_val = ctx.emit_gamma(
        non_empty_rid,
        has_more,
        &[],
        &[single_rid, loop_rid],
        leaf_fact,
        span,
    );
    ctx.set_region_results(non_empty_rid, &[non_empty_val]);
    non_empty_rid
}

fn build_flat_fold_theta(
    ctx: &mut ZirLowerer<'_>,
    loop_env: (ValueId, ValueId, ValueId),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    op: ReducerOp,
    span: Span,
) -> RegionId {
    let (vals, len, one) = loop_env;
    let (int_fact, bool_fact, leaf_fact) = facts;
    let (theta_rid, t_params) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact.clone()),
            ParamSpec::new(leaf_fact.clone()),
        ],
    );
    let (idx, acc) = (t_params[0], t_params[1]);
    let elem = ctx.emit_prim(
        theta_rid,
        PrimOp::ArrayGet,
        &[vals, idx],
        leaf_fact.clone(),
        span,
    );
    let prim = reducer_zir_prim(op, &leaf_fact.ty);
    let next_acc = ctx.emit_prim(theta_rid, prim, &[acc, elem], leaf_fact.clone(), span);
    let next_idx = ctx.emit_prim(theta_rid, PrimOp::Add, &[idx, one], int_fact.clone(), span);
    let cont = ctx.emit_prim(
        theta_rid,
        PrimOp::Lt,
        &[next_idx, len],
        bool_fact.clone(),
        span,
    );
    ctx.set_region_results(theta_rid, &[cont, next_idx, next_acc]);
    theta_rid
}

fn emit_fold_map_level(
    ctx: &mut ZirLowerer<'_>,
    fn_sym: SymId,
    key_ty: &ZirType,
    in_sub_ty: &ZirType,
    out_sub_ty: &ZirType,
    inner_fid: FuncId,
    span: Span,
) -> FuncId {
    let in_map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(key_ty.clone()),
        Box::new(in_sub_ty.clone()),
    ));
    let out_map_fact = EdgeFact::typed(ZirType::Map(
        Box::new(key_ty.clone()),
        Box::new(out_sub_ty.clone()),
    ));
    let keys_arr_fact = EdgeFact::typed(ZirType::Array(Box::new(key_ty.clone())));
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);

    let (rid, params) = ctx.create_region(RegionKind::Function, &[ParamSpec::new(in_map_fact)]);
    let m = params[0];
    let keys = ctx.emit_prim(rid, PrimOp::MapKeys, &[m], keys_arr_fact, span);
    let len = ctx.emit_prim(rid, PrimOp::ArrayLen, &[keys], int_fact.clone(), span);
    let zero = ctx.emit_const(rid, ConstVal::Int(Int::zero()), int_fact.clone(), span);
    let empty_out = ctx.emit_prim(rid, PrimOp::MapMake, &[], out_map_fact.clone(), span);
    let is_empty = ctx.emit_prim(rid, PrimOp::Eq, &[len, zero], bool_fact.clone(), span);

    let (non_empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let one = ctx.emit_const(
        non_empty_rid,
        ConstVal::Int(Int::one()),
        int_fact.clone(),
        span,
    );
    let theta_rid = build_map_level_theta(
        ctx,
        (m, keys, len, one),
        (key_ty, in_sub_ty, out_sub_ty),
        (&int_fact, &bool_fact, &out_map_fact),
        inner_fid,
        span,
    );
    let theta_res = ctx.builder.emit_theta(
        non_empty_rid,
        theta_rid,
        &[zero, empty_out],
        &[int_fact, out_map_fact.clone()],
        span,
    );
    let theta_outs = ctx.try_zir(theta_res, (NodeId(0), Vec::new())).1;
    let final_map = theta_outs.get(1).copied().unwrap_or(empty_out);
    ctx.set_region_results(non_empty_rid, &[final_map]);

    let (empty_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(empty_rid, &[empty_out]);

    let out = ctx.emit_gamma(
        rid,
        is_empty,
        &[],
        &[non_empty_rid, empty_rid],
        &out_map_fact,
        span,
    );
    ctx.set_region_results(rid, &[out]);
    ctx.add_function(fn_sym, rid, false, span)
}

fn build_map_level_theta(
    ctx: &mut ZirLowerer<'_>,
    loop_env: (ValueId, ValueId, ValueId, ValueId),
    tys: (&ZirType, &ZirType, &ZirType),
    facts: (&EdgeFact, &EdgeFact, &EdgeFact),
    inner_fid: FuncId,
    span: Span,
) -> RegionId {
    let (m, keys, len, one) = loop_env;
    let (key_ty, in_sub_ty, out_sub_ty) = tys;
    let (int_fact, bool_fact, out_map_fact) = facts;
    let (theta_rid, t_params) = ctx.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact.clone()),
            ParamSpec::new(out_map_fact.clone()),
        ],
    );
    let (idx, acc_map) = (t_params[0], t_params[1]);
    let k = ctx.emit_prim(
        theta_rid,
        PrimOp::ArrayGet,
        &[keys, idx],
        EdgeFact::typed(key_ty.clone()),
        span,
    );
    let sub = ctx.emit_prim(
        theta_rid,
        PrimOp::MapGet,
        &[m, k],
        EdgeFact::typed(in_sub_ty.clone()),
        span,
    );
    let out_sub_fact = EdgeFact::typed(out_sub_ty.clone());
    let red_sub = ctx.emit_apply(
        theta_rid,
        ApplyTarget::Direct(inner_fid),
        &[sub],
        &out_sub_fact,
        span,
    );
    let next_map = ctx.emit_prim(
        theta_rid,
        PrimOp::MapSet,
        &[acc_map, k, red_sub],
        out_map_fact.clone(),
        span,
    );
    let next_idx = ctx.emit_prim(theta_rid, PrimOp::Add, &[idx, one], int_fact.clone(), span);
    let cont = ctx.emit_prim(
        theta_rid,
        PrimOp::Lt,
        &[next_idx, len],
        bool_fact.clone(),
        span,
    );
    ctx.set_region_results(theta_rid, &[cont, next_idx, next_map]);
    theta_rid
}

const fn reducer_zir_prim(op: ReducerOp, leaf_ty: &ZirType) -> PrimOp {
    match op {
        ReducerOp::Add => PrimOp::Add,
        ReducerOp::Mul => PrimOp::Mul,
        ReducerOp::And => PrimOp::And,
        ReducerOp::Or => PrimOp::Or,
        ReducerOp::Concat => match leaf_ty {
            ZirType::Array(_) => PrimOp::ArrayConcat,
            ZirType::Bytes => PrimOp::BytesConcat,
            _ => PrimOp::Add,
        },
    }
}

fn emit_reducer_identity(
    ctx: &mut ZirLowerer<'_>,
    region: RegionId,
    op: ReducerOp,
    leaf_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if op == ReducerOp::Concat && matches!(leaf_fact.ty, ZirType::Array(_)) {
        return ctx.emit_prim(region, PrimOp::ArrayMake, &[], leaf_fact.clone(), span);
    }
    let val = match op {
        ReducerOp::Add => match leaf_fact.ty {
            ZirType::Rat => ConstVal::Rat(Rat::zero()),
            ZirType::F64 => ConstVal::F64(CanonF64::new(-0.0)),
            ZirType::F32 => ConstVal::F32(CanonF32::new(-0.0)),
            _ => ConstVal::Int(Int::zero()),
        },
        ReducerOp::Mul => match leaf_fact.ty {
            ZirType::Rat => ConstVal::Rat(Rat::one()),
            ZirType::F64 => ConstVal::F64(CanonF64::new(1.0)),
            ZirType::F32 => ConstVal::F32(CanonF32::new(1.0)),
            _ => ConstVal::Int(Int::one()),
        },
        ReducerOp::And => ConstVal::Bool(true),
        ReducerOp::Or => ConstVal::Bool(false),
        ReducerOp::Concat => match leaf_fact.ty {
            ZirType::Bytes => ConstVal::Bytes(Vec::new()),
            _ => ConstVal::Str(String::new()),
        },
    };
    ctx.emit_const(region, val, leaf_fact.clone(), span)
}

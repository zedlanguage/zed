//! Native Cranelift SSA lowering and C-ABI symbol registration for
//! `R3-02a/keypaths` (`PrimOp::Keypath*`) and multi-level `PrimOp::Reindex`
//! depth analysis.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;
use zed_zir::{NodeId, PrimOp, ValueId, ZirType};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_lower::FuncLowerCtx;

/// Declared Cranelift `FuncId` handles for `zed_rt_keypath_*` C-ABI symbols.
#[derive(Clone, Copy, Debug)]
pub struct KeypathRtSymbols {
    /// `zed_rt_keypath_show(ctx, ptr, len) -> Word`
    pub show: ClifFuncId,
    /// `zed_rt_keypath_origin(ctx, ptr, len) -> Word`
    pub origin: ClifFuncId,
    /// `zed_rt_keypath_origin_show(ctx, ot, op) -> Word`
    pub origin_show: ClifFuncId,
    /// `zed_rt_keypath_shard(ctx, kt, kp, pt, pp, st, sp) -> Word`
    pub shard: ClifFuncId,
    /// `zed_rt_keypath_entries(ctx, invalid_limit, ct, cp) -> Word`
    pub entries: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const WORD: &[Type] = &[I64, I64];

const KEYPATH_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_keypath_show", &[I64, I64, I64], WORD),
    ("zed_rt_keypath_origin", &[I64, I64, I64], WORD),
    ("zed_rt_keypath_origin_show", &[I64, I64, I64], WORD),
    (
        "zed_rt_keypath_shard",
        &[I64, I64, I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_rt_keypath_entries", &[I64, I32, I64, I64], WORD),
];

/// Registers all `zed_rt_keypath_*` C-ABI symbols with Cranelift JIT.
pub(crate) fn register_keypath_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        ("zed_rt_keypath_show", abi::zed_rt_keypath_show as *const u8),
        (
            "zed_rt_keypath_origin",
            abi::zed_rt_keypath_origin as *const u8,
        ),
        (
            "zed_rt_keypath_origin_show",
            abi::zed_rt_keypath_origin_show as *const u8,
        ),
        (
            "zed_rt_keypath_shard",
            abi::zed_rt_keypath_shard as *const u8,
        ),
        (
            "zed_rt_keypath_entries",
            abi::zed_rt_keypath_entries as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `zed_rt_keypath_*` C-ABI symbols as imports in `module`.
pub(crate) fn declare_keypath_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<KeypathRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(KEYPATH_DECL_SPECS.len());
    for &(name, params, rets) in KEYPATH_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(KeypathRtSymbols {
        show: ids[0],
        origin: ids[1],
        origin_show: ids[2],
        shard: ids[3],
        entries: ids[4],
    })
}

/// Lowers any `PrimOp::Keypath*` primitive into Cranelift SSA, returning `None`
/// for unrelated primitives.
pub(crate) fn try_emit_keypath_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let k = fl.mctx.rt.keypath;
    let out = match op {
        PrimOp::KeypathShow => emit_pack_ctx_only(fl, k.show, inputs, out_repr),
        PrimOp::KeypathOrigin => emit_pack_ctx_only(fl, k.origin, inputs, out_repr),
        PrimOp::KeypathOriginShow => {
            let (ot, op_v) = box_in(fl, inputs, 0);
            call_unbox(fl, k.origin_show, &[fl.ctx_val, ot, op_v], out_repr)
        }
        PrimOp::KeypathShard => {
            let (kt, kp) = box_in(fl, inputs, 0);
            let (pt, pp) = box_in(fl, inputs, 1);
            let (st, sp) = box_in(fl, inputs, 2);
            call_unbox(fl, k.shard, &[fl.ctx_val, kt, kp, pt, pp, st, sp], out_repr)
        }
        PrimOp::KeypathEntries => {
            let (ct, cp) = box_in(fl, inputs, 0);
            let inv = fl
                .builder
                .ins()
                .iconst(types::I32, i64::from(fl.mctx.atoms.invalid));
            call_unbox(fl, k.entries, &[fl.ctx_val, inv, ct, cp], out_repr)
        }
        _ => return None,
    };
    Some(out)
}

/// Emits `PrimOp::Reindex`, dispatching 1-level remaps to `zed_jit_reindex_owned`
/// and multi-level `as`/`into` remaps to `zed_jit_reindex_nested_owned`.
pub(crate) fn emit_reindex_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let j = fl.mctx.rt.join;
    let (in_d, out_d) = reindex_depths_for_node(fl, nid, inputs);
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    if in_d == 1 && out_d == 1 {
        return call_unbox(fl, j.reindex, &[fl.ctx_val, atoms_ptr, ptr, len], out_repr);
    }
    let id = fl.builder.ins().iconst(types::I32, i64::from(in_d));
    let od = fl.builder.ins().iconst(types::I32, i64::from(out_d));
    call_unbox(
        fl,
        j.reindex_nested,
        &[fl.ctx_val, atoms_ptr, ptr, len, id, od],
        out_repr,
    )
}

fn reindex_depths_for_node<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
) -> (u32, u32) {
    let src_ty = inputs
        .first()
        .and_then(|&v| fl.mctx.zir.edge_fact(v))
        .map(|f| &f.ty);
    let out_ty = fl
        .mctx
        .zir
        .node_outputs(nid)
        .and_then(|o| o.first())
        .and_then(|&v| fl.mctx.zir.edge_fact(v))
        .map(|f| &f.ty);
    let val_fn_ty = inputs
        .get(2)
        .and_then(|&v| fl.mctx.zir.edge_fact(v))
        .map(|f| &f.ty);
    let key_fn_ty = inputs
        .get(1)
        .and_then(|&v| fl.mctx.zir.edge_fact(v))
        .map(|f| &f.ty);
    let src_d = src_ty.map_or(1, zir_coll_depth);
    let out_d = out_ty.map_or(1, zir_coll_depth);
    let (vin_d, vout_d) = match val_fn_ty {
        Some(ZirType::Function { params, results }) => {
            let vi = params.last().map_or(0, zir_coll_depth);
            let vo = results.first().map_or(0, zir_coll_depth);
            (vi, vo)
        }
        _ => match key_fn_ty {
            Some(ZirType::Function { params, .. }) if params.len() == 2 => {
                let vi = params.last().map_or(0, zir_coll_depth);
                (vi, vi)
            }
            _ => return (1, 1),
        },
    };
    let in_depth = src_d.saturating_sub(vin_d).max(1);
    let out_depth = out_d.saturating_sub(vout_d).max(1);
    (in_depth, out_depth)
}

fn zir_coll_depth(ty: &ZirType) -> u32 {
    let mut best = 0u32;
    let mut stack = vec![(ty, 0u32)];
    while let Some((cur, depth)) = stack.pop() {
        match cur {
            ZirType::Map(_, v) | ZirType::Array(v) => {
                let next = depth.saturating_add(1);
                best = best.max(next);
                stack.push((v.as_ref(), next));
            }
            ZirType::Set(_) | ZirType::Range(_) => {
                best = best.max(depth.saturating_add(1));
            }
            ZirType::Union(arms) => {
                for arm in arms {
                    if !matches!(arm, ZirType::Atom(_)) {
                        stack.push((arm, depth));
                    }
                }
            }
            _ => {
                best = best.max(depth);
            }
        }
    }
    best
}

fn call_unbox<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    args: &[cranelift_codegen::ir::Value],
    out_repr: ValRepr,
) -> SsaVal {
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl.builder.ins().call(callee, args);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

fn box_in<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    let v = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, v)
}

fn emit_pack_ctx_only<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    call_unbox(fl, sym, &[fl.ctx_val, ptr, len], out_repr)
}

#[cfg(test)]
mod c3_cov_tests {
    use super::*;

    #[test]
    fn zir_coll_depth_union_set_and_range() {
        let ty = ZirType::Union(vec![
            ZirType::Set(Box::new(ZirType::Int)),
            ZirType::Range(Box::new(ZirType::Int)),
            ZirType::Atom(None),
        ]);
        assert_eq!(zir_coll_depth(&ty), 1);
        let m = ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Array(Box::new(ZirType::Unknown))),
        );
        assert_eq!(zir_coll_depth(&m), 2);
    }
}

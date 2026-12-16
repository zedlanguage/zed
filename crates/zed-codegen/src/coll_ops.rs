//! Native Cranelift SSA lowering and C-ABI symbol registration for `R3-01`
//! persistent collections (`PVec`, `PMap`, `PSet`), zero-copy `Bytes`, and
//! exact integer `Range` primitives (`coll-codegen`).

#[path = "ssa_type_test.rs"]
mod ssa_type_test;

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{NodeId, PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::match_gen::interval_set::{emit_interval_set_pack, emit_test_interval_set_ssa};
use crate::ssa_flat_map::{
    emit_flat_map_contains_fast, emit_flat_map_get_fast, emit_flat_map_len_fast,
    emit_flat_map_set_fast,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_restitute::{
    emit_array_push_fast, emit_array_set_fast, try_emit_pvec_pop_restitute,
};
use crate::{rt_coll, rt_coll_map, rt_coll_seq};

/// Declared Cranelift `FuncId` handles for `R3-01` collection runtime shims.
#[derive(Clone, Copy, Debug)]
pub struct CollRtSymbols {
    /// `zed_jit_pvec_push_owned(ctx, atoms, arr, val) -> Word`
    pub pvec_push: ClifFuncId,
    /// `zed_jit_pvec_pop_owned(ctx, atoms, arr) -> Word`
    pub pvec_pop: ClifFuncId,
    /// `zed_jit_pvec_set_owned(ctx, atoms, arr, idx, val) -> Word`
    pub pvec_set: ClifFuncId,
    /// `zed_jit_pvec_concat_owned(ctx, atoms, lhs, rhs) -> Word`
    pub pvec_concat: ClifFuncId,
    /// `zed_jit_pmap_make_owned(ctx, atoms, ptr, len) -> Word`
    pub pmap_make: ClifFuncId,
    /// `zed_jit_pmap_get_owned(ctx, atoms, map, key) -> Word`
    pub pmap_get: ClifFuncId,
    /// `zed_jit_pmap_set_owned(ctx, atoms, map, key, val) -> Word`
    pub pmap_set: ClifFuncId,
    /// `zed_jit_pmap_remove_owned(ctx, atoms, map, key) -> Word`
    pub pmap_remove: ClifFuncId,
    /// `zed_jit_pmap_contains(ctx, atoms, map, key) -> Word`
    pub pmap_contains: ClifFuncId,
    /// `zed_jit_pmap_extract_owned(ctx, atoms, map, values) -> Word`
    pub pmap_extract: ClifFuncId,
    /// `zed_jit_pset_make_owned(ctx, atoms, ptr, len) -> Word`
    pub pset_make: ClifFuncId,
    /// `zed_jit_pset_insert_owned(ctx, atoms, set, elem) -> Word`
    pub pset_insert: ClifFuncId,
    /// `zed_jit_pset_remove_owned(ctx, atoms, set, elem) -> Word`
    pub pset_remove: ClifFuncId,
    /// `zed_jit_pset_binary_owned(ctx, op, atoms, a, b) -> Word`
    pub pset_binary: ClifFuncId,
    /// `zed_jit_bytes_make_owned(ctx, atoms, ptr, len) -> Word`
    pub bytes_make: ClifFuncId,
    /// `zed_jit_bytes_get(ctx, atoms, bs, idx) -> Word`
    pub bytes_get: ClifFuncId,
    /// `zed_jit_bytes_slice_owned(ctx, atoms, bs, start, end) -> Word`
    pub bytes_slice: ClifFuncId,
    /// `zed_jit_bytes_concat_owned(ctx, atoms, a, b) -> Word`
    pub bytes_concat: ClifFuncId,
    /// `zed_jit_range_make_owned(ctx, atoms, start, end, inclusive) -> Word`
    pub range_make: ClifFuncId,
    /// `zed_jit_range_make_open_owned(ctx, atoms, start) -> Word`
    pub range_make_open: ClifFuncId,
    /// `zed_jit_range_get(ctx, atoms, rng, idx) -> Word`
    pub range_get: ClifFuncId,
    /// `zed_jit_range_contains(ctx, atoms, rng, val) -> Word`
    pub range_contains: ClifFuncId,
    /// `zed_jit_range_slice_owned(ctx, atoms, rng, start, end) -> Word`
    pub range_slice: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const W1: &[Type] = &[I64, I64, I64, I64];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];

const COLL_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_jit_pvec_push_owned", W2, WORD),
    ("zed_jit_pvec_pop_owned", W1, WORD),
    ("zed_jit_pvec_set_owned", W3, WORD),
    ("zed_jit_pvec_concat_owned", W2, WORD),
    ("zed_jit_pmap_make_owned", W1, WORD),
    ("zed_jit_pmap_get_owned", W2, WORD),
    ("zed_jit_pmap_set_owned", W3, WORD),
    ("zed_jit_pmap_remove_owned", W2, WORD),
    ("zed_jit_pmap_contains", W2, WORD),
    (
        "zed_jit_pmap_extract_owned",
        &[I64, I64, I64, I64, I8],
        WORD,
    ),
    ("zed_jit_pset_make_owned", W1, WORD),
    ("zed_jit_pset_insert_owned", W2, WORD),
    ("zed_jit_pset_remove_owned", W2, WORD),
    (
        "zed_jit_pset_binary_owned",
        &[I64, I32, I64, I64, I64, I64, I64],
        WORD,
    ),
    ("zed_jit_bytes_make_owned", W1, WORD),
    ("zed_jit_bytes_get", W2, WORD),
    ("zed_jit_bytes_slice_owned", W3, WORD),
    ("zed_jit_bytes_concat_owned", W2, WORD),
    (
        "zed_jit_range_make_owned",
        &[I64, I64, I64, I64, I64, I64, I8],
        WORD,
    ),
    ("zed_jit_range_make_open_owned", W1, WORD),
    ("zed_jit_range_get", W2, WORD),
    ("zed_jit_range_contains", W2, WORD),
    ("zed_jit_range_slice_owned", W3, WORD),
];

/// Registers all `R3-01` collection runtime C-ABI symbols with Cranelift JIT.
pub(crate) fn register_coll_rt_symbols(builder: &mut JITBuilder) {
    register_pvec_map_symbols(builder);
    register_seq_range_symbols(builder);
}

fn register_pvec_map_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_pvec_push_owned",
            rt_coll::zed_jit_pvec_push_owned as *const u8,
        ),
        (
            "zed_jit_pvec_pop_owned",
            rt_coll::zed_jit_pvec_pop_owned as *const u8,
        ),
        (
            "zed_jit_pvec_set_owned",
            rt_coll::zed_jit_pvec_set_owned as *const u8,
        ),
        (
            "zed_jit_pvec_concat_owned",
            rt_coll::zed_jit_pvec_concat_owned as *const u8,
        ),
        (
            "zed_jit_pmap_make_owned",
            rt_coll_map::zed_jit_pmap_make_owned as *const u8,
        ),
        (
            "zed_jit_pmap_get_owned",
            rt_coll_map::zed_jit_pmap_get_owned as *const u8,
        ),
        (
            "zed_jit_pmap_set_owned",
            rt_coll_map::zed_jit_pmap_set_owned as *const u8,
        ),
        (
            "zed_jit_pmap_remove_owned",
            rt_coll_map::zed_jit_pmap_remove_owned as *const u8,
        ),
        (
            "zed_jit_pmap_contains",
            rt_coll_map::zed_jit_pmap_contains as *const u8,
        ),
        (
            "zed_jit_pmap_extract_owned",
            rt_coll_map::zed_jit_pmap_extract_owned as *const u8,
        ),
        (
            "zed_jit_pset_make_owned",
            rt_coll_map::zed_jit_pset_make_owned as *const u8,
        ),
        (
            "zed_jit_pset_insert_owned",
            rt_coll_map::zed_jit_pset_insert_owned as *const u8,
        ),
        (
            "zed_jit_pset_remove_owned",
            rt_coll_map::zed_jit_pset_remove_owned as *const u8,
        ),
        (
            "zed_jit_pset_binary_owned",
            rt_coll_map::zed_jit_pset_binary_owned as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

fn register_seq_range_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_bytes_make_owned",
            rt_coll_seq::zed_jit_bytes_make_owned as *const u8,
        ),
        (
            "zed_jit_bytes_get",
            rt_coll_seq::zed_jit_bytes_get as *const u8,
        ),
        (
            "zed_jit_bytes_slice_owned",
            rt_coll_seq::zed_jit_bytes_slice_owned as *const u8,
        ),
        (
            "zed_jit_bytes_concat_owned",
            rt_coll_seq::zed_jit_bytes_concat_owned as *const u8,
        ),
        (
            "zed_jit_range_make_owned",
            rt_coll_seq::zed_jit_range_make_owned as *const u8,
        ),
        (
            "zed_jit_range_make_open_owned",
            rt_coll_seq::zed_jit_range_make_open_owned as *const u8,
        ),
        (
            "zed_jit_range_get",
            rt_coll_seq::zed_jit_range_get as *const u8,
        ),
        (
            "zed_jit_range_contains",
            rt_coll_seq::zed_jit_range_contains as *const u8,
        ),
        (
            "zed_jit_range_slice_owned",
            rt_coll_seq::zed_jit_range_slice_owned as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `R3-01` collection runtime symbols as imports in `module`.
pub(crate) fn declare_coll_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<CollRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(COLL_DECL_SPECS.len());
    for &(name, params, rets) in COLL_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(CollRtSymbols {
        pvec_push: ids[0],
        pvec_pop: ids[1],
        pvec_set: ids[2],
        pvec_concat: ids[3],
        pmap_make: ids[4],
        pmap_get: ids[5],
        pmap_set: ids[6],
        pmap_remove: ids[7],
        pmap_contains: ids[8],
        pmap_extract: ids[9],
        pset_make: ids[10],
        pset_insert: ids[11],
        pset_remove: ids[12],
        pset_binary: ids[13],
        bytes_make: ids[14],
        bytes_get: ids[15],
        bytes_slice: ids[16],
        bytes_concat: ids[17],
        range_make: ids[18],
        range_make_open: ids[19],
        range_get: ids[20],
        range_contains: ids[21],
        range_slice: ids[22],
    })
}

/// Lowers any `R3-01` collection/bytes/range [`PrimOp`] into Cranelift SSA,
/// returning `None` for non-R3-01 primitives.
pub(crate) fn try_emit_r3_coll_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
    reuse_from: Option<ValueId>,
    elide_bounds: bool,
) -> Result<Option<SsaVal>, CodegenError> {
    let c = fl.mctx.rt.coll;
    let out = match op {
        PrimOp::ArrayPush => emit_array_push_fast(fl, inputs, out_repr),
        PrimOp::ArrayPop => try_emit_pvec_pop_restitute(fl, nid, inputs, out_repr)
            .unwrap_or_else(|| emit_w1(fl, c.pvec_pop, inputs, out_repr)),
        PrimOp::ArraySet => emit_array_set_fast(fl, nid, inputs, out_repr, elide_bounds),
        PrimOp::ArrayConcat => emit_w2(fl, c.pvec_concat, inputs, out_repr),
        PrimOp::MapMake => emit_pack(fl, c.pmap_make, inputs),
        PrimOp::MapGet => emit_flat_map_get_fast(fl, inputs, c.pmap_get, out_repr),
        PrimOp::MapSet => emit_flat_map_set_fast(fl, inputs, c.pmap_set, out_repr),
        PrimOp::MapRemove => emit_w2(fl, c.pmap_remove, inputs, out_repr),
        PrimOp::MapLen => emit_flat_map_len_fast(fl, inputs, out_repr),
        PrimOp::SetLen => emit_w1(fl, fl.mctx.rt.len, inputs, out_repr),
        PrimOp::BytesLen => crate::ssa_bytes_fast::emit_bytes_len_fast(fl, inputs, out_repr),
        PrimOp::RangeLen => emit_w1_flag(fl, c.pmap_extract, inputs, 2, out_repr),
        PrimOp::MapContains => emit_flat_map_contains_fast(fl, inputs, c.pmap_contains, out_repr),
        PrimOp::SetContains => emit_w2(fl, c.pmap_contains, inputs, out_repr),
        PrimOp::MapKeys => emit_w1_flag(fl, c.pmap_extract, inputs, 0, out_repr),
        PrimOp::MapValues => emit_w1_flag(fl, c.pmap_extract, inputs, 1, out_repr),
        PrimOp::SetMake
            if inputs.len() >= 2 && zed_zir::is_interval_set_make_value(fl.mctx.zir, inputs[0]) =>
        {
            emit_interval_set_pack(fl, c.pset_make, &inputs[1..])
        }
        PrimOp::SetMake => emit_pack(fl, c.pset_make, inputs),
        PrimOp::SetInsert => emit_w2(fl, c.pset_insert, inputs, out_repr),
        PrimOp::SetRemove => emit_w2(fl, c.pset_remove, inputs, out_repr),
        PrimOp::SetUnion => emit_w2_op(fl, c.pset_binary, 0, inputs, out_repr),
        PrimOp::SetInter => emit_w2_op(fl, c.pset_binary, 1, inputs, out_repr),
        PrimOp::SetDiff => emit_w2_op(fl, c.pset_binary, 2, inputs, out_repr),
        PrimOp::BytesMake => emit_pack(fl, c.bytes_make, inputs),
        PrimOp::BytesGet => {
            crate::ssa_bytes_fast::emit_bytes_get_fast(fl, inputs, out_repr, elide_bounds)
        }
        PrimOp::BytesSlice => emit_w3(fl, c.bytes_slice, inputs, out_repr),
        PrimOp::BytesConcat => emit_w2(fl, c.bytes_concat, inputs, out_repr),
        PrimOp::RangeMake { inclusive } => {
            let res = emit_w2_flag(fl, c.range_make, inputs, i64::from(inclusive), out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        PrimOp::RangeMakeOpen => {
            let res = emit_w1(fl, c.range_make_open, inputs, out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        PrimOp::RangeGet => emit_w2(fl, c.range_get, inputs, out_repr),
        PrimOp::RangeContains => {
            if inputs.len() == 2
                && let Some(spec) = zed_zir::decode_test_interval_set_value(fl.mctx.zir, inputs[0])
            {
                emit_test_interval_set_ssa(fl, nid, &spec, inputs[1], out_repr)?
            } else if inputs.len() == 2
                && let Some(raw) = zed_zir::type_test_spec_bytes(fl.mctx.zir, inputs[0])
            {
                ssa_type_test::emit_type_test_ssa(fl, raw, inputs[1], out_repr)?
            } else {
                emit_w2(fl, c.range_contains, inputs, out_repr)
            }
        }
        PrimOp::RangeSlice => {
            let res = emit_w3(fl, c.range_slice, inputs, out_repr);
            release_deferred_reuse(fl, reuse_from);
            res
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn release_deferred_reuse<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    reuse_from: Option<ValueId>,
) {
    if let Some(old_vid) = reuse_from {
        let old_val = fl.val(old_vid);
        let (ot, op) = box_to_word(&mut fl.builder, old_val);
        let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, old_vid);
        let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, ot, op]);
    }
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

fn box_input<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: usize,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    let v = inputs.get(idx).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    box_to_word(&mut fl.builder, v)
}

fn emit_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, ptr, len],
        ValRepr::BoxedWord,
    )
}

fn emit_w1<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap], out_repr)
}

fn emit_w1_flag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: i64,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let flag_v = fl.builder.ins().iconst(types::I8, flag);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap, flag_v], out_repr)
}

fn emit_w2<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let (bt, bp) = box_input(fl, inputs, 1);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap, bt, bp], out_repr)
}

fn emit_w2_flag<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: i64,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let (bt, bp) = box_input(fl, inputs, 1);
    let flag_v = fl.builder.ins().iconst(types::I8, flag);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, flag_v],
        out_repr,
    )
}

fn emit_w2_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    op_code: i64,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let (bt, bp) = box_input(fl, inputs, 1);
    let op_v = fl.builder.ins().iconst(types::I32, op_code);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, op_v, atoms_ptr, at, ap, bt, bp],
        out_repr,
    )
}

fn emit_w3<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_input(fl, inputs, 0);
    let (bt, bp) = box_input(fl, inputs, 1);
    let (ct, cp) = box_input(fl, inputs, 2);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, ct, cp],
        out_repr,
    )
}

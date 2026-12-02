//! Cranelift SSA lowering and C-ABI symbol registration for `R3-02b2`
//! ordered `PamSeq`, prefix-scan, 3-region binary join, persistent `diff`,
//! n-way Leapfrog, interval overlap, and range-algebra primitives.

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::ssa_lower::FuncLowerCtx;
use crate::{rt_join_ops, rt_join_scan, rt_join_seq};

/// Declared Cranelift `FuncId` handles for `R3-02b2` join/seq/scan runtime shims.
#[derive(Clone, Copy, Debug)]
pub struct JoinRtSymbols {
    /// `zed_jit_seq_make_owned` handle.
    pub seq_make: ClifFuncId,
    /// `zed_jit_seq_concat_owned` handle.
    pub seq_concat: ClifFuncId,
    /// `zed_jit_seq_slice_owned` handle.
    pub seq_slice: ClifFuncId,
    /// `zed_jit_seq_slice_by_key_owned` handle.
    pub seq_slice_by_key: ClifFuncId,
    /// `zed_jit_seq_sort_owned` handle.
    pub seq_sort: ClifFuncId,
    /// `zed_jit_seq_chunk_by_owned` handle.
    pub seq_chunk_by: ClifFuncId,
    /// `zed_jit_seq_range_summary_owned` handle.
    pub seq_range_summary: ClifFuncId,
    /// `zed_jit_seq_ordered_values_owned` handle.
    pub seq_ordered_values: ClifFuncId,
    /// `zed_jit_seq_filter_owned` handle.
    pub seq_filter: ClifFuncId,
    /// `zed_jit_prefix_scan_owned` handle.
    pub prefix_scan: ClifFuncId,
    /// `zed_jit_join3_owned` handle.
    pub join3: ClifFuncId,
    /// `zed_jit_join_diff_owned` handle.
    pub join_diff: ClifFuncId,
    /// `zed_jit_join_nway_owned` handle.
    pub join_nway: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const W1: &[Type] = &[I64, I64, I64, I64];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];

const JOIN_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_jit_seq_make_owned", W1, WORD),
    ("zed_jit_seq_concat_owned", W2, WORD),
    ("zed_jit_seq_slice_owned", W3, WORD),
    ("zed_jit_seq_slice_by_key_owned", W1, WORD),
    ("zed_jit_seq_sort_owned", W1, WORD),
    ("zed_jit_seq_chunk_by_owned", W2, WORD),
    ("zed_jit_seq_range_summary_owned", W3, WORD),
    ("zed_jit_seq_ordered_values_owned", W1, WORD),
    ("zed_jit_seq_filter_owned", W2, WORD),
    ("zed_jit_prefix_scan_owned", W1, WORD),
    ("zed_jit_join3_owned", W1, WORD),
    ("zed_jit_join_diff_owned", W3, WORD),
    ("zed_jit_join_nway_owned", W1, WORD),
];

/// Registers all `R3-02b2` join/seq/scan C-ABI symbols with Cranelift JIT.
pub(crate) fn register_join_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_seq_make_owned",
            rt_join_seq::zed_jit_seq_make_owned as *const u8,
        ),
        (
            "zed_jit_seq_concat_owned",
            rt_join_seq::zed_jit_seq_concat_owned as *const u8,
        ),
        (
            "zed_jit_seq_slice_owned",
            rt_join_seq::zed_jit_seq_slice_owned as *const u8,
        ),
        (
            "zed_jit_seq_slice_by_key_owned",
            rt_join_seq::zed_jit_seq_slice_by_key_owned as *const u8,
        ),
        (
            "zed_jit_seq_sort_owned",
            rt_join_seq::zed_jit_seq_sort_owned as *const u8,
        ),
        (
            "zed_jit_seq_chunk_by_owned",
            rt_join_seq::zed_jit_seq_chunk_by_owned as *const u8,
        ),
        (
            "zed_jit_seq_range_summary_owned",
            rt_join_seq::zed_jit_seq_range_summary_owned as *const u8,
        ),
        (
            "zed_jit_seq_ordered_values_owned",
            rt_join_seq::zed_jit_seq_ordered_values_owned as *const u8,
        ),
        (
            "zed_jit_seq_filter_owned",
            rt_join_seq::zed_jit_seq_filter_owned as *const u8,
        ),
        (
            "zed_jit_prefix_scan_owned",
            rt_join_scan::zed_jit_prefix_scan_owned as *const u8,
        ),
        (
            "zed_jit_join3_owned",
            rt_join_ops::zed_jit_join3_owned as *const u8,
        ),
        (
            "zed_jit_join_diff_owned",
            rt_join_ops::zed_jit_join_diff_owned as *const u8,
        ),
        (
            "zed_jit_join_nway_owned",
            rt_join_ops::zed_jit_join_nway_owned as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `R3-02b2` join/seq/scan C-ABI symbols in `module`.
pub(crate) fn declare_join_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<JoinRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(JOIN_DECL_SPECS.len());
    for &(name, params, rets) in JOIN_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(JoinRtSymbols {
        seq_make: ids[0],
        seq_concat: ids[1],
        seq_slice: ids[2],
        seq_slice_by_key: ids[3],
        seq_sort: ids[4],
        seq_chunk_by: ids[5],
        seq_range_summary: ids[6],
        seq_ordered_values: ids[7],
        seq_filter: ids[8],
        prefix_scan: ids[9],
        join3: ids[10],
        join_diff: ids[11],
        join_nway: ids[12],
    })
}

/// Lowers any `R3-02b2` sequence, prefix-scan, join, or `Discard` [`PrimOp`] into
/// Cranelift SSA, returning `None` for other primitives.
pub(crate) fn try_emit_r3_join_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let j = fl.mctx.rt.join;
    let out = match op {
        PrimOp::SeqMake => emit_pack(fl, j.seq_make, inputs, out_repr),
        PrimOp::SeqConcat => emit_w2(fl, j.seq_concat, inputs, out_repr),
        PrimOp::SeqSlice => emit_w3(fl, j.seq_slice, inputs, out_repr),
        PrimOp::SeqSliceByKey => emit_pack(fl, j.seq_slice_by_key, inputs, out_repr),
        PrimOp::SeqSort => emit_pack(fl, j.seq_sort, inputs, out_repr),
        PrimOp::SeqChunkBy => emit_w2(fl, j.seq_chunk_by, inputs, out_repr),
        PrimOp::SeqRangeSummary => emit_w3(fl, j.seq_range_summary, inputs, out_repr),
        PrimOp::SeqOrderedValues => emit_w1(fl, j.seq_ordered_values, inputs, out_repr),
        PrimOp::Discard => emit_w2(fl, j.seq_filter, inputs, out_repr),
        PrimOp::PrefixScan => emit_pack(fl, j.prefix_scan, inputs, out_repr),
        PrimOp::Join3 => emit_pack(fl, j.join3, inputs, out_repr),
        PrimOp::JoinDiff => emit_w3(fl, j.join_diff, inputs, out_repr),
        PrimOp::JoinNWay => emit_pack(fl, j.join_nway, inputs, out_repr),
        _ => return None,
    };
    Some(out)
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

fn emit_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let vals = fl.vals(inputs);
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, ptr, len], out_repr)
}

fn emit_w1<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap], out_repr)
}

fn emit_w2<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let (bt, bp) = box_in(fl, inputs, 1);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap, bt, bp], out_repr)
}

fn emit_w3<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let (bt, bp) = box_in(fl, inputs, 1);
    let (ct, cp) = box_in(fl, inputs, 2);
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, ct, cp],
        out_repr,
    )
}

//! Cranelift SSA lowering and C-ABI symbol registration for `R3-02b2`
//! ordered `PamSeq`, prefix-scan, 3-region binary join, persistent `diff`,
//! n-way Leapfrog, interval overlap, and range-algebra primitives.

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{EmptyLevelPolicy, NodeId, PrimOp, ValueId, ZirClassesMode, ZirRemapOp, ZirType};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::closure_gen::pack_words_to_slot;
use crate::rt_discard::{DISCARD_FLAG_DROP_EMPTY, DISCARD_FLAG_TOP_DOWN};
use crate::rt_remap::{
    CLASSES_MODE_ADJ_MAP, CLASSES_MODE_LINK_MAP, CLASSES_MODE_PAIR_SEQ, CLASSES_MODE_PAIR_SET,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_fuel::emit_post_non_scc_fuel_check;
use crate::{rt_discard, rt_join_ops, rt_join_scan, rt_join_seq, rt_join_summary, rt_remap};

/// Declared Cranelift `FuncId` handles for `R3-02b2` join/seq/scan and remap runtime shims.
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
    /// `zed_jit_seq_range_summary_hinted_owned` handle.
    pub seq_range_summary_hinted: ClifFuncId,
    /// `zed_jit_seq_ordered_values_owned` handle.
    pub seq_ordered_values: ClifFuncId,
    /// `zed_jit_discard_owned` handle.
    pub discard: ClifFuncId,
    /// `zed_jit_prefix_scan_owned` handle.
    pub prefix_scan: ClifFuncId,
    /// `zed_jit_join3_owned` handle.
    pub join3: ClifFuncId,
    /// `zed_jit_join_diff_owned` handle.
    pub join_diff: ClifFuncId,
    /// `zed_jit_join_nway_owned` handle.
    pub join_nway: ClifFuncId,
    /// `zed_jit_reindex_owned` handle.
    pub reindex: ClifFuncId,
    /// `zed_jit_group_owned` handle.
    pub group: ClifFuncId,
    /// `zed_jit_map_inverse_owned` handle.
    pub map_inverse: ClifFuncId,
    /// `zed_jit_map_image_owned` handle.
    pub map_image: ClifFuncId,
    /// `zed_jit_classes_owned` handle.
    pub classes: ClifFuncId,
}

const I64: Type = types::I64;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];
const W1: &[Type] = &[I64, I64, I64, I64];
const W1_U8: &[Type] = &[I64, I64, I64, I64, I8];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W2_U8: &[Type] = &[I64, I64, I64, I64, I64, I64, I8];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];
const W3_U8: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64, I8];

const JOIN_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_jit_seq_make_owned", W1, WORD),
    ("zed_jit_seq_concat_owned", W2, WORD),
    ("zed_jit_seq_slice_owned", W3, WORD),
    ("zed_jit_seq_slice_by_key_owned", W1, WORD),
    ("zed_jit_seq_sort_owned", W1, WORD),
    ("zed_jit_seq_chunk_by_owned", W2, WORD),
    ("zed_jit_seq_range_summary_hinted_owned", W3_U8, WORD),
    ("zed_jit_seq_ordered_values_owned", W1, WORD),
    ("zed_jit_discard_owned", W2_U8, WORD),
    ("zed_jit_prefix_scan_owned", W1, WORD),
    ("zed_jit_join3_owned", W1, WORD),
    ("zed_jit_join_diff_owned", W3, WORD),
    ("zed_jit_join_nway_owned", W1, WORD),
    ("zed_jit_reindex_owned", W1, WORD),
    ("zed_jit_group_owned", W2, WORD),
    ("zed_jit_map_inverse_owned", W1, WORD),
    ("zed_jit_map_image_owned", W1, WORD),
    ("zed_jit_classes_owned", W1_U8, WORD),
];

/// Registers all `R3-02b2` join/seq/scan and remap C-ABI symbols with Cranelift JIT.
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
            "zed_jit_seq_range_summary_hinted_owned",
            rt_join_summary::zed_jit_seq_range_summary_hinted_owned as *const u8,
        ),
        (
            "zed_jit_seq_ordered_values_owned",
            rt_join_seq::zed_jit_seq_ordered_values_owned as *const u8,
        ),
        (
            "zed_jit_discard_owned",
            rt_discard::zed_jit_discard_owned as *const u8,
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
        (
            "zed_jit_reindex_owned",
            rt_remap::zed_jit_reindex_owned as *const u8,
        ),
        (
            "zed_jit_group_owned",
            rt_remap::zed_jit_group_owned as *const u8,
        ),
        (
            "zed_jit_map_inverse_owned",
            rt_remap::zed_jit_map_inverse_owned as *const u8,
        ),
        (
            "zed_jit_map_image_owned",
            rt_remap::zed_jit_map_image_owned as *const u8,
        ),
        (
            "zed_jit_classes_owned",
            rt_remap::zed_jit_classes_owned as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `R3-02b2` join/seq/scan and remap C-ABI symbols in `module`.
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
        seq_range_summary_hinted: ids[6],
        seq_ordered_values: ids[7],
        discard: ids[8],
        prefix_scan: ids[9],
        join3: ids[10],
        join_diff: ids[11],
        join_nway: ids[12],
        reindex: ids[13],
        group: ids[14],
        map_inverse: ids[15],
        map_image: ids[16],
        classes: ids[17],
    })
}

/// Lowers any `R3-02b2` sequence, prefix-scan, join, `Discard`, or remap [`PrimOp`]
/// into Cranelift SSA, returning `None` for other primitives.
pub(crate) fn try_emit_r3_join_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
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
        PrimOp::SeqRangeSummary => {
            let hint = range_summary_zir_carrier_hint(fl, nid, inputs);
            emit_w3_u8(fl, j.seq_range_summary_hinted, inputs, hint, out_repr)
        }
        PrimOp::SeqOrderedValues => emit_w1(fl, j.seq_ordered_values, inputs, out_repr),
        PrimOp::Discard => {
            let flags = discard_flags_for_node(fl, nid);
            emit_w2_u8(fl, j.discard, inputs, flags, out_repr)
        }
        PrimOp::PrefixScan => emit_pack(fl, j.prefix_scan, inputs, out_repr),
        PrimOp::Join3 => emit_pack(fl, j.join3, inputs, out_repr),
        PrimOp::JoinDiff => emit_w3(fl, j.join_diff, inputs, out_repr),
        PrimOp::JoinNWay => emit_pack(fl, j.join_nway, inputs, out_repr),
        PrimOp::Reindex => emit_pack(fl, j.reindex, inputs, out_repr),
        PrimOp::Group => emit_w2(fl, j.group, inputs, out_repr),
        PrimOp::MapInverse => emit_w1(fl, j.map_inverse, inputs, out_repr),
        PrimOp::MapImage => emit_w1(fl, j.map_image, inputs, out_repr),
        PrimOp::Classes => {
            let mode = classes_mode_for_node(fl, nid);
            emit_w1_u8(fl, j.classes, inputs, mode, out_repr)
        }
        _ => return None,
    };
    if fl.mctx.ext.active_fuel.is_some() && is_callback_join_prim(op) {
        let outputs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]).to_vec();
        emit_post_non_scc_fuel_check(fl, nid, None, &outputs, &[out]);
    }
    Some(out)
}

fn is_callback_join_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::SeqSliceByKey
            | PrimOp::SeqSort
            | PrimOp::SeqChunkBy
            | PrimOp::PrefixScan
            | PrimOp::Discard
            | PrimOp::Group
            | PrimOp::Reindex
            | PrimOp::Join3
            | PrimOp::JoinDiff
            | PrimOp::JoinNWay
    )
}

fn discard_flags_for_node<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, nid: NodeId) -> u8 {
    let Some(info) = fl.mctx.zir.remap_of(nid) else {
        return 0;
    };
    let mut flags = 0u8;
    if matches!(info.op, ZirRemapOp::Discard { top_down: true }) {
        flags |= DISCARD_FLAG_TOP_DOWN;
    }
    if info.empty_level_policy == EmptyLevelPolicy::DropExplicit {
        flags |= DISCARD_FLAG_DROP_EMPTY;
    }
    flags
}

fn classes_mode_for_node<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, nid: NodeId) -> u8 {
    match fl.mctx.zir.remap_of(nid).map(|info| info.op) {
        Some(ZirRemapOp::Classes(ZirClassesMode::PairSeq)) => CLASSES_MODE_PAIR_SEQ,
        Some(ZirRemapOp::Classes(ZirClassesMode::PairSet)) => CLASSES_MODE_PAIR_SET,
        Some(ZirRemapOp::Classes(ZirClassesMode::LinkMap)) => CLASSES_MODE_LINK_MAP,
        Some(ZirRemapOp::Classes(ZirClassesMode::AdjMap)) => CLASSES_MODE_ADJ_MAP,
        _ => CLASSES_MODE_PAIR_SEQ,
    }
}

fn range_summary_zir_carrier_hint<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
) -> u8 {
    if let Some(in_ty) = inputs
        .first()
        .and_then(|&vid| fl.mctx.zir.edge_fact(vid))
        .map(|f| &f.ty)
    {
        let h = zir_coll_elem_carrier_hint(in_ty);
        if h != 0 {
            return h;
        }
    }
    fl.mctx
        .zir
        .node_outputs(nid)
        .and_then(|outs| outs.first())
        .and_then(|&vid| fl.mctx.zir.edge_fact(vid))
        .map_or(0, |f| zir_scalar_carrier_hint(&f.ty))
}

pub(crate) fn zir_coll_elem_carrier_hint(ty: &ZirType) -> u8 {
    let mut stack = vec![ty];
    let mut found: Option<u8> = None;
    while let Some(cur) = stack.pop() {
        let elem = match cur {
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => e.as_ref(),
            ZirType::Map(_, v) => v.as_ref(),
            ZirType::Union(arms) => {
                stack.extend(arms.iter());
                continue;
            }
            ZirType::Atom(_) => continue,
            _ => return 0,
        };
        let h = zir_scalar_carrier_hint(elem);
        if h == 0 {
            return 0;
        }
        match found {
            None => found = Some(h),
            Some(prev) if prev == h => {}
            Some(_) => return 0,
        }
    }
    found.unwrap_or(0)
}

pub(crate) fn zir_scalar_carrier_hint(ty: &ZirType) -> u8 {
    let mut stack = vec![ty];
    let mut found: Option<u8> = None;
    while let Some(cur) = stack.pop() {
        let h = match cur {
            ZirType::Int => 1,
            ZirType::F64 | ZirType::F32 => 2,
            ZirType::Rat => 3,
            ZirType::Union(arms) => {
                stack.extend(arms.iter());
                continue;
            }
            ZirType::Atom(_) => continue,
            _ => return 0,
        };
        match found {
            None => found = Some(h),
            Some(prev) if prev == h => {}
            Some(_) => return 0,
        }
    }
    found.unwrap_or(0)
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

fn emit_w1_u8<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: u8,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let fv = fl.builder.ins().iconst(types::I8, i64::from(flag));
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap, fv], out_repr)
}

fn emit_w2_u8<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: u8,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let (bt, bp) = box_in(fl, inputs, 1);
    let fv = fl.builder.ins().iconst(types::I8, i64::from(flag));
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, fv],
        out_repr,
    )
}

fn emit_w3_u8<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    flag: u8,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let (bt, bp) = box_in(fl, inputs, 1);
    let (ct, cp) = box_in(fl, inputs, 2);
    let fv = fl.builder.ins().iconst(types::I8, i64::from(flag));
    let atoms_ptr = fl.atoms_ptr_val();
    call_unbox(
        fl,
        sym,
        &[fl.ctx_val, atoms_ptr, at, ap, bt, bp, ct, cp, fv],
        out_repr,
    )
}

//! Cranelift SSA fast-path call emitter for extracted declarative 2D `Ring2`
//! hyperplane families (`Wave O3-B` / `P0-5`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use core::mem::{offset_of, size_of};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, InstBuilder, StackSlot, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::abi::{
    WF_FAM_A_IS_U8, WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B,
    WF_FAM_HAS_B_DEFAULT, WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontFamily2DCallArgs,
};
use zed_zir::{NodeId, ValueId};

use crate::CodegenError;
use crate::abi_map::{
    SsaVal, ValRepr, box_to_word, convert_repr, jump_with_results, unbox_from_word,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::wavefront_tiled::extract::ExtractedWavefront2DFamily;
use crate::wavefront_tiled::unswitch::SeqElemKind;

/// Lowered Cranelift handles for one certified declarative 2D `Ring2` family.
#[derive(Clone, Debug)]
pub struct LoweredWavefront2DFamily {
    /// Extracted ZIR family descriptor (bounds, sequences, captures, bodies).
    pub extracted: ExtractedWavefront2DFamily,
    /// Compiled `{symbol}_dispatch` Cranelift function ID.
    pub disp_fid: ClifFuncId,
    /// Compiled `{symbol}_col0` Cranelift function ID.
    pub col0_fid: ClifFuncId,
    /// True when `--no-threads` or single-core target forces `workers = 1`.
    pub force_single_worker: bool,
}

fn as_i64<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Value {
    let v = fl.val(vid);
    match convert_repr(&mut fl.builder, v, ValRepr::UnboxedI64) {
        SsaVal::I64(v) => v,
        _ => fl.builder.ins().iconst(types::I64, 0),
    }
}

fn store_i64_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    off: usize,
    v: Value,
) {
    fl.builder
        .ins()
        .stack_store(types::I64, v, slot, off as i32);
}

fn store_word_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    off: usize,
    val: SsaVal,
) {
    let (tag, payload) = box_to_word(&mut fl.builder, val);
    store_i64_slot(fl, slot, off, tag);
    store_i64_slot(fl, slot, off + 8, payload);
}

fn load_word_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot: StackSlot,
    repr: ValRepr,
) -> SsaVal {
    let tag = fl.builder.ins().stack_load(types::I64, types::I64, slot, 0);
    let payload = fl.builder.ins().stack_load(types::I64, types::I64, slot, 8);
    unbox_from_word(&mut fl.builder, repr, tag, payload)
}

fn build_flags(fam: &ExtractedWavefront2DFamily) -> u64 {
    let mut flags = 0u64;
    if fam.needs_last_col {
        flags |= WF_FAM_NEEDS_LAST_COL;
    }
    if let Some(a) = fam.a_seq {
        flags |= WF_FAM_HAS_A;
        if a.kind == SeqElemKind::U8 {
            flags |= WF_FAM_A_IS_U8;
        }
        if a.default_val.is_some() {
            flags |= WF_FAM_HAS_A_DEFAULT;
        }
    }
    if let Some(b) = fam.b_seq {
        flags |= WF_FAM_HAS_B;
        if b.kind == SeqElemKind::U8 {
            flags |= WF_FAM_B_IS_U8;
        }
        if b.default_val.is_some() {
            flags |= WF_FAM_HAS_B_DEFAULT;
        }
    }
    if fam.unboxed_proven {
        flags |= WF_FAM_UNBOXED_PROVEN;
    }
    flags
}

fn build_extras_ptr<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, extra_vals: &[ValueId]) -> Value {
    if extra_vals.is_empty() {
        return fl.builder.ins().iconst(types::I64, 0);
    }
    let bytes = (extra_vals.len() * 8) as u32;
    let slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        bytes,
        3,
    ));
    for (idx, &ev) in extra_vals.iter().enumerate() {
        let iv = as_i64(fl, ev);
        store_i64_slot(fl, slot, idx * 8, iv);
    }
    fl.builder.ins().stack_addr(types::I64, slot, 0)
}

pub(crate) fn emit_wavefront_2d_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wf: &LoweredWavefront2DFamily,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    let fam = &wf.extracted;
    let m_val = as_i64(fl, fam.hi0_v);
    let n_val = as_i64(fl, fam.hi1_v);
    let extras_ptr = build_extras_ptr(fl, &fam.extra_vals);

    let out_row_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let out_col_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let out_row_ptr = fl.builder.ins().stack_addr(types::I64, out_row_slot, 0);
    let out_col_ptr = if fam.needs_last_col {
        fl.builder.ins().stack_addr(types::I64, out_col_slot, 0)
    } else {
        fl.builder.ins().iconst(types::I64, 0)
    };

    let args_bytes = size_of::<WavefrontFamily2DCallArgs>() as u32;
    let args_slot = fl.builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        args_bytes,
        3,
    ));
    populate_call_args_slot(
        fl,
        wf,
        args_slot,
        (m_val, n_val, extras_ptr, out_row_ptr, out_col_ptr),
        init_vals,
    );
    let args_ptr = fl.builder.ins().stack_addr(types::I64, args_slot, 0);
    let bridge_ref = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.gen_ops.wf_tiled_2d_family_run, fl.builder.func);
    let call = fl.builder.ins().call(bridge_ref, &[fl.ctx_val, args_ptr]);
    let rc = fl.builder.inst_results(call)[0];
    let ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 0);

    let (ok_blk, fb_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(ok, ok_blk, &[], fb_blk, &[]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let next_i = fl.builder.ins().iadd_imm_s(m_val, 1);
    let final_i = convert_repr(&mut fl.builder, SsaVal::I64(next_i), out_reprs[0]);
    let final_row = load_word_slot(fl, out_row_slot, out_reprs[1]);
    let prev_row = convert_repr(&mut fl.builder, init_vals[1], out_reprs[2]);
    let mut fast_outs = vec![final_i, final_row, prev_row];
    if fam.needs_last_col {
        fast_outs.push(load_word_slot(fl, out_col_slot, out_reprs[3]));
    }
    jump_with_results(&mut fl.builder, exit_blk, &fast_outs, out_reprs);

    fl.builder.switch_to_block(fb_blk);
    fl.builder.seal_block(fb_blk);
    jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
    Ok(())
}

fn populate_call_args_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wf: &LoweredWavefront2DFamily,
    args_slot: StackSlot,
    ptrs: (Value, Value, Value, Value, Value),
    init_vals: &[SsaVal],
) {
    let fam = &wf.extracted;
    let (m_val, n_val, extras_ptr, out_row_ptr, out_col_ptr) = ptrs;
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, m),
        m_val,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, n),
        n_val,
    );
    store_word_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, row0),
        init_vals[1],
    );
    store_word_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, scratch_row),
        init_vals[2],
    );
    let init_col_v = if fam.needs_last_col {
        init_vals[3]
    } else {
        SsaVal::Unit
    };
    store_word_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, init_col),
        init_col_v,
    );
    let a_val = fam.a_seq.map_or(SsaVal::Unit, |s| fl.val(s.value));
    let b_val = fam.b_seq.map_or(SsaVal::Unit, |s| fl.val(s.value));
    store_word_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, a_seq),
        a_val,
    );
    store_word_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, b_seq),
        b_val,
    );
    let a_def = fl.builder.ins().iconst(
        types::I64,
        fam.a_seq.and_then(|s| s.default_val).unwrap_or(0),
    );
    let b_def = fl.builder.ins().iconst(
        types::I64,
        fam.b_seq.and_then(|s| s.default_val).unwrap_or(0),
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, a_default),
        a_def,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, b_default),
        b_def,
    );
    let flags_v = fl.builder.ins().iconst(types::I64, build_flags(fam) as i64);
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, flags),
        flags_v,
    );
    let workers_v = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(wf.force_single_worker));
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, workers),
        workers_v,
    );
    let col0_ref = fl
        .mctx
        .clif
        .declare_func_in_func(wf.col0_fid, fl.builder.func);
    let col0_addr = fl.builder.ins().func_addr(types::I64, col0_ref);
    let disp_ref = fl
        .mctx
        .clif
        .declare_func_in_func(wf.disp_fid, fl.builder.func);
    let disp_addr = fl.builder.ins().func_addr(types::I64, disp_ref);
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, col0_fn),
        col0_addr,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, disp_fn),
        disp_addr,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, extras_ptr),
        extras_ptr,
    );
    let elen_v = fl
        .builder
        .ins()
        .iconst(types::I64, fam.extra_vals.len() as i64);
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, extras_len),
        elen_v,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, out_final_row),
        out_row_ptr,
    );
    store_i64_slot(
        fl,
        args_slot,
        offset_of!(WavefrontFamily2DCallArgs, out_last_col),
        out_col_ptr,
    );
}

/// Dispatches a `Theta` entry through the lowered 2D wavefront fast path when `nid`
/// was extracted, otherwise jumps straight to `header_blk` with `init_vals`.
pub(crate) fn emit_theta_entry_or_wf_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
    header_blk: Block,
    exit_blk: Block,
) -> Result<(), CodegenError> {
    if let Some(wf) = fl.mctx.wavefront_2d_families.get(&nid).cloned() {
        fl.mctx.loop_gen_thetas_lowered += 1;
        emit_wavefront_2d_fast_path(
            fl,
            &wf,
            init_vals,
            param_reprs,
            out_reprs,
            header_blk,
            exit_blk,
        )
    } else {
        jump_with_results(&mut fl.builder, header_blk, init_vals, param_reprs);
        Ok(())
    }
}

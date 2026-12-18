//! Inline Cranelift SSA switch-key decoding for bare `#atom`, heap-boxed
//! `ObjTag::AtomPayload` ADT tags, and boxed `int` scrutinees without calling
//! out-of-line C-ABI `zed_jit_user_atom_id` or scalar `rc_dec` shims.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ObjTag, tag};
use zed_zir::ValueId;

use crate::abi_map::{INTERNAL_RESOURCE_TAG, SsaVal};
use crate::match_plan::SwitchKind;
use crate::ssa_lower::FuncLowerCtx;

const HDR_TAG_OFFSET: i32 = 8;
const HDR_LEN_OFFSET: i32 = 12;

fn emit_rc_dec<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, base: ValueId, wt: Value, wp: Value) {
    let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, base);
    let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
}

fn emit_heap_atom_decode<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    release_src: Option<ValueId>,
    merge_blk: Block,
) {
    let flags = MachMemFlags::trusted().with_readonly();
    let obj_tag = fl.builder.ins().load(types::I8, flags, wp, HDR_TAG_OFFSET);
    let raw_id = fl.builder.ins().uload32(flags, wp, HDR_LEN_OFFSET);
    let is_ap =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::Equal, obj_tag, i64::from(ObjTag::AtomPayload as u8));
    let res_lim = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(INTERNAL_RESOURCE_TAG));
    let is_user = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, raw_id, res_lim);
    let heap_ok = fl.builder.ins().band(is_ap, is_user);
    if let Some(base) = release_src {
        emit_rc_dec(fl, base, wt, wp);
    }
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(raw_id), BlockArg::Value(heap_ok)],
    );
}

/// Decodes a `SwitchKind::Atom` `SsaVal::Word(wt, wp)` inline in SSA without
/// calling `zed_jit_user_atom_id`, matching `rt_shims::user_atom_id_of` exactly:
/// - `wt == tag::ATOM`: valid iff `wp != PAR_BOOL_CANCELLED_ATOM` (zero RC).
/// - `wt == tag::HEAP_PTR && wp != 0`: loads `ObjHeader.tag` (`+8`) and
///   `ObjHeader.len` (`+12`), valid iff `ObjTag::AtomPayload` and
///   `raw_id < INTERNAL_RESOURCE_TAG`, releasing `wp` only on this heap path.
/// - All other tags: invalid `(0, false)` (zero RC).
fn decode_atom_word_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    release_src: Option<ValueId>,
) -> (Value, Option<Value>) {
    let atom_blk = fl.builder.create_block();
    let non_atom_blk = fl.builder.create_block();
    let heap_blk = fl.builder.create_block();
    let miss_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I8);

    let atom_tag = fl.builder.ins().iconst(types::I64, tag::ATOM as i64);
    let is_atom = fl.builder.ins().icmp(IntCC::Equal, wt, atom_tag);
    fl.builder
        .ins()
        .brif(is_atom, atom_blk, &[], non_atom_blk, &[]);

    fl.builder.switch_to_block(atom_blk);
    fl.builder.seal_block(atom_blk);
    let cancelled = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM));
    let atom_ok = fl.builder.ins().icmp(IntCC::NotEqual, wp, cancelled);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(wp), BlockArg::Value(atom_ok)]);

    fl.builder.switch_to_block(non_atom_blk);
    fl.builder.seal_block(non_atom_blk);
    let heap_tag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
    let is_heap = fl.builder.ins().icmp(IntCC::Equal, wt, heap_tag);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let non_null = fl.builder.ins().icmp(IntCC::NotEqual, wp, zero);
    let is_live_heap = fl.builder.ins().band(is_heap, non_null);
    fl.builder
        .ins()
        .brif(is_live_heap, heap_blk, &[], miss_blk, &[]);

    fl.builder.switch_to_block(heap_blk);
    fl.builder.seal_block(heap_blk);
    emit_heap_atom_decode(fl, wt, wp, release_src, merge_blk);

    fl.builder.switch_to_block(miss_blk);
    fl.builder.seal_block(miss_blk);
    let miss_id = fl.builder.ins().iconst(types::I64, 0);
    let miss_ok = fl.builder.ins().iconst(types::I8, 0);
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(miss_id), BlockArg::Value(miss_ok)],
    );

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let params = fl.builder.block_params(merge_blk);
    (params[0], Some(params[1]))
}

/// Decodes a `SwitchKind::Int` `SsaVal::Word(wt, wp)`, guarding any field-load
/// `rc_dec` behind `wt == tag::HEAP_PTR` so unboxed `int` words never call RC.
fn decode_int_word_inline<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    release_src: Option<ValueId>,
) -> (Value, Option<Value>) {
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    let is_int = fl.builder.ins().icmp(IntCC::Equal, wt, int_tag);
    if let Some(base) = release_src {
        let dec_blk = fl.builder.create_block();
        let done_blk = fl.builder.create_block();
        let heap_tag = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
        let is_heap = fl.builder.ins().icmp(IntCC::Equal, wt, heap_tag);
        fl.builder.ins().brif(is_heap, dec_blk, &[], done_blk, &[]);
        fl.builder.switch_to_block(dec_blk);
        fl.builder.seal_block(dec_blk);
        emit_rc_dec(fl, base, wt, wp);
        fl.builder.ins().jump(done_blk, &[]);
        fl.builder.switch_to_block(done_blk);
        fl.builder.seal_block(done_blk);
    }
    (wp, Some(is_int))
}

/// Decodes a lowered switch scrutinee into `(key_i64, optional_valid_i8)`.
pub(super) fn decode_switch_key_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: SwitchKind,
    val: SsaVal,
    release_src: Option<ValueId>,
) -> (Value, Option<Value>) {
    match (kind, val) {
        (SwitchKind::Int, SsaVal::I64(v)) | (SwitchKind::Atom, SsaVal::Atom(v)) => (v, None),
        (SwitchKind::Atom, SsaVal::Word(wt, wp)) => {
            decode_atom_word_inline(fl, wt, wp, release_src)
        }
        (SwitchKind::Int, SsaVal::Word(wt, wp)) => decode_int_word_inline(fl, wt, wp, release_src),
        _ => {
            let zero = fl.builder.ins().iconst(types::I64, 0);
            let fls = fl.builder.ins().iconst(types::I8, 0);
            (zero, Some(fls))
        }
    }
}

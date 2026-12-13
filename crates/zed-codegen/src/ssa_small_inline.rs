//! Inline Cranelift SSA fast paths for zero-allocation `SmallString` (`tag::SMALL_STR = 6`)
//! and `SmallBytes` (`tag::SMALL_BYTES = 7`) words (`0..=14` inline bytes).
//!
//! Layout invariants (compile-time verified against [`zed_rt::Word`]):
//! - `Word::tag` byte 0 (`tag & 0xFF`): discriminant (`6` = `SMALL_STR`, `7` = `SMALL_BYTES`)
//! - `Word::tag` byte 1 (`(tag >> 8) & 0xFF`): active byte length (`0..=14`)
//! - `Word::tag` bytes 2..8: inline bytes `0..6`
//! - `Word::payload` bytes 0..8: inline bytes `6..14`

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{SMALL_INLINE_CAP, Word, tag};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{classify_index, guard_step};
use crate::ssa_lower::FuncLowerCtx;

const SMALL_TAG_MASK: i64 = 0xFF;
const SMALL_LEN_SHIFT: i64 = 8;
const SMALL_TAG_BYTES: i64 = 6;
const SMALL_TAG_DATA_OFF: i64 = 2;

const _: () = {
    assert!(SMALL_INLINE_CAP == 14);
    assert!(tag::SMALL_STR == 6);
    assert!(tag::SMALL_BYTES == 7);
    let Some(ws) = Word::small_str("0123456789abcd") else {
        panic!("14-byte small_str must pack inline");
    };
    assert!((ws.tag() & 0xFF) == tag::SMALL_STR);
    assert!(((ws.tag() >> 8) & 0xFF) == 14);
    assert!(((ws.tag() >> 16) & 0xFF) == b'0' as u64);
    assert!(((ws.tag() >> 56) & 0xFF) == b'5' as u64);
    assert!((ws.payload_bits() & 0xFF) == b'6' as u64);
    assert!(((ws.payload_bits() >> 56) & 0xFF) == b'd' as u64);
    let Some(wb) = Word::small_bytes(b"abc") else {
        panic!("3-byte small_bytes must pack inline");
    };
    assert!((wb.tag() & 0xFF) == tag::SMALL_BYTES);
    assert!(wb.small_len() == 3);
    assert!(matches!(wb.small_byte_at(2), Some(b'c')));
};

/// Branchlessly extracts byte `idx` (`0 <= idx < 14`) from an inline `SmallString`
/// or `SmallBytes` `(wt, wp)` pair in pure registers with zero memory loads.
pub(crate) fn extract_small_inline_byte(
    b: &mut FunctionBuilder<'_>,
    wt: Value,
    wp: Value,
    idx: Value,
) -> Value {
    let in_tag = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, idx, SMALL_TAG_BYTES);
    let src_word = b.ins().select(in_tag, wt, wp);
    let tag_shift_bytes = b.ins().iadd_imm_s(idx, SMALL_TAG_DATA_OFF);
    let pay_shift_bytes = b.ins().iadd_imm_s(idx, -SMALL_TAG_BYTES);
    let shift_bytes = b.ins().select(in_tag, tag_shift_bytes, pay_shift_bytes);
    let shift_bits = b.ins().ishl_imm_u(shift_bytes, 3);
    let shifted = b.ins().ushr(src_word, shift_bits);
    b.ins().band_imm_u(shifted, SMALL_TAG_MASK)
}

/// Emits an inline fast path for `StrByteLen` (`expected_kind = tag::SMALL_STR`)
/// or `BytesLen` (`expected_kind = tag::SMALL_BYTES`), extracting `(wt >> 8) & 0xFF`
/// directly in registers and falling back to cold `slow_sym` for heap ropes/bytes,
/// failure atoms, or `#typeMismatch`.
pub(crate) fn emit_small_len_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    expected_kind: u64,
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (wt, wp) = box_to_word(&mut fl.builder, v);
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    let kind = fl.builder.ins().band_imm_u(wt, SMALL_TAG_MASK);
    let is_kind = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, kind, expected_kind as i64);
    guard_step(&mut fl.builder, is_kind, slow_blk);
    let shifted = fl.builder.ins().ushr_imm_u(wt, SMALL_LEN_SHIFT);
    let len = fl.builder.ins().band_imm_u(shifted, SMALL_TAG_MASK);
    let len_ok =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SMALL_INLINE_CAP as i64);
    guard_step(&mut fl.builder, len_ok, slow_blk);

    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(int_tag), BlockArg::Value(len)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp]);
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}

/// Emits an inline fast path for `StrByteAt` (`expected_kind = tag::SMALL_STR`)
/// or `BytesGet` (`expected_kind = tag::SMALL_BYTES`), bounds-checking `0 <= idx < len`
/// and extracting byte `idx` via pure register shift+mask with cold fallback to
/// `slow_sym` for heap ropes/bytes, out-of-bounds `#outOfBounds`, or `#typeMismatch`.
pub(crate) fn emit_small_byte_at_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    expected_kind: u64,
    slow_sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let base_v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let idx_v = inputs.get(1).map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (wt, wp) = box_to_word(&mut fl.builder, base_v);
    let Some((idx_guard, idx_i64, _)) = classify_index(&mut fl.builder, idx_v, false) else {
        let (it, ip) = box_to_word(&mut fl.builder, idx_v);
        let atoms_ptr = fl.atoms_ptr_val();
        let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp, it, ip]);
        let (st, sp) = {
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
        };
        return unbox_from_word(&mut fl.builder, out_repr, st, sp);
    };
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);

    if let Some(ig) = idx_guard {
        guard_step(&mut fl.builder, ig, slow_blk);
    }
    let kind = fl.builder.ins().band_imm_u(wt, SMALL_TAG_MASK);
    let is_kind = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, kind, expected_kind as i64);
    guard_step(&mut fl.builder, is_kind, slow_blk);
    let shifted = fl.builder.ins().ushr_imm_u(wt, SMALL_LEN_SHIFT);
    let len = fl.builder.ins().band_imm_u(shifted, SMALL_TAG_MASK);
    let len_ok =
        fl.builder
            .ins()
            .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, len, SMALL_INLINE_CAP as i64);
    guard_step(&mut fl.builder, len_ok, slow_blk);
    let in_bounds = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_i64, len);
    guard_step(&mut fl.builder, in_bounds, slow_blk);

    let byte = extract_small_inline_byte(&mut fl.builder, wt, wp, idx_i64);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder.ins().jump(
        merge_blk,
        &[BlockArg::Value(int_tag), BlockArg::Value(byte)],
    );

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (it, ip) = box_to_word(&mut fl.builder, idx_v);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(slow_sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp, it, ip]);
    let (st, sp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(st), BlockArg::Value(sp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    let (mt, mp) = (ps[0], ps[1]);
    unbox_from_word(&mut fl.builder, out_repr, mt, mp)
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

    use crate::{JitConfig, JitModule};

    #[test]
    fn small_byte_at_and_len_cover_fast_and_non_int_slow_paths()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let (fid, r, ps) = b.begin_function(
            it.intern("small_bytes_paths"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (_, blen) = b.emit_prim(
            r,
            PrimOp::BytesLen,
            &[ps[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, bok) = b.emit_prim(
            r,
            PrimOp::BytesGet,
            &[ps[0], ps[1]],
            EdgeFact::unknown(),
            sp,
        )?;
        let (_, bbad) = b.emit_prim(
            r,
            PrimOp::BytesGet,
            &[ps[0], ps[2]],
            EdgeFact::unknown(),
            sp,
        )?;
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[blen, bok], EdgeFact::unknown(), sp)?;
        let _ = sum;
        b.set_region_results(r, &[bbad])?;
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let s = OwnedWord::from_scalar(
            crate::ssa_small_inline::Word::small_bytes(b"abcdefghij").ok_or("b")?,
        )?;
        let res = jit.call_by_name_owned(
            it.intern("small_bytes_paths"),
            &mut ctx,
            &[&s, &OwnedWord::int(7), &OwnedWord::bool(true)],
        )?;
        assert!(res.is_atom(), "expected #typeMismatch atom, got {res:?}");
        let _ = ctx.heap.release(s);
        let _ = ctx.heap.release(res);
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(())
    }
}

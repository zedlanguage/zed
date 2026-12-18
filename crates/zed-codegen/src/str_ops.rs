//! Native Cranelift SSA lowering and C-ABI symbol registration for
//! `R9-04/string-char-primitives` (`PrimOp::Str*`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, make_sig, unbox_from_word};
use crate::rt_cast_str;
use crate::rt_cast_str_norm;
use crate::rt_low_float;
use crate::rt_str;
use crate::rt_str_eq;
use crate::rt_type_test;
use crate::ssa_lower::FuncLowerCtx;

/// Declared Cranelift `FuncId` handles for `Utf8String` and cast runtime shims.
#[derive(Clone, Copy, Debug)]
pub struct StrRtSymbols {
    /// `zed_jit_str_from_codepoint_owned(ctx, atoms, cp) -> Word`
    pub from_codepoint: ClifFuncId,
    /// `zed_jit_str_char_at_owned(ctx, atoms, s, idx) -> Word`
    pub char_at: ClifFuncId,
    /// `zed_jit_str_slice_owned(ctx, atoms, s, start, end) -> Word`
    pub slice: ClifFuncId,
    /// `zed_jit_str_byte_at(ctx, atoms, s, idx) -> Word`
    pub byte_at: ClifFuncId,
    /// `zed_jit_str_len(ctx, atoms, s) -> Word`
    pub len: ClifFuncId,
    /// `zed_jit_str_byte_len(ctx, atoms, s) -> Word`
    pub byte_len: ClifFuncId,
    /// `zed_jit_str_bytes_owned(ctx, atoms, s) -> Word`
    pub bytes: ClifFuncId,
    /// `zed_jit_str_from_bytes_owned(ctx, atoms, bs) -> Word`
    pub from_bytes: ClifFuncId,
    /// `zed_jit_cast_to_int_owned(ctx, atoms, v) -> Word`
    pub cast_to_int: ClifFuncId,
    /// `zed_jit_cast_to_f64(ctx, atoms, v) -> Word`
    pub cast_to_f64: ClifFuncId,
    /// `zed_jit_cast_to_f32(ctx, atoms, v) -> Word`
    pub cast_to_f32: ClifFuncId,
    /// `zed_jit_cast_float_format(ctx, atoms, v, fmt_tag) -> Word`
    pub cast_float_format: ClifFuncId,
    /// `zed_jit_cast_to_str_owned(ctx, atoms, v, is_f32) -> Word`
    pub cast_to_str: ClifFuncId,
    /// `zed_jit_str_codepoints_owned(ctx, atoms, s) -> Word`
    pub codepoints: ClifFuncId,
    /// `zed_jit_str_split_owned(ctx, atoms, s, sep) -> Word`
    pub split: ClifFuncId,
    /// `zed_jit_str_join_owned(ctx, atoms, arr, sep) -> Word`
    pub join: ClifFuncId,
    /// `zed_jit_str_lower_owned(ctx, atoms, s) -> Word`
    pub lower: ClifFuncId,
    /// `zed_jit_str_upper_owned(ctx, atoms, s) -> Word`
    pub upper: ClifFuncId,
    /// `zed_jit_str_trim_owned(ctx, atoms, s) -> Word`
    pub trim: ClifFuncId,
    /// `zed_jit_str_nfc_owned(ctx, atoms, s) -> Word`
    pub nfc: ClifFuncId,
    /// `zed_jit_str_nfd_owned(ctx, atoms, s) -> Word`
    pub nfd: ClifFuncId,
    /// `zed_jit_str_nfkc_owned(ctx, atoms, s) -> Word`
    pub nfkc: ClifFuncId,
    /// `zed_jit_str_nfkd_owned(ctx, atoms, s) -> Word`
    pub nfkd: ClifFuncId,
    /// `zed_jit_type_test(ctx, spec_ptr, spec_len, w) -> u8`
    pub type_test: ClifFuncId,
    /// `zed_jit_str_eq_static(ctx, atoms, wt, wp, ptr, len) -> Word`
    pub eq_static: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const W1: &[Type] = &[I64, I64, I64, I64];
const W1_B: &[Type] = &[I64, I64, I64, I64, types::I8];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];
const TY_TEST: &[Type] = &[I64, I64, I64, I64, I64];

const STR_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_jit_str_from_codepoint_owned", W1, WORD),
    ("zed_jit_str_char_at_owned", W2, WORD),
    ("zed_jit_str_slice_owned", W3, WORD),
    ("zed_jit_str_byte_at", W2, WORD),
    ("zed_jit_str_len", W1, WORD),
    ("zed_jit_str_byte_len", W1, WORD),
    ("zed_jit_str_bytes_owned", W1, WORD),
    ("zed_jit_str_from_bytes_owned", W1, WORD),
    ("zed_jit_cast_to_int_owned", W1, WORD),
    ("zed_jit_cast_to_f64", W1, WORD),
    ("zed_jit_cast_to_f32", W1, WORD),
    ("zed_jit_cast_float_format", W2, WORD),
    ("zed_jit_cast_to_str_owned", W1_B, WORD),
    ("zed_jit_str_codepoints_owned", W1, WORD),
    ("zed_jit_str_split_owned", W2, WORD),
    ("zed_jit_str_join_owned", W2, WORD),
    ("zed_jit_str_lower_owned", W1, WORD),
    ("zed_jit_str_upper_owned", W1, WORD),
    ("zed_jit_str_trim_owned", W1, WORD),
    ("zed_jit_str_nfc_owned", W1, WORD),
    ("zed_jit_str_nfd_owned", W1, WORD),
    ("zed_jit_str_nfkc_owned", W1, WORD),
    ("zed_jit_str_nfkd_owned", W1, WORD),
    ("zed_jit_type_test", TY_TEST, &[types::I8]),
    ("zed_jit_str_eq_static", W2, WORD),
];

/// Registers all `Utf8String` and cast primitive C-ABI symbols with Cranelift JIT.
pub(crate) fn register_str_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_jit_str_from_codepoint_owned",
            rt_str::zed_jit_str_from_codepoint_owned as *const u8,
        ),
        (
            "zed_jit_str_char_at_owned",
            rt_str::zed_jit_str_char_at_owned as *const u8,
        ),
        (
            "zed_jit_str_slice_owned",
            rt_str::zed_jit_str_slice_owned as *const u8,
        ),
        (
            "zed_jit_str_byte_at",
            rt_str::zed_jit_str_byte_at as *const u8,
        ),
        ("zed_jit_str_len", rt_str::zed_jit_str_len as *const u8),
        (
            "zed_jit_str_byte_len",
            rt_str::zed_jit_str_byte_len as *const u8,
        ),
        (
            "zed_jit_str_bytes_owned",
            rt_str::zed_jit_str_bytes_owned as *const u8,
        ),
        (
            "zed_jit_str_from_bytes_owned",
            rt_str::zed_jit_str_from_bytes_owned as *const u8,
        ),
        (
            "zed_jit_cast_to_int_owned",
            rt_cast_str::zed_jit_cast_to_int_owned as *const u8,
        ),
        (
            "zed_jit_cast_to_f64",
            rt_cast_str::zed_jit_cast_to_f64 as *const u8,
        ),
        (
            "zed_jit_cast_to_f32",
            rt_cast_str::zed_jit_cast_to_f32 as *const u8,
        ),
        (
            "zed_jit_cast_float_format",
            rt_low_float::zed_jit_cast_float_format as *const u8,
        ),
        (
            "zed_jit_cast_to_str_owned",
            rt_cast_str::zed_jit_cast_to_str_owned as *const u8,
        ),
        (
            "zed_jit_str_codepoints_owned",
            rt_cast_str::zed_jit_str_codepoints_owned as *const u8,
        ),
        (
            "zed_jit_str_split_owned",
            rt_cast_str::zed_jit_str_split_owned as *const u8,
        ),
        (
            "zed_jit_str_join_owned",
            rt_cast_str::zed_jit_str_join_owned as *const u8,
        ),
        (
            "zed_jit_str_lower_owned",
            rt_cast_str::zed_jit_str_lower_owned as *const u8,
        ),
        (
            "zed_jit_str_upper_owned",
            rt_cast_str::zed_jit_str_upper_owned as *const u8,
        ),
        (
            "zed_jit_str_trim_owned",
            rt_cast_str::zed_jit_str_trim_owned as *const u8,
        ),
        (
            "zed_jit_str_nfc_owned",
            rt_cast_str_norm::zed_jit_str_nfc_owned as *const u8,
        ),
        (
            "zed_jit_str_nfd_owned",
            rt_cast_str_norm::zed_jit_str_nfd_owned as *const u8,
        ),
        (
            "zed_jit_str_nfkc_owned",
            rt_cast_str_norm::zed_jit_str_nfkc_owned as *const u8,
        ),
        (
            "zed_jit_str_nfkd_owned",
            rt_cast_str_norm::zed_jit_str_nfkd_owned as *const u8,
        ),
        (
            "zed_jit_type_test",
            rt_type_test::zed_jit_type_test as *const u8,
        ),
        (
            "zed_jit_str_eq_static",
            rt_str_eq::zed_jit_str_eq_static as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `Utf8String` and cast primitive runtime symbols as imports in `module`.
pub(crate) fn declare_str_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<StrRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(STR_DECL_SPECS.len());
    for &(name, params, rets) in STR_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(StrRtSymbols {
        from_codepoint: ids[0],
        char_at: ids[1],
        slice: ids[2],
        byte_at: ids[3],
        len: ids[4],
        byte_len: ids[5],
        bytes: ids[6],
        from_bytes: ids[7],
        cast_to_int: ids[8],
        cast_to_f64: ids[9],
        cast_to_f32: ids[10],
        cast_float_format: ids[11],
        cast_to_str: ids[12],
        codepoints: ids[13],
        split: ids[14],
        join: ids[15],
        lower: ids[16],
        upper: ids[17],
        trim: ids[18],
        nfc: ids[19],
        nfd: ids[20],
        nfkc: ids[21],
        nfkd: ids[22],
        type_test: ids[23],
        eq_static: ids[24],
    })
}

/// Lowers any `PrimOp::Str*` or `PrimOp::Cast*` primitive into Cranelift SSA,
/// returning `None` for unrelated primitives.
pub(crate) fn try_emit_str_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let s = fl.mctx.rt.str_ops;
    let out = match op {
        PrimOp::CodecApply => emit_codec_apply(fl, inputs, out_repr),
        PrimOp::StrFromCodepoint => emit_w1(fl, s.from_codepoint, inputs, out_repr),
        PrimOp::StrCharAt => emit_w2(fl, s.char_at, inputs, out_repr),
        PrimOp::StrSlice => emit_w3(fl, s.slice, inputs, out_repr),
        PrimOp::StrByteAt => crate::ssa_str_fast::emit_str_byte_at_fast(fl, inputs, out_repr),
        PrimOp::StrLen => emit_w1(fl, s.len, inputs, out_repr),
        PrimOp::StrByteLen => crate::ssa_str_fast::emit_str_byte_len_fast(fl, inputs, out_repr),
        PrimOp::StrBytes => emit_w1(fl, s.bytes, inputs, out_repr),
        PrimOp::StrFromBytes => emit_w1(fl, s.from_bytes, inputs, out_repr),
        PrimOp::CastToInt => {
            crate::ssa_f64_conv::emit_cast_to_int_fast(fl, s.cast_to_int, inputs, out_repr)
        }
        PrimOp::CastToF64 => emit_cast_to_f64(fl, s.cast_to_f64, inputs, out_repr),
        PrimOp::CastToF32 => emit_cast_to_f32(fl, s.cast_to_f32, inputs, out_repr),
        PrimOp::CastFloatFormat => {
            crate::low_float_emit::emit_cast_float_format(fl, s.cast_float_format, inputs, out_repr)
        }
        PrimOp::CastToStr => emit_cast_to_str(fl, s.cast_to_str, inputs, false, out_repr),
        PrimOp::CastF32ToStr => emit_cast_to_str(fl, s.cast_to_str, inputs, true, out_repr),
        PrimOp::StrCodepoints => emit_w1(fl, s.codepoints, inputs, out_repr),
        PrimOp::StrSplit => emit_w2(fl, s.split, inputs, out_repr),
        PrimOp::StrJoin => emit_w2(fl, s.join, inputs, out_repr),
        PrimOp::StrLower => emit_w1(fl, s.lower, inputs, out_repr),
        PrimOp::StrUpper => emit_w1(fl, s.upper, inputs, out_repr),
        PrimOp::StrTrim => emit_w1(fl, s.trim, inputs, out_repr),
        PrimOp::StrNfc => emit_w1(fl, s.nfc, inputs, out_repr),
        PrimOp::StrNfd => emit_w1(fl, s.nfd, inputs, out_repr),
        PrimOp::StrNfkc => emit_w1(fl, s.nfkc, inputs, out_repr),
        PrimOp::StrNfkd => emit_w1(fl, s.nfkd, inputs, out_repr),
        _ => return None,
    };
    Some(out)
}

fn emit_codec_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let (ot, op) = box_in(fl, inputs, 0);
    let (pt, pp) = box_in(fl, inputs, 1);
    let (vt, vp) = box_in(fl, inputs, 2);
    let atoms = fl.mctx.atoms;
    let bad = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(atoms.bad_encoding));
    let alloc = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(atoms.alloc_failed));
    let invalid = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(atoms.invalid));
    call_unbox(
        fl,
        fl.mctx.rt.codec_apply,
        &[fl.ctx_val, bad, alloc, invalid, ot, op, pt, pp, vt, vp],
        out_repr,
    )
}

fn emit_cast_to_f64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if let Some(&vid) = inputs.first() {
        match fl.val(vid) {
            SsaVal::F64(f) => return convert_repr(&mut fl.builder, SsaVal::F64(f), out_repr),
            SsaVal::F32(f) => {
                let v = fl.builder.ins().fpromote(types::F64, f);
                return convert_repr(&mut fl.builder, SsaVal::F64(v), out_repr);
            }
            SsaVal::I64(n) => {
                let v = fl.builder.ins().fcvt_from_sint(types::F64, n);
                return convert_repr(&mut fl.builder, SsaVal::F64(v), out_repr);
            }
            SsaVal::Word(tv, pv) => {
                return crate::ssa_prim_f64::emit_word_cast_to_f64(fl, sym, tv, pv, out_repr);
            }
            _ => {}
        }
    }
    emit_w1(fl, sym, inputs, out_repr)
}

fn emit_cast_to_f32<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if let Some(&vid) = inputs.first() {
        match fl.val(vid) {
            SsaVal::F32(f) => return convert_repr(&mut fl.builder, SsaVal::F32(f), out_repr),
            SsaVal::F64(f) => {
                let v = fl.builder.ins().fdemote(types::F32, f);
                return convert_repr(&mut fl.builder, SsaVal::F32(v), out_repr);
            }
            SsaVal::I64(n) => {
                let v = fl.builder.ins().fcvt_from_sint(types::F32, n);
                return convert_repr(&mut fl.builder, SsaVal::F32(v), out_repr);
            }
            _ => {}
        }
    }
    emit_w1(fl, sym, inputs, out_repr)
}

fn emit_cast_to_str<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    is_f32: bool,
    out_repr: ValRepr,
) -> SsaVal {
    let (at, ap) = box_in(fl, inputs, 0);
    let atoms_ptr = fl.atoms_ptr_val();
    let flag = fl.builder.ins().iconst(types::I8, i64::from(is_f32));
    call_unbox(fl, sym, &[fl.ctx_val, atoms_ptr, at, ap, flag], out_repr)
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

#[cfg(test)]
#[path = "str_ops_tests.rs"]
mod tests;

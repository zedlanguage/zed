//! Native Cranelift SSA lowering and C-ABI symbol registration for
//! `R9-04/string-char-primitives` (`PrimOp::Str*`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{PrimOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::rt_str;
use crate::ssa_lower::FuncLowerCtx;

/// Declared Cranelift `FuncId` handles for `Utf8String` primitive runtime shims.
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
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const W1: &[Type] = &[I64, I64, I64, I64];
const W2: &[Type] = &[I64, I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64];

const STR_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_jit_str_from_codepoint_owned", W1, WORD),
    ("zed_jit_str_char_at_owned", W2, WORD),
    ("zed_jit_str_slice_owned", W3, WORD),
    ("zed_jit_str_byte_at", W2, WORD),
    ("zed_jit_str_len", W1, WORD),
    ("zed_jit_str_byte_len", W1, WORD),
    ("zed_jit_str_bytes_owned", W1, WORD),
    ("zed_jit_str_from_bytes_owned", W1, WORD),
];

/// Registers all `Utf8String` primitive C-ABI symbols with Cranelift JIT.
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
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `Utf8String` primitive runtime symbols as imports in `module`.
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
    })
}

/// Lowers any `PrimOp::Str*` primitive into Cranelift SSA, returning `None`
/// for non-string primitives.
pub(crate) fn try_emit_str_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let s = fl.mctx.rt.str_ops;
    let out = match op {
        PrimOp::StrFromCodepoint => emit_w1(fl, s.from_codepoint, inputs, out_repr),
        PrimOp::StrCharAt => emit_w2(fl, s.char_at, inputs, out_repr),
        PrimOp::StrSlice => emit_w3(fl, s.slice, inputs, out_repr),
        PrimOp::StrByteAt => emit_w2(fl, s.byte_at, inputs, out_repr),
        PrimOp::StrLen => emit_w1(fl, s.len, inputs, out_repr),
        PrimOp::StrByteLen => emit_w1(fl, s.byte_len, inputs, out_repr),
        PrimOp::StrBytes => emit_w1(fl, s.bytes, inputs, out_repr),
        PrimOp::StrFromBytes => emit_w1(fl, s.from_bytes, inputs, out_repr),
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

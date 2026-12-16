//! Cranelift symbol declarations, JIT registration, and sound ZIR-type-guided
//! callee selection for the split binary primitive C-ABI shims (`Wave S2`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::types;
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_zir::{PrimOp, ValueId, ZirModule, ZirType};

use crate::CodegenError;
use crate::abi_map::make_sig;
use crate::rt_arith_slim::{
    zed_jit_prim_eq, zed_jit_prim_f64_bin, zed_jit_prim_f64_ord, zed_jit_prim_int_addsub,
    zed_jit_prim_int_divmod, zed_jit_prim_int_mul, zed_jit_prim_int_ord, zed_jit_prim_ord,
    zed_jit_prim_str_concat,
};
use crate::rt_symbols::RtSymbols;

/// Cranelift function IDs for the split binary primitive C-ABI shims.
#[derive(Clone, Copy, Debug)]
pub struct SlimPrimRtSymbols {
    /// `zed_jit_prim_str_concat(ctx, op, atoms, a, b) -> Word`
    pub str_concat: ClifFuncId,
    /// `zed_jit_prim_int_addsub(ctx, op, atoms, a, b) -> Word`
    pub int_addsub: ClifFuncId,
    /// `zed_jit_prim_int_mul(ctx, op, atoms, a, b) -> Word`
    pub int_mul: ClifFuncId,
    /// `zed_jit_prim_int_divmod(ctx, op, atoms, a, b) -> Word`
    pub int_divmod: ClifFuncId,
    /// `zed_jit_prim_f64_bin(ctx, op, atoms, a, b) -> Word`
    pub f64_bin: ClifFuncId,
    /// `zed_jit_prim_eq(ctx, op, atoms, a, b) -> Word`
    pub eq: ClifFuncId,
    /// `zed_jit_prim_ord(ctx, op, atoms, a, b) -> Word`
    pub ord: ClifFuncId,
    /// `zed_jit_prim_int_ord(ctx, op, atoms, a, b) -> Word`
    pub int_ord: ClifFuncId,
    /// `zed_jit_prim_f64_ord(ctx, op, atoms, a, b) -> Word`
    pub f64_ord: ClifFuncId,
}

const SLIM_BIN_PARAMS: &[types::Type] = &[
    types::I64,
    types::I32,
    types::I64,
    types::I64,
    types::I64,
    types::I64,
    types::I64,
];
const WORD_RET: &[types::Type] = &[types::I64, types::I64];

/// Registers all split binary primitive shims on `builder` for JIT execution.
pub(crate) fn register_slim_prim_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_jit_prim_str_concat",
        zed_jit_prim_str_concat as *const u8,
    );
    builder.symbol(
        "zed_jit_prim_int_addsub",
        zed_jit_prim_int_addsub as *const u8,
    );
    builder.symbol("zed_jit_prim_int_mul", zed_jit_prim_int_mul as *const u8);
    builder.symbol(
        "zed_jit_prim_int_divmod",
        zed_jit_prim_int_divmod as *const u8,
    );
    builder.symbol("zed_jit_prim_f64_bin", zed_jit_prim_f64_bin as *const u8);
    builder.symbol("zed_jit_prim_eq", zed_jit_prim_eq as *const u8);
    builder.symbol("zed_jit_prim_ord", zed_jit_prim_ord as *const u8);
    builder.symbol("zed_jit_prim_int_ord", zed_jit_prim_int_ord as *const u8);
    builder.symbol("zed_jit_prim_f64_ord", zed_jit_prim_f64_ord as *const u8);
}

/// Declares all split binary primitive shims in `module`.
pub(crate) fn declare_slim_prim_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<SlimPrimRtSymbols, CodegenError> {
    let sig = make_sig(module, SLIM_BIN_PARAMS, WORD_RET);
    let mut decl = |name: &str| -> Result<ClifFuncId, CodegenError> {
        Ok(module.declare_function(name, Linkage::Import, &sig)?)
    };
    Ok(SlimPrimRtSymbols {
        str_concat: decl("zed_jit_prim_str_concat")?,
        int_addsub: decl("zed_jit_prim_int_addsub")?,
        int_mul: decl("zed_jit_prim_int_mul")?,
        int_divmod: decl("zed_jit_prim_int_divmod")?,
        f64_bin: decl("zed_jit_prim_f64_bin")?,
        eq: decl("zed_jit_prim_eq")?,
        ord: decl("zed_jit_prim_ord")?,
        int_ord: decl("zed_jit_prim_int_ord")?,
        f64_ord: decl("zed_jit_prim_f64_ord")?,
    })
}

fn zir_type_only_matches(ty: &ZirType, pred: &impl Fn(&ZirType) -> bool) -> bool {
    if pred(ty) || matches!(ty, ZirType::Atom(_)) {
        return true;
    }
    match ty {
        ZirType::Union(alts) => {
            !alts.is_empty() && alts.iter().all(|a| zir_type_only_matches(a, pred))
        }
        _ => false,
    }
}

fn inputs_only_kind(zir: &ZirModule, inputs: &[ValueId], pred: impl Fn(&ZirType) -> bool) -> bool {
    inputs.len() == 2
        && inputs.iter().all(|&v| {
            zir.edge_fact(v)
                .is_some_and(|f| zir_type_only_matches(&f.ty, &pred))
        })
}

/// Returns `true` when `op == PrimOp::Add` on two operands statically typed as
/// `Utf8String` (or unions of `Utf8String` with failure atoms).
#[must_use]
pub(crate) fn is_known_str_concat(zir: &ZirModule, op: PrimOp, inputs: &[ValueId]) -> bool {
    op == PrimOp::Add && inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::Str))
}

/// Returns `true` when both operands are statically typed as `Int` (or unions
/// of `Int` with failure atoms), excluding `F64`/`F32`/`Rat`/`Utf8String`/`Any`.
#[must_use]
pub(crate) fn is_known_int_binop(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::Int))
}

/// Returns `true` when both operands are statically typed as `F64`/`F32` (or
/// unions with failure atoms).
#[must_use]
pub(crate) fn is_known_float_binop(zir: &ZirModule, inputs: &[ValueId]) -> bool {
    inputs_only_kind(zir, inputs, |t| matches!(t, ZirType::F64 | ZirType::F32))
}

/// Selects the narrowest sound C-ABI binary primitive callee for `(op, inputs)`
/// so `--gc-sections` drops unused runtime subsystems.
#[must_use]
pub(crate) fn select_binary_prim_callee(
    rt: &RtSymbols,
    zir: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> ClifFuncId {
    match op {
        PrimOp::Eq | PrimOp::Ne => rt.slim_prim.eq,
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge if is_known_int_binop(zir, inputs) => {
            rt.slim_prim.int_ord
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge if is_known_float_binop(zir, inputs) => {
            rt.slim_prim.f64_ord
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge => rt.slim_prim.ord,
        PrimOp::Add if is_known_str_concat(zir, op, inputs) => rt.slim_prim.str_concat,
        PrimOp::Add | PrimOp::Sub if is_known_int_binop(zir, inputs) => rt.slim_prim.int_addsub,
        PrimOp::Mul if is_known_int_binop(zir, inputs) => rt.slim_prim.int_mul,
        PrimOp::Div | PrimOp::Mod if is_known_int_binop(zir, inputs) => rt.slim_prim.int_divmod,
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div | PrimOp::Mod
            if is_known_float_binop(zir, inputs) =>
        {
            rt.slim_prim.f64_bin
        }
        _ => rt.prim_binary,
    }
}

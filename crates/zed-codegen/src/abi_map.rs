//! Zed 16-byte [`Word`] Cranelift ABI mapping and SSA register boxing/unboxing
//! helpers (`R1-08a` `abi-map`).

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, Block, BlockArg, DataFlowGraph, InstBuilder, InstructionData, MachMemFlags, Opcode,
    Signature, Type, Value, ValueDef, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_num::CANON_F32_NAN_BITS;
use zed_rt::{CANON_NAN_BITS, Word, tag};

use crate::CodegenError;

pub use crate::atom_table::AtomTable;
pub use crate::rt_symbols::{RtSymbols, declare_rt_symbols, register_rt_symbols};

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag for exact rational values.
pub const INTERNAL_RAT_TAG: u32 = u32::MAX - 1;

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag for raw byte buffers.
pub const INTERNAL_BYTES_TAG: u32 = u32::MAX - 2;

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag distinguishing multi-element
/// atom payloads (`#tag(a, b)`) from single-tuple payloads (`#tag((a, b))`).
pub const INTERNAL_MULTI_PAYLOAD_TAG: u32 = u32::MAX - 3;

/// Reserved internal sentinel atom tag passed as item 0 of `zed_jit_pset_make_owned`
/// to dispatch canonical `ObjTag::IntervalSet` allocation without adding C-ABI symbols.
pub const INTERNAL_INTERVAL_SET_TAG: u32 = u32::MAX - 4;

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag for Perceus-managed resource boxes.
pub const INTERNAL_RESOURCE_TAG: u32 = u32::MAX - 5;

/// Bit flag ORed into C-ABI primitive opcodes when arithmetic must round in IEEE-754 `f32`.
pub const F32_OP_FLAG: u32 = 1 << 8;

/// Native SSA register representation selected for one ZIR [`zed_zir::ValueId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValRepr {
    /// Zero-register unit value `()`.
    UnboxedUnit,
    /// Single `I8` (`0` or `1`) boolean SSA register.
    UnboxedBool,
    /// Single signed `I64` integer SSA register (zero boxing, zero RC).
    UnboxedI64,
    /// Single IEEE-754 `F32` SSA register with canonical quiet NaN.
    UnboxedF32,
    /// Single IEEE-754 `F64` SSA register with canonical quiet NaN.
    UnboxedF64,
    /// Single `I64` bare atom ID register.
    UnboxedAtom,
    /// Single `I64` pointer-niched pair-tree register (`0` = sentinel atom, aligned ptr = 24B `NichedPairNode`, low-bit `1` = tagged atom).
    NichedPtr(u32),
    /// Two `I64` SSA registers `(tag, payload)` matching 16-byte `#[repr(C)] Word`.
    BoxedWord,
}

impl ValRepr {
    /// Appends the Cranelift [`AbiParam`] types carrying a value of this representation.
    pub fn push_abi_params(self, out: &mut Vec<AbiParam>) {
        match self {
            Self::UnboxedUnit => {}
            Self::UnboxedBool => out.push(AbiParam::new(types::I8)),
            Self::UnboxedI64 | Self::UnboxedAtom | Self::NichedPtr(_) => {
                out.push(AbiParam::new(types::I64))
            }
            Self::UnboxedF32 => out.push(AbiParam::new(types::F32)),
            Self::UnboxedF64 => out.push(AbiParam::new(types::F64)),
            Self::BoxedWord => {
                out.push(AbiParam::new(types::I64));
                out.push(AbiParam::new(types::I64));
            }
        }
    }

    /// Appends the Cranelift IR [`Type`]s needed for block parameters of this representation.
    pub fn push_block_types(self, out: &mut Vec<Type>) {
        match self {
            Self::UnboxedUnit => {}
            Self::UnboxedBool => out.push(types::I8),
            Self::UnboxedI64 | Self::UnboxedAtom | Self::NichedPtr(_) => out.push(types::I64),
            Self::UnboxedF32 => out.push(types::F32),
            Self::UnboxedF64 => out.push(types::F64),
            Self::BoxedWord => {
                out.push(types::I64);
                out.push(types::I64);
            }
        }
    }
}

/// Cranelift SSA value(s) corresponding to one ZIR [`zed_zir::ValueId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SsaVal {
    /// Zero-register unit value.
    Unit,
    /// `I8` boolean register (`0` or `1`).
    Bool(Value),
    /// Signed `I64` integer register.
    I64(Value),
    /// Canonical-NaN `F32` float register.
    F32(Value),
    /// Canonical-NaN `F64` float register.
    F64(Value),
    /// Bare `I64` atom ID register.
    Atom(Value),
    /// Pointer-niched pair-tree `I64` register with sentinel atom ID.
    NichedPtr(Value, u32),
    /// 16-byte `Word` carried in two native `I64` SSA registers `(tag, payload)`.
    Word(Value, Value),
}

impl SsaVal {
    /// Returns the [`ValRepr`] of this SSA value.
    #[must_use]
    pub const fn repr(self) -> ValRepr {
        match self {
            Self::Unit => ValRepr::UnboxedUnit,
            Self::Bool(_) => ValRepr::UnboxedBool,
            Self::I64(_) => ValRepr::UnboxedI64,
            Self::F32(_) => ValRepr::UnboxedF32,
            Self::F64(_) => ValRepr::UnboxedF64,
            Self::Atom(_) => ValRepr::UnboxedAtom,
            Self::NichedPtr(_, s) => ValRepr::NichedPtr(s),
            Self::Word(_, _) => ValRepr::BoxedWord,
        }
    }

    /// Appends underlying Cranelift [`Value`]s to `out` (0, 1, or 2 registers).
    pub fn push_values(self, out: &mut Vec<Value>) {
        match self {
            Self::Unit => {}
            Self::Bool(v)
            | Self::I64(v)
            | Self::F32(v)
            | Self::F64(v)
            | Self::Atom(v)
            | Self::NichedPtr(v, _) => {
                out.push(v);
            }
            Self::Word(t, p) => {
                out.push(t);
                out.push(p);
            }
        }
    }

    /// Reconstructs an [`SsaVal`] from `repr` and a slice cursor `vals[pos..]`.
    pub fn from_slice(
        repr: ValRepr,
        vals: &[Value],
        pos: &mut usize,
    ) -> Result<Self, CodegenError> {
        let take = |pos: &mut usize| -> Result<Value, CodegenError> {
            let v = vals
                .get(*pos)
                .copied()
                .ok_or_else(|| CodegenError::Backend("missing SSA value in unpack".to_owned()))?;
            *pos += 1;
            Ok(v)
        };
        match repr {
            ValRepr::UnboxedUnit => Ok(Self::Unit),
            ValRepr::UnboxedBool => Ok(Self::Bool(take(pos)?)),
            ValRepr::UnboxedI64 => Ok(Self::I64(take(pos)?)),
            ValRepr::UnboxedF32 => Ok(Self::F32(take(pos)?)),
            ValRepr::UnboxedF64 => Ok(Self::F64(take(pos)?)),
            ValRepr::UnboxedAtom => Ok(Self::Atom(take(pos)?)),
            ValRepr::NichedPtr(s) => Ok(Self::NichedPtr(take(pos)?, s)),
            ValRepr::BoxedWord => Ok(Self::Word(take(pos)?, take(pos)?)),
        }
    }
}

/// Boxes any [`SsaVal`] into a 2-register `(tag: I64, payload: I64)` [`Word`] pair.
#[must_use]
pub fn box_to_word(builder: &mut FunctionBuilder<'_>, val: SsaVal) -> (Value, Value) {
    match val {
        SsaVal::Word(t, p) => (t, p),
        SsaVal::Unit => (
            builder.ins().iconst(types::I64, tag::UNIT as i64),
            builder.ins().iconst(types::I64, 0),
        ),
        SsaVal::Bool(b) => {
            let t = builder.ins().iconst(types::I64, tag::BOOL as i64);
            let p = builder.ins().uextend(types::I64, b);
            (t, p)
        }
        SsaVal::I64(v) => (builder.ins().iconst(types::I64, tag::INT as i64), v),
        SsaVal::F32(f) => {
            let wide = builder.ins().fpromote(types::F64, f);
            let canon = canonicalize_f64_ssa(builder, wide);
            let bits = builder
                .ins()
                .bitcast(types::I64, MachMemFlags::new(), canon);
            (builder.ins().iconst(types::I64, tag::F64 as i64), bits)
        }
        SsaVal::F64(f) => {
            let canon = canonicalize_f64_ssa(builder, f);
            let bits = builder
                .ins()
                .bitcast(types::I64, MachMemFlags::new(), canon);
            (builder.ins().iconst(types::I64, tag::F64 as i64), bits)
        }
        SsaVal::Atom(a) => (builder.ins().iconst(types::I64, tag::ATOM as i64), a),
        SsaVal::NichedPtr(raw, _) => (builder.ins().iconst(types::I64, tag::HEAP_PTR as i64), raw),
    }
}

fn is_float_known_canonical(dfg: &DataFlowGraph, v: Value, is_f64: bool, depth: u8) -> bool {
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return false;
    };
    if depth >= 4 {
        return false;
    }
    match dfg.insts[inst] {
        InstructionData::UnaryIeee64 {
            opcode: Opcode::F64const,
            imm,
        } if is_f64 => !f64::from_bits(imm.bits()).is_nan() || imm.bits() == CANON_NAN_BITS,
        InstructionData::UnaryIeee32 {
            opcode: Opcode::F32const,
            imm,
        } if !is_f64 => !f32::from_bits(imm.bits()).is_nan() || imm.bits() == CANON_F32_NAN_BITS,
        InstructionData::Unary {
            opcode: Opcode::FcvtFromSint | Opcode::FcvtFromUint,
            ..
        } => true,
        InstructionData::Ternary {
            opcode: Opcode::Select,
            args: [c, t, f],
        } => {
            let idemp = if let (ValueDef::Result(ti, 0), ValueDef::Result(ci, 0)) =
                (dfg.value_def(t), dfg.value_def(c))
            {
                let ck = match dfg.insts[ti] {
                    InstructionData::UnaryIeee64 {
                        opcode: Opcode::F64const,
                        imm,
                    } => is_f64 && imm.bits() == CANON_NAN_BITS,
                    InstructionData::UnaryIeee32 {
                        opcode: Opcode::F32const,
                        imm,
                    } => !is_f64 && imm.bits() == CANON_F32_NAN_BITS,
                    _ => false,
                };
                ck && matches!(
                    dfg.insts[ci],
                    InstructionData::FloatCompare { opcode: Opcode::Fcmp, cond: FloatCC::Unordered, args: [x, y] }
                        if x == f && y == f
                )
            } else {
                false
            };
            idemp
                || (is_float_known_canonical(dfg, t, is_f64, depth + 1)
                    && is_float_known_canonical(dfg, f, is_f64, depth + 1))
        }
        _ => false,
    }
}

/// Canonicalizes an `F32` SSA register so any NaN bit pattern becomes [`CANON_F32_NAN_BITS`].
#[must_use]
pub fn canonicalize_f32_ssa(builder: &mut FunctionBuilder<'_>, f: Value) -> Value {
    if is_float_known_canonical(&builder.func.dfg, f, false, 0) {
        return f;
    }
    let is_nan = builder.ins().fcmp(FloatCC::Unordered, f, f);
    let canon = builder.ins().f32const(f32::from_bits(CANON_F32_NAN_BITS));
    builder.ins().select(is_nan, canon, f)
}

/// Canonicalizes an `F64` SSA register so any NaN bit pattern becomes [`CANON_NAN_BITS`].
#[must_use]
pub fn canonicalize_f64_ssa(builder: &mut FunctionBuilder<'_>, f: Value) -> Value {
    if is_float_known_canonical(&builder.func.dfg, f, true, 0) {
        return f;
    }
    let is_nan = builder.ins().fcmp(FloatCC::Unordered, f, f);
    let canon = builder.ins().f64const(f64::from_bits(CANON_NAN_BITS));
    builder.ins().select(is_nan, canon, f)
}

/// Unboxes a `(tag: I64, payload: I64)` [`Word`] pair into `target` representation.
#[must_use]
pub fn unbox_from_word(
    builder: &mut FunctionBuilder<'_>,
    target: ValRepr,
    tag_val: Value,
    payload: Value,
) -> SsaVal {
    match target {
        ValRepr::UnboxedUnit => SsaVal::Unit,
        ValRepr::UnboxedBool => {
            let bool_tag = builder.ins().iconst(types::I64, tag::BOOL as i64);
            let is_bool = builder.ins().icmp(IntCC::Equal, tag_val, bool_tag);
            let zero = builder.ins().iconst(types::I64, 0);
            let is_nz = builder.ins().icmp(IntCC::NotEqual, payload, zero);
            SsaVal::Bool(builder.ins().band(is_bool, is_nz))
        }
        ValRepr::UnboxedI64 => SsaVal::I64(payload),
        ValRepr::UnboxedF32 => {
            let f64_v = builder
                .ins()
                .bitcast(types::F64, MachMemFlags::new(), payload);
            SsaVal::F32(builder.ins().fdemote(types::F32, f64_v))
        }
        ValRepr::UnboxedF64 => {
            let f = builder
                .ins()
                .bitcast(types::F64, MachMemFlags::new(), payload);
            SsaVal::F64(f)
        }
        ValRepr::UnboxedAtom => SsaVal::Atom(payload),
        ValRepr::NichedPtr(s) => SsaVal::NichedPtr(payload, s),
        ValRepr::BoxedWord => SsaVal::Word(tag_val, payload),
    }
}

/// Converts `val` into `target` [`ValRepr`] in SSA registers.
#[must_use]
pub fn convert_repr(builder: &mut FunctionBuilder<'_>, val: SsaVal, target: ValRepr) -> SsaVal {
    if val.repr() == target {
        return val;
    }
    if let (SsaVal::Atom(a), ValRepr::NichedPtr(s)) = (val, target) {
        let is_sent = builder.ins().icmp_imm_s(IntCC::Equal, a, i64::from(s));
        let shifted = builder.ins().ishl_imm_u(a, 3);
        let tagged = builder.ins().bor_imm_u(shifted, 1);
        let zero = builder.ins().iconst(types::I64, 0);
        let raw = builder.ins().select(is_sent, zero, tagged);
        return SsaVal::NichedPtr(raw, s);
    }
    match (val, target) {
        (SsaVal::F32(f), ValRepr::UnboxedF64) => SsaVal::F64(builder.ins().fpromote(types::F64, f)),
        (SsaVal::F64(f), ValRepr::UnboxedF32) => SsaVal::F32(builder.ins().fdemote(types::F32, f)),
        _ => {
            let (t, p) = box_to_word(builder, val);
            unbox_from_word(builder, target, t, p)
        }
    }
}

/// Constant byte buffers owned by a compiled [`crate::jit::JitModule`] so embedded
/// pointers in JIT machine code remain valid for the module's lifetime.
#[derive(Debug, Default)]
pub struct ConstBlobPool {
    blobs: Vec<Box<[u8]>>,
}

impl ConstBlobPool {
    /// Allocates a stable heap copy of `bytes` and returns `(ptr_as_i64, len_as_i64)`.
    pub fn intern_bytes(&mut self, bytes: &[u8]) -> (i64, i64) {
        if bytes.is_empty() {
            return (0, 0);
        }
        let boxed: Box<[u8]> = bytes.to_vec().into_boxed_slice();
        let ptr = boxed.as_ptr() as usize as i64;
        let len = boxed.len() as i64;
        self.blobs.push(boxed);
        (ptr, len)
    }

    /// Returns the number of pinned constant blobs.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.blobs.len()
    }

    /// Returns `true` when no constant blobs have been interned.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.blobs.is_empty()
    }
}

/// Builds the direct-argument `CallConv::Tail` signature for closure trampolines:
/// `(ctx: I64, clo_t: I64, clo_p: I64, clo_owned: I8, [arg_t: I64, arg_p: I64] * arity) -> (I64, I64)`.
#[must_use]
pub fn closure_tail_sig<M: Module>(_module: &M, arity: usize) -> Signature {
    let mut sig = Signature::new(CallConv::Tail);
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I8));
    for _ in 0..arity {
        sig.params.push(AbiParam::new(types::I64));
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    sig
}

/// Builds the uniform C-ABI signature for closure trampolines:
/// `(ctx: I64, clo_tag: I64, clo_pay: I64, args_ptr: I64, args_len: I64) -> (I64, I64)`.
#[must_use]
pub fn closure_trampoline_sig<M: Module>(module: &M) -> Signature {
    make_sig(
        module,
        &[types::I64, types::I64, types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    )
}

/// Builds the uniform C-ABI entrypoint wrapper signature:
/// `(ctx: I64, args_ptr: I64, args_len: I64) -> (I64, I64)`.
#[must_use]
pub fn entry_wrapper_sig<M: Module>(module: &M) -> Signature {
    make_sig(
        module,
        &[types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    )
}

/// Builds the C-ABI signature for the AOT runtime driver:
/// `zed_aot_run(entry: I64, stack_limit: I32, caps_bits: I32, output_mode: I32, cli_spec: I64, argc: I32, argv: I64) -> I32`.
#[must_use]
pub(crate) fn aot_run_sig<M: Module>(module: &M) -> Signature {
    make_sig(
        module,
        &[
            types::I64,
            types::I32,
            types::I32,
            types::I32,
            types::I64,
            types::I32,
            types::I64,
        ],
        &[types::I32],
    )
}

pub(crate) fn make_sig<M: Module>(module: &M, params: &[Type], rets: &[Type]) -> Signature {
    let mut sig = module.make_signature();
    for &p in params {
        sig.params.push(AbiParam::new(p));
    }
    for &r in rets {
        sig.returns.push(AbiParam::new(r));
    }
    sig
}

pub(crate) fn append_merge_params(
    builder: &mut FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) {
    let mut tys: Vec<Type> = Vec::new();
    for &r in reprs {
        r.push_block_types(&mut tys);
    }
    for ty in tys {
        builder.append_block_param(blk, ty);
    }
}

pub(crate) fn jump_with_results(
    builder: &mut FunctionBuilder<'_>,
    target: Block,
    vals: &[SsaVal],
    reprs: &[ValRepr],
) {
    let mut raw: Vec<Value> = Vec::new();
    for (idx, &r) in reprs.iter().enumerate() {
        let v = vals.get(idx).copied().unwrap_or(SsaVal::Unit);
        convert_repr(builder, v, r).push_values(&mut raw);
    }
    let args: Vec<BlockArg> = raw.into_iter().map(BlockArg::Value).collect();
    builder.ins().jump(target, &args);
}

pub(crate) fn unpack_block_results(
    builder: &FunctionBuilder<'_>,
    blk: Block,
    reprs: &[ValRepr],
) -> Result<Vec<SsaVal>, CodegenError> {
    let raw = builder.block_params(blk);
    let mut pos = 0;
    let mut out = Vec::with_capacity(reprs.len());
    for &r in reprs {
        out.push(SsaVal::from_slice(r, raw, &mut pos)?);
    }
    Ok(out)
}

const _: () = {
    assert!(std::mem::size_of::<Word>() == 16);
    assert!(std::mem::align_of::<Word>() == 8);
    assert!(std::mem::size_of::<AtomTable>() == 168);
};

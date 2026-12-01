//! Zed 16-byte [`Word`] Cranelift ABI mapping and SSA register boxing/unboxing
//! helpers (`R1-08a` `abi-map`).

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{AbiParam, InstBuilder, MachMemFlags, Signature, Type, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_intern::Interner;
use zed_num::CANON_F32_NAN_BITS;
use zed_rt::{CANON_NAN_BITS, Word, builtin_atom, tag};

use crate::CodegenError;

pub use crate::rt_symbols::{RtSymbols, declare_rt_symbols, register_rt_symbols};

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag for exact rational values.
pub const INTERNAL_RAT_TAG: u32 = u32::MAX - 1;

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag for raw byte buffers.
pub const INTERNAL_BYTES_TAG: u32 = u32::MAX - 2;

/// Reserved internal [`zed_rt::ObjTag::AtomPayload`] tag distinguishing multi-element
/// atom payloads (`#tag(a, b)`) from single-tuple payloads (`#tag((a, b))`).
pub const INTERNAL_MULTI_PAYLOAD_TAG: u32 = u32::MAX - 3;

/// Bit flag ORed into C-ABI primitive opcodes when arithmetic must round in IEEE-754 `f32`.
pub const F32_OP_FLAG: u32 = 1 << 8;

/// Built-in failure atom IDs used by JIT-compiled code when raising runtime errors.
///
/// Defaults to [`zed_rt::builtin_atom`] constants for standalone ZIR execution
/// and can be populated from an [`Interner`] so `#divByZero`, `#outOfBounds`,
/// and `#invalid` match elaborated ZIR `ElseHandle` arms verbatim.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AtomTable {
    /// `#divByZero` atom identifier.
    pub div_by_zero: u32,
    /// `#intOverflow` atom identifier.
    pub int_overflow: u32,
    /// `#outOfBounds` atom identifier.
    pub out_of_bounds: u32,
    /// `#invalid` atom identifier.
    pub invalid: u32,
    /// `#stackOverflow` atom identifier.
    pub stack_overflow: u32,
    /// `#typeMismatch` atom identifier.
    pub type_mismatch: u32,
    /// `#arityMismatch` atom identifier.
    pub arity_mismatch: u32,
    /// `#allocFailed` atom identifier.
    pub alloc_failed: u32,
    /// `#errs` multi-failure merge atom identifier.
    pub errs: u32,
    /// Interned `stderr` port symbol ID for routing `PortOp::Push` to `zed_rt_port_stderr_write`.
    pub stderr_port: u32,
    /// `#notFound` lookup-miss atom identifier.
    pub not_found: u32,
    /// `#empty` empty-collection pop atom identifier.
    pub empty: u32,
    /// `#invalidUtf8` invalid UTF-8 decoding atom identifier.
    pub invalid_utf8: u32,
    /// `#timeout` resource-limit timeout atom identifier.
    pub timeout: u32,
    /// `#permissionDenied` port capability denial atom identifier.
    pub permission_denied: u32,
    /// `#ioError` underlying port I/O error atom identifier.
    pub io_error: u32,
    /// `#replayMismatch` deterministic replay divergence atom identifier.
    pub replay_mismatch: u32,
    /// `#invalidLimit` invalid resource-limit configuration atom identifier.
    pub invalid_limit: u32,
    /// Interned `stdout` port symbol ID.
    pub stdout_port: u32,
    /// Interned `stdin` port symbol ID.
    pub stdin_port: u32,
    /// Interned `stdio` port symbol ID.
    pub stdio_port: u32,
    /// Interned `clock` port symbol ID.
    pub clock_port: u32,
}

impl Default for AtomTable {
    fn default() -> Self {
        Self {
            div_by_zero: builtin_atom::DIV_BY_ZERO,
            int_overflow: builtin_atom::INT_OVERFLOW,
            out_of_bounds: builtin_atom::OUT_OF_BOUNDS,
            invalid: builtin_atom::TYPE_MISMATCH,
            stack_overflow: builtin_atom::STACK_OVERFLOW,
            type_mismatch: builtin_atom::TYPE_MISMATCH,
            arity_mismatch: builtin_atom::ARITY_MISMATCH,
            alloc_failed: builtin_atom::ALLOC_FAILED,
            errs: builtin_atom::TYPE_MISMATCH,
            stderr_port: u32::MAX,
            not_found: builtin_atom::NOT_FOUND,
            empty: 16,
            invalid_utf8: builtin_atom::INVALID_UTF8,
            timeout: builtin_atom::TIMEOUT,
            permission_denied: builtin_atom::PERMISSION_DENIED,
            io_error: builtin_atom::IO_ERROR,
            replay_mismatch: builtin_atom::REPLAY_MISMATCH,
            invalid_limit: builtin_atom::INVALID_LIMIT,
            stdout_port: u32::MAX,
            stdin_port: u32::MAX,
            stdio_port: u32::MAX,
            clock_port: u32::MAX,
        }
    }
}

impl AtomTable {
    /// Interns standard built-in failure atom names in `interner` so runtime
    /// errors carry the exact `SymId` IDs matched by elaborated `ElseHandle` arms.
    #[must_use]
    pub fn from_interner(interner: &mut Interner) -> Self {
        Self {
            div_by_zero: interner.intern("divByZero").0,
            int_overflow: interner.intern("intOverflow").0,
            out_of_bounds: interner.intern("outOfBounds").0,
            invalid: interner.intern("invalid").0,
            stack_overflow: interner.intern("stackOverflow").0,
            type_mismatch: interner.intern("typeMismatch").0,
            arity_mismatch: interner.intern("arityMismatch").0,
            alloc_failed: interner.intern("allocFailed").0,
            errs: interner.intern("errs").0,
            stderr_port: interner.intern("stderr").0,
            not_found: interner.intern("notFound").0,
            empty: interner.intern("empty").0,
            invalid_utf8: interner.intern("invalidUtf8").0,
            timeout: interner.intern("timeout").0,
            permission_denied: interner.intern("permissionDenied").0,
            io_error: interner.intern("ioError").0,
            replay_mismatch: interner.intern("replayMismatch").0,
            invalid_limit: interner.intern("invalidLimit").0,
            stdout_port: interner.intern("stdout").0,
            stdin_port: interner.intern("stdin").0,
            stdio_port: interner.intern("stdio").0,
            clock_port: interner.intern("clock").0,
        }
    }

    /// Serializes this `#[repr(C)]` table into its exact 88-byte little-endian layout
    /// for embedding inside AOT `.rodata` sections.
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; 88] {
        let fields = [
            self.div_by_zero,
            self.int_overflow,
            self.out_of_bounds,
            self.invalid,
            self.stack_overflow,
            self.type_mismatch,
            self.arity_mismatch,
            self.alloc_failed,
            self.errs,
            self.stderr_port,
            self.not_found,
            self.empty,
            self.invalid_utf8,
            self.timeout,
            self.permission_denied,
            self.io_error,
            self.replay_mismatch,
            self.invalid_limit,
            self.stdout_port,
            self.stdin_port,
            self.stdio_port,
            self.clock_port,
        ];
        let mut out = [0u8; 88];
        for (idx, f) in fields.iter().enumerate() {
            let off = idx * 4;
            out[off..off + 4].copy_from_slice(&f.to_le_bytes());
        }
        out
    }
}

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
    /// Two `I64` SSA registers `(tag, payload)` matching 16-byte `#[repr(C)] Word`.
    BoxedWord,
}

impl ValRepr {
    /// Appends the Cranelift [`AbiParam`] types carrying a value of this representation.
    pub fn push_abi_params(self, out: &mut Vec<AbiParam>) {
        match self {
            Self::UnboxedUnit => {}
            Self::UnboxedBool => out.push(AbiParam::new(types::I8)),
            Self::UnboxedI64 | Self::UnboxedAtom => out.push(AbiParam::new(types::I64)),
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
            Self::UnboxedI64 | Self::UnboxedAtom => out.push(types::I64),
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
            Self::Word(_, _) => ValRepr::BoxedWord,
        }
    }

    /// Appends underlying Cranelift [`Value`]s to `out` (0, 1, or 2 registers).
    pub fn push_values(self, out: &mut Vec<Value>) {
        match self {
            Self::Unit => {}
            Self::Bool(v) | Self::I64(v) | Self::F32(v) | Self::F64(v) | Self::Atom(v) => {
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
    }
}

/// Canonicalizes an `F32` SSA register so any NaN bit pattern becomes [`CANON_F32_NAN_BITS`].
#[must_use]
pub fn canonicalize_f32_ssa(builder: &mut FunctionBuilder<'_>, f: Value) -> Value {
    let is_nan = builder.ins().fcmp(FloatCC::Unordered, f, f);
    let canon = builder.ins().f32const(f32::from_bits(CANON_F32_NAN_BITS));
    builder.ins().select(is_nan, canon, f)
}

/// Canonicalizes an `F64` SSA register so any NaN bit pattern becomes [`CANON_NAN_BITS`].
#[must_use]
pub fn canonicalize_f64_ssa(builder: &mut FunctionBuilder<'_>, f: Value) -> Value {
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
            let zero = builder.ins().iconst(types::I64, 0);
            SsaVal::Bool(builder.ins().icmp(IntCC::NotEqual, payload, zero))
        }
        ValRepr::UnboxedI64 => SsaVal::I64(payload),
        ValRepr::UnboxedF32 => {
            let f64_v = builder
                .ins()
                .bitcast(types::F64, MachMemFlags::new(), payload);
            let f32_v = builder.ins().fdemote(types::F32, f64_v);
            SsaVal::F32(canonicalize_f32_ssa(builder, f32_v))
        }
        ValRepr::UnboxedF64 => {
            let f = builder
                .ins()
                .bitcast(types::F64, MachMemFlags::new(), payload);
            SsaVal::F64(f)
        }
        ValRepr::UnboxedAtom => SsaVal::Atom(payload),
        ValRepr::BoxedWord => SsaVal::Word(tag_val, payload),
    }
}

/// Converts `val` into `target` [`ValRepr`] in SSA registers.
#[must_use]
pub fn convert_repr(builder: &mut FunctionBuilder<'_>, val: SsaVal, target: ValRepr) -> SsaVal {
    if val.repr() == target {
        return val;
    }
    match (val, target) {
        (SsaVal::F32(f), ValRepr::UnboxedF64) => {
            let wide = builder.ins().fpromote(types::F64, f);
            SsaVal::F64(canonicalize_f64_ssa(builder, wide))
        }
        (SsaVal::F64(f), ValRepr::UnboxedF32) => {
            let narrow = builder.ins().fdemote(types::F32, f);
            SsaVal::F32(canonicalize_f32_ssa(builder, narrow))
        }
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
/// `zed_aot_run(entry: I64, stack_limit: I32, caps_bits: I32, output_mode: I32) -> I32`.
#[must_use]
pub(crate) fn aot_run_sig<M: Module>(module: &M) -> Signature {
    make_sig(
        module,
        &[types::I64, types::I32, types::I32, types::I32],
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

const _: () = {
    assert!(std::mem::size_of::<Word>() == 16);
    assert!(std::mem::align_of::<Word>() == 8);
    assert!(std::mem::size_of::<AtomTable>() == 88);
};

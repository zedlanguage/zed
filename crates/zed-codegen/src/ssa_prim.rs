//! Constant and scalar primitive operation SSA lowering (`R1-08a` `ssa-lower` + `proof-opts`).

#![forbid(unsafe_code)]

use crate::CodegenError;
use crate::abi_map::{F32_OP_FLAG, SsaVal, ValRepr, box_to_word, convert_repr};
use crate::coll_ops::try_emit_r3_coll_prim;
use crate::intrinsics_emit::emit_target_has_intrinsic;
use crate::join_ops::try_emit_r3_join_prim;
use crate::keypath_ops::try_emit_keypath_prim;
use crate::match_gen::interval_set::is_interval_set_unit_const;
use crate::proof_opts::{ConstScalar, NodeOptInfo};
use crate::rt_arith::encode_rat_blob;
use crate::rt_symbols_slim::select_binary_prim_callee as bin_callee;
use crate::scalar_ret_lower as sr;
use crate::ssa_coll::{
    emit_array_get, emit_array_len, emit_array_slice, emit_atom_is, emit_atom_wrap,
    emit_is_any_atom, emit_record_make, emit_record_with, emit_unary_rt_word, emit_word_seq_alloc,
    unbox_owned_word,
};
use crate::ssa_fast_div::{
    emit_fast_i64_arith, resolve_const_i64, resolve_nonneg_i64, try_emit_i64_const_lhs,
    try_emit_i64_const_rhs, try_emit_word_const_fast,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::{emit_box_alloc_zeroed, emit_write_hole_slot};
use crate::ssa_niche_pair::emit_tuple_make_or_niched;
use crate::ssa_o15b_fast as o15b;
use crate::ssa_prim_boxed::try_emit_boxed_int_fast;
use crate::ssa_prim_boxed_f64 as pf64;
use crate::ssa_prim_domain::{try_emit_domain_abs, try_emit_domain_shift};
use crate::ssa_prim_euclid::{emit_i64_div_or_mod, try_emit_small_const, try_emit_small_word_eq};
use crate::ssa_prim_f64 as sf64;
use crate::ssa_prim_small_int::{
    try_emit_boxed_unary_fast, try_emit_bv_peephole_binop,
    try_emit_word_small_int_binop_with_inputs as try_small_int_binop,
};
use crate::ssa_restitute::has_dismantle_take;
use crate::ssa_rt_compile::try_emit_r7_prim;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use num_bigint::Sign;
use zed_zir::{ConstId, ConstVal, NodeId, PrimOp, ValueId, ZirType};

/// Encodes a scalar/boxed [`PrimOp`] into its C-ABI `u32` opcode (`Backend` error otherwise).
pub fn prim_opcode(op: PrimOp) -> Result<u32, CodegenError> {
    use PrimOp as P;
    let code = match op {
        P::Add => Some(1),
        P::Sub => Some(2),
        P::Mul => Some(3),
        P::Div => Some(4),
        P::Mod => Some(5),
        P::Neg => Some(6),
        P::Abs => Some(7),
        P::Pow => Some(8),
        P::Eq => Some(9),
        P::Ne => Some(10),
        P::Lt => Some(11),
        P::Le => Some(12),
        P::Gt => Some(13),
        P::Ge => Some(14),
        P::And => Some(15),
        P::Or => Some(16),
        P::Not => Some(17),
        P::Xor => Some(18),
        P::BitAnd => Some(19),
        P::BitOr => Some(20),
        P::BitXor => Some(21),
        P::BitNot => Some(22),
        P::Shl => Some(23),
        P::Shr => Some(24),
        P::TupleMake | P::TupleGet(_) | P::ArrayMake | P::ArrayGet | P::ArrayLen => None,
        P::ArraySlice | P::AtomWrap(_) | P::AtomTag | P::AtomPayload | P::AtomIs(_) => None,
        P::IsAnyAtom | P::RecordMake | P::RecordGet(_) | P::RecordWith(_) => None,
        P::ArrayPush | P::ArrayPop | P::ArraySet | P::ArrayConcat => None,
        P::MapMake | P::MapGet | P::MapSet | P::MapRemove | P::MapLen => None,
        P::MapContains | P::MapKeys | P::MapValues | P::SetMake | P::SetInsert => None,
        P::SetRemove | P::SetContains | P::SetLen | P::SetUnion | P::SetInter => None,
        P::SetDiff | P::BytesMake | P::BytesLen | P::BytesGet | P::BytesSlice => None,
        P::BytesConcat | P::RangeMake { .. } | P::RangeMakeOpen | P::RangeLen => None,
        P::RangeGet | P::RangeContains | P::RangeSlice | P::Reindex | P::Group => None,
        P::Discard | P::MapInverse | P::MapImage | P::Classes | P::SeqMake => None,
        P::SeqConcat | P::SeqSlice | P::SeqSliceByKey | P::SeqSort | P::SeqChunkBy => None,
        P::SeqRangeSummary | P::SeqOrderedValues | P::PrefixScan | P::Join3 | P::JoinDiff => None,
        P::JoinNWay | P::BoxAllocZeroed | P::WriteHoleSlot | P::TargetHasIntrinsic(_) => None,
        P::StrFromCodepoint | P::StrCharAt | P::StrSlice | P::StrByteAt | P::StrLen => None,
        P::StrByteLen | P::StrBytes | P::StrFromBytes | P::StrCodepoints | P::StrSplit => None,
        P::StrLower | P::StrUpper | P::StrTrim | P::StrNfc | P::StrNfd => None,
        P::StrNfkc | P::StrNfkd | P::CastToInt | P::CastToF64 | P::CastToF32 => None,
        P::CastFloatFormat | P::CastToStr | P::CastF32ToStr | P::CodecApply | P::ParFold => None,
        P::DbspApply | P::CollPatch | P::KeypathShow | P::KeypathOrigin | P::KeypathShard => None,
        P::KeypathOriginShow | P::KeypathEntries | P::RtCompile | P::GrammarParse => None,
        P::GrammarSerialize | P::GrammarParseRecover | P::StoreOp | P::CollPartWin | P::StrJoin => {
            None
        }
    };
    code.ok_or_else(|| CodegenError::Backend(format!("unhandled non-scalar PrimOp: {op:?}")))
}

/// Emits a folded [`ConstScalar`] directly into `target` representation.
pub fn emit_const_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scalar: ConstScalar,
    target: ValRepr,
) -> SsaVal {
    let raw = match scalar {
        ConstScalar::Unit => SsaVal::Unit,
        ConstScalar::Bool(b) => SsaVal::Bool(fl.builder.ins().iconst(types::I8, i64::from(b))),
        ConstScalar::Int(k) => SsaVal::I64(fl.builder.ins().iconst(types::I64, k)),
        ConstScalar::F32Bits(bits) => SsaVal::F32(fl.builder.ins().f32const(f32::from_bits(bits))),
        ConstScalar::F64Bits(bits) => SsaVal::F64(fl.builder.ins().f64const(f64::from_bits(bits))),
    };
    convert_repr(&mut fl.builder, raw, target)
}

/// Lowers `NodeKind::Const(cid)` into `out_repr`.
pub fn emit_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cid: ConstId,
    out_vid: Option<ValueId>,
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let raw = if let Some(cv) = fl.mctx.zir.const_val(cid).cloned() {
        match &cv {
            ConstVal::Unit => SsaVal::Unit,
            ConstVal::Bool(b) => SsaVal::Bool(fl.builder.ins().iconst(types::I8, i64::from(*b))),
            ConstVal::Int(n) => match n.to_i64() {
                Some(k) => SsaVal::I64(fl.builder.ins().iconst(types::I64, k)),
                None => emit_bigint_const(fl, n)?,
            },
            ConstVal::F64(f) => SsaVal::F64(fl.builder.ins().f64const(f.get())),
            ConstVal::F32(f) => SsaVal::F32(fl.builder.ins().f32const(f.get())),
            ConstVal::Atom(sym) => {
                SsaVal::Atom(fl.builder.ins().iconst(types::I64, i64::from(sym.0)))
            }
            ConstVal::Str(s) => match try_emit_small_const(fl, &cv) {
                Some(inline) => inline,
                None => emit_blob_call(fl, s.as_bytes(), fl.mctx.rt.const_str)?,
            },
            ConstVal::Bytes(b) if is_interval_set_unit_const(fl.mctx.zir, b, out_vid) => {
                SsaVal::Unit
            }
            ConstVal::Bytes(b) => match try_emit_small_const(fl, &cv) {
                Some(inline) => inline,
                None => emit_blob_call(fl, b, fl.mctx.rt.const_bytes)?,
            },
            ConstVal::Rat(r) => emit_blob_call(fl, &encode_rat_blob(r), fl.mctx.rt.const_rat)?,
        }
    } else {
        SsaVal::Unit
    };
    Ok(convert_repr(&mut fl.builder, raw, out_repr))
}

fn emit_bigint_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    n: &zed_num::Int,
) -> Result<SsaVal, CodegenError> {
    let (sign, digits) = n.to_bigint().to_u64_digits();
    let sign_i8: i64 = match sign {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    };
    let mut bytes = Vec::with_capacity(digits.len() * 8);
    for d in digits {
        bytes.extend_from_slice(&d.to_le_bytes());
    }
    let (pv, lv) = fl.intern_blob_val(&bytes)?;
    let atoms_ptr = fl.atoms_ptr_val();
    let sv = fl.builder.ins().iconst(types::I8, sign_i8);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.const_bigint, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, sv, pv, lv]);
    let res = fl.builder.inst_results(call);
    Ok(SsaVal::Word(res[0], res[1]))
}

fn emit_blob_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bytes: &[u8],
    rt_fn: cranelift_module::FuncId,
) -> Result<SsaVal, CodegenError> {
    let (pv, lv) = fl.intern_blob_val(bytes)?;
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(rt_fn, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, pv, lv]);
    let res = fl.builder.inst_results(call);
    Ok(SsaVal::Word(res[0], res[1]))
}

/// Lowers `NodeKind::Prim(op)` using proof-driven unboxed SSA fast paths where
/// proved safe, falling back to `zed-rt`/`rt_shims`/`rt_arith` on boxed values.
pub fn emit_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
    opt: NodeOptInfo,
) -> Result<SsaVal, CodegenError> {
    Ok(match op {
        PrimOp::TupleMake => emit_tuple_make_or_niched(fl, inputs, opt.reuse_from, out_repr),
        PrimOp::ArrayMake => {
            if inputs.is_empty()
                && opt.reuse_from.is_none()
                && let Some(sv) =
                    crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::try_emit_stack_empty_array(
                        fl, nid, out_repr,
                    )
            {
                sv
            } else {
                emit_word_seq_alloc(fl, inputs, opt.reuse_from, false)
            }
        }
        PrimOp::TupleGet(idx) => {
            o15b::emit_tuple_get_borrowed(fl, nid, inputs, idx, out_repr, has_dismantle_take(fl, nid))
        }
        PrimOp::ArrayGet => emit_array_get(fl, inputs, out_repr, opt.elide_bounds),
        PrimOp::ArrayLen => emit_array_len(fl, inputs, out_repr),
        PrimOp::ArraySlice => emit_array_slice(fl, inputs, out_repr),
        PrimOp::AtomWrap(sym) => emit_atom_wrap(fl, sym.0, inputs, opt.reuse_from),
        PrimOp::AtomTag => emit_unary_rt_word(fl, inputs, fl.mctx.rt.atom_tag, out_repr),
        PrimOp::AtomPayload => emit_unary_rt_word(fl, inputs, fl.mctx.rt.atom_payload, out_repr),
        PrimOp::AtomIs(sym) => emit_atom_is(fl, sym.0, inputs, out_repr),
        PrimOp::IsAnyAtom => emit_is_any_atom(fl, inputs, out_repr),
        PrimOp::RecordMake => emit_record_make(fl, inputs, opt.reuse_from),
        PrimOp::RecordGet(sym) => {
            sr::record_get_or_scalar(fl, inputs, sym, out_repr, has_dismantle_take(fl, nid))
        }
        PrimOp::RecordWith(sym) => emit_record_with(fl, inputs, sym.0, out_repr),
        PrimOp::BoxAllocZeroed => emit_box_alloc_zeroed(fl, inputs, opt.reuse_from)?,
        PrimOp::WriteHoleSlot => emit_write_hole_slot(fl, inputs, out_repr)?,
        PrimOp::TargetHasIntrinsic(id) => emit_target_has_intrinsic(fl, id, out_repr),
        _ => match try_emit_r3_coll_prim(
            fl,
            nid,
            op,
            inputs,
            out_repr,
            opt.reuse_from,
            opt.elide_bounds,
        )?
        .or_else(|| try_emit_r3_join_prim(fl, nid, op, inputs, out_repr))
        .or_else(|| crate::str_ops::try_emit_str_prim(fl, op, inputs, out_repr))
        .or_else(|| crate::ssa_par_fold::try_emit_par_fold(fl, op, inputs, out_repr))
        .or_else(|| crate::ssa_dbsp::try_emit_dbsp_prim(fl, op, inputs, out_repr))
        .or_else(|| crate::ssa_gen::try_emit_gen_prim(fl, nid, op, inputs, out_repr))
        .or_else(|| try_emit_keypath_prim(fl, op, inputs, out_repr))
        .or_else(|| try_emit_r7_prim(fl, op, inputs, out_repr))
        {
            Some(res) => res,
            None => emit_scalar_or_boxed_prim(fl, nid, op, inputs, out_repr, opt)?,
        },
    })
}

fn is_f32_boxed_op<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    use PrimOp as P;
    if !matches!(
        op,
        P::Add | P::Sub | P::Mul | P::Div | P::Mod | P::Neg | P::Abs
    ) {
        return false;
    }
    let is_f32 = |v| {
        fl.mctx
            .zir
            .edge_fact(v)
            .is_some_and(|f| f.ty == ZirType::F32)
    };
    let out_f32 = fl
        .mctx
        .zir
        .node_outputs(nid)
        .and_then(|o| o.first())
        .is_some_and(|&v| is_f32(v));
    out_f32 || (!inputs.is_empty() && inputs.iter().all(|&v| is_f32(v)))
}

fn emit_scalar_or_boxed_prim<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
    opt: NodeOptInfo,
) -> Result<SsaVal, CodegenError> {
    let vals = fl.vals(inputs);
    let f32_flag = if is_f32_boxed_op(fl, nid, op, inputs) {
        F32_OP_FLAG
    } else {
        0
    };
    if let Some(fast) = try_emit_unboxed_fast_path(fl, op, inputs, &vals, out_repr, opt, f32_flag) {
        return Ok(convert_repr(&mut fl.builder, fast, out_repr));
    }
    if let Some(f) = try_small_int_binop(fl, op, inputs, &vals, out_repr, f32_flag) {
        return Ok(f);
    }
    let raw_op = prim_opcode(op)? | f32_flag;
    let atoms_ptr = fl.atoms_ptr_val();
    let opcode = fl.builder.ins().iconst(types::I32, i64::from(raw_op));
    let (rt, rp) = match vals.as_slice() {
        [a] => {
            let (at, ap) = box_to_word(&mut fl.builder, *a);
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.prim_unary, fl.builder.func);
            let call = fl
                .builder
                .ins()
                .call(callee, &[fl.ctx_val, opcode, atoms_ptr, at, ap]);
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
        }
        [a, b] => {
            let (at, ap) = box_to_word(&mut fl.builder, *a);
            let (bt, bp) = box_to_word(&mut fl.builder, *b);
            let callee_id = bin_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(callee_id, fl.builder.func);
            let call = fl
                .builder
                .ins()
                .call(callee, &[fl.ctx_val, opcode, atoms_ptr, at, ap, bt, bp]);
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
        }
        _ => {
            return Err(CodegenError::Backend(format!(
                "invalid arity {} for primitive {op:?}",
                vals.len()
            )));
        }
    };
    Ok(unbox_owned_word(fl, out_repr, rt, rp))
}

fn try_emit_unboxed_fast_path<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
    opt: NodeOptInfo,
    f32_flag: u32,
) -> Option<SsaVal> {
    let boxed_int = |fl: &mut FuncLowerCtx<'_, '_, M>| {
        (f32_flag == 0)
            .then(|| try_emit_boxed_int_fast(fl, op, inputs, vals[0], vals[1], out_repr))
            .flatten()
    };
    match vals {
        [SsaVal::I64(a)] => match op {
            PrimOp::Neg if opt.elide_overflow => Some(SsaVal::I64(fl.builder.ins().ineg(*a))),
            PrimOp::Abs => try_emit_domain_abs(fl, inputs, *a, opt.elide_overflow),
            PrimOp::BitNot => Some(SsaVal::I64(fl.builder.ins().bnot(*a))),
            _ => None,
        },
        [SsaVal::F32(a)] if op == PrimOp::Neg => Some(SsaVal::F32(fl.builder.ins().fneg(*a))),
        [SsaVal::F32(a)] if op == PrimOp::Abs => Some(SsaVal::F32(fl.builder.ins().fabs(*a))),
        [SsaVal::F64(a)] if op == PrimOp::Neg => Some(SsaVal::F64(fl.builder.ins().fneg(*a))),
        [SsaVal::F64(a)] if op == PrimOp::Abs => Some(SsaVal::F64(fl.builder.ins().fabs(*a))),
        [SsaVal::Bool(a)] if op == PrimOp::Not => {
            let one = fl.builder.ins().iconst(types::I8, 1);
            Some(SsaVal::Bool(fl.builder.ins().bxor(*a, one)))
        }
        [SsaVal::I64(a), SsaVal::I64(b)] => try_fast_i64_binop(fl, op, inputs, *a, *b, opt)
            .or_else(|| try_small_int_binop(fl, op, inputs, vals, out_repr, f32_flag))
            .or_else(|| boxed_int(fl)),
        [SsaVal::Word(_, _)] if f32_flag == 0 => try_emit_boxed_unary_fast(fl, op, vals[0])
            .or_else(|| sf64::try_emit_boxed_f64_unary_fast(fl, op, inputs, vals[0], out_repr)),
        [SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)] => {
            try_emit_small_word_eq(fl, op, *ta, *pa, *tb, *pb)
                .or_else(|| try_emit_word_const_fast(fl, op, inputs, vals, out_repr, f32_flag))
                .or_else(|| {
                    (f32_flag == 0)
                        .then(|| pf64::try_emit_word_or_f64_binop(fl, op, inputs, vals, out_repr))
                        .flatten()
                })
                .or_else(|| {
                    sf64::try_emit_boxed_word_pair(
                        fl, op, inputs, vals[0], vals[1], out_repr, f32_flag,
                    )
                })
        }
        [SsaVal::F64(_), SsaVal::Word(_, _)] | [SsaVal::Word(_, _), SsaVal::F64(_)]
            if f32_flag == 0 =>
        {
            pf64::try_emit_word_or_f64_binop(fl, op, inputs, vals, out_repr).or_else(|| {
                pf64::try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr)
            })
        }
        [SsaVal::I64(a), SsaVal::Word(_, _)] => {
            try_emit_i64_const_rhs(fl, op, inputs, *a, opt.elide_overflow)
                .or_else(|| try_emit_word_const_fast(fl, op, inputs, vals, out_repr, f32_flag))
                .or_else(|| boxed_int(fl))
        }
        [SsaVal::I64(a), _] => try_emit_i64_const_rhs(fl, op, inputs, *a, opt.elide_overflow),
        [SsaVal::Word(_, _), SsaVal::I64(b)] => {
            try_emit_i64_const_lhs(fl, op, inputs, *b, opt.elide_overflow)
                .or_else(|| try_emit_word_const_fast(fl, op, inputs, vals, out_repr, f32_flag))
                .or_else(|| boxed_int(fl))
        }
        [_, SsaVal::I64(b)] => try_emit_i64_const_lhs(fl, op, inputs, *b, opt.elide_overflow),
        [SsaVal::F32(a), SsaVal::F32(b)] => try_fast_float_binop(fl, op, *a, *b, SsaVal::F32),
        [SsaVal::F64(a), SsaVal::F64(b)] => try_fast_float_binop(fl, op, *a, *b, SsaVal::F64),
        [SsaVal::Bool(a), SsaVal::Bool(b)] => pf64::try_fast_bool_binop(fl, op, inputs, *a, *b),
        _ => None,
    }
}

fn try_fast_i64_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
    opt: NodeOptInfo,
) -> Option<SsaVal> {
    if let Some(v) = crate::ssa_range_opt::try_emit_i64_superopt(fl, op, inputs, a, b, opt) {
        return Some(v);
    }
    if let Some(v) = try_emit_bv_peephole_binop(fl, op, inputs, a, opt.elide_overflow) {
        return Some(v);
    }
    match op {
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul if opt.elide_overflow => {
            emit_fast_i64_arith(fl, op, inputs, a, b).map(SsaVal::I64)
        }
        PrimOp::Div | PrimOp::Mod => {
            let cb = inputs.get(1).and_then(|&v| resolve_const_i64(fl, v));
            let a_nonneg = inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
            emit_i64_div_or_mod(fl, op, inputs, (a, b), cb, a_nonneg, opt)
        }
        PrimOp::Shl | PrimOp::Shr => try_emit_domain_shift(fl, op, inputs, (a, b), opt),
        PrimOp::BitAnd => Some(SsaVal::I64(fl.builder.ins().band(a, b))),
        PrimOp::BitOr => Some(SsaVal::I64(fl.builder.ins().bor(a, b))),
        PrimOp::BitXor => Some(SsaVal::I64(fl.builder.ins().bxor(a, b))),
        _ => {
            let cc = match op {
                PrimOp::Eq => IntCC::Equal,
                PrimOp::Ne => IntCC::NotEqual,
                PrimOp::Lt => IntCC::SignedLessThan,
                PrimOp::Le => IntCC::SignedLessThanOrEqual,
                PrimOp::Gt => IntCC::SignedGreaterThan,
                PrimOp::Ge => IntCC::SignedGreaterThanOrEqual,
                _ => return None,
            };
            Some(SsaVal::Bool(fl.builder.ins().icmp(cc, a, b)))
        }
    }
}

fn try_fast_float_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    a: Value,
    b: Value,
    wrap: fn(Value) -> SsaVal,
) -> Option<SsaVal> {
    let cc = match op {
        PrimOp::Add => return Some(wrap(fl.builder.ins().fadd(a, b))),
        PrimOp::Sub => return Some(wrap(fl.builder.ins().fsub(a, b))),
        PrimOp::Mul => return Some(wrap(fl.builder.ins().fmul(a, b))),
        PrimOp::Div => return Some(wrap(fl.builder.ins().fdiv(a, b))),
        PrimOp::Eq => FloatCC::Equal,
        PrimOp::Ne => FloatCC::NotEqual,
        PrimOp::Lt => FloatCC::LessThan,
        PrimOp::Le => FloatCC::LessThanOrEqual,
        PrimOp::Gt => FloatCC::GreaterThan,
        PrimOp::Ge => FloatCC::GreaterThanOrEqual,
        _ => return None,
    };
    Some(SsaVal::Bool(fl.builder.ins().fcmp(cc, a, b)))
}

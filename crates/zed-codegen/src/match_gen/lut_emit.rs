//! Cranelift SSA emission for branchless `select` CMOV chains (`1..=4` arms)
//! and zero-relocation `.rodata` constant lookup tables (`Scalar8`,
//! `BoxedWord16`, and packed deduplicated `Utf8Str`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{DataDescription, Module};
use zed_zir::{RcOp, RegionId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::match_plan::SwitchPlan;
use crate::ssa_entry::emit_rc_ops;
use crate::ssa_lower::FuncLowerCtx;
use crate::tail_lower::RegionOutcome;

use super::extract_switch_key_guarded;
use super::lut::{LutTable, PreparedLut, ScalarLutKind};

fn define_rodata<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bytes: Vec<u8>,
    align: u64,
) -> Result<Value, CodegenError> {
    let did = fl.mctx.clif.declare_anonymous_data(false, false)?;
    let mut desc = DataDescription::new();
    desc.set_align(align);
    desc.define(bytes.into_boxed_slice());
    fl.mctx.clif.define_data(did, &desc)?;
    let gv = fl.mctx.clif.declare_data_in_func(did, fl.builder.func);
    Ok(fl.builder.ins().symbol_value(types::I64, gv))
}

fn emit_select_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    key_i64: Value,
    valid_opt: Option<Value>,
    kind: ScalarLutKind,
    cases: &[(i64, u64)],
    default_bits: u64,
    out_repr: ValRepr,
) -> SsaVal {
    let def_v = fl.builder.ins().iconst(types::I64, default_bits as i64);
    let mut acc = def_v;
    for &(k, bits) in cases {
        let kv = fl.builder.ins().iconst(types::I64, k);
        let eq = fl.builder.ins().icmp(IntCC::Equal, key_i64, kv);
        let cv = fl.builder.ins().iconst(types::I64, bits as i64);
        acc = fl.builder.ins().select(eq, cv, acc);
    }
    if let Some(valid) = valid_opt {
        acc = fl.builder.ins().select(valid, acc, def_v);
    }
    decode_scalar_lut_val(fl, kind, acc, out_repr)
}

fn emit_select_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    key_i64: Value,
    valid_opt: Option<Value>,
    cases: &[(i64, u64, u64)],
    default_tag: u64,
    default_payload: u64,
) -> SsaVal {
    let uniform_tag = cases.iter().all(|&(_, t, _)| t == default_tag);
    let def_t = fl.builder.ins().iconst(types::I64, default_tag as i64);
    let def_p = fl.builder.ins().iconst(types::I64, default_payload as i64);
    let (mut acc_t, mut acc_p) = (def_t, def_p);
    for &(k, t, p) in cases {
        let kv = fl.builder.ins().iconst(types::I64, k);
        let eq = fl.builder.ins().icmp(IntCC::Equal, key_i64, kv);
        if !uniform_tag {
            let tv = fl.builder.ins().iconst(types::I64, t as i64);
            acc_t = fl.builder.ins().select(eq, tv, acc_t);
        }
        let pv = fl.builder.ins().iconst(types::I64, p as i64);
        acc_p = fl.builder.ins().select(eq, pv, acc_p);
    }
    if let Some(valid) = valid_opt {
        if !uniform_tag {
            acc_t = fl.builder.ins().select(valid, acc_t, def_t);
        }
        acc_p = fl.builder.ins().select(valid, acc_p, def_p);
    }
    SsaVal::Word(acc_t, acc_p)
}

fn emit_rodata_lut_load<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    delta: Value,
    in_range: Value,
    table: Vec<u8>,
    def0: u64,
    def1: Option<u64>,
) -> Result<(Value, Option<Value>), CodegenError> {
    let (load_blk, default_blk, merge_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    fl.builder.append_block_param(merge_blk, types::I64);
    if def1.is_some() {
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    fl.builder
        .ins()
        .brif(in_range, load_blk, &[], default_blk, &[]);
    fl.builder.switch_to_block(load_blk);
    fl.builder.seal_block(load_blk);
    let base = define_rodata(fl, table, 8)?;
    let byte_off = fl
        .builder
        .ins()
        .ishl_imm_u(delta, if def1.is_some() { 4 } else { 3 });
    let addr = fl.builder.ins().iadd(base, byte_off);
    let flags = MachMemFlags::trusted().with_readonly();
    let v0 = fl.builder.ins().load(types::I64, flags, addr, 0);
    if def1.is_some() {
        let v1 = fl.builder.ins().load(types::I64, flags, addr, 8);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(v0), BlockArg::Value(v1)]);
    } else {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(v0)]);
    }
    fl.builder.switch_to_block(default_blk);
    fl.builder.seal_block(default_blk);
    let d0 = fl.builder.ins().iconst(types::I64, def0 as i64);
    if let Some(d1_bits) = def1 {
        let d1 = fl.builder.ins().iconst(types::I64, d1_bits as i64);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(d0), BlockArg::Value(d1)]);
    } else {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(d0)]);
    }
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let params = fl.builder.block_params(merge_blk);
    Ok((params[0], def1.map(|_| params[1])))
}

fn decode_scalar_lut_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: ScalarLutKind,
    raw: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let val = match kind {
        ScalarLutKind::Int => SsaVal::I64(raw),
        ScalarLutKind::Bool => SsaVal::Bool(fl.builder.ins().ireduce(types::I8, raw)),
        ScalarLutKind::Atom => SsaVal::Atom(raw),
        ScalarLutKind::F32 => {
            let b32 = fl.builder.ins().ireduce(types::I32, raw);
            SsaVal::F32(
                fl.builder
                    .ins()
                    .bitcast(types::F32, MachMemFlags::new(), b32),
            )
        }
        ScalarLutKind::F64 => SsaVal::F64(fl.builder.ins().bitcast(
            types::F64,
            MachMemFlags::new(),
            raw,
        )),
    };
    convert_repr(&mut fl.builder, val, out_repr)
}

fn emit_utf8_str_lut<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    delta: Value,
    in_range: Value,
    table: Vec<u8>,
    blob: Vec<u8>,
    default_desc: u64,
) -> Result<SsaVal, CodegenError> {
    let (desc, _) = emit_rodata_lut_load(fl, delta, in_range, table, default_desc, None)?;
    let off = fl.builder.ins().ushr_imm_u(desc, 32);
    let mask = fl.builder.ins().iconst(types::I64, 0xFFFF_FFFF_i64);
    let len = fl.builder.ins().band(desc, mask);
    let ptr = if blob.is_empty() {
        fl.builder.ins().iconst(types::I64, 0)
    } else {
        let blob_base = define_rodata(fl, blob, 1)?;
        fl.builder.ins().iadd(blob_base, off)
    };
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.const_str, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ptr, len]);
    let r = fl.builder.inst_results(call);
    Ok(SsaVal::Word(r[0], r[1]))
}

fn apply_shared_rc<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, rid: RegionId, ops: &[RcOp]) {
    if !ops.is_empty() {
        emit_rc_ops(fl, rid, ops, None);
    }
}

fn emit_rodata_range_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    key_i64: Value,
    valid_opt: Option<Value>,
    lo: i64,
    span: usize,
) -> (Value, Value) {
    let delta = if lo == 0 {
        key_i64
    } else {
        let base = fl.builder.ins().iconst(types::I64, lo);
        fl.builder.ins().isub(key_i64, base)
    };
    let span_v = fl.builder.ins().iconst(types::I64, span as i64);
    let in_bounds = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, delta, span_v);
    let in_range = match valid_opt {
        Some(v) => fl.builder.ins().band(v, in_bounds),
        None => in_bounds,
    };
    (delta, in_range)
}

/// Lowers a validated [`PreparedLut`] into branchless `select` CMOV IR or
/// bounded `.rodata` load IR while preserving shared outer Perceus RC ops.
pub(super) fn emit_prepared_lut<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &SwitchPlan,
    prep: PreparedLut,
    out_repr: ValRepr,
) -> Result<RegionOutcome, CodegenError> {
    let (key_i64, valid_opt) = extract_switch_key_guarded(fl, plan.scrut, plan.kind);
    apply_shared_rc(fl, plan.default_rid, &prep.pre_rc);
    let res = match prep.table {
        LutTable::SelectScalar {
            kind,
            cases,
            default_bits,
        } => emit_select_scalar(fl, key_i64, valid_opt, kind, &cases, default_bits, out_repr),
        LutTable::SelectWord {
            cases,
            default_tag,
            default_payload,
        } => emit_select_word(fl, key_i64, valid_opt, &cases, default_tag, default_payload),
        LutTable::Scalar8 {
            kind,
            table,
            default_bits,
        } => {
            let (delta, in_range) =
                emit_rodata_range_check(fl, key_i64, valid_opt, prep.lo, prep.span);
            let (raw, _) = emit_rodata_lut_load(fl, delta, in_range, table, default_bits, None)?;
            decode_scalar_lut_val(fl, kind, raw, out_repr)
        }
        LutTable::BoxedWord16 {
            table,
            default_tag,
            default_payload,
        } => {
            let (delta, in_range) =
                emit_rodata_range_check(fl, key_i64, valid_opt, prep.lo, prep.span);
            let (t, p_opt) = emit_rodata_lut_load(
                fl,
                delta,
                in_range,
                table,
                default_tag,
                Some(default_payload),
            )?;
            SsaVal::Word(t, p_opt.unwrap_or(t))
        }
        LutTable::Utf8Str {
            table,
            blob,
            default_desc,
        } => {
            let (delta, in_range) =
                emit_rodata_range_check(fl, key_i64, valid_opt, prep.lo, prep.span);
            emit_utf8_str_lut(fl, delta, in_range, table, blob, default_desc)?
        }
    };
    apply_shared_rc(fl, plan.default_rid, &prep.post_rc);
    Ok(RegionOutcome::Value(vec![res]))
}

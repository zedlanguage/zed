//! Pure safe reference evaluator and Cranelift SSA emitter for verified
//! [`LoopBodyProgram`] scalar ZIR loop bodies (`0` `unsafe`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{CellOutcome, builtin_atom};
use zed_zir::{PrimOp, RegionId, ValueId};

use crate::abi_map::SsaVal;
use crate::loop_gen::LoopGenError;
use crate::loop_gen_body::{BodyBinOp, BodyInst, BodyUnOp, LoopBodyProgram, is_safe_const_divisor};
use crate::ssa_lower::FuncLowerCtx;

/// Exact scalar value type verified during `loop_gen` body extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BodyValType {
    /// Proved signed 64-bit integer scalar (`ZirType::Int` with `i64` bounds).
    Int,
    /// Exact boolean scalar (`ZirType::Bool`).
    Bool,
}

/// Verified overflow-free, exact-typed scalar `Theta` body lowered into native SSA.
#[derive(Clone, Debug)]
pub(crate) struct ThetaScalarBody {
    /// Flat topological instruction stream over `[body_params..., captures...]`.
    pub(crate) insts: Vec<BodyInst>,
    /// Outer scalar values captured from enclosing regions.
    pub(crate) captures: Vec<ValueId>,
    /// Output slot index for each `Theta` body result `[cont_pred, next_carried...]`.
    pub(crate) result_slots: Vec<u32>,
    /// Exact scalar type for each `Theta` body result.
    pub(crate) result_types: Vec<BodyValType>,
}

/// Evaluates `body` in pure safe Rust on `args`, matching the compiled Cranelift SSA bit-for-bit.
pub fn eval_loop_body_ref(
    body: &LoopBodyProgram,
    args: &[i64],
) -> Result<CellOutcome<i64>, LoopGenError> {
    if args.len() != body.param_count as usize {
        return Err(LoopGenError::InvalidSpec {
            reason: "loop body argument count mismatch",
        });
    }
    body.validate_structural()?;
    let mut vals = vec![0i64; body.insts.len()];
    for (idx, &inst) in body.insts.iter().enumerate() {
        vals[idx] = match inst {
            BodyInst::Param(p) => args[p as usize],
            BodyInst::ConstInt(v) => v,
            BodyInst::ConstBool(b) => i64::from(b),
            BodyInst::Un(op, a) => eval_un(op, vals[a as usize]),
            BodyInst::Bin(op, a, b) => match eval_bin(op, vals[a as usize], vals[b as usize]) {
                CellOutcome::Ok(v) => v,
                CellOutcome::FailAtom(atom) => return Ok(CellOutcome::FailAtom(atom)),
            },
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                if vals[cond as usize] != 0 {
                    vals[then_val as usize]
                } else {
                    vals[else_val as usize]
                }
            }
            BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            } => {
                if (vals[cond as usize] != 0) == fail_on_true {
                    return Ok(CellOutcome::FailAtom(atom_id));
                }
                0
            }
        };
    }
    Ok(CellOutcome::Ok(vals[body.result_slot as usize]))
}

const fn eval_un(op: BodyUnOp, a: i64) -> i64 {
    match op {
        BodyUnOp::Neg => a.wrapping_neg(),
        BodyUnOp::Abs => a.wrapping_abs(),
        BodyUnOp::Not => (a == 0) as i64,
        BodyUnOp::BitNot => !a,
    }
}

const fn eval_bin(op: BodyBinOp, a: i64, b: i64) -> CellOutcome<i64> {
    let v = match op {
        BodyBinOp::Add => a.wrapping_add(b),
        BodyBinOp::Sub => a.wrapping_sub(b),
        BodyBinOp::Mul => a.wrapping_mul(b),
        BodyBinOp::Div => {
            if b == 0 {
                return CellOutcome::FailAtom(builtin_atom::DIV_BY_ZERO);
            }
            a.wrapping_div_euclid(b)
        }
        BodyBinOp::Mod => {
            if b <= 0 {
                return CellOutcome::FailAtom(builtin_atom::DIV_BY_ZERO);
            }
            a.wrapping_rem_euclid(b)
        }
        BodyBinOp::Eq => (a == b) as i64,
        BodyBinOp::Ne => (a != b) as i64,
        BodyBinOp::Lt => (a < b) as i64,
        BodyBinOp::Le => (a <= b) as i64,
        BodyBinOp::Gt => (a > b) as i64,
        BodyBinOp::Ge => (a >= b) as i64,
        BodyBinOp::And => (a != 0 && b != 0) as i64,
        BodyBinOp::Or => (a != 0 || b != 0) as i64,
        BodyBinOp::Xor => ((a != 0) ^ (b != 0)) as i64,
        BodyBinOp::BitAnd => a & b,
        BodyBinOp::BitOr => a | b,
        BodyBinOp::BitXor => a ^ b,
        BodyBinOp::Shl => a.wrapping_shl(b as u32),
        BodyBinOp::Shr => a.wrapping_shr(b as u32),
    };
    CellOutcome::Ok(v)
}

#[derive(Clone, Copy)]
pub(crate) enum FailSink {
    None,
    LoopExit {
        exit_blk: Block,
        fail_idx_out: Value,
        idx_val: Value,
    },
    BoundaryOut {
        fail_atom_out: Value,
    },
}

/// Emits native Cranelift SSA directly from a verified [`LoopBodyProgram`].
pub(crate) fn emit_body_ssa(
    b: &mut FunctionBuilder<'_>,
    body: &LoopBodyProgram,
    params: &[Value],
    sink: FailSink,
) -> Value {
    let vals = emit_inst_stream(b, &body.insts, params, sink);
    vals[body.result_slot as usize]
}

/// Emits native Cranelift SSA for a verified scalar [`ThetaScalarBody`] inside `emit_theta`.
pub(crate) fn emit_theta_body_ssa(
    b: &mut FunctionBuilder<'_>,
    body: &ThetaScalarBody,
    params: &[Value],
) -> Vec<SsaVal> {
    let vals = emit_inst_stream(b, &body.insts, params, FailSink::None);
    body.result_slots
        .iter()
        .zip(body.result_types.iter())
        .map(|(&slot, &ty)| match ty {
            BodyValType::Int => SsaVal::I64(vals[slot as usize]),
            BodyValType::Bool => {
                SsaVal::Bool(b.ins().icmp_imm_s(IntCC::NotEqual, vals[slot as usize], 0))
            }
        })
        .collect()
}

fn emit_inst_stream(
    b: &mut FunctionBuilder<'_>,
    insts: &[BodyInst],
    params: &[Value],
    sink: FailSink,
) -> Vec<Value> {
    let mut vals: Vec<Value> = Vec::with_capacity(insts.len());
    for &inst in insts {
        let v = match inst {
            BodyInst::Param(p) => params[p as usize],
            BodyInst::ConstInt(k) => b.ins().iconst(types::I64, k),
            BodyInst::ConstBool(flag) => b.ins().iconst(types::I64, i64::from(flag)),
            BodyInst::Un(op, a) => emit_un_ssa(b, op, vals[a as usize]),
            BodyInst::Bin(op, a, c) => emit_bin_ssa(b, insts, op, a, c, &vals, sink),
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                let nz = b.ins().icmp_imm_s(IntCC::NotEqual, vals[cond as usize], 0);
                b.ins()
                    .select(nz, vals[then_val as usize], vals[else_val as usize])
            }
            BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            } => {
                let cc = if fail_on_true {
                    IntCC::NotEqual
                } else {
                    IntCC::Equal
                };
                let trig = b.ins().icmp_imm_s(cc, vals[cond as usize], 0);
                emit_conditional_fail(b, trig, atom_id, sink);
                b.ins().iconst(types::I64, 0)
            }
        };
        vals.push(v);
    }
    vals
}

fn emit_un_ssa(b: &mut FunctionBuilder<'_>, op: BodyUnOp, a: Value) -> Value {
    match op {
        BodyUnOp::Neg => b.ins().ineg(a),
        BodyUnOp::Abs => b.ins().iabs(a),
        BodyUnOp::Not => {
            let z = b.ins().icmp_imm_s(IntCC::Equal, a, 0);
            b.ins().uextend(types::I64, z)
        }
        BodyUnOp::BitNot => b.ins().bnot(a),
    }
}

fn emit_bin_ssa(
    b: &mut FunctionBuilder<'_>,
    insts: &[BodyInst],
    op: BodyBinOp,
    a_slot: u32,
    b_slot: u32,
    vals: &[Value],
    sink: FailSink,
) -> Value {
    let (a, rhs) = (vals[a_slot as usize], vals[b_slot as usize]);
    match op {
        BodyBinOp::Add => b.ins().iadd(a, rhs),
        BodyBinOp::Sub => b.ins().isub(a, rhs),
        BodyBinOp::Mul => b.ins().imul(a, rhs),
        BodyBinOp::Div | BodyBinOp::Mod => {
            emit_div_mod_ssa(b, insts, op == BodyBinOp::Mod, a, b_slot, rhs, sink)
        }
        BodyBinOp::Eq => emit_cmp_i64(b, IntCC::Equal, a, rhs),
        BodyBinOp::Ne => emit_cmp_i64(b, IntCC::NotEqual, a, rhs),
        BodyBinOp::Lt => emit_cmp_i64(b, IntCC::SignedLessThan, a, rhs),
        BodyBinOp::Le => emit_cmp_i64(b, IntCC::SignedLessThanOrEqual, a, rhs),
        BodyBinOp::Gt => emit_cmp_i64(b, IntCC::SignedGreaterThan, a, rhs),
        BodyBinOp::Ge => emit_cmp_i64(b, IntCC::SignedGreaterThanOrEqual, a, rhs),
        BodyBinOp::And => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, a, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, rhs, 0);
            let r = b.ins().band(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::Or => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, a, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, rhs, 0);
            let r = b.ins().bor(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::Xor => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, a, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, rhs, 0);
            let r = b.ins().bxor(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::BitAnd => b.ins().band(a, rhs),
        BodyBinOp::BitOr => b.ins().bor(a, rhs),
        BodyBinOp::BitXor => b.ins().bxor(a, rhs),
        BodyBinOp::Shl => b.ins().ishl(a, rhs),
        BodyBinOp::Shr => b.ins().sshr(a, rhs),
    }
}

fn emit_cmp_i64(b: &mut FunctionBuilder<'_>, cc: IntCC, a: Value, rhs: Value) -> Value {
    let c = b.ins().icmp(cc, a, rhs);
    b.ins().uextend(types::I64, c)
}

fn emit_div_mod_ssa(
    b: &mut FunctionBuilder<'_>,
    insts: &[BodyInst],
    is_mod: bool,
    a: Value,
    b_slot: u32,
    rhs: Value,
    sink: FailSink,
) -> Value {
    let op = if is_mod {
        BodyBinOp::Mod
    } else {
        BodyBinOp::Div
    };
    let safe_const = is_safe_const_divisor(insts, op, b_slot);
    if is_mod {
        if !safe_const {
            let non_pos = b.ins().icmp_imm_s(IntCC::SignedLessThanOrEqual, rhs, 0);
            emit_conditional_fail(b, non_pos, builtin_atom::DIV_BY_ZERO, sink);
        }
        let r = b.ins().srem(a, rhs);
        let r_neg = b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
        let r_pos = b.ins().iadd(r, rhs);
        return b.ins().select(r_neg, r_pos, r);
    }
    if safe_const {
        return emit_euclid_div_ssa(b, a, rhs);
    }
    let is_zero = b.ins().icmp_imm_s(IntCC::Equal, rhs, 0);
    emit_conditional_fail(b, is_zero, builtin_atom::DIV_BY_ZERO, sink);
    let is_min = b.ins().icmp_imm_s(IntCC::Equal, a, i64::MIN);
    let is_neg1 = b.ins().icmp_imm_s(IntCC::Equal, rhs, -1);
    let is_ovf = b.ins().band(is_min, is_neg1);
    let one = b.ins().iconst(types::I64, 1);
    let safe_rhs = b.ins().select(is_ovf, one, rhs);
    let euclid = emit_euclid_div_ssa(b, a, safe_rhs);
    let ovf_res = b.ins().iconst(types::I64, i64::MIN);
    b.ins().select(is_ovf, ovf_res, euclid)
}

fn emit_euclid_div_ssa(b: &mut FunctionBuilder<'_>, a: Value, rhs: Value) -> Value {
    let q = b.ins().sdiv(a, rhs);
    let r = b.ins().srem(a, rhs);
    let r_neg = b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
    let rhs_neg = b.ins().icmp_imm_s(IntCC::SignedLessThan, rhs, 0);
    let one = b.ins().iconst(types::I64, 1);
    let neg_one = b.ins().iconst(types::I64, -1);
    let adj = b.ins().select(rhs_neg, one, neg_one);
    let q_adj = b.ins().iadd(q, adj);
    b.ins().select(r_neg, q_adj, q)
}

fn emit_conditional_fail(
    b: &mut FunctionBuilder<'_>,
    trigger: Value,
    atom_id: u32,
    sink: FailSink,
) {
    let fail_blk = b.create_block();
    let cont_blk = b.create_block();
    b.ins().brif(trigger, fail_blk, &[], cont_blk, &[]);
    b.switch_to_block(fail_blk);
    b.seal_block(fail_blk);
    let atom_v = b.ins().iconst(types::I64, i64::from(atom_id));
    match sink {
        FailSink::LoopExit {
            exit_blk,
            fail_idx_out,
            idx_val,
        } => {
            b.ins()
                .store(MachMemFlags::trusted(), idx_val, fail_idx_out, 0);
            b.ins().jump(exit_blk, &[BlockArg::Value(atom_v)]);
        }
        FailSink::BoundaryOut { fail_atom_out } => {
            b.ins()
                .store(MachMemFlags::trusted(), atom_v, fail_atom_out, 0);
            let zero = b.ins().iconst(types::I64, 0);
            b.ins().return_(&[zero]);
        }
        FailSink::None => {
            b.ins().jump(cont_blk, &[]);
        }
    }
    b.switch_to_block(cont_blk);
    b.seal_block(cont_blk);
}

/// Attempts to lower an eligible bounded, exact-typed scalar `Theta` body directly
/// through `loop_gen`'s unboxed Cranelift SSA emitter inside `ssa_ctrl::emit_theta`.
pub(crate) fn try_lower_theta_loop_gen<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<Vec<SsaVal>> {
    if !fl.mctx.ext.active_frame_slots.scope_slots(body).is_empty() {
        return None;
    }
    let tprog = crate::loop_gen_body_extract::try_extract_theta_scalar_body(
        fl.mctx.zir,
        fl.mctx.opt,
        fl.mctx.rc,
        body,
    )?;
    let mut params = Vec::with_capacity(body_params.len() + tprog.captures.len());
    for &vid in body_params.iter().chain(tprog.captures.iter()) {
        let v = match fl.val(vid) {
            SsaVal::I64(v) => v,
            SsaVal::Bool(b) => fl.builder.ins().uextend(types::I64, b),
            _ => return None,
        };
        params.push(v);
    }
    fl.mctx.loop_gen_thetas_lowered += 1;
    Some(emit_theta_body_ssa(&mut fl.builder, &tprog, &params))
}

pub(crate) fn bin_bounds(
    op: BodyBinOp,
    alo: i128,
    ahi: i128,
    blo: i128,
    bhi: i128,
) -> Option<(i128, i128)> {
    match op {
        BodyBinOp::Add => alo.checked_add(blo).zip(ahi.checked_add(bhi)),
        BodyBinOp::Sub => alo.checked_sub(bhi).zip(ahi.checked_sub(blo)),
        _ => {
            let (mut lo, mut hi) = (i128::MAX, i128::MIN);
            for (x, y) in [(alo, blo), (alo, bhi), (ahi, blo), (ahi, bhi)] {
                let p = x.checked_mul(y)?;
                lo = lo.min(p);
                hi = hi.max(p);
            }
            Some((lo, hi))
        }
    }
}

pub(crate) fn bitwise_bounds(
    op: BodyBinOp,
    ba: Option<(i128, i128)>,
    bb: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    if op == BodyBinOp::BitAnd {
        if let Some((blo, bhi)) = bb
            && blo >= 0
        {
            return Some((0, bhi));
        }
        if let Some((alo, ahi)) = ba
            && alo >= 0
        {
            return Some((0, ahi));
        }
    }
    Some((i128::from(i64::MIN), i128::from(i64::MAX)))
}

pub(crate) fn div_bounds(
    ba: Option<(i128, i128)>,
    bb: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    let (alo, ahi) = ba?;
    if let Some((blo, bhi)) = bb
        && blo >= 1
    {
        let lo = alo.div_euclid(if alo >= 0 { bhi } else { blo });
        let hi = ahi.div_euclid(if ahi >= 0 { blo } else { bhi });
        return Some((lo, hi));
    }
    let cap = alo
        .unsigned_abs()
        .max(ahi.unsigned_abs())
        .min(i64::MAX as u128) as i128;
    Some((
        if alo == i128::from(i64::MIN) {
            i128::from(i64::MIN)
        } else {
            -cap
        },
        cap,
    ))
}

pub(crate) const fn map_un_op(op: PrimOp) -> Option<BodyUnOp> {
    match op {
        PrimOp::Neg => Some(BodyUnOp::Neg),
        PrimOp::Abs => Some(BodyUnOp::Abs),
        PrimOp::Not => Some(BodyUnOp::Not),
        PrimOp::BitNot => Some(BodyUnOp::BitNot),
        _ => None,
    }
}

pub(crate) const fn map_bin_op(op: PrimOp) -> Option<BodyBinOp> {
    match op {
        PrimOp::Add => Some(BodyBinOp::Add),
        PrimOp::Sub => Some(BodyBinOp::Sub),
        PrimOp::Mul => Some(BodyBinOp::Mul),
        PrimOp::Div => Some(BodyBinOp::Div),
        PrimOp::Mod => Some(BodyBinOp::Mod),
        PrimOp::Eq => Some(BodyBinOp::Eq),
        PrimOp::Ne => Some(BodyBinOp::Ne),
        PrimOp::Lt => Some(BodyBinOp::Lt),
        PrimOp::Le => Some(BodyBinOp::Le),
        PrimOp::Gt => Some(BodyBinOp::Gt),
        PrimOp::Ge => Some(BodyBinOp::Ge),
        PrimOp::And => Some(BodyBinOp::And),
        PrimOp::Or => Some(BodyBinOp::Or),
        PrimOp::Xor => Some(BodyBinOp::Xor),
        PrimOp::BitAnd => Some(BodyBinOp::BitAnd),
        PrimOp::BitOr => Some(BodyBinOp::BitOr),
        PrimOp::BitXor => Some(BodyBinOp::BitXor),
        PrimOp::Shl => Some(BodyBinOp::Shl),
        PrimOp::Shr => Some(BodyBinOp::Shr),
        _ => None,
    }
}

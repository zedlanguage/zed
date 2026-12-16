//! Post-lowering Cranelift CLIF SIMD & scalar-loop optimizer (`0` `unsafe`).
//!
//! General-purpose, IEEE-754 bit-exact passes run before Cranelift compilation:
//! 1. Exact `fmul(2.0, x) -> fadd(x, x)` strength reduction on `f64`.
//! 2. Identity `f64x2` repack elimination and scalar-pair `fadd`/`fsub`/`fmul`
//!    vectorization into `f64x2` ops.
//! 3. Loop-carried `f64x2` block-parameter promotion across backedges.
//! 4. `f64x2` dual-lane compare escape-chain folding into `fcmp.f64x2` + `bitmask`.
//! 5. Entry-block hoisting & deduplication of invariant `f64x2` splats/packs.
//! 6. Dominating `min(x + 1, C) -> x + 1` folding when guarded by `x < C`.
//! 7. Single-block cold `extractlane` sinking and dead pure-instruction cleanup.

#![forbid(unsafe_code)]

use cranelift_codegen::cursor::{Cursor, FuncCursor};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, DataFlowGraph, Function, Inst, InstBuilder, InstructionData, Opcode, Value, ValueDef,
    types,
};
use zed_hash::FastHashMap;

use super::simd_opt;

const F64_TWO_BITS: u64 = 2.0_f64.to_bits();

/// Runs all sound post-lowering CLIF loop/SIMD optimizations on `func`.
pub(crate) fn optimize_clif_function(func: &mut Function) {
    rewrite_fmul_by_two(func);
    for _ in 0..2 {
        if !simplify_and_vectorize_f64x2_pairs(func) {
            break;
        }
        func.dfg.resolve_all_aliases();
    }
    simd_opt::promote_loop_f64x2_params(func);
    func.dfg.resolve_all_aliases();
    simd_opt::fold_f64x2_dual_escape(func);
    func.dfg.resolve_all_aliases();
    hoist_invariant_f64x2_packs(func);
    func.dfg.resolve_all_aliases();
    fold_dominating_inc_min(func);
    func.dfg.resolve_all_aliases();
    simd_opt::sweep_dead_pure_insts(func);
    simd_opt::sink_single_block_extractlanes(func);
}

pub(super) fn replace_inst_with_val(func: &mut Function, inst: Inst, new_val: Value) {
    let res = func.dfg.first_result(inst);
    func.dfg.detach_inst_results(inst);
    func.dfg.change_to_alias(res, new_val);
    func.layout.remove_inst(inst);
}

pub(super) fn resolve_f64_const(dfg: &DataFlowGraph, v: Value) -> Option<u64> {
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    match dfg.insts[inst] {
        InstructionData::UnaryIeee64 {
            opcode: Opcode::F64const,
            imm,
        } => Some(imm.bits()),
        _ => None,
    }
}

pub(super) fn resolve_i64_const(dfg: &DataFlowGraph, v: Value) -> Option<i64> {
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    match dfg.insts[inst] {
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => Some(imm.bits()),
        _ => None,
    }
}

pub(super) fn extract_f64x2_lane(dfg: &DataFlowGraph, v: Value) -> Option<(Value, u8)> {
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return None;
    };
    match dfg.insts[inst] {
        InstructionData::BinaryImm8 {
            opcode: Opcode::Extractlane,
            arg,
            imm,
        } if dfg.value_type(arg) == types::F64X2 => Some((dfg.resolve_aliases(arg), imm)),
        _ => None,
    }
}

pub(super) fn unpack_f64x2_insert(dfg: &DataFlowGraph, inst: Inst) -> Option<(Value, Value)> {
    let InstructionData::TernaryImm8 {
        opcode: Opcode::Insertlane,
        args,
        imm: 1,
    } = dfg.insts[inst]
    else {
        return None;
    };
    let vec_v = dfg.resolve_aliases(args[0]);
    if dfg.value_type(vec_v) != types::F64X2 {
        return None;
    }
    let ValueDef::Result(splat_inst, 0) = dfg.value_def(vec_v) else {
        return None;
    };
    let InstructionData::Unary {
        opcode: Opcode::Splat,
        arg,
    } = dfg.insts[splat_inst]
    else {
        return None;
    };
    Some((dfg.resolve_aliases(arg), dfg.resolve_aliases(args[1])))
}

pub(super) fn unwrap_bool_cond(dfg: &DataFlowGraph, v: Value) -> Value {
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return v;
    };
    let InstructionData::IntCompare {
        opcode: Opcode::Icmp,
        cond: IntCC::NotEqual,
        args,
    } = dfg.insts[inst]
    else {
        return v;
    };
    let other = if resolve_i64_const(dfg, args[1]) == Some(0) {
        args[0]
    } else if resolve_i64_const(dfg, args[0]) == Some(0) {
        args[1]
    } else {
        return v;
    };
    let other = dfg.resolve_aliases(other);
    if let ValueDef::Result(uinst, 0) = dfg.value_def(other)
        && let InstructionData::Unary {
            opcode: Opcode::Uextend,
            arg,
        } = dfg.insts[uinst]
    {
        return dfg.resolve_aliases(arg);
    }
    v
}

fn is_f64x2_two(dfg: &DataFlowGraph, v: Value) -> bool {
    let v = dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = dfg.value_def(v) else {
        return false;
    };
    match dfg.insts[inst] {
        InstructionData::UnaryConst {
            opcode: Opcode::Vconst,
            constant_handle,
        } => {
            let bytes = dfg.constants.get(constant_handle).as_slice();
            let two = F64_TWO_BITS.to_le_bytes();
            bytes.len() == 16 && bytes[..8] == two && bytes[8..] == two
        }
        InstructionData::Unary {
            opcode: Opcode::Splat,
            arg,
        } => resolve_f64_const(dfg, arg) == Some(F64_TWO_BITS),
        _ => false,
    }
}

/// Replaces IEEE-754 exact `fmul(2.0, x)` / `fmul(x, 2.0)` with `fadd(x, x)` on `f64` and `f64x2`.
fn rewrite_fmul_by_two(func: &mut Function) {
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            let InstructionData::Binary {
                opcode: Opcode::Fmul,
                args,
            } = func.dfg.insts[inst]
            else {
                continue;
            };
            let ty = func.dfg.value_type(func.dfg.first_result(inst));
            let is_two = |v: Value| match ty {
                types::F64 => resolve_f64_const(&func.dfg, v) == Some(F64_TWO_BITS),
                types::F64X2 => is_f64x2_two(&func.dfg, v),
                _ => false,
            };
            let x = if is_two(args[0]) {
                args[1]
            } else if is_two(args[1]) {
                args[0]
            } else {
                continue;
            };
            let mut cur = FuncCursor::new(func);
            cur.goto_inst(inst);
            let sum = cur.ins().fadd(x, x);
            replace_inst_with_val(cur.func, inst, sum);
        }
    }
}

fn emit_pack_f64x2(cur: &mut FuncCursor<'_>, lo: Value, hi: Value) -> Value {
    let lo = cur.func.dfg.resolve_aliases(lo);
    let hi = cur.func.dfg.resolve_aliases(hi);
    if lo == hi {
        return cur.ins().splat(types::F64X2, lo);
    }
    if let (Some((v0, 0)), Some((v1, 1))) = (
        extract_f64x2_lane(&cur.func.dfg, lo),
        extract_f64x2_lane(&cur.func.dfg, hi),
    ) && v0 == v1
    {
        return v0;
    }
    let s = cur.ins().splat(types::F64X2, lo);
    cur.ins().insertlane(s, hi, 1)
}

fn simplify_and_vectorize_f64x2_pairs(func: &mut Function) -> bool {
    let mut changed = false;
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            let Some((lo, hi)) = unpack_f64x2_insert(&func.dfg, inst) else {
                continue;
            };
            if let (Some((v0, 0)), Some((v1, 1))) = (
                extract_f64x2_lane(&func.dfg, lo),
                extract_f64x2_lane(&func.dfg, hi),
            ) && v0 == v1
            {
                replace_inst_with_val(func, inst, v0);
                changed = true;
                continue;
            }
            let (ValueDef::Result(i_lo, 0), ValueDef::Result(i_hi, 0)) =
                (func.dfg.value_def(lo), func.dfg.value_def(hi))
            else {
                continue;
            };
            if func.layout.inst_block(i_lo) != Some(block)
                || func.layout.inst_block(i_hi) != Some(block)
            {
                continue;
            }
            let (
                InstructionData::Binary {
                    opcode: op_lo,
                    args: a_lo,
                },
                InstructionData::Binary {
                    opcode: op_hi,
                    args: a_hi,
                },
            ) = (func.dfg.insts[i_lo], func.dfg.insts[i_hi])
            else {
                continue;
            };
            if op_lo != op_hi || !matches!(op_lo, Opcode::Fadd | Opcode::Fsub | Opcode::Fmul) {
                continue;
            }
            let mut cur = FuncCursor::new(func);
            cur.goto_inst(inst);
            let va = emit_pack_f64x2(&mut cur, a_lo[0], a_hi[0]);
            let vb = emit_pack_f64x2(&mut cur, a_lo[1], a_hi[1]);
            let vres = match op_lo {
                Opcode::Fadd => cur.ins().fadd(va, vb),
                Opcode::Fsub => cur.ins().fsub(va, vb),
                _ => cur.ins().fmul(va, vb),
            };
            replace_inst_with_val(cur.func, inst, vres);
            changed = true;
        }
    }
    changed
}

fn val_defined_in_block(func: &Function, v: Value, target: Block) -> bool {
    let v = func.dfg.resolve_aliases(v);
    match func.dfg.value_def(v) {
        ValueDef::Param(b, _) => b == target,
        ValueDef::Result(inst, _) => func.layout.inst_block(inst) == Some(target),
        ValueDef::Union(_, _) => false,
    }
}

fn hoist_invariant_f64x2_packs(func: &mut Function) {
    let Some(entry) = func.layout.entry_block() else {
        return;
    };
    let Some(entry_term) = func.layout.last_inst(entry) else {
        return;
    };
    let mut splats: FastHashMap<Value, Value> = FastHashMap::default();
    let mut const_splats: FastHashMap<u64, Value> = FastHashMap::default();
    let mut pairs: FastHashMap<(Value, Value), Value> = FastHashMap::default();
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        if block == entry {
            continue;
        }
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            if let Some((lo, hi)) = unpack_f64x2_insert(&func.dfg, inst)
                && val_defined_in_block(func, lo, entry)
                && val_defined_in_block(func, hi, entry)
            {
                let hoisted = *pairs.entry((lo, hi)).or_insert_with(|| {
                    let mut cur = FuncCursor::new(func);
                    cur.goto_inst(entry_term);
                    let s = cur.ins().splat(types::F64X2, lo);
                    cur.ins().insertlane(s, hi, 1)
                });
                replace_inst_with_val(func, inst, hoisted);
                continue;
            }
            let InstructionData::Unary {
                opcode: Opcode::Splat,
                arg,
            } = func.dfg.insts[inst]
            else {
                continue;
            };
            let res = func.dfg.first_result(inst);
            if func.dfg.value_type(res) != types::F64X2 {
                continue;
            }
            if let Some(bits) = resolve_f64_const(&func.dfg, arg) {
                let hoisted = *const_splats.entry(bits).or_insert_with(|| {
                    let mut cur = FuncCursor::new(func);
                    cur.goto_inst(entry_term);
                    let c = cur.ins().f64const(f64::from_bits(bits));
                    cur.ins().splat(types::F64X2, c)
                });
                replace_inst_with_val(func, inst, hoisted);
            } else if val_defined_in_block(func, arg, entry) {
                let hoisted = *splats.entry(arg).or_insert_with(|| {
                    let mut cur = FuncCursor::new(func);
                    cur.goto_inst(entry_term);
                    cur.ins().splat(types::F64X2, arg)
                });
                replace_inst_with_val(func, inst, hoisted);
            }
        }
    }
}

fn guard_upper_bound(func: &Function, pred: Block, target: Block) -> Option<(Value, i64)> {
    let term = func.layout.last_inst(pred)?;
    let InstructionData::Brif { arg, blocks, .. } = func.dfg.insts[term] else {
        return None;
    };
    let t_blk = blocks[0].block(&func.dfg.value_lists);
    let f_blk = blocks[1].block(&func.dfg.value_lists);
    let took_true = if t_blk == target && f_blk != target {
        true
    } else if f_blk == target && t_blk != target {
        false
    } else {
        return None;
    };
    let cond = unwrap_bool_cond(&func.dfg, arg);
    let ValueDef::Result(cinst, 0) = func.dfg.value_def(cond) else {
        return None;
    };
    let InstructionData::IntCompare {
        opcode: Opcode::Icmp,
        cond: cc,
        args,
    } = func.dfg.insts[cinst]
    else {
        return None;
    };
    let limit = resolve_i64_const(&func.dfg, args[1])?;
    if limit == i64::MAX {
        return None;
    }
    let proves_lt = (!took_true && cc == IntCC::SignedGreaterThanOrEqual)
        || (took_true && cc == IntCC::SignedLessThan);
    proves_lt.then(|| (func.dfg.resolve_aliases(args[0]), limit))
}

fn fold_dominating_inc_min(func: &mut Function) {
    let preds = simd_opt::build_predecessors(func);
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let Some(ps) = preds.get(&block) else {
            continue;
        };
        if ps.len() != 1 {
            continue;
        }
        let Some((x_val, limit)) = guard_upper_bound(func, ps[0], block) else {
            continue;
        };
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            let InstructionData::Ternary {
                opcode: Opcode::Select,
                args: [sel_c, t_val, f_val],
            } = func.dfg.insts[inst]
            else {
                continue;
            };
            if resolve_i64_const(&func.dfg, f_val) != Some(limit) {
                continue;
            }
            let t_val = func.dfg.resolve_aliases(t_val);
            let ValueDef::Result(cinst, 0) = func.dfg.value_def(func.dfg.resolve_aliases(sel_c))
            else {
                continue;
            };
            let InstructionData::IntCompare {
                opcode: Opcode::Icmp,
                cond: IntCC::SignedLessThan,
                args: cargs,
            } = func.dfg.insts[cinst]
            else {
                continue;
            };
            if func.dfg.resolve_aliases(cargs[0]) != t_val
                || resolve_i64_const(&func.dfg, cargs[1]) != Some(limit)
            {
                continue;
            }
            let ValueDef::Result(ainst, 0) = func.dfg.value_def(t_val) else {
                continue;
            };
            let InstructionData::Binary {
                opcode: Opcode::Iadd,
                args: aargs,
            } = func.dfg.insts[ainst]
            else {
                continue;
            };
            let is_x_plus_1 = (func.dfg.resolve_aliases(aargs[0]) == x_val
                && resolve_i64_const(&func.dfg, aargs[1]) == Some(1))
                || (func.dfg.resolve_aliases(aargs[1]) == x_val
                    && resolve_i64_const(&func.dfg, aargs[0]) == Some(1));
            if is_x_plus_1 {
                replace_inst_with_val(func, inst, t_val);
            }
        }
    }
}

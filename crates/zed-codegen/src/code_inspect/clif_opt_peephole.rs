//! Post-lowering Cranelift CLIF peephole & loop-invariant promotion pass (`0` `unsafe`).
//!
//! Runs after `clif_opt::optimize_clif_function` before Cranelift compilation:
//! 1. Entry-block hoisting & exact-bit deduplication of `iconst`, `f64const`,
//!    `f32const`, and `vconst` across inner loops (preserving `-0.0` and NaN bits).
//! 2. `select(c, x, x) -> x`, constant-condition `select`, `bitcast(T, bitcast(U, x)) -> x`,
//!    `ireduce(T, uextend/sextend(U, x)) -> x`, and exact integer algebraic identities
//!    (`x + 0`, `x - 0`, `x * 1`, `x | 0`, `x ^ 0`, `x | x`, `x & x`, zero shifts).
//! 3. Same-block trusted (`notrap`) load CSE (cleared on any store or call) and
//!    entry-dominated / unconditional-header trusted load hoisting in pure read-only loops.
//! 4. Dead pure instruction sweep via `simd_opt::sweep_dead_pure_insts`.

#![forbid(unsafe_code)]

use cranelift_codegen::cursor::{Cursor, FuncCursor};
use cranelift_codegen::ir::{
    Block, DataFlowGraph, Function, Inst, InstBuilder, InstructionData, MachMemFlags, MemFlagsData,
    Opcode, Type, Value, ValueDef,
};
use zed_hash::FastHashMap;

use super::clif_opt::replace_inst_with_val;
use super::simd_opt;

/// Runs all sound post-lowering CLIF peephole and loop-register promotion passes
/// on `func`, preserving Cranelift IR verifier validity and IEEE-754 bit-exactness.
pub(crate) fn optimize_clif_peepholes(func: &mut Function) {
    hoist_and_dedup_constants(func);
    func.dfg.resolve_all_aliases();
    for _ in 0..3 {
        let mut changed = run_local_peepholes(func);
        func.dfg.resolve_all_aliases();
        changed |= run_trusted_load_cse_and_hoist(func);
        func.dfg.resolve_all_aliases();
        if !changed {
            break;
        }
    }
    simd_opt::sweep_dead_pure_insts(func);
    sweep_dead_peephole_ops(func);
}

fn sweep_dead_peephole_ops(func: &mut Function) {
    loop {
        let used = simd_opt::collect_used_values(func);
        let mut dead = Vec::new();
        for block in func.layout.blocks() {
            for inst in func.layout.block_insts(block) {
                let op = func.dfg.insts[inst].opcode();
                if matches!(
                    op,
                    Opcode::Bitcast
                        | Opcode::F32const
                        | Opcode::Vconst
                        | Opcode::Ireduce
                        | Opcode::Sextend
                        | Opcode::Iadd
                        | Opcode::Isub
                        | Opcode::Imul
                        | Opcode::Band
                        | Opcode::Bor
                        | Opcode::Bxor
                        | Opcode::Ishl
                        | Opcode::Ushr
                        | Opcode::Sshr
                ) && let &[res] = func.dfg.inst_results(inst)
                    && !used.contains(&res)
                {
                    dead.push(inst);
                }
            }
        }
        if dead.is_empty() {
            break;
        }
        for inst in dead {
            func.layout.remove_inst(inst);
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum ConstKey {
    Int(Type, i64),
    F64(u64),
    F32(u32),
    Vec(Type, Vec<u8>),
}

fn classify_const(dfg: &DataFlowGraph, inst: Inst) -> Option<ConstKey> {
    let &[res] = dfg.inst_results(inst) else {
        return None;
    };
    let ty = dfg.value_type(res);
    match dfg.insts[inst] {
        InstructionData::UnaryImm {
            opcode: Opcode::Iconst,
            imm,
        } => Some(ConstKey::Int(ty, imm.bits())),
        InstructionData::UnaryIeee64 {
            opcode: Opcode::F64const,
            imm,
        } => Some(ConstKey::F64(imm.bits())),
        InstructionData::UnaryIeee32 {
            opcode: Opcode::F32const,
            imm,
        } => Some(ConstKey::F32(imm.bits())),
        InstructionData::UnaryConst {
            opcode: Opcode::Vconst,
            constant_handle,
        } => Some(ConstKey::Vec(
            ty,
            dfg.constants.get(constant_handle).as_slice().to_vec(),
        )),
        _ => None,
    }
}

fn emit_hoisted_const(func: &mut Function, entry_term: Inst, key: &ConstKey) -> Value {
    let mut cur = FuncCursor::new(func);
    cur.goto_inst(entry_term);
    match key {
        ConstKey::Int(ty, bits) => cur.ins().iconst(*ty, *bits),
        ConstKey::F64(bits) => cur.ins().f64const(f64::from_bits(*bits)),
        ConstKey::F32(bits) => cur.ins().f32const(f32::from_bits(*bits)),
        ConstKey::Vec(ty, bytes) => {
            let h = cur.func.dfg.constants.insert(bytes.as_slice().into());
            cur.ins().vconst(*ty, h)
        }
    }
}

fn hoist_and_dedup_constants(func: &mut Function) {
    let Some(entry) = func.layout.entry_block() else {
        return;
    };
    let Some(entry_term) = func.layout.last_inst(entry) else {
        return;
    };
    let mut seen: FastHashMap<ConstKey, Value> = FastHashMap::default();
    let entry_insts: Vec<Inst> = func.layout.block_insts(entry).collect();
    for inst in entry_insts {
        if let Some(key) = classify_const(&func.dfg, inst) {
            if let Some(&prev) = seen.get(&key) {
                replace_inst_with_val(func, inst, prev);
            } else {
                seen.insert(key, func.dfg.first_result(inst));
            }
        }
    }
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        if block == entry {
            continue;
        }
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            let Some(key) = classify_const(&func.dfg, inst) else {
                continue;
            };
            let hoisted = if let Some(&prev) = seen.get(&key) {
                prev
            } else {
                let v = emit_hoisted_const(func, entry_term, &key);
                seen.insert(key, v);
                v
            };
            replace_inst_with_val(func, inst, hoisted);
        }
    }
}

fn resolve_int_const(dfg: &DataFlowGraph, v: Value) -> Option<i64> {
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

fn simplify_select(dfg: &DataFlowGraph, inst: Inst) -> Option<Value> {
    let InstructionData::Ternary {
        opcode: Opcode::Select | Opcode::SelectSpectreGuard,
        args: [cond, t_val, f_val],
    } = dfg.insts[inst]
    else {
        return None;
    };
    let (tv, fv) = (dfg.resolve_aliases(t_val), dfg.resolve_aliases(f_val));
    if tv == fv {
        return Some(tv);
    }
    resolve_int_const(dfg, cond).map(|c| if c != 0 { tv } else { fv })
}

fn simplify_cast_roundtrip(dfg: &DataFlowGraph, inst: Inst) -> Option<Value> {
    let res_ty = dfg.value_type(dfg.first_result(inst));
    match dfg.insts[inst] {
        InstructionData::LoadNoOffset {
            opcode: Opcode::Bitcast,
            flags,
            arg,
        } => {
            let inner_v = dfg.resolve_aliases(arg);
            let default_flags = MemFlagsData::from(MachMemFlags::new());
            if dfg.value_type(inner_v) == res_ty && dfg.mem_flags[flags] == default_flags {
                return Some(inner_v);
            }
            let ValueDef::Result(inner_i, 0) = dfg.value_def(inner_v) else {
                return None;
            };
            if let InstructionData::LoadNoOffset {
                opcode: Opcode::Bitcast,
                flags: inner_flags,
                arg: orig,
            } = dfg.insts[inner_i]
            {
                let orig_v = dfg.resolve_aliases(orig);
                if inner_flags == flags && dfg.value_type(orig_v) == res_ty {
                    return Some(orig_v);
                }
            }
            None
        }
        InstructionData::Unary {
            opcode: Opcode::Ireduce,
            arg,
        } => {
            let inner_v = dfg.resolve_aliases(arg);
            let ValueDef::Result(inner_i, 0) = dfg.value_def(inner_v) else {
                return None;
            };
            if let InstructionData::Unary {
                opcode: Opcode::Uextend | Opcode::Sextend,
                arg: orig,
            } = dfg.insts[inner_i]
            {
                let orig_v = dfg.resolve_aliases(orig);
                if dfg.value_type(orig_v) == res_ty {
                    return Some(orig_v);
                }
            }
            None
        }
        _ => None,
    }
}

fn simplify_int_algebraic(dfg: &DataFlowGraph, inst: Inst) -> Option<Value> {
    match dfg.insts[inst] {
        InstructionData::Binary { opcode, args } => {
            let (a, b) = (dfg.resolve_aliases(args[0]), dfg.resolve_aliases(args[1]));
            let (ca, cb) = (resolve_int_const(dfg, a), resolve_int_const(dfg, b));
            match opcode {
                Opcode::Iadd | Opcode::Bor | Opcode::Bxor => {
                    if cb == Some(0) {
                        Some(a)
                    } else if ca == Some(0) {
                        Some(b)
                    } else if opcode == Opcode::Bor && a == b {
                        Some(a)
                    } else {
                        None
                    }
                }
                Opcode::Isub | Opcode::Ishl | Opcode::Ushr | Opcode::Sshr if cb == Some(0) => {
                    Some(a)
                }
                Opcode::Imul => {
                    if cb == Some(1) {
                        Some(a)
                    } else if ca == Some(1) {
                        Some(b)
                    } else {
                        None
                    }
                }
                Opcode::Band if a == b => Some(a),
                _ => None,
            }
        }
        _ => None,
    }
}

fn run_local_peepholes(func: &mut Function) -> bool {
    let mut changed = false;
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            if func.dfg.inst_results(inst).len() != 1 {
                continue;
            }
            let repl = simplify_select(&func.dfg, inst)
                .or_else(|| simplify_cast_roundtrip(&func.dfg, inst))
                .or_else(|| simplify_int_algebraic(&func.dfg, inst));
            if let Some(new_val) = repl {
                replace_inst_with_val(func, inst, new_val);
                changed = true;
            }
        }
    }
    changed
}

fn func_is_read_only(func: &Function) -> bool {
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            let op = func.dfg.insts[inst].opcode();
            if op.can_store() || op.is_call() {
                return false;
            }
        }
    }
    true
}

fn val_defined_in_entry(func: &Function, v: Value, entry: Block) -> bool {
    let v = func.dfg.resolve_aliases(v);
    match func.dfg.value_def(v) {
        ValueDef::Param(b, _) => b == entry,
        ValueDef::Result(inst, _) => func.layout.inst_block(inst) == Some(entry),
        ValueDef::Union(_, _) => false,
    }
}

fn trusted_load_key(dfg: &DataFlowGraph, inst: Inst) -> Option<(Value, i32, Type, MemFlagsData)> {
    let InstructionData::Load {
        opcode: Opcode::Load,
        flags,
        offset,
        arg,
    } = dfg.insts[inst]
    else {
        return None;
    };
    let flags_data = dfg.mem_flags[flags];
    if !flags_data.notrap() {
        return None;
    }
    let ty = dfg.value_type(dfg.first_result(inst));
    Some((dfg.resolve_aliases(arg), i32::from(offset), ty, flags_data))
}

fn hoist_uncond_header_loads(
    func: &mut Function,
    entry: Block,
    entry_term: Inst,
    entry_loads: &mut FastHashMap<(Value, i32, Type), Value>,
) -> bool {
    let InstructionData::Jump { destination, .. } = func.dfg.insts[entry_term] else {
        return false;
    };
    let hdr = destination.block(&func.dfg.value_lists);
    if hdr == entry {
        return false;
    }
    let mut changed = false;
    let hdr_insts: Vec<Inst> = func.layout.block_insts(hdr).collect();
    for inst in hdr_insts {
        let Some((base, off, ty, flags)) = trusted_load_key(&func.dfg, inst) else {
            continue;
        };
        if !val_defined_in_entry(func, base, entry) {
            continue;
        }
        let key = (base, off, ty);
        let hoisted = if let Some(&prev) = entry_loads.get(&key) {
            prev
        } else {
            let mut cur = FuncCursor::new(func);
            cur.goto_inst(entry_term);
            let v = cur.ins().load(ty, flags, base, off);
            entry_loads.insert(key, v);
            v
        };
        replace_inst_with_val(func, inst, hoisted);
        changed = true;
    }
    changed
}

fn run_trusted_load_cse_and_hoist(func: &mut Function) -> bool {
    let Some(entry) = func.layout.entry_block() else {
        return false;
    };
    let Some(entry_term) = func.layout.last_inst(entry) else {
        return false;
    };
    let mut changed = false;
    let read_only = func_is_read_only(func);
    let mut entry_loads: FastHashMap<(Value, i32, Type), Value> = FastHashMap::default();
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let mut local: FastHashMap<(Value, i32, Type), Value> = FastHashMap::default();
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            let op = func.dfg.insts[inst].opcode();
            if op.can_store() || op.is_call() {
                local.clear();
                continue;
            }
            let Some((base, off, ty, _)) = trusted_load_key(&func.dfg, inst) else {
                continue;
            };
            let key = (base, off, ty);
            if let Some(&prev) = local.get(&key).or_else(|| {
                (read_only && block != entry)
                    .then(|| entry_loads.get(&key))
                    .flatten()
            }) {
                replace_inst_with_val(func, inst, prev);
                changed = true;
            } else {
                let res = func.dfg.first_result(inst);
                local.insert(key, res);
                if block == entry && read_only {
                    entry_loads.insert(key, res);
                }
            }
        }
    }
    if read_only {
        changed |= hoist_uncond_header_loads(func, entry, entry_term, &mut entry_loads);
    }
    changed
}

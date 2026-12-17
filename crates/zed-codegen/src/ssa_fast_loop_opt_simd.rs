//! Loop-carried `f64x2` block-parameter promotion and dual-lane escape bitmask
//! folding helpers for [`super::clif_opt`] (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::cursor::{Cursor, FuncCursor};
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    Block, BlockArg, Function, Inst, InstBuilder, InstructionData, Opcode, Value, ValueDef, types,
};
use zed_hash::{FastHashMap, FastHashSet};

use super::clif_opt::{
    extract_f64x2_lane, replace_inst_with_val, resolve_f64_const, resolve_i64_const,
    unpack_f64x2_insert, unwrap_bool_cond,
};

pub(super) fn build_predecessors(func: &Function) -> FastHashMap<Block, Vec<Block>> {
    let mut preds: FastHashMap<Block, Vec<Block>> = FastHashMap::default();
    for block in func.layout.blocks() {
        if let Some(term) = func.layout.last_inst(block) {
            for bc in func.dfg.insts[term]
                .branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
            {
                let dst = bc.block(&func.dfg.value_lists);
                let entry = preds.entry(dst).or_default();
                if !entry.contains(&block) {
                    entry.push(block);
                }
            }
        }
    }
    preds
}

fn find_packed_param_pairs(func: &Function, header: Block, preds: &[Block]) -> Vec<(usize, usize)> {
    let params = func.dfg.block_params(header);
    let mut param_idx: FastHashMap<Value, usize> = FastHashMap::default();
    for (i, &p) in params.iter().enumerate() {
        if func.dfg.value_type(p) == types::F64 {
            param_idx.insert(p, i);
        }
    }
    let mut packed_pairs: FastHashSet<(usize, usize)> = FastHashSet::default();
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            if let Some((lo, hi)) = unpack_f64x2_insert(&func.dfg, inst)
                && let (Some(&i), Some(&j)) = (param_idx.get(&lo), param_idx.get(&hi))
                && i != j
            {
                packed_pairs.insert((i, j));
            }
        }
    }
    let mut chosen = Vec::new();
    let mut used_idx = FastHashSet::default();
    let mut sorted: Vec<(usize, usize)> = packed_pairs.into_iter().collect();
    sorted.sort_unstable();
    for (i, j) in sorted {
        if !used_idx.contains(&i) && !used_idx.contains(&j) {
            let pred_pair = |pred: Block| -> Option<(Value, Value)> {
                let term = func.layout.last_inst(pred)?;
                let InstructionData::Jump { destination, .. } = func.dfg.insts[term] else {
                    return None;
                };
                let args: Vec<BlockArg> = destination.args(&func.dfg.value_lists).collect();
                Some((args.get(i)?.as_value()?, args.get(j)?.as_value()?))
            };
            let mut has_vec_backedge = false;
            let mut all_valid = true;
            for &pred in preds {
                let Some((a_i, a_j)) = pred_pair(pred) else {
                    all_valid = false;
                    break;
                };
                if let (Some((v0, 0)), Some((v1, 1))) = (
                    extract_f64x2_lane(&func.dfg, a_i),
                    extract_f64x2_lane(&func.dfg, a_j),
                ) && v0 == v1
                {
                    has_vec_backedge = true;
                }
            }
            if all_valid && has_vec_backedge {
                used_idx.insert(i);
                used_idx.insert(j);
                chosen.push((i, j));
            }
        }
    }
    chosen
}

/// Promotes paired `f64` loop-header block parameters into `f64x2` parameters
/// when a backedge supplies `(extractlane(V, 0), extractlane(V, 1))` and the
/// loop body repacks the pair with `insertlane(splat(p_i), p_j, 1)`.
pub(super) fn promote_loop_f64x2_params(func: &mut Function) {
    let preds_map = build_predecessors(func);
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for header in blocks {
        let Some(preds) = preds_map.get(&header) else {
            continue;
        };
        if preds.len() < 2 {
            continue;
        }
        let pairs = find_packed_param_pairs(func, header, preds);
        if pairs.is_empty() {
            continue;
        }
        let orig_params: Vec<Value> = func.dfg.block_params(header).to_vec();
        let mut new_vec_params = Vec::with_capacity(pairs.len());
        let mut pair_to_vec: FastHashMap<(Value, Value), Value> = FastHashMap::default();
        for &(i, j) in &pairs {
            let vp = func.dfg.append_block_param(header, types::F64X2);
            new_vec_params.push(vp);
            pair_to_vec.insert((orig_params[i], orig_params[j]), vp);
        }
        for &pred in preds {
            if let Some(term) = func.layout.last_inst(pred)
                && let InstructionData::Jump { destination, .. } = func.dfg.insts[term]
            {
                let mut args: Vec<BlockArg> = destination.args(&func.dfg.value_lists).collect();
                for &(i, j) in &pairs {
                    if let (Some(a_i), Some(a_j)) = (args[i].as_value(), args[j].as_value()) {
                        let vec_arg = if let (Some((v0, 0)), Some((v1, 1))) = (
                            extract_f64x2_lane(&func.dfg, a_i),
                            extract_f64x2_lane(&func.dfg, a_j),
                        ) && v0 == v1
                        {
                            v0
                        } else {
                            let mut cur = FuncCursor::new(func);
                            cur.goto_inst(term);
                            let s = cur.ins().splat(types::F64X2, a_i);
                            cur.ins().insertlane(s, a_j, 1)
                        };
                        args.push(BlockArg::Value(vec_arg));
                    }
                }
                let mut cur = FuncCursor::new(func);
                cur.goto_inst(term);
                cur.ins().jump(header, &args);
                cur.func.layout.remove_inst(term);
            }
        }
        let all_blocks: Vec<Block> = func.layout.blocks().collect();
        for b in all_blocks {
            let insts: Vec<Inst> = func.layout.block_insts(b).collect();
            for inst in insts {
                if let Some((lo, hi)) = unpack_f64x2_insert(&func.dfg, inst)
                    && let Some(&vp) = pair_to_vec.get(&(lo, hi))
                {
                    replace_inst_with_val(func, inst, vp);
                }
            }
        }
        func.dfg.resolve_all_aliases();
        sweep_dead_pure_insts(func);
        prune_dead_header_params(func, header, preds, &pairs, &orig_params);
    }
}

fn prune_dead_header_params(
    func: &mut Function,
    header: Block,
    preds: &[Block],
    pairs: &[(usize, usize)],
    orig_params: &[Value],
) {
    let used = collect_used_values(func);
    let mut remove_indices: Vec<usize> = Vec::new();
    for &(i, j) in pairs {
        if !used.contains(&orig_params[i]) {
            remove_indices.push(i);
        }
        if !used.contains(&orig_params[j]) {
            remove_indices.push(j);
        }
    }
    if remove_indices.is_empty() {
        return;
    }
    remove_indices.sort_unstable();
    let remove_set: FastHashSet<usize> = remove_indices.iter().copied().collect();
    for &idx in remove_indices.iter().rev() {
        func.dfg.remove_block_param(orig_params[idx]);
    }
    for &pred in preds {
        if let Some(term) = func.layout.last_inst(pred)
            && let InstructionData::Jump { destination, .. } = func.dfg.insts[term]
        {
            let args: Vec<BlockArg> = destination
                .args(&func.dfg.value_lists)
                .enumerate()
                .filter(|(idx, _)| !remove_set.contains(idx))
                .map(|(_, a)| a)
                .collect();
            let mut cur = FuncCursor::new(func);
            cur.goto_inst(term);
            cur.ins().jump(header, &args);
            cur.func.layout.remove_inst(term);
        }
    }
}

struct DualEscapeMatch {
    term: Inst,
    vec_val: Value,
    cc: FloatCC,
    const_bits: u64,
    b_both: Block,
    b_lane0: Block,
    b_lane1: Block,
    b_neither: Block,
    b_mid1: Block,
    b_mid2: Block,
}

fn match_single_cond_brif(
    func: &Function,
    block: Block,
    want_cond: Value,
) -> Option<(Block, Block)> {
    let term = func.layout.last_inst(block)?;
    let InstructionData::Brif { arg, blocks, .. } = func.dfg.insts[term] else {
        return None;
    };
    if blocks[0].len(&func.dfg.value_lists) != 0 || blocks[1].len(&func.dfg.value_lists) != 0 {
        return None;
    }
    for inst in func.layout.block_insts(block) {
        if inst == term {
            continue;
        }
        if !matches!(
            func.dfg.insts[inst].opcode(),
            Opcode::Uextend | Opcode::Iconst | Opcode::Icmp
        ) {
            return None;
        }
    }
    if unwrap_bool_cond(&func.dfg, arg) != want_cond {
        return None;
    }
    Some((
        blocks[0].block(&func.dfg.value_lists),
        blocks[1].block(&func.dfg.value_lists),
    ))
}

fn extract_lane_fcmp(func: &Function, v: Value) -> Option<(Value, u8, FloatCC, u64)> {
    let v = func.dfg.resolve_aliases(v);
    let ValueDef::Result(inst, 0) = func.dfg.value_def(v) else {
        return None;
    };
    let InstructionData::FloatCompare {
        opcode: Opcode::Fcmp,
        cond,
        args,
    } = func.dfg.insts[inst]
    else {
        return None;
    };
    let (vec_val, lane) = extract_f64x2_lane(&func.dfg, args[0])?;
    let bits = resolve_f64_const(&func.dfg, args[1])?;
    Some((vec_val, lane, cond, bits))
}

fn match_dual_escape(
    func: &Function,
    block: Block,
    preds: &FastHashMap<Block, Vec<Block>>,
) -> Option<DualEscapeMatch> {
    let term = func.layout.last_inst(block)?;
    let InstructionData::Brif { arg, blocks, .. } = func.dfg.insts[term] else {
        return None;
    };
    if blocks[0].len(&func.dfg.value_lists) != 0 || blocks[1].len(&func.dfg.value_lists) != 0 {
        return None;
    }
    let b_both = blocks[0].block(&func.dfg.value_lists);
    let b_mid1 = blocks[1].block(&func.dfg.value_lists);
    if preds.get(&b_mid1).map(Vec::len) != Some(1) {
        return None;
    }
    let sel_val = unwrap_bool_cond(&func.dfg, arg);
    let ValueDef::Result(sinst, 0) = func.dfg.value_def(sel_val) else {
        return None;
    };
    let InstructionData::Ternary {
        opcode: Opcode::Select,
        args: [c0, c1, f_val],
    } = func.dfg.insts[sinst]
    else {
        return None;
    };
    if resolve_i64_const(&func.dfg, f_val) != Some(0) {
        return None;
    }
    let c0 = func.dfg.resolve_aliases(c0);
    let c1 = func.dfg.resolve_aliases(c1);
    let (v0, l0, cc0, k0) = extract_lane_fcmp(func, c0)?;
    let (v1, l1, cc1, k1) = extract_lane_fcmp(func, c1)?;
    if v0 != v1 || l0 != 0 || l1 != 1 || cc0 != cc1 || k0 != k1 {
        return None;
    }
    let (b_lane0, b_mid2) = match_single_cond_brif(func, b_mid1, c0)?;
    if preds.get(&b_mid2).map(Vec::len) != Some(1) {
        return None;
    }
    let (b_lane1, b_neither) = match_single_cond_brif(func, b_mid2, c1)?;
    Some(DualEscapeMatch {
        term,
        vec_val: v0,
        cc: cc0,
        const_bits: k0,
        b_both,
        b_lane0,
        b_lane1,
        b_neither,
        b_mid1,
        b_mid2,
    })
}

/// Folds a 3-branch scalar dual-lane escape chain (`e0 && e1`, `e0`, `e1`) on
/// `fcmp cc (extractlane V, 0/1), K` into `fcmp.f64x2` + `bitmask.i8` with a
/// single hot-path `brif` and a cold escape-dispatch block.
pub(super) fn fold_f64x2_dual_escape(func: &mut Function) {
    let preds = build_predecessors(func);
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        if !func.layout.is_block_inserted(block) {
            continue;
        }
        let Some(m) = match_dual_escape(func, block, &preds) else {
            continue;
        };
        let term = m.term;
        let b_esc = func.dfg.make_block();
        let b_one = func.dfg.make_block();
        func.layout.append_block(b_esc);
        func.layout.append_block(b_one);
        let mut cur = FuncCursor::new(func);
        cur.goto_inst(term);
        let k_f64 = cur.ins().f64const(f64::from_bits(m.const_bits));
        let k_vec = cur.ins().splat(types::F64X2, k_f64);
        let v_cmp = cur.ins().fcmp(m.cc, m.vec_val, k_vec);
        let v_msk = cur.ins().vhigh_bits(types::I8, v_cmp);
        cur.ins().brif(v_msk, b_esc, &[], m.b_neither, &[]);
        cur.func.layout.remove_inst(term);

        cur.goto_bottom(b_esc);
        let c3 = cur.ins().iconst(types::I8, 3);
        let is_both = cur.ins().icmp(IntCC::Equal, v_msk, c3);
        cur.ins().brif(is_both, m.b_both, &[], b_one, &[]);

        cur.goto_bottom(b_one);
        let c1 = cur.ins().iconst(types::I8, 1);
        let is_l0 = cur.ins().icmp(IntCC::Equal, v_msk, c1);
        cur.ins().brif(is_l0, m.b_lane0, &[], m.b_lane1, &[]);

        for dead in [m.b_mid1, m.b_mid2] {
            let dead_insts: Vec<Inst> = cur.func.layout.block_insts(dead).collect();
            for di in dead_insts {
                cur.func.layout.remove_inst(di);
            }
            cur.func.layout.remove_block(dead);
        }
    }
}

fn for_each_inst_use(func: &Function, inst: Inst, mut f: impl FnMut(Value)) {
    for &v in func.dfg.inst_args(inst) {
        f(func.dfg.resolve_aliases(v));
    }
    for bc in
        func.dfg.insts[inst].branch_destination(&func.dfg.jump_tables, &func.dfg.exception_tables)
    {
        for arg in bc.args(&func.dfg.value_lists) {
            if let Some(v) = arg.as_value() {
                f(func.dfg.resolve_aliases(v));
            }
        }
    }
}

pub(super) fn collect_used_values(func: &Function) -> FastHashSet<Value> {
    let mut used = FastHashSet::default();
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            for_each_inst_use(func, inst, |v| {
                used.insert(v);
            });
        }
    }
    used
}

fn is_pure_removable_op(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::Extractlane
            | Opcode::Insertlane
            | Opcode::Splat
            | Opcode::Fadd
            | Opcode::Fsub
            | Opcode::Fmul
            | Opcode::Fcmp
            | Opcode::Icmp
            | Opcode::Select
            | Opcode::Uextend
            | Opcode::F64const
            | Opcode::Iconst
            | Opcode::VhighBits
    )
}

pub(super) fn sweep_dead_pure_insts(func: &mut Function) {
    let mut use_counts: FastHashMap<Value, usize> = FastHashMap::default();
    let mut worklist: Vec<Inst> = Vec::new();
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            for_each_inst_use(func, inst, |v| *use_counts.entry(v).or_insert(0) += 1);
        }
    }
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            if is_pure_removable_op(func.dfg.insts[inst].opcode()) {
                let res = func.dfg.inst_results(inst);
                if res.len() == 1 && use_counts.get(&res[0]).copied().unwrap_or(0) == 0 {
                    worklist.push(inst);
                }
            }
        }
    }
    while let Some(inst) = worklist.pop() {
        if func.layout.inst_block(inst).is_none() {
            continue;
        }
        let args: Vec<Value> = func
            .dfg
            .inst_args(inst)
            .iter()
            .map(|&v| func.dfg.resolve_aliases(v))
            .collect();
        func.layout.remove_inst(inst);
        for v in args {
            if let Some(cnt) = use_counts.get_mut(&v)
                && *cnt > 0
            {
                *cnt -= 1;
                if *cnt == 0
                    && let ValueDef::Result(def_inst, 0) = func.dfg.value_def(v)
                    && func.layout.inst_block(def_inst).is_some()
                    && is_pure_removable_op(func.dfg.insts[def_inst].opcode())
                    && func.dfg.inst_results(def_inst).len() == 1
                {
                    worklist.push(def_inst);
                }
            }
        }
    }
}

pub(super) fn sink_single_block_extractlanes(func: &mut Function) {
    let mut use_blocks: FastHashMap<Value, FastHashSet<Block>> = FastHashMap::default();
    for block in func.layout.blocks() {
        for inst in func.layout.block_insts(block) {
            for_each_inst_use(func, inst, |v| {
                use_blocks.entry(v).or_default().insert(block);
            });
        }
    }
    let blocks: Vec<Block> = func.layout.blocks().collect();
    for block in blocks {
        let insts: Vec<Inst> = func.layout.block_insts(block).collect();
        for inst in insts {
            if func.dfg.insts[inst].opcode() != Opcode::Extractlane {
                continue;
            }
            let res = func.dfg.first_result(inst);
            if let Some(ub) = use_blocks.get(&res) {
                let mut it = ub.iter();
                if let Some(&target) = it.next()
                    && it.next().is_none()
                    && target != block
                    && let Some(first_inst) = func.layout.first_inst(target)
                {
                    func.layout.remove_inst(inst);
                    func.layout.insert_inst(inst, first_inst);
                }
            }
        }
    }
}

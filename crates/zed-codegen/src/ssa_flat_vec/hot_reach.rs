//! Bounded fixed-point transitive call-graph loop reachability for `FlatVec` fast paths
//! (`0` `unsafe`).
//!
//! Avoids the flat `<= 64`-function / `<= 256`-node cutoff cliff on multi-workload binaries
//! by admitting inline `FlatI64`/`FlatF64` `get`/`set` fast paths for any function
//! transitively reachable from a `Theta` loop, self-recursive loop, or mutual-recursion
//! cycle (including through `Lambda`, `Gamma`, `ElseHandle`, and parallel-fork regions).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::{ObjTag, tag};
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_lower::FuncLowerCtx;

const FLAT_OR_EMPTY_ARRAY_LEN_MASK: i64 = (1i64 << (ObjTag::Array as u8))
    | (1i64 << (ObjTag::FlatI64 as u8))
    | (1i64 << (ObjTag::FlatF64 as u8));

/// Generous per-function ZIR node ceiling for transitive loop-hot `FlatVec` specialization,
/// admitting real multi-field codec decoders while keeping giant cold init tables compact.
const FLAT_VEC_HOT_MAX_NODES: usize = 4096;

fn push_child_regions(
    zir: &ZirModule,
    kind: NodeKind,
    in_loop: bool,
    stack: &mut Vec<(RegionId, bool)>,
) {
    match kind {
        NodeKind::Theta { body } => stack.push((body, true)),
        NodeKind::Lambda { body, .. } => stack.push((body, in_loop)),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                stack.push((br, in_loop));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push((body, in_loop));
            for arm in zir.else_arms(arms).unwrap_or(&[]) {
                stack.push((arm.handler, in_loop));
            }
            if let Some(def_rid) = default_arm {
                stack.push((def_rid, in_loop));
            }
        }
        _ => {}
    }
}

fn count_func_nodes_capped(zir: &ZirModule, root: RegionId, cap: usize) -> usize {
    let mut total = 0usize;
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        total += reg.nodes.len();
        if total > cap {
            return total;
        }
        for &nid in &reg.nodes {
            if let Some(node) = zir.nodes.get(nid) {
                push_child_regions(zir, node.kind, false, &mut stack);
            }
        }
    }
    total
}

fn mark_cycle_funcs(adj: &[Vec<usize>], hot: &mut [bool], queue: &mut Vec<usize>) {
    let n = adj.len();
    let mut seen = vec![0u32; n];
    let mut bfs = Vec::new();
    for start in 0..n {
        if hot[start] || adj[start].is_empty() {
            continue;
        }
        let stamp = (start as u32) + 1;
        bfs.clear();
        for &next in &adj[start] {
            if next == start {
                hot[start] = true;
                queue.push(start);
                bfs.clear();
                break;
            }
            if seen[next] != stamp {
                seen[next] = stamp;
                bfs.push(next);
            }
        }
        let mut head = 0usize;
        while head < bfs.len() {
            let cur = bfs[head];
            head += 1;
            for &next in &adj[cur] {
                if next == start {
                    hot[start] = true;
                    queue.push(start);
                    head = bfs.len();
                    break;
                }
                if seen[next] != stamp {
                    seen[next] = stamp;
                    bfs.push(next);
                }
            }
        }
    }
}

/// Computes transitive loop-hot reachability for `zir` via a bounded call-graph fixed-point.
pub(super) fn compute_transitive_loop_hot(zir: &ZirModule) -> Vec<bool> {
    let n = zir.funcs.len();
    if n == 0 {
        return Vec::new();
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut hot = vec![false; n];
    let mut queue = Vec::new();
    let mut stack = Vec::new();

    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let caller = fid.index();
        stack.clear();
        stack.push((fdef.body, false));
        while let Some((rid, in_loop)) = stack.pop() {
            let Some(reg) = zir.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = zir.nodes.get(nid) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                {
                    let ci = callee.index();
                    if ci < n {
                        adj[caller].push(ci);
                        if in_loop && !hot[ci] {
                            hot[ci] = true;
                            queue.push(ci);
                        }
                    }
                } else {
                    push_child_regions(zir, node.kind, in_loop, &mut stack);
                }
            }
        }
    }
    mark_cycle_funcs(&adj, &mut hot, &mut queue);

    let mut head = 0usize;
    while head < queue.len() {
        let cur = queue[head];
        head += 1;
        for &callee in &adj[cur] {
            if !hot[callee] {
                hot[callee] = true;
                queue.push(callee);
            }
        }
    }
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let idx = fid.index();
        if hot[idx]
            && count_func_nodes_capped(zir, fdef.body, FLAT_VEC_HOT_MAX_NODES)
                > FLAT_VEC_HOT_MAX_NODES
        {
            hot[idx] = false;
        }
    }
    hot
}

fn is_transitively_loop_hot(zir: &ZirModule, fid: FuncId) -> bool {
    let table = compute_transitive_loop_hot(zir);
    table.get(fid.index()).copied().unwrap_or(false)
}

/// Returns `true` when `fl` should emit inline `FlatVec` `get`/`set` fast paths:
/// either already in a direct loop / small module, or transitively reachable from a loop.
pub(super) fn should_inline_flat_vec<M: Module>(fl: &FuncLowerCtx<'_, '_, M>) -> bool {
    if crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        return true;
    }
    fl.mctx
        .ext
        .active_func_id
        .is_some_and(|fid| is_transitively_loop_hot(fl.mctx.zir, fid))
}

/// Returns the static unboxed element representation (`UnboxedI64` / `UnboxedF64`)
/// when `coll_vid` is statically known to be `[int]` or `[f64]`.
pub(super) fn static_flat_elem_repr<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    coll_vid: Option<ValueId>,
) -> Option<ValRepr> {
    let ty = &fl.mctx.zir.edge_fact(coll_vid?)?.ty;
    match ty {
        ZirType::Array(elem) => match elem.as_ref() {
            ZirType::Int => Some(ValRepr::UnboxedI64),
            ZirType::F64 => Some(ValRepr::UnboxedF64),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn mark_cold_continuation<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, slow_blk: Block) {
    if let Some(cur) = fl.builder.current_block()
        && cur != slow_blk
    {
        fl.builder.set_cold_block(cur);
    }
}

pub(super) fn box_if_needed(b: &mut FunctionBuilder<'_>, val: SsaVal, out_repr: ValRepr) -> SsaVal {
    if out_repr != ValRepr::BoxedWord {
        return val;
    }
    match val {
        SsaVal::I64(v) => SsaVal::Word(b.ins().iconst(types::I64, tag::INT as i64), v),
        SsaVal::F64(v) => {
            let (t, p) = box_to_word(b, SsaVal::F64(v));
            SsaVal::Word(t, p)
        }
        other => other,
    }
}

pub(super) fn emit_flat_len_header_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    mf: MachMemFlags,
    cp: Value,
    obj_tag: Value,
    slow_blk: Block,
) -> Value {
    let one = fl.builder.ins().iconst(types::I64, 1);
    let bit = fl.builder.ins().ishl(one, obj_tag);
    let hit = fl
        .builder
        .ins()
        .band_imm_u(bit, FLAT_OR_EMPTY_ARRAY_LEN_MASK);
    let is_hdr = fl.builder.ins().icmp_imm_u(IntCC::NotEqual, hit, 0);
    super::guard_step(&mut fl.builder, is_hdr, slow_blk);
    fl.builder.ins().uload32(mf, cp, super::FLAT_LEN_OFF)
}

pub(super) fn try_emit_specialized_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    (ct, cp): (Value, Value),
    idx_v: SsaVal,
    out_repr: ValRepr,
    elide_bounds: bool,
) -> Option<SsaVal> {
    if let Some(v) =
        crate::ssa_flat_field_load::try_emit_flat_field_get(fl, inputs, out_repr, elide_bounds)
    {
        return Some(v);
    }
    if out_repr == ValRepr::BoxedWord {
        return crate::ssa_pvec_fast::try_emit_pvec_single_tail_get(
            fl,
            inputs,
            (ct, cp),
            idx_v,
            elide_bounds,
        );
    }
    None
}

#[cfg(test)]
#[path = "hot_reach_tests.rs"]
mod tests;

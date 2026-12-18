//! Direct state-to-state CFG jump threading for state-machine `Theta` loops
//! (`Wave O21`, `#![forbid(unsafe_code)]`).
//!
//! When a `Theta` body consists of a top-level `Gamma` dispatching on a carried
//! integer state variable (`body_params[0]`, as emitted by `contify_scc` or
//! user-written state machines):
//! - Each state `s` gets its own Cranelift entry block `state_blk[s]` carrying
//!   only non-invariant, non-exit-only loop state (omitting `state_id`,
//!   loop-invariant parameters, and exit-only result accumulators).
//! - Tail-position nested `Gamma` branches thread directly to `state_blk[t]`
//!   (when `cond == true` and `next_state == Const(t)`) or `exit_blk` (when
//!   `cond == false`), eliminating the per-iteration `br_table` indirect jump,
//!   outer `Gamma` merge phis, and `continue_flag` branches.

#![forbid(unsafe_code)]

#[path = "ssa_theta_high_arity.rs"]
pub(crate) mod high_arity;

use cranelift_codegen::ir::{Block, InstBuilder, types};
use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::box_to_word;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_flat_header_licm::{hoist_theta_flat_headers, is_gamma_invariant_carried};
use crate::ssa_loop_prealloc::prealloc_theta_builders;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_theta_thread::{emit_sm_entry_jump, finish_dispatch_blk, lower_sm_region};
use crate::tail_lower::{append_merge_params, unpack_block_results};

struct SmPlan {
    branches: Vec<RegionId>,
    is_inv: Vec<bool>,
    is_exit_only: Vec<bool>,
    pub(crate) active_slots: Vec<usize>,
}

pub(crate) fn pack_sm_active_vals<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vals: &[SsaVal],
    ctx: &SmLowerCtx,
) -> Vec<SsaVal> {
    vals.iter()
        .zip(&ctx.active_heap_only)
        .map(|(&v, &heap_only)| {
            if heap_only {
                let (_, ptr) = box_to_word(&mut fl.builder, v);
                SsaVal::I64(ptr)
            } else {
                v
            }
        })
        .collect()
}

pub(crate) struct SmLowerCtx {
    pub(crate) state_blks: Vec<Block>,
    pub(crate) exit_blk: Block,
    pub(crate) dispatch_blk: Option<Block>,
    pub(crate) active_slots: Vec<usize>,
    pub(crate) active_reprs: Vec<ValRepr>,
    pub(crate) active_heap_only: Vec<bool>,
    pub(crate) out_reprs: Vec<ValRepr>,
    pub(crate) param_reprs: Vec<ValRepr>,
}

pub(crate) fn const_bool(zir: &ZirModule, vid: ValueId) -> Option<bool> {
    let ValueOrigin::NodeOutput { node, index: 0 } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

pub(crate) fn const_int(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, index: 0 } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        ConstVal::Bool(b) => Some(i64::from(*b)),
        _ => None,
    }
}

pub(crate) fn collect_used_node_inputs(zir: &ZirModule, root: RegionId) -> FastHashSet<ValueId> {
    let mut used = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            for &iv in zir.node_inputs(nid).unwrap_or(&[]) {
                used.insert(iv);
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(dr) = default_arm {
                        stack.push(dr);
                    }
                }
                NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ParBool { branches, .. } => {
                    stack.extend_from_slice(zir.par_bool_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    used
}

pub(crate) fn is_exit_only_slot(
    zir: &ZirModule,
    pvid: ValueId,
    start: ValueId,
    cond_start: ValueId,
) -> bool {
    let mut stack = vec![(start, cond_start)];
    let mut visited = FastHashSet::default();
    while let Some((v, cv)) = stack.pop() {
        if const_bool(zir, cv) == Some(false) {
            continue;
        }
        if v == pvid {
            continue;
        }
        if !visited.insert((v, cv)) {
            continue;
        }
        let Some(def) = zir.values.get(v) else {
            return false;
        };
        let ValueOrigin::NodeOutput { node, index } = def.origin else {
            return false;
        };
        let Some(cdef) = zir.values.get(cv) else {
            return false;
        };
        let ValueOrigin::NodeOutput {
            node: cnode,
            index: cidx,
        } = cdef.origin
        else {
            return false;
        };
        if node != cnode {
            return false;
        }
        let Some(NodeKind::Gamma { branches }) = zir.nodes.get(node).map(|n| n.kind) else {
            return false;
        };
        let Some(brs) = zir.gamma_branches(branches) else {
            return false;
        };
        if brs.is_empty() {
            return false;
        }
        for &br in brs {
            let Some(breg) = zir.regions.get(br) else {
                return false;
            };
            let (Some(&bv), Some(&bcv)) = (
                breg.results.get(index as usize),
                breg.results.get(cidx as usize),
            ) else {
                return false;
            };
            stack.push((bv, bcv));
        }
    }
    true
}

fn match_state_machine_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<SmPlan> {
    if !fl.mctx.opt.enabled
        || fl.mctx.ext.active_fuel.is_some()
        || fl.mctx.par_bool.active_cancel_flag.is_some()
        || body_params.len() < 2
    {
        return None;
    }
    if fl.mctx.share.has_region_exit_promotions(body) {
        return None;
    }
    if let Some(rc_reg) = fl.mctx.rc.region(body)
        && (!rc_reg.entry_ops.is_empty() || !rc_reg.exit_ops.is_empty())
    {
        return None;
    }
    let zir = fl.mctx.zir;
    let body_reg = zir.regions.get(body)?;
    if body_reg.nodes.len() != 1 || body_reg.results.len() != 1 + body_params.len() {
        return None;
    }
    let gamma_nid = body_reg.nodes[0];
    if fl.mctx.share.has_node_promotions(gamma_nid) {
        return None;
    }
    if let Some(nops) = fl.mctx.rc.node(gamma_nid)
        && (!nops.pre.is_empty() || !nops.post.is_empty())
    {
        return None;
    }
    let NodeKind::Gamma { branches } = zir.nodes.get(gamma_nid)?.kind else {
        return None;
    };
    let g_in = zir.node_inputs(gamma_nid)?;
    let g_out = zir.node_outputs(gamma_nid)?;
    if g_in.len() != 1 || g_in[0] != body_params[0] || g_out != body_reg.results.as_slice() {
        return None;
    }
    let br_ids = zir.gamma_branches(branches)?;
    if br_ids.len() < 2 {
        return None;
    }
    let sel_repr = fl.mctx.opt.repr(body_params[0]);
    if !matches!(sel_repr, ValRepr::UnboxedI64 | ValRepr::UnboxedBool) {
        return None;
    }

    let used_in = collect_used_node_inputs(zir, body);
    let cond_res = body_reg.results[0];
    let mut is_inv = vec![false; body_params.len()];
    let mut is_exit_only = vec![false; body_params.len()];
    let mut active_slots = Vec::with_capacity(body_params.len());
    for (k, &pvid) in body_params.iter().enumerate().skip(1) {
        let next_v = body_reg.results[1 + k];
        if is_gamma_invariant_carried(zir, pvid, next_v) {
            is_inv[k] = true;
        } else if !used_in.contains(&pvid) && is_exit_only_slot(zir, pvid, next_v, cond_res) {
            is_exit_only[k] = true;
        } else {
            active_slots.push(k);
        }
    }
    Some(SmPlan {
        branches: br_ids.to_vec(),
        is_inv,
        is_exit_only,
        active_slots,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "state-machine lowering threads state blocks and ctx"
)]
fn lower_sm_states<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    branches: &[RegionId],
    is_inv: &[bool],
    is_exit_only: &[bool],
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    ctx: &mut SmLowerCtx,
) -> Result<(), CodegenError> {
    fl.mctx.ext.theta_depth += 1;
    for (s, &br_rid) in branches.iter().enumerate() {
        fl.builder.switch_to_block(ctx.state_blks[s]);
        let active_vals = unpack_block_results(&fl.builder, ctx.state_blks[s], &ctx.active_reprs)?;
        let st_i64 = fl.builder.ins().iconst(types::I64, s as i64);
        let st_val = convert_repr(&mut fl.builder, SsaVal::I64(st_i64), param_reprs[0]);
        fl.set_val(body_params[0], st_val);
        let mut active_pos = 0usize;
        for (k, &pvid) in body_params.iter().enumerate().skip(1) {
            if is_inv[k] || is_exit_only[k] {
                let iv = init_vals.get(k).copied().unwrap_or(SsaVal::Unit);
                let cv = convert_repr(&mut fl.builder, iv, param_reprs[k]);
                fl.set_val(pvid, cv);
            } else {
                let v = match (ctx.active_heap_only[active_pos], active_vals[active_pos]) {
                    (true, SsaVal::I64(ptr)) => {
                        let ht = fl.builder.ins().iconst(types::I64, tag::HEAP_PTR as i64);
                        SsaVal::Word(ht, ptr)
                    }
                    (_, other) => other,
                };
                fl.set_val(pvid, v);
                active_pos += 1;
            }
        }
        lower_sm_region(fl, br_rid, ctx)?;
    }
    fl.mctx.ext.theta_depth -= 1;
    Ok(())
}

fn build_sm_lower_ctx<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    active_slots: Vec<usize>,
    branch_count: usize,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    param_reprs: &[ValRepr],
    out_reprs: &[ValRepr],
) -> (SmLowerCtx, Vec<SsaVal>) {
    let active_heap_only: Vec<bool> = active_slots
        .iter()
        .map(|&k| {
            param_reprs[k] == ValRepr::BoxedWord
                && crate::ssa_flat_push::is_guaranteed_heap_array(
                    fl.mctx.opt,
                    fl.mctx.zir,
                    body_params[k],
                )
        })
        .collect();
    let active_reprs: Vec<ValRepr> = active_slots
        .iter()
        .zip(&active_heap_only)
        .map(|(&k, &h)| {
            if h {
                ValRepr::UnboxedI64
            } else {
                param_reprs[k]
            }
        })
        .collect();
    let active_inits: Vec<SsaVal> = active_slots
        .iter()
        .map(|&k| init_vals.get(k).copied().unwrap_or(SsaVal::Unit))
        .collect();
    let state_blks: Vec<Block> = (0..branch_count)
        .map(|_| {
            let b = fl.builder.create_block();
            append_merge_params(&mut fl.builder, b, &active_reprs);
            b
        })
        .collect();
    let exit_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, exit_blk, out_reprs);
    let ctx = SmLowerCtx {
        state_blks,
        exit_blk,
        dispatch_blk: None,
        active_slots,
        active_reprs,
        active_heap_only,
        out_reprs: out_reprs.to_vec(),
        param_reprs: param_reprs.to_vec(),
    };
    (ctx, active_inits)
}

/// Attempts to lower a state-machine `Theta` with direct state-to-state jumps,
/// invariant parameter elision, and exit-only accumulator elision.
pub(crate) fn try_emit_state_machine_theta<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    let body_params = fl
        .mctx
        .zir
        .regions
        .get(body)
        .map_or_else(Vec::new, |r| r.params.clone());
    if let Some(res) =
        crate::ssa_ctrl::ssa_theta_fast_loop::ssa_fast_loop_stack::try_emit_stack_1d_flat_theta(
            fl,
            body,
            inputs,
            outputs,
            &body_params,
        )?
    {
        return Ok(Some(res));
    }
    let Some(plan) = match_state_machine_theta(fl, body, &body_params) else {
        return high_arity::try_emit_high_arity_scalar_theta(
            fl,
            body,
            inputs,
            outputs,
            &body_params,
        );
    };
    let param_reprs: Vec<ValRepr> = body_params.iter().map(|&p| fl.mctx.opt.repr(p)).collect();
    let out_reprs: Vec<ValRepr> = outputs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
    let mut init_vals = fl.vals(inputs);
    prealloc_theta_builders(fl, body, inputs, &body_params, &mut init_vals);
    let licm_arr = crate::ssa_flat_licm::hoist_theta_flat_arrays(fl, body);
    let mut_licm =
        crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(fl, body, &body_params, &init_vals);
    let licm = hoist_theta_flat_headers(fl, body, &body_params, inputs, &init_vals);

    let (mut ctx, active_inits) = build_sm_lower_ctx(
        fl,
        plan.active_slots,
        plan.branches.len(),
        &body_params,
        &init_vals,
        &param_reprs,
        &out_reprs,
    );
    let init_state_vid = *crate::need(inputs.first(), "theta missing state input")?;
    let init_state_val = init_vals.first().copied().unwrap_or(SsaVal::Unit);
    emit_sm_entry_jump(fl, init_state_vid, init_state_val, &active_inits, &ctx);

    lower_sm_states(
        fl,
        &plan.branches,
        &plan.is_inv,
        &plan.is_exit_only,
        &body_params,
        &init_vals,
        &param_reprs,
        &mut ctx,
    )?;
    finish_dispatch_blk(fl, &ctx)?;
    for &sblk in &ctx.state_blks {
        fl.builder.seal_block(sblk);
    }
    mut_licm.restore(fl);
    licm.restore(fl);
    fl.mctx.ext.active_frame_slots.flat_licm.restore(licm_arr);

    fl.builder.switch_to_block(ctx.exit_blk);
    fl.builder.seal_block(ctx.exit_blk);
    unpack_block_results(&fl.builder, ctx.exit_blk, &out_reprs).map(Some)
}

//! Speculative branchless `select` for boxed-`int` two-arm `Gamma`s (`Wave O25`).
//!
//! `min(a, b)`, `max(a, b)`, and `if p then a else b` over unbounded `int` values keep a
//! `BoxedWord` result, so the unboxed `select` lowering rejects them and their
//! data-dependent branch mispredicts on random inputs. When both arms only return
//! already-computed `int` values and their sole RC ops are `Dup`/`Drop` of those same
//! values, one well-predicted guard proving both words are inline `tag::INT` (making
//! every such RC op a no-op) lets the payloads merge with a single `select` (`cmov`).
//! Heap (big-int) operands take the exact original branchy lowering on a cold path.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeId, NodeKind, RcOp, RegionId, ValueId, ZirType};

use super::{AnalysisCtx, eval_pure_prefix_nodes};
use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_lower::{FuncLowerCtx, lower_region_outcome};
use crate::tail_lower::RegionOutcome;

/// Returns the arm `node_order` when `rid` only forwards an `int` value and all of
/// its arm-level RC ops are `Dup`/`Drop` of `allowed` values.
fn passthrough_arm(
    ctx: AnalysisCtx<'_>,
    rid: RegionId,
    allowed: [ValueId; 2],
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let (reg, rplan) = (ctx.zir.regions.get(rid)?, ctx.rc.region(rid)?);
    let &[res] = reg.results.as_slice() else {
        return None;
    };
    let is_int_v = |v| {
        ctx.zir
            .edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::Int))
    };
    let is_int = is_int_v(res);
    let mut extra_checked = Vec::new();
    let ops_ok = rplan.entry_ops.iter().chain(&rplan.exit_ops).all(|op| {
        let (RcOp::Dup(v) | RcOp::Drop(v)) = *op else {
            return false;
        };
        if allowed.contains(&v) {
            return true;
        }
        if reg.params.contains(&v) && is_int_v(v) {
            extra_checked.push(v);
            return true;
        }
        false
    });
    let nodes_ok = rplan.node_order.iter().all(|&nid| {
        let no_rc = ctx
            .rc
            .node(nid)
            .is_none_or(|o| o.pre.is_empty() && o.post.is_empty());
        no_rc
            && match ctx.zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::LoadParam { .. }) => true,
                Some(NodeKind::Const(cid)) => matches!(
                    ctx.zir.const_val(cid),
                    Some(ConstVal::Int(n)) if n.to_i64().is_some()
                ),
                _ => false,
            }
            && !ctx.share.has_node_promotions(nid)
    });
    let clean = ctx.rc.region_refills(rid).is_empty() && !ctx.share.has_region_exit_promotions(rid);
    (is_int && ops_ok && nodes_ok && clean).then(|| (rplan.node_order.clone(), extra_checked))
}

/// Returns the `(false_result, true_result)` pair when both arms are pass-through
/// `int` forwards eligible for speculative `select`.
type BoxedSelectArms = (ValueId, ValueId, Vec<NodeId>, Vec<NodeId>, Vec<ValueId>);

fn boxed_int_select_arms(
    ctx: AnalysisCtx<'_>,
    br_false: RegionId,
    br_true: RegionId,
) -> Option<BoxedSelectArms> {
    let res_f = *ctx.zir.regions.get(br_false)?.results.first()?;
    let res_t = *ctx.zir.regions.get(br_true)?.results.first()?;
    let (nodes_f, mut extras) = passthrough_arm(ctx, br_false, [res_f, res_t])?;
    let (nodes_t, extras_t) = passthrough_arm(ctx, br_true, [res_f, res_t])?;
    extras.extend(extras_t);
    Some((res_f, res_t, nodes_f, nodes_t, extras))
}

/// Splits an `int` [`SsaVal`] into `(Option<tag>, payload)` (`None` tag = statically inline).
fn int_word_parts(v: SsaVal) -> Option<(Option<Value>, Value)> {
    match v {
        SsaVal::Word(t, p) => Some((Some(t), p)),
        SsaVal::I64(x) => Some((None, x)),
        _ => None,
    }
}

fn emit_both_inline_int<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    tags: &[Option<Value>],
) -> Option<Value> {
    let mut seen: Vec<Value> = Vec::with_capacity(tags.len());
    let mut acc: Option<Value> = None;
    for &t in tags.iter().flatten() {
        if seen.contains(&t) {
            continue;
        }
        seen.push(t);
        let is_int = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, t, tag::INT as i64);
        acc = Some(match acc {
            Some(prev) => fl.builder.ins().band(prev, is_int),
            None => is_int,
        });
    }
    acc
}

/// Lowers a boxed-`int` pass-through `Gamma` into a guarded `select`, returning
/// `None` (with zero emitted IR) when ineligible.
pub(crate) fn try_emit_boxed_int_select<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond: Value,
    br_false: RegionId,
    br_true: RegionId,
    fwd_vals: &[SsaVal],
) -> Result<Option<SsaVal>, CodegenError> {
    let actx = AnalysisCtx {
        zir: fl.mctx.zir,
        rc: fl.mctx.rc,
        opt: fl.mctx.opt,
        share: &fl.mctx.share,
    };
    let Some((res_f, res_t, nodes_f, nodes_t, extras)) =
        boxed_int_select_arms(actx, br_false, br_true)
    else {
        return Ok(None);
    };
    eval_pure_prefix_nodes(fl, br_false, fwd_vals, &nodes_f)?;
    let raw_f = fl.val(res_f);
    eval_pure_prefix_nodes(fl, br_true, fwd_vals, &nodes_t)?;
    let raw_t = fl.val(res_t);
    let (Some((tf, pf)), Some((tt, pt))) = (int_word_parts(raw_f), int_word_parts(raw_t)) else {
        return Ok(None);
    };
    let mut tags = vec![tf, tt];
    for v in extras {
        let Some((tv, _)) = int_word_parts(fl.val(v)) else {
            return Ok(None);
        };
        tags.push(tv);
    }
    let merge = fl.builder.create_block();
    fl.builder.append_block_param(merge, types::I64);
    fl.builder.append_block_param(merge, types::I64);
    if let Some(ok) = emit_both_inline_int(fl, &tags) {
        let (fast, slow) = (fl.builder.create_block(), fl.builder.create_block());
        fl.builder.set_cold_block(slow);
        fl.builder.ins().brif(ok, fast, &[], slow, &[]);
        fl.builder.switch_to_block(slow);
        fl.builder.seal_block(slow);
        emit_branchy_fallback(fl, cond, [br_false, br_true], fwd_vals, merge)?;
        fl.builder.switch_to_block(fast);
        fl.builder.seal_block(fast);
    }
    let chosen = fl.builder.ins().select(cond, pt, pf);
    let int_tag = fl.builder.ins().iconst(types::I64, tag::INT as i64);
    fl.builder
        .ins()
        .jump(merge, &[int_tag.into(), chosen.into()]);
    fl.builder.switch_to_block(merge);
    fl.builder.seal_block(merge);
    let ps = fl.builder.block_params(merge);
    Ok(Some(SsaVal::Word(ps[0], ps[1])))
}

/// Emits the original two-arm branch lowering (with full arm RC ops) into `merge`.
fn emit_branchy_fallback<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond: Value,
    arms: [RegionId; 2],
    fwd_vals: &[SsaVal],
    merge: Block,
) -> Result<(), CodegenError> {
    let blocks = [fl.builder.create_block(), fl.builder.create_block()];
    fl.builder.ins().brif(cond, blocks[1], &[], blocks[0], &[]);
    for (rid, blk) in arms.into_iter().zip(blocks) {
        fl.builder.switch_to_block(blk);
        fl.builder.seal_block(blk);
        bind_region_params(fl, rid, fwd_vals);
        if let RegionOutcome::Value(res) = lower_region_outcome(fl, rid, false)? {
            let v = res.first().copied().unwrap_or(SsaVal::Unit);
            let boxed = convert_repr(&mut fl.builder, v, ValRepr::BoxedWord);
            let (t, p) = box_to_word(&mut fl.builder, boxed);
            fl.builder.ins().jump(merge, &[t.into(), p.into()]);
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "ssa_select_boxed_tests.rs"]
mod tests;

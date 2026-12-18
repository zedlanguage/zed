//! Straight-line `FlatI64`/`FlatF64` uniqueness & header chain forwarding (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::{ObjTag, tag};
use zed_zir::{
    IdSpan, ModuleRcPlan, NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_mut_licm::{HoistedMutFlat, guard_mut_flat_set};
use crate::ssa_flat_vec::{
    FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, FlatElemSsa, guard_heap_pre, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_ext::ssa_ump_elide::guard_uniq_and_tag_ump;

fn ops_have_dup(ops: &[RcOp], target: Option<ValueId>) -> bool {
    ops.iter()
        .any(|op| matches!(op, RcOp::Dup(v) if target.is_none_or(|t| *v == t)))
}

fn region_has_dup(
    rc: &ModuleRcPlan,
    rid: RegionId,
    nodes: &[NodeId],
    target: Option<ValueId>,
) -> bool {
    rc.region(rid)
        .is_some_and(|rp| ops_have_dup(&rp.entry_ops, target) || ops_have_dup(&rp.exit_ops, target))
        || nodes.iter().any(|&nid| {
            rc.node(nid)
                .is_some_and(|no| ops_have_dup(&no.pre, target) || ops_have_dup(&no.post, target))
        })
}

fn value_has_no_dup<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    let Some(root) = fl
        .mctx
        .ext
        .active_func_id
        .and_then(|f| fl.mctx.zir.funcs.get(f))
        .map(|f| f.body)
    else {
        return false;
    };
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let nodes = fl.mctx.zir.regions.get(rid).map_or(&[][..], |r| &r.nodes);
        if region_has_dup(fl.mctx.rc, rid, nodes, Some(vid)) {
            return false;
        }
        for &nid in nodes {
            match fl.mctx.zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) => stack.push(body),
                Some(
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    },
                ) => stack.extend_from_slice(fl.mctx.zir.gamma_branches(branches).unwrap_or(&[])),
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    stack.push(body);
                    stack.extend(
                        fl.mctx
                            .zir
                            .else_arms(arms)
                            .unwrap_or(&[])
                            .iter()
                            .map(|a| a.handler),
                    );
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    true
}

fn else_handlers_non_mutating(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    arms: IdSpan,
    default_arm: Option<RegionId>,
) -> bool {
    let handlers = zir
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(default_arm);
    for rid in handlers {
        let nodes = zir.regions.get(rid).map_or(&[][..], |r| &r.nodes);
        if region_has_dup(rc, rid, nodes, None) {
            return false;
        }
        for &nid in nodes {
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::LoadParam { .. } | NodeKind::Const(_)) => {}
                Some(NodeKind::Prim(
                    PrimOp::ArrayPush | PrimOp::ArrayPop | PrimOp::ArraySet | PrimOp::ArraySlice,
                )) => {
                    return false;
                }
                Some(NodeKind::Prim(_)) => {}
                _ => return false,
            }
        }
    }
    true
}

/// Returns `true` when `out_vid` can safely forward its verified unique `FlatI64`/`FlatF64` header.
#[must_use]
pub(crate) fn can_chain_flat_out<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    out_vid: Option<ValueId>,
    is_else_handle: bool,
) -> bool {
    let Some(ovid) = out_vid.filter(|_| fl.mctx.opt.enabled) else {
        return false;
    };
    if fl.mctx.opt.repr(ovid) != ValRepr::BoxedWord
        || fl.mctx.val_uses.get(ovid.index()).copied().unwrap_or(0) == 0
    {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node, .. }) = fl.mctx.zir.values.get(ovid).map(|v| v.origin)
    else {
        return false;
    };
    if fl.mctx.share.has_node_promotions(node) {
        return false;
    }
    if is_else_handle {
        let Some(NodeKind::ElseHandle {
            arms, default_arm, ..
        }) = fl.mctx.zir.nodes.get(node).map(|n| n.kind)
        else {
            return false;
        };
        if !else_handlers_non_mutating(fl.mctx.zir, fl.mctx.rc, arms, default_arm) {
            return false;
        }
    }
    value_has_no_dup(fl, ovid)
}

/// Emits a dominance-preserving `HEAP_PTR && ptr != 0 && rc == 1 && obj_tag == expected` check
/// using sequential short-circuit branches (no `setcc` + `and` + `testb` materialization).
pub(crate) fn emit_chain_header_guard(
    b: &mut FunctionBuilder<'_>,
    at: Value,
    ap: Value,
    expected_tag: ObjTag,
) -> (HoistedMutFlat, Value) {
    let mf = MachMemFlags::trusted();
    let (nn_blk, hdr_blk, tag_blk) = (b.create_block(), b.create_block(), b.create_block());
    let (ok_blk, fail_blk, join_blk) = (b.create_block(), b.create_block(), b.create_block());
    b.set_cold_block(fail_blk);
    for ty in [types::I64, types::I64, types::I64, types::I8] {
        b.append_block_param(join_blk, ty);
    }
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, at, tag::HEAP_PTR as i64);
    b.ins().brif(is_heap, nn_blk, &[], fail_blk, &[]);

    b.switch_to_block(nn_blk);
    b.seal_block(nn_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, ap, 0);
    b.ins().brif(non_null, hdr_blk, &[], fail_blk, &[]);

    b.switch_to_block(hdr_blk);
    b.seal_block(hdr_blk);
    let rc = b.ins().load(types::I64, mf, ap, FLAT_RC_OFF);
    let is_uniq = b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    b.ins().brif(is_uniq, tag_blk, &[], fail_blk, &[]);

    b.switch_to_block(tag_blk);
    b.seal_block(tag_blk);
    let otag = b.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let tag_ok = b.ins().icmp_imm_s(IntCC::Equal, otag, expected_tag as i64);
    b.ins().brif(tag_ok, ok_blk, &[], fail_blk, &[]);

    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    let (len, one8) = (
        b.ins().uload32(mf, ap, FLAT_LEN_OFF),
        b.ins().iconst(types::I8, 1),
    );
    b.ins()
        .jump(join_blk, &[ap.into(), otag.into(), len.into(), one8.into()]);

    b.switch_to_block(fail_blk);
    b.seal_block(fail_blk);
    let (sent, z64, z8) = (
        b.ins().iconst(types::I64, 1),
        b.ins().iconst(types::I64, 0),
        b.ins().iconst(types::I8, 0),
    );
    b.ins()
        .jump(join_blk, &[sent.into(), z64.into(), z64.into(), z8.into()]);

    b.switch_to_block(join_blk);
    b.seal_block(join_blk);
    let ps = b.block_params(join_blk);
    let mh = HoistedMutFlat {
        pre_ptr: ps[0],
        obj_tag: ps[1],
        len: ps[2],
        known_tag: Some(expected_tag),
        invariant_ok: None,
    };
    (mh, ps[3])
}

/// Shared guard + straight-line uniqueness/header chain forwarding for `ArraySet` and `FusedElse(Set)`.
#[expect(
    clippy::too_many_arguments,
    reason = "shared flat-set guard & chain helper"
)]
pub(crate) fn guard_and_chain_set<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    out_vid: Option<ValueId>,
    is_else_handle: bool,
    allow_new_chain: bool,
    (at, ap): (Value, Value),
    (idx_ok, idx_reg, elide): (Option<Value>, Value, bool),
    elem: FlatElemSsa,
    slow_blk: Block,
) -> Value {
    let expected = match elem {
        FlatElemSsa::I64(_) => Some(ObjTag::FlatI64),
        FlatElemSsa::F64(_) => Some(ObjTag::FlatF64),
        FlatElemSsa::Word(_, _) => None,
    };
    let mut_h = expected.and_then(|_| {
        inputs
            .first()
            .and_then(|&v| fl.mctx.ext.hoisted_mut_flat_vecs.get(v))
    });
    let chain_ok = expected.is_some() && can_chain_flat_out(fl, out_vid, is_else_handle);
    if let Some(mh) = mut_h {
        let el = elide
            || fl
                .mctx
                .ext
                .hoisted_mut_flat_vecs
                .proves_idx(inputs.get(1).copied(), mh);
        guard_mut_flat_set(fl, ap, mh, idx_ok, idx_reg, elem, el, slow_blk);
        if chain_ok && let Some(ovid) = out_vid {
            fl.mctx.ext.hoisted_mut_flat_vecs.insert_scoped(ovid, mh);
        }
        return mh.pre_ptr;
    }
    if chain_ok
        && allow_new_chain
        && let (Some(exp_tag), Some(ovid)) = (expected, out_vid)
    {
        let (mh, hdr_ok) = emit_chain_header_guard(&mut fl.builder, at, ap, exp_tag);
        guard_step(&mut fl.builder, hdr_ok, slow_blk);
        if let Some(iok) = idx_ok {
            guard_step(&mut fl.builder, iok, slow_blk);
        }
        if !elide {
            let in_b = fl
                .builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, idx_reg, mh.len);
            guard_step(&mut fl.builder, in_b, slow_blk);
        }
        fl.mctx.ext.hoisted_mut_flat_vecs.insert_scoped(ovid, mh);
        return mh.pre_ptr;
    }
    guard_heap_pre(&mut fl.builder, at, idx_ok, slow_blk);
    guard_uniq_and_tag_ump(
        fl,
        Some(nid),
        inputs.first().copied(),
        at,
        ap,
        elem,
        slow_blk,
    );
    if !elide {
        let len = fl
            .builder
            .ins()
            .uload32(MachMemFlags::trusted(), ap, FLAT_LEN_OFF);
        let in_b = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_reg, len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
    ap
}

/// Pre-hoists the array input's unique flat-vector header before a guarded `FusedElse(Set)` prefix.
pub(crate) fn pre_chain_fused_set_input<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    fwd_vals: &[SsaVal],
    nid: NodeId,
    out_vid: Option<ValueId>,
) {
    let Some(ins) = fl
        .mctx
        .zir
        .node_inputs(nid)
        .filter(|_| can_chain_flat_out(fl, out_vid, true))
    else {
        return;
    };
    let (Some(&arr_vid), Some(&val_vid)) = (ins.first(), ins.get(2)) else {
        return;
    };
    if fl.mctx.ext.hoisted_mut_flat_vecs.get(arr_vid).is_some() {
        return;
    }
    let mut arr_sv = fl.val(arr_vid);
    if let Some(reg) = fl.mctx.zir.regions.get(body) {
        for (i, &p) in reg.params.iter().enumerate() {
            if p == arr_vid
                && let Some(&sv) = fwd_vals.get(i)
            {
                arr_sv = sv;
                break;
            }
        }
    }
    if matches!(arr_sv, SsaVal::Unit) {
        return;
    }
    let is_f64 = fl.mctx.opt.repr(val_vid) == ValRepr::UnboxedF64
        || fl
            .mctx
            .zir
            .edge_fact(val_vid)
            .is_some_and(|f| matches!(f.ty, ZirType::F64));
    let exp = if is_f64 {
        ObjTag::FlatF64
    } else {
        ObjTag::FlatI64
    };
    let (at, ap) = box_to_word(&mut fl.builder, arr_sv);
    let (mh, _) = emit_chain_header_guard(&mut fl.builder, at, ap, exp);
    fl.mctx.ext.hoisted_mut_flat_vecs.insert_scoped(arr_vid, mh);
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeRcOps, ParamSpec, RegionKind,
        RegionRcPlan,
    };

    #[test]
    fn else_handlers_non_mutating_rejects_mutations_dups_and_calls() {
        let mut mb = ModuleBuilder::new();
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let unk = EdgeFact::unknown();
        let pspec = [ParamSpec {
            name: None,
            fact: unk.clone(),
        }];
        let (f0, r_main, ps) = mb
            .begin_function(it.intern("f0"), &pspec, true, sp)
            .unwrap();
        let (r_ok, _) = mb.create_region(RegionKind::ElseHandler, &[]).unwrap();
        let (n_c, v_c) = mb
            .emit_const(r_ok, ConstVal::Int(1.into()), unk.clone(), sp)
            .unwrap();
        mb.set_region_results(r_ok, &[v_c]).unwrap();

        let (r_mut, _) = mb.create_region(RegionKind::ElseHandler, &[]).unwrap();
        let (_, v_set) = mb
            .emit_prim(r_mut, PrimOp::ArraySet, &[ps[0], v_c, v_c], unk.clone(), sp)
            .unwrap();
        mb.set_region_results(r_mut, &[v_set]).unwrap();

        let (r_call, _) = mb.create_region(RegionKind::ElseHandler, &[]).unwrap();
        let (_, call_outs) = mb
            .emit_apply(
                r_call,
                ApplyTarget::Direct(f0),
                &[ps[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        mb.set_region_results(r_call, &[call_outs[0]]).unwrap();

        let atom = it.intern("outOfBounds");
        let arm = |handler| [ElseArm { atom, handler }];
        let (n_e1, v_e1) = mb
            .emit_else_handle(
                r_main,
                r_ok,
                &arm(r_ok),
                None,
                &[ps[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        let (n_e2, _) = mb
            .emit_else_handle(
                r_main,
                r_ok,
                &arm(r_mut),
                None,
                &[ps[0]],
                std::slice::from_ref(&unk),
                sp,
            )
            .unwrap();
        let (n_e3, _) = mb
            .emit_else_handle(r_main, r_ok, &arm(r_call), None, &[ps[0]], &[unk], sp)
            .unwrap();
        mb.set_region_results(r_main, &[v_e1[0]]).unwrap();
        let zir = mb.finish();

        let arms_of = |nid: NodeId| {
            let NodeKind::ElseHandle { arms, .. } = zir.nodes.get(nid).unwrap().kind else {
                unreachable!()
            };
            arms
        };
        let mut rc = ModuleRcPlan::default();
        assert!(else_handlers_non_mutating(&zir, &rc, arms_of(n_e1), None));
        assert!(!else_handlers_non_mutating(&zir, &rc, arms_of(n_e2), None));
        assert!(!else_handlers_non_mutating(&zir, &rc, arms_of(n_e3), None));

        let rp = RegionRcPlan {
            region: r_ok,
            param_modes: vec![],
            node_order: vec![],
            entry_ops: vec![RcOp::Dup(ps[0])],
            exit_ops: vec![],
        };
        rc.regions.insert(r_ok, rp);
        assert!(!else_handlers_non_mutating(&zir, &rc, arms_of(n_e1), None));

        let mut np = NodeRcOps::default();
        np.post.push(RcOp::Dup(v_c));
        rc.node_ops.insert(n_c, np);
        assert!(region_has_dup(&rc, r_call, &[n_c], Some(v_c)));
    }

    #[test]
    fn hoisted_mut_flat_table_scoped_restore_prevents_branch_leak() {
        use crate::ssa_flat_mut_licm::HoistedMutFlatTable;
        let mk = |n: u32| HoistedMutFlat {
            pre_ptr: Value::from_u32(n),
            obj_tag: Value::from_u32(n + 1),
            len: Value::from_u32(n + 2),
            known_tag: Some(ObjTag::FlatI64),
            invariant_ok: None,
        };
        let (v0, v1) = (ValueId(0), ValueId(1));
        let (h_outer, h_b0, h_b1) = (mk(10), mk(20), mk(30));
        let mut tbl = HoistedMutFlatTable::default();
        tbl.insert_scoped(v0, h_outer);
        let mark = tbl.save_scope();
        tbl.insert_scoped(v0, h_b0);
        tbl.insert_scoped(v1, h_b1);
        assert_eq!(tbl.get(v0).map(|h| h.pre_ptr), Some(h_b0.pre_ptr));
        assert_eq!(tbl.get(v1).map(|h| h.pre_ptr), Some(h_b1.pre_ptr));
        tbl.restore_scope(mark);
        assert_eq!(tbl.get(v0).map(|h| h.pre_ptr), Some(h_outer.pre_ptr));
        assert!(tbl.get(v1).is_none());
        tbl.clear();
        assert!(tbl.get(v0).is_none());
    }
}

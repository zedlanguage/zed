//! Precision fresh-allocation, non-retaining borrow, `StackLocal` arity, and
//! `TryReuse` escape propagation classifiers for [`crate::memory_plan`].
//!
//! Enables fail-closed promotion of non-escaping `RecordMake`, `BytesBuf`
//! (`BytesMake`, `StrBytes`), small `TupleMake`, and `struct ... grammar`
//! decoded records / serialized byte buffers (`GrammarParse`, `GrammarSerialize`,
//! `GrammarParseRecover`) to [`crate::memory_plan::StaticPlacement::StackLocal`]
//! and [`crate::memory_plan::StaticPlacement::RegionArena`].

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::facts::ZirType;
use crate::ir::{NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};
use crate::memory_plan::StaticPlacement;
use crate::memory_plan_ops::is_fresh_alloc_prim;
use crate::prim_meta::value_may_be_atom;
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, RcOp};

/// Returns `true` iff `op` only projects or slices heap storage from operand `0`
/// (its remaining operands are numeric indices/lengths that are never retained).
#[must_use]
pub const fn prim_links_slot0_only(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArraySlice
            | PrimOp::BytesSlice
            | PrimOp::SeqSlice
            | PrimOp::StrSlice
            | PrimOp::ArrayGet
            | PrimOp::ArrayPop
            | PrimOp::TupleGet(_)
            | PrimOp::RecordGet(_)
            | PrimOp::AtomPayload
    )
}

/// Maximum `PrimOp::TupleMake` operand arity eligible for [`StaticPlacement::StackLocal`].
///
/// Larger non-escaping tuples stay `StaticCard::Unique` on `Heap` in Phase 1 so
/// [`crate::memory_plan_arena::plan_region_arenas`] promotes them to `RegionArena`
/// without unbounded stack-frame growth.
pub const MAX_STACK_LOCAL_TUPLE_ARITY: usize = 16;

/// Returns `true` iff `ty` is a `struct ... grammar` parse output (`Record` or
/// union of `Record` and failure `Atom` variants, never `Str` or `Unknown`).
#[must_use]
pub fn is_struct_grammar_output_ty(ty: &ZirType) -> bool {
    match ty {
        ZirType::Record(_) => true,
        ZirType::Union(arms) if !arms.is_empty() => {
            let mut has_record = false;
            for arm in arms {
                match arm {
                    ZirType::Record(_) => has_record = true,
                    ZirType::Atom(_) => {}
                    _ => return false,
                }
            }
            has_record
        }
        _ => false,
    }
}

/// Returns `true` iff `vid` carries a monomorphic [`ZirType::Record`] edge fact.
#[must_use]
pub fn is_record_only_ty(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.ty, ZirType::Record(_)))
}

/// Returns `true` iff no RC-managed operand in `ins` can carry a payload atom
/// that runtime `propagate_borrowed_atoms` could retain and pass through.
#[must_use]
pub fn inputs_cannot_propagate_rc_atom(module: &ZirModule, ins: &[ValueId]) -> bool {
    ins.iter()
        .all(|&iv| !value_needs_rc(module, iv) || !value_may_be_atom(module, iv))
}

/// Returns `true` iff output `0` of `(kind, ins, outs)` is guaranteed to produce
/// a fresh single-owner (`rc == 1`) heap allocation (or unboxed scalar/inline word)
/// whenever `outs[0]` requires RC.
#[must_use]
pub fn is_fresh_unique_node_output(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    match kind {
        NodeKind::Lambda { .. } => true,
        NodeKind::Prim(PrimOp::AtomWrap(_)) => !ins.is_empty(),
        NodeKind::Prim(PrimOp::BytesMake) => inputs_cannot_propagate_rc_atom(module, ins),
        NodeKind::Prim(PrimOp::StrBytes | PrimOp::StrFromBytes) => {
            ins.len() == 1 && inputs_cannot_propagate_rc_atom(module, ins)
        }
        NodeKind::Prim(PrimOp::GrammarParse) => {
            ins.len() == 3
                && outs
                    .first()
                    .and_then(|&ov| module.edge_fact(ov))
                    .is_some_and(|f| is_struct_grammar_output_ty(&f.ty))
        }
        NodeKind::Prim(PrimOp::GrammarSerialize) => {
            ins.len() == 3 && ins.get(2).is_some_and(|&v| is_record_only_ty(module, v))
        }
        NodeKind::Prim(PrimOp::GrammarParseRecover) => ins.len() == 4,
        NodeKind::Prim(op) => is_fresh_alloc_prim(op),
        _ => false,
    }
}

/// Returns `true` iff output `0` of `(kind, ins, outs)` is eligible for
/// [`StaticPlacement::StackLocal`] when non-escaping and locally consumed.
#[must_use]
pub fn is_stack_local_eligible_node(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    if matches!(kind, NodeKind::Prim(PrimOp::TupleMake)) && ins.len() > MAX_STACK_LOCAL_TUPLE_ARITY
    {
        return false;
    }
    is_fresh_unique_node_output(module, kind, ins, outs)
}

/// Returns `true` iff `vid` originates from a `RecordMake`, `BytesBuf` (`BytesMake` /
/// `StrBytes`), small `TupleMake`, or `struct ... grammar` node whose stack frame
/// slot in its defining region soundly bounds drops across child `Gamma` / `ElseHandle` arms.
#[must_use]
pub fn allows_branch_drop_stack_local(module: &ZirModule, vid: ValueId) -> bool {
    let Some(vdef) = module.values.get(vid) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin else {
        return false;
    };
    let Some(n) = module.nodes.get(node) else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let outs = module.node_outputs(node).unwrap_or(&[]);
    matches!(
        n.kind,
        NodeKind::Prim(
            PrimOp::RecordMake
                | PrimOp::BytesMake
                | PrimOp::StrBytes
                | PrimOp::TupleMake
                | PrimOp::GrammarParse
                | PrimOp::GrammarSerialize
                | PrimOp::GrammarParseRecover
        )
    ) && is_stack_local_eligible_node(module, n.kind, ins, outs)
}

/// Returns `true` iff a `Borrowed` input at `slot` of `(kind, ins, outs)` may be
/// retained (`inc_rc`) inside an output heap object during node execution.
#[must_use]
pub fn borrowed_slot_may_retain(
    module: &ZirModule,
    kind: NodeKind,
    slot: usize,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => false,
        NodeKind::Prim(op) => prim_borrowed_slot_may_retain(module, op, slot, ins, outs),
        _ => true,
    }
}

fn prim_borrowed_slot_may_retain(
    module: &ZirModule,
    op: PrimOp,
    slot: usize,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    if matches!(
        op,
        PrimOp::ArrayLen
            | PrimOp::ArrayGet
            | PrimOp::TupleGet(_)
            | PrimOp::RecordGet(_)
            | PrimOp::MapLen
            | PrimOp::MapGet
            | PrimOp::MapContains
            | PrimOp::SetLen
            | PrimOp::SetContains
            | PrimOp::BytesLen
            | PrimOp::BytesGet
            | PrimOp::StrLen
            | PrimOp::RangeLen
            | PrimOp::RangeContains
            | PrimOp::RangeGet
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
            | PrimOp::AtomTag
            | PrimOp::AtomPayload
            | PrimOp::GrammarParseRecover
    ) {
        return false;
    }
    let Some(&v) = ins.get(slot) else {
        return true;
    };
    match op {
        PrimOp::GrammarParse => {
            !(slot < 2
                || module
                    .edge_fact(v)
                    .is_some_and(|f| matches!(f.ty, ZirType::Bytes))
                || outs
                    .first()
                    .and_then(|&ov| module.edge_fact(ov))
                    .is_some_and(|f| is_struct_grammar_output_ty(&f.ty)))
        }
        PrimOp::GrammarSerialize => !(slot < 2 || (slot == 2 && is_record_only_ty(module, v))),
        PrimOp::StrByteLen
        | PrimOp::StrByteAt
        | PrimOp::StrCharAt
        | PrimOp::StrBytes
        | PrimOp::StrFromBytes
        | PrimOp::StrCodepoints
        | PrimOp::StrSplit
        | PrimOp::StrJoin
        | PrimOp::StrLower
        | PrimOp::StrUpper
        | PrimOp::StrTrim
        | PrimOp::StrNfc
        | PrimOp::StrNfd
        | PrimOp::StrNfkc
        | PrimOp::StrNfkd
        | PrimOp::ParFold
        | PrimOp::KeypathShard => value_may_be_atom(module, v),
        _ => true,
    }
}

/// Demotes any `StackLocal` placement on a `RcOp::TryReuse { from, target_node }`
/// source whenever `target_node`'s reused output does not remain `StackLocal` in
/// the exact same enclosing region (preventing in-place reused stack slots from escaping).
pub(crate) fn propagate_reuse_stack_disqualifications(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    placements: &mut [StaticPlacement],
    stack_local_count: &mut usize,
) {
    let mut pairs: Vec<(usize, NodeId)> = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        if let Some(nops) = rc.node(nid) {
            for &op in &nops.pre {
                if let RcOp::TryReuse { from, target_node } = op {
                    pairs.push((from.index(), target_node));
                }
            }
        }
    }
    if pairs.is_empty() {
        return;
    }
    loop {
        let mut changed = false;
        for &(from_idx, target_node) in &pairs {
            let Some(StaticPlacement::StackLocal { enclosing_region }) =
                placements.get(from_idx).copied()
            else {
                continue;
            };
            let target_ok = module
                .node_outputs(target_node)
                .and_then(|outs| outs.first())
                .and_then(|ov| placements.get(ov.index()).copied())
                == Some(StaticPlacement::StackLocal { enclosing_region });
            if !target_ok {
                placements[from_idx] = StaticPlacement::Heap;
                *stack_local_count = stack_local_count.saturating_sub(1);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::facts::EdgeFact;
    use crate::ir::{ConstVal, NodeKind as NK, PrimOp as P, RegionKind, ValueId};
    use crate::memory_plan::{MAX_STACK_LOCAL_TUPLE_ARITY as MAX_T, plan_static_memory};
    use crate::memory_plan_arena::plan_region_arenas;
    use crate::rc_model::RcOp;
    use crate::{ModuleBuilder, ParamSpec, ZirType as T, plan_module_rc};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;

    fn ok<T, E>(r: Result<T, E>) -> T {
        match r {
            Ok(v) => v,
            Err(_) => unreachable!(),
        }
    }

    #[test]
    fn classify_covers_hole_slot_theta_and_sliced_arena_promotion() {
        let (sp, mut it, ef) = (Span::synthetic(), Interner::new(), EdgeFact::typed);
        let fx = it.intern("x");
        let (if_, bf, byf) = (ef(T::Int), ef(T::Bool), ef(T::Bytes));
        let (rf, wf) = (
            ef(T::Record(vec![(fx, T::Int)])),
            ef(T::Tuple(vec![T::Bool; MAX_T + 1])),
        );
        let mut mb = ModuleBuilder::new();
        let (fid, r0, _) = ok(mb.begin_function(it.intern("cls_t"), &[], true, sp));
        mb.set_entry(fid);
        let (_, c0) = ok(mb.emit_const(r0, ConstVal::Int(Int::from(0)), if_.clone(), sp));
        let (_, c2) = ok(mb.emit_const(r0, ConstVal::Int(Int::from(2)), if_.clone(), sp));
        let (_, kf) = ok(mb.emit_const(r0, ConstVal::Bool(false), bf.clone(), sp));
        let (_, kx) = ok(mb.emit_const(r0, ConstVal::Atom(fx), ef(T::Atom(Some(fx))), sp));
        let (_, b0) = ok(mb.emit_prim(r0, P::BytesMake, &[c2, c2], byf.clone(), sp));
        let (tb, tps) = ok(mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(byf.clone())]));
        let (_, tl) = ok(mb.emit_prim(tb, P::BytesLen, &[tps[0]], if_.clone(), sp));
        let (_, bn) = ok(mb.emit_prim(tb, P::BytesMake, &[tl], byf.clone(), sp));
        ok(mb.set_region_results(tb, &[kf, bn]));
        let (_, tout) = ok(mb.emit_theta(r0, tb, &[b0], std::slice::from_ref(&byf), sp));
        let (_, ol) = ok(mb.emit_prim(r0, P::BytesLen, &[tout[0]], if_.clone(), sp));
        let (_, rb) = ok(mb.emit_prim(r0, P::BytesMake, &[c2, c2, c2], byf.clone(), sp));
        let (_, sb) = ok(mb.emit_prim(r0, P::BytesSlice, &[rb, c0, c2], byf, sp));
        let (_, sl) = ok(mb.emit_prim(r0, P::BytesLen, &[sb], if_.clone(), sp));
        let (_, hl) = ok(mb.emit_prim(r0, P::BoxAllocZeroed, &[c2, c0], rf.clone(), sp));
        let (_, rc_v) = ok(mb.emit_prim(r0, P::RecordMake, &[kx, sl], rf, sp));
        let _ = ok(mb.emit_prim(r0, P::WriteHoleSlot, &[hl, c0, rc_v], if_.clone(), sp));
        let (_, wt) = ok(mb.emit_prim(r0, P::TupleMake, &[kf; MAX_T + 1], wf, sp));
        let _ = ok(mb.emit_prim(r0, P::TupleGet(0), &[wt], bf, sp));
        let (_, res) = ok(mb.emit_prim(r0, P::Add, &[ol, sl], if_, sp));
        ok(mb.set_region_results(r0, &[res]));
        let m = mb.finish();
        let rc = ok(plan_module_rc(&m));
        let mut plan = ok(plan_static_memory(&m, &rc));
        assert!(!plan.placement(b0).is_stack_local());
        assert!(plan.placement(tout[0]).is_stack_local());
        let arena = plan_region_arenas(&m, &rc, &mut plan);
        assert!(arena.promoted_values >= 2);
        assert!(plan.placement(rb).is_region_arena());
        assert!(plan.placement(wt).is_region_arena());
    }

    #[test]
    fn classify_grammar_borrow_and_arena_edges() {
        let (sp, mut it, ef) = (Span::synthetic(), Interner::new(), EdgeFact::typed);
        let fx = it.intern("x");
        let (rt, at) = (T::Record(vec![(fx, T::Int)]), T::Atom(Some(fx)));
        assert!(is_struct_grammar_output_ty(&rt));
        assert!(is_struct_grammar_output_ty(&T::Union(vec![
            rt.clone(),
            at.clone()
        ])));
        assert!(!is_struct_grammar_output_ty(&T::Union(vec![
            rt.clone(),
            T::Str
        ])));
        assert!(!is_struct_grammar_output_ty(&T::Union(vec![])));
        assert!(!is_struct_grammar_output_ty(&T::Str));
        let (if_, sf, bf, rf) = (ef(T::Int), ef(T::Str), ef(T::Bytes), ef(rt));
        let mut mb = ModuleBuilder::new();
        let (fid, r0, rps) =
            ok(mb.begin_function(it.intern("cg"), &[ParamSpec::new(sf.clone())], true, sp));
        mb.set_entry(fid);
        let (_, lp) = ok(mb.emit_load_param(r0, 0, sf, sp));
        let (_, c0) = ok(mb.emit_const(r0, ConstVal::Int(Int::from(0)), if_.clone(), sp));
        let (_, kx) = ok(mb.emit_const(r0, ConstVal::Atom(fx), ef(at), sp));
        let (_, sb) = ok(mb.emit_prim(r0, P::StrBytes, &[lp], bf.clone(), sp));
        let (_, gp) = ok(mb.emit_prim(r0, P::GrammarParse, &[c0, c0, sb], rf.clone(), sp));
        let (_, gs) = ok(mb.emit_prim(r0, P::GrammarSerialize, &[c0, c0, gp], bf, sp));
        let (_, gr) = ok(mb.emit_prim(r0, P::GrammarParseRecover, &[c0, c0, gs, c0], rf, sp));
        let (_, aw) = ok(mb.emit_prim(r0, P::AtomWrap(fx), &[c0], if_, sp));
        let _ = ok(mb.emit_return(r0, &[aw], sp));
        ok(mb.set_region_results(r0, &[aw]));
        let m = mb.finish();
        assert!(is_record_only_ty(&m, gp));
        assert!(!is_record_only_ty(&m, c0));
        for (op, ins, out) in [
            (P::AtomWrap(fx), &[c0][..], aw),
            (P::StrBytes, &[lp], sb),
            (P::GrammarParse, &[c0, c0, sb], gp),
            (P::GrammarSerialize, &[c0, c0, gp], gs),
            (P::GrammarParseRecover, &[c0, c0, gs, c0], gr),
        ] {
            assert!(is_fresh_unique_node_output(&m, NK::Prim(op), ins, &[out]));
        }
        assert!(!allows_branch_drop_stack_local(&m, ValueId(9999)));
        assert!(!allows_branch_drop_stack_local(&m, rps[0]));
        assert!(allows_branch_drop_stack_local(&m, gp));
        assert!(!borrowed_slot_may_retain(&m, NK::Return, 0, &[aw], &[]));
        assert!(borrowed_slot_may_retain(
            &m,
            NK::Prim(P::StrByteLen),
            9,
            &[lp],
            &[]
        ));
        assert!(!borrowed_slot_may_retain(
            &m,
            NK::Prim(P::GrammarParse),
            2,
            &[c0, c0, sb],
            &[gp]
        ));
        assert!(!borrowed_slot_may_retain(
            &m,
            NK::Prim(P::GrammarParse),
            2,
            &[c0, c0, lp],
            &[gp]
        ));
        assert!(!borrowed_slot_may_retain(
            &m,
            NK::Prim(P::GrammarSerialize),
            2,
            &[c0, c0, gp],
            &[gs]
        ));
        assert!(borrowed_slot_may_retain(
            &m,
            NK::Prim(P::StrByteLen),
            0,
            &[kx],
            &[]
        ));
        let mut rc = ok(plan_module_rc(&m));
        let mut plan = ok(plan_static_memory(&m, &rc));
        let tn = match m.nodes.iter_enumerated().next() {
            Some((n, _)) => n,
            None => unreachable!(),
        };
        if let Some(reg) = rc.regions.get_mut(r0) {
            reg.exit_ops.push(RcOp::Restitute {
                value: sb,
                source_node: tn,
                tag: fx,
            });
            reg.exit_ops.push(RcOp::DismantleTake {
                agg: sb,
                dst: gp,
                field_index: 0,
                slot_mask: 1,
            });
        }
        let _ = plan_region_arenas(&m, &rc, &mut plan);
    }
}

//! Dead root-predicate elision for collapsed RVSDG `Gamma` switch chains (`Wave O11`).
//!
//! When `match_gen::try_emit_gamma_switch_chain` collapses a right-nested `Gamma`
//! decision chain into a `br_table` or `.rodata` LUT, the first arm's selector
//! predicate (e.g. `ch == 97`) is no longer consumed by the `Gamma`. Skipping
//! pure, RC-free, single-consumer root predicate nodes before lowering prevents
//! dead side-effecting `zed_jit_prim_binary` calls from remaining in the hot block.

use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ModuleRcPlan, NodeId, NodeKind, RcOp, RegionId, RegionRcPlan, ValueId, ZirModule};

use crate::abi_map::ValRepr;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::LowerModuleCtx;

use super::{
    ScrutineeSource, SwitchAnalysisCtx, SwitchKind, collect_switch_chain_with,
    pred_vals_confined_to_region,
};

/// Returns the set of pure, RC-free root-predicate nodes inside `rid` whose
/// outputs are exclusively consumed by a `Gamma` node that will collapse into a
/// switch / `.rodata` LUT.
#[must_use]
pub(crate) fn collect_region_switch_skip_nodes<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    node_order: &[NodeId],
) -> FastHashSet<NodeId> {
    let (zir, rc, opt, val_uses) = (mctx.zir, mctx.rc, mctx.opt, mctx.val_uses.as_slice());
    let mut skip: FastHashSet<NodeId> = FastHashSet::default();
    if mctx.ct_rc_scopes.is_cryptosafe_switch(rid) {
        return skip;
    }
    let empty_map = crate::ssa_lower::FuncValMap::default();
    let actx = SwitchAnalysisCtx {
        zir,
        rc,
        opt,
        val_uses,
        val_map: &empty_map,
        ct_scopes: Some(&mctx.ct_rc_scopes),
    };
    for &nid in node_order {
        let gopt = opt.node(nid);
        if gopt.is_dead || gopt.static_gamma_branch.is_some() {
            continue;
        }
        let Some(NodeKind::Gamma { branches }) = zir.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let brs = zir.gamma_branches(branches).unwrap_or(&[]);
        let inputs = zir.node_inputs(nid).unwrap_or(&[]);
        let outputs = zir.node_outputs(nid).unwrap_or(&[]);
        if brs.len() != 2 || inputs.is_empty() {
            continue;
        }
        let Some(plan) = collect_switch_chain_with(
            &actx,
            inputs[0],
            &inputs[1..],
            brs[0],
            brs[1],
            outputs.len(),
            |scrut, kind| scrut_compatible_by_repr(opt, scrut, kind),
        ) else {
            continue;
        };
        let pred_vec: Vec<NodeId> = plan.root_pred_nodes.iter().copied().collect();
        if pred_vec.is_empty()
            || !pred_vals_confined_to_region(&actx, rid, &pred_vec, nid)
            || !pred_nodes_rc_free(zir, rc, &pred_vec)
        {
            continue;
        }
        skip.extend(pred_vec);
    }
    skip
}

fn scrut_compatible_by_repr(opt: &ModuleOptPlan, scrut: ScrutineeSource, kind: SwitchKind) -> bool {
    match scrut {
        ScrutineeSource::Value(vid) => matches!(
            (kind, opt.repr(vid)),
            (SwitchKind::Int, ValRepr::UnboxedI64 | ValRepr::BoxedWord)
                | (SwitchKind::Atom, ValRepr::UnboxedAtom | ValRepr::BoxedWord)
        ),
        ScrutineeSource::RecordField(_, _) | ScrutineeSource::TupleElem(_, _) => true,
    }
}

fn pred_nodes_rc_free(zir: &ZirModule, rc: &ModuleRcPlan, pred_nodes: &[NodeId]) -> bool {
    pred_nodes.iter().all(|&nid| {
        zir.nodes
            .get(nid)
            .is_some_and(|n| matches!(n.kind, NodeKind::Prim(_) | NodeKind::Const(_)))
            && rc
                .node(nid)
                .is_none_or(|ops| ops.pre.is_empty() && ops.post.is_empty())
    })
}

pub(super) fn bind_else_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) -> bool {
    let Some(reg) = zir.regions.get(rid) else {
        return false;
    };
    if reg.params.len() != fwd.len() {
        return false;
    }
    for (&p, &f) in reg.params.iter().zip(fwd) {
        let outer = aliases.get(&f).copied().unwrap_or(f);
        aliases.insert(p, outer);
    }
    true
}

pub(super) fn append_else_alias_pairs(
    zir: &ZirModule,
    rid: RegionId,
    aliases: &FastHashMap<ValueId, ValueId>,
    out: &mut Vec<(ValueId, ValueId)>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for &p in &reg.params {
            if let Some(&outer) = aliases.get(&p) {
                out.push((p, outer));
            }
        }
    }
}

pub(super) fn resolve_forwarded_inputs(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<Vec<ValueId>> {
    let mut out = Vec::with_capacity(fwd.len());
    for &f in fwd {
        if let Some(&outer) = aliases.get(&f) {
            out.push(outer);
        } else if zir.values.get(f).is_some_and(|v| v.region != rid) {
            out.push(f);
        } else {
            return None;
        }
    }
    Some(out)
}

pub(super) fn remap_outer_rc_op(
    zir: &ZirModule,
    rid: RegionId,
    op: RcOp,
    g_out: &[ValueId],
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<Option<RcOp>> {
    match op {
        RcOp::Dup(vid) | RcOp::Drop(vid) if !g_out.contains(&vid) => {
            if let Some(&outer) = aliases.get(&vid) {
                let mapped = if matches!(op, RcOp::Dup(_)) {
                    RcOp::Dup(outer)
                } else {
                    RcOp::Drop(outer)
                };
                Some(Some(mapped))
            } else if zir.values.get(vid).is_some_and(|v| v.region != rid) {
                Some(Some(op))
            } else {
                Some(None)
            }
        }
        _ => None,
    }
}

pub(super) fn collect_else_region_rc(
    ctx: &SwitchAnalysisCtx<'_>,
    rid: RegionId,
    rplan: &RegionRcPlan,
    pred_slice: &[NodeId],
    gamma_nid: NodeId,
    g_out: &[ValueId],
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<(Vec<RcOp>, Vec<RcOp>)> {
    let zir = ctx.zir;
    let (mut pre, mut suf) = (Vec::new(), Vec::new());
    let mut ok = true;

    let mut push_outer = |ops: &[RcOp], dst: &mut Vec<RcOp>| {
        for &op in ops {
            match remap_outer_rc_op(zir, rid, op, g_out, aliases) {
                Some(Some(mapped)) => dst.push(mapped),
                Some(None) => {}
                None => ok = false,
            }
        }
    };

    push_outer(&rplan.entry_ops, &mut pre);
    for nops in pred_slice.iter().filter_map(|&nid| ctx.rc.node(nid)) {
        push_outer(&nops.pre, &mut pre);
        push_outer(&nops.post, &mut pre);
    }
    let (g_pre, g_post) = ctx
        .rc
        .node(gamma_nid)
        .map_or((&[][..], &[][..]), |n| (&n.pre[..], &n.post[..]));
    push_outer(g_pre, &mut pre);
    push_outer(g_post, &mut suf);
    push_outer(&rplan.exit_ops, &mut suf);
    ok.then_some((pre, suf))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::{BytePos, FileId, Span};
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    #[test]
    fn alias_and_rc_remap_helpers_cover_edge_branches() {
        let mut interner = Interner::new();
        let mut mb = ModuleBuilder::new();
        let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
        let int_f = EdgeFact::typed(ZirType::Int);
        let (_, root, ps) = mb
            .begin_function(
                interner.intern("f"),
                &[ParamSpec::new(int_f.clone())],
                false,
                sp,
            )
            .expect("begin fn");
        let (er, er_ps) = mb
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("else reg");
        let (_, loc_v) = mb
            .emit_const(er, ConstVal::Int(Int::from(1)), int_f, sp)
            .expect("const");
        mb.set_region_results(er, &[loc_v]).expect("er res");
        mb.set_region_results(root, &[ps[0]]).expect("root res");
        let zir = mb.finish();

        let mut aliases = FastHashMap::default();
        assert!(!bind_else_aliases(&zir, RegionId(99), &[], &mut aliases));
        assert!(!bind_else_aliases(&zir, er, &[], &mut aliases));
        assert!(bind_else_aliases(&zir, er, &[ps[0]], &mut aliases));
        assert_eq!(aliases.get(&er_ps[0]), Some(&ps[0]));

        assert_eq!(
            resolve_forwarded_inputs(&zir, er, &[er_ps[0], ps[0]], &aliases),
            Some(vec![ps[0], ps[0]])
        );
        assert_eq!(resolve_forwarded_inputs(&zir, er, &[loc_v], &aliases), None);

        assert_eq!(
            remap_outer_rc_op(&zir, er, RcOp::Dup(er_ps[0]), &[], &aliases),
            Some(Some(RcOp::Dup(ps[0])))
        );
        assert_eq!(
            remap_outer_rc_op(&zir, er, RcOp::Drop(er_ps[0]), &[], &aliases),
            Some(Some(RcOp::Drop(ps[0])))
        );
        assert_eq!(
            remap_outer_rc_op(&zir, er, RcOp::Dup(ps[0]), &[], &aliases),
            Some(Some(RcOp::Dup(ps[0])))
        );
        assert_eq!(
            remap_outer_rc_op(&zir, er, RcOp::Drop(loc_v), &[], &aliases),
            Some(None)
        );
        assert_eq!(
            remap_outer_rc_op(&zir, er, RcOp::Dup(ps[0]), &[ps[0]], &aliases),
            None
        );
    }
}

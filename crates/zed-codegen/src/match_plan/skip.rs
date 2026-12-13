//! Dead root-predicate elision for collapsed RVSDG `Gamma` switch chains (`Wave O11`).
//!
//! When `match_gen::try_emit_gamma_switch_chain` collapses a right-nested `Gamma`
//! decision chain into a `br_table` or `.rodata` LUT, the first arm's selector
//! predicate (e.g. `ch == 97`) is no longer consumed by the `Gamma`. Skipping
//! pure, RC-free, single-consumer root predicate nodes before lowering prevents
//! dead side-effecting `zed_jit_prim_binary` calls from remaining in the hot block.

use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_zir::{ModuleRcPlan, NodeId, NodeKind, RegionId, ZirModule};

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
    let empty_map = crate::ssa_lower::FuncValMap::with_len(zir.values.len());
    let actx = SwitchAnalysisCtx {
        zir,
        rc,
        opt,
        val_uses,
        val_map: &empty_map,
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
        if brs.len() != 2 || inputs.len() != 1 {
            continue;
        }
        let Some(plan) = collect_switch_chain_with(
            &actx,
            inputs[0],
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

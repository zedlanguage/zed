//! Dead closure-parameter pruning for monomorphically specialized private
//! higher-order helpers in [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_zir::{FuncId, NodeKind, RegionId, ValueId, ZirModule};

use crate::closure_defunc::clone::push_value_pool;
use crate::closure_defunc::plan::HelperSpecPlan;
use crate::closure_defunc::prune::reindex_region_params;

/// Prunes unused `Function`-typed parameters from specialized private helpers
/// and their direct call sites so dead call-site `Lambda`s can be eliminated.
pub(crate) fn prune_helper_unused_fn_params(
    module: &mut ZirModule,
    helper_specs: &BTreeMap<FuncId, HelperSpecPlan>,
    uses: &[u32],
) -> bool {
    let mut changed = false;
    for hplan in helper_specs.values() {
        let Some(body_params) = module.regions.get(hplan.body_rid).map(|r| r.params.clone()) else {
            continue;
        };
        if region_has_load_param(module, hplan.body_rid) {
            continue;
        }
        let mut keep_mask = Vec::with_capacity(body_params.len());
        let mut pruned = false;
        for &pvid in &body_params {
            let is_fn_ty = module
                .edge_fact(pvid)
                .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
            if is_fn_ty && uses.get(pvid.index()).copied().unwrap_or(1) == 0 {
                keep_mask.push(false);
                pruned = true;
            } else {
                keep_mask.push(true);
            }
        }
        if !pruned {
            continue;
        }
        let keep_params: Vec<ValueId> = body_params
            .iter()
            .enumerate()
            .filter_map(|(i, &p)| keep_mask[i].then_some(p))
            .collect();
        let _ = module
            .regions
            .get_mut(hplan.body_rid)
            .map(|r| r.params = keep_params);
        reindex_region_params(module, hplan.body_rid);
        for site in &hplan.call_sites {
            let old_in = module.node_inputs(site.apply_nid).unwrap_or(&[]).to_vec();
            let keep_in: Vec<ValueId> = old_in
                .iter()
                .enumerate()
                .filter_map(|(i, &v)| keep_mask.get(i).copied().unwrap_or(true).then_some(v))
                .collect();
            let in_span = push_value_pool(module, &keep_in);
            let _ = module
                .nodes
                .get_mut(site.apply_nid)
                .map(|n| n.inputs = in_span);
        }
        changed = true;
    }
    changed
}

fn region_has_load_param(module: &ZirModule, rid: RegionId) -> bool {
    module.regions.get(rid).is_some_and(|r| {
        r.nodes.iter().any(|&nid| {
            module
                .nodes
                .get(nid)
                .is_some_and(|n| matches!(n.kind, NodeKind::LoadParam { .. }))
        })
    })
}

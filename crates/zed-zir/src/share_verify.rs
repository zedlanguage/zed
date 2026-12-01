//! Independent `O(V + E)` soundness verifier for [`SharePlan`].
//!
//! Independently re-derives region boundaries, Tarjan call-graph SCCs, and
//! required promotion sites, then checks that no `Local` value flows unpromoted
//! into any `MaybeShared` sink, shared container, shared closure, parallel
//! region/node/function, or inter-thread port, and verifies function summaries
//! and the BLAKE3 plan digest.

use zed_ds::Id;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::share::{ShareError, ShareMode, SharePlan, ShareRoots};
use crate::share_graph::{RegionShareMeta, build_region_share_meta, crosses_parallel_boundary};
use crate::share_promote::collect_required_promote_sites;
use crate::validate::validate_module;

/// Independently verifies every soundness invariant of `plan` for `module` and `roots`.
pub fn verify_share_plan(
    module: &ZirModule,
    roots: &ShareRoots,
    plan: &SharePlan,
) -> Result<(), ShareError> {
    validate_module(module)?;
    roots.validate(module)?;
    check_plan_sizes(module, plan)?;

    let meta = build_region_share_meta(module, roots);
    let deepest_shared_lambdas =
        meta.compute_deepest_shared_lambdas(|v| plan.value_mode(v).is_shared());
    let ctx = VerifyCtx {
        module,
        roots,
        plan,
        meta: &meta,
        deepest_shared_lambdas: &deepest_shared_lambdas,
    };

    ctx.verify_region_flags()?;
    ctx.verify_roots()?;
    ctx.verify_all_nodes()?;
    ctx.verify_region_results()?;
    ctx.verify_func_summaries()?;
    ctx.verify_promote_sites()?;

    let expected = plan.compute_digest();
    if plan.digest != expected {
        return Err(ShareError::DigestMismatch {
            expected,
            found: plan.digest,
        });
    }
    Ok(())
}

fn check_plan_sizes(module: &ZirModule, plan: &SharePlan) -> Result<(), ShareError> {
    if plan.value_modes.len() != module.values.len() {
        return Err(ShareError::PlanSizeMismatch {
            table: "value_modes",
            expected: module.values.len(),
            got: plan.value_modes.len(),
        });
    }
    if plan.func_summaries.len() != module.funcs.len() {
        return Err(ShareError::PlanSizeMismatch {
            table: "func_summaries",
            expected: module.funcs.len(),
            got: plan.func_summaries.len(),
        });
    }
    if plan.region_parallel.len() != module.regions.len() {
        return Err(ShareError::PlanSizeMismatch {
            table: "region_parallel",
            expected: module.regions.len(),
            got: plan.region_parallel.len(),
        });
    }
    Ok(())
}

pub(crate) struct VerifyCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) roots: &'a ShareRoots,
    pub(crate) plan: &'a SharePlan,
    pub(crate) meta: &'a RegionShareMeta,
    pub(crate) deepest_shared_lambdas: &'a [Option<(u32, NodeId, ValueId)>],
}

impl VerifyCtx<'_> {
    #[inline]
    pub(crate) fn mode(&self, v: ValueId) -> ShareMode {
        self.plan.value_mode(v)
    }

    pub(crate) fn require_shared(
        &self,
        region: RegionId,
        node: Option<NodeId>,
        value: ValueId,
        reason: &'static str,
    ) -> Result<(), ShareError> {
        if self.mode(value).is_local() {
            return Err(ShareError::UnpromotedEscape {
                region,
                node,
                value,
                reason,
            });
        }
        Ok(())
    }

    pub(crate) fn require_ctrl_eq(
        &self,
        node: NodeId,
        region: RegionId,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Result<(), ShareError> {
        if self.mode(lhs) != self.mode(rhs) {
            return Err(ShareError::ControlFlowShareMismatch {
                node,
                region,
                lhs,
                rhs,
            });
        }
        Ok(())
    }

    fn verify_region_flags(&self) -> Result<(), ShareError> {
        for (rid, _) in self.module.regions.iter_enumerated() {
            let expected = self.meta.region_parallel[rid.index()];
            let got = self.plan.is_region_parallel(rid);
            if got != expected {
                return Err(ShareError::RegionParallelMismatch {
                    region: rid,
                    expected,
                    got,
                });
            }
        }
        Ok(())
    }

    fn verify_roots(&self) -> Result<(), ShareError> {
        for &v in &self.roots.shared_values {
            let rid = self.module.values.get(v).map_or(RegionId(0), |d| d.region);
            self.require_shared(rid, None, v, "explicit shared_values root")?;
        }
        for (fid, func) in self.module.funcs.iter_enumerated() {
            if self.meta.func_is_parallel_entry[fid.index()] {
                self.verify_region_boundary_shared(func.body, "parallel entrypoint function")?;
            }
        }
        for &rid in &self.roots.parallel_regions {
            self.verify_region_boundary_shared(rid, "parallel_regions boundary")?;
        }
        for &nid in &self.roots.parallel_nodes {
            let rid = self.module.nodes.get(nid).map_or(RegionId(0), |n| n.region);
            for &v in self.module.node_inputs(nid).unwrap_or(&[]) {
                self.require_shared(rid, Some(nid), v, "parallel_nodes input")?;
            }
            for &v in self.module.node_outputs(nid).unwrap_or(&[]) {
                self.require_shared(rid, Some(nid), v, "parallel_nodes output")?;
            }
        }
        Ok(())
    }

    fn verify_region_boundary_shared(
        &self,
        rid: RegionId,
        reason: &'static str,
    ) -> Result<(), ShareError> {
        if let Some(region) = self.module.regions.get(rid) {
            for &p in &region.params {
                self.require_shared(rid, None, p, reason)?;
            }
            for &r in &region.results {
                self.require_shared(rid, None, r, reason)?;
            }
        }
        Ok(())
    }

    fn verify_all_nodes(&self) -> Result<(), ShareError> {
        for (nid, node) in self.module.nodes.iter_enumerated() {
            let rid = node.region;
            let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
            let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
            if !matches!(node.kind, NodeKind::Return) {
                for &inp in inputs {
                    self.verify_outer_ref(rid, Some(nid), inp)?;
                }
            }
            self.verify_node(nid, rid, node.kind, inputs, outputs)?;
        }
        Ok(())
    }

    fn verify_region_results(&self) -> Result<(), ShareError> {
        for (rid, region) in self.module.regions.iter_enumerated() {
            for &res in &region.results {
                self.verify_outer_ref(rid, None, res)?;
            }
        }
        Ok(())
    }

    fn verify_outer_ref(
        &self,
        rid: RegionId,
        nid: Option<NodeId>,
        val: ValueId,
    ) -> Result<(), ShareError> {
        if crosses_parallel_boundary(self.module, self.meta, rid, val) {
            self.require_shared(rid, nid, val, "outer value crossing parallel boundary")?;
        }
        if let Some((lam_nid, lam_val)) = self.meta.deepest_shared_crossed_lambda(
            self.module,
            self.deepest_shared_lambdas,
            rid,
            val,
        ) && self.mode(val).is_local()
        {
            return Err(ShareError::ClosureShareMismatch {
                node: lam_nid,
                lhs: lam_val,
                rhs: val,
                reason: "shared lambda references Local outer value",
            });
        }
        Ok(())
    }

    fn verify_func_summaries(&self) -> Result<(), ShareError> {
        for (fid, func) in self.module.funcs.iter_enumerated() {
            let Some(sum) = self.plan.func_summary(fid) else {
                return Err(ShareError::FuncSummaryMismatch {
                    func: fid,
                    reason: "missing function summary entry",
                });
            };
            let Some(breg) = self.module.regions.get(func.body) else {
                continue;
            };
            let expect_params: Vec<ShareMode> = breg.params.iter().map(|&v| self.mode(v)).collect();
            let expect_results: Vec<ShareMode> =
                breg.results.iter().map(|&v| self.mode(v)).collect();
            if sum.param_modes != expect_params {
                return Err(ShareError::FuncSummaryMismatch {
                    func: fid,
                    reason: "param_modes disagrees with function body params",
                });
            }
            if sum.result_modes != expect_results {
                return Err(ShareError::FuncSummaryMismatch {
                    func: fid,
                    reason: "result_modes disagrees with function body results",
                });
            }
            if sum.may_run_in_parallel != self.meta.func_parallel[fid.index()] {
                return Err(ShareError::FuncSummaryMismatch {
                    func: fid,
                    reason: "may_run_in_parallel disagrees with call-graph reachability",
                });
            }
            if sum.call_scc != self.meta.func_scc[fid.index()] {
                return Err(ShareError::FuncSummaryMismatch {
                    func: fid,
                    reason: "call_scc disagrees with Tarjan SCC index",
                });
            }
        }
        Ok(())
    }

    fn verify_promote_sites(&self) -> Result<(), ShareError> {
        for pair in self.plan.promote_to_atomic.windows(2) {
            if pair[0] >= pair[1] {
                return Err(ShareError::InvalidPromoteSite {
                    site: pair[1],
                    reason: "promote_to_atomic must be strictly sorted and deduplicated",
                });
            }
        }
        for &site in &self.plan.promote_to_atomic {
            if self.module.values.get(site.value).is_none() {
                return Err(ShareError::InvalidPromoteSite {
                    site,
                    reason: "value out of bounds",
                });
            }
            if !value_needs_rc(self.module, site.value) {
                return Err(ShareError::InvalidPromoteSite {
                    site,
                    reason: "unboxed scalar value needs no atomic promotion",
                });
            }
            if self.mode(site.value).is_local() {
                return Err(ShareError::InvalidPromoteSite {
                    site,
                    reason: "promoted value is still marked Local",
                });
            }
        }
        let modes: Vec<ShareMode> = self
            .module
            .values
            .iter_enumerated()
            .map(|(v, _)| self.mode(v))
            .collect();
        let required = collect_required_promote_sites(self.module, self.roots, self.meta, &modes);
        for req in &required {
            if self.plan.promote_to_atomic.binary_search(req).is_err() {
                return Err(ShareError::MissingPromoteSite { site: *req });
            }
        }
        if self.plan.promote_to_atomic.len() != required.len() {
            for &site in &self.plan.promote_to_atomic {
                if required.binary_search(&site).is_err() {
                    return Err(ShareError::InvalidPromoteSite {
                        site,
                        reason: "unexpected promotion site not required by any share boundary",
                    });
                }
            }
        }
        Ok(())
    }
}

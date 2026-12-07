//! Exact `ParFork` and `DagSchedule` BTA value-dependency wiring helper for
//! [`super::reach_wire::ValueWireState`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{FuncId, IdSpan, NodeKind, ValueId};

use crate::bta::ValueBta;
use crate::bta::hints::{merge_opt_csum, zir_type_may_contain_closure};
use crate::bta::reach::RegionSubtreeSummary;
use crate::bta::reach_wire::ValueWireState;

impl RegionSubtreeSummary {
    pub(crate) const PURE: Self = Self {
        is_pure: true,
        effects: ValueBta::STATIC,
    };
    pub(crate) const IMPURE_DYNAMIC: Self = Self {
        is_pure: false,
        effects: ValueBta::DYNAMIC,
    };

    #[inline]
    pub(crate) const fn merge(self, other: Self) -> Self {
        let is_pure = self.is_pure && other.is_pure;
        let eff = self.effects.join(other.effects);
        let effects = if is_pure {
            eff
        } else {
            eff.join(ValueBta::DYNAMIC)
        };
        Self {
            is_pure,
            effects: effects.normalized(),
        }
    }
}

impl ValueWireState<'_> {
    pub(super) fn mark_closures_impure(&mut self, vids: &[ValueId], check_type: bool) {
        for &vid in vids {
            let needs = !check_type
                || self
                    .module
                    .edge_fact(vid)
                    .is_none_or(|ef| zir_type_may_contain_closure(&ef.ty));
            if needs {
                self.data.closure_seed[vid.index()] = merge_opt_csum(
                    self.data.closure_seed[vid.index()],
                    Some(RegionSubtreeSummary::IMPURE_DYNAMIC),
                );
            }
        }
    }

    pub(super) fn wire_direct_apply(
        &mut self,
        callee: FuncId,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let sum = self.funcs.get(callee.index()).copied().unwrap_or_default();
        let mut extra = ValueBta::at_stage(sum.min_stage);
        if !sum.is_pure_static_callable {
            extra = extra.join(ValueBta::DYNAMIC);
        }
        extra.is_untrusted |= sum.introduces_untrusted;
        extra.is_secret |= sum.introduces_secret;
        extra.is_hint |= sum.introduces_hint;
        let extra = extra.normalized();
        self.add_all_deps(ins, outs, work, mem);
        for &ov in outs {
            self.seed_if_unsettled(ov, extra);
        }
        self.mark_closures_impure(outs, true);
    }

    pub(super) fn wire_par_or_dag(
        &mut self,
        kind: NodeKind,
        span: IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
        work: &mut u64,
        mem: &mut usize,
    ) {
        let mut sub = RegionSubtreeSummary::PURE;
        for &r in self.module.gamma_branches(span).unwrap_or(&[]) {
            sub = sub.merge(self.rmeta.region_summary(r));
        }
        zed_zir::for_each_par_node_dataflow_edge(self.module, kind, ins, outs, |s, d| {
            self.add_dep(d, s, work, mem);
        });
        self.seed_impure_outputs(sub, outs);
    }
}

//! Exact `ParFork` and `DagSchedule` BTA value-dependency wiring helper for
//! [`super::reach_wire::ValueWireState`].

#![forbid(unsafe_code)]

use zed_zir::{IdSpan, NodeKind, ValueId};

use crate::bta::reach::RegionSubtreeSummary;
use crate::bta::reach_wire::ValueWireState;

impl ValueWireState<'_> {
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

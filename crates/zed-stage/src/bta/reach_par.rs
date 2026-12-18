//! Exact `ParFork` and `DagSchedule` BTA value-dependency wiring helper for
//! [`super::reach_wire::ValueWireState`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{FuncId, IdSpan, NodeKind, RegionId, ValueId};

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

    pub(super) fn is_gamma_invariant_fwd(
        &self,
        brs: &[RegionId],
        fwd_len: usize,
        out_slot: usize,
    ) -> bool {
        if brs.is_empty() || fwd_len == 0 {
            return false;
        }
        let mut common_slot: Option<usize> = None;
        for &br_rid in brs {
            let Some(reg) = self.module.regions.get(br_rid) else {
                return false;
            };
            let Some(&res) = reg.results.get(out_slot) else {
                return false;
            };
            let Some(pos) = reg.params.iter().take(fwd_len).position(|&p| p == res) else {
                return false;
            };
            if let Some(prev) = common_slot {
                if prev != pos {
                    return false;
                }
            } else {
                common_slot = Some(pos);
            }
        }
        common_slot.is_some()
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec,
        RegionKind, WorkQuantum, ZirType,
    };

    use crate::StageLevel;
    use crate::bta::{BtaConfig, BtaSeeds, analyze_bta};

    #[expect(clippy::panic, reason = "unit test helper for ZIR builder results")]
    fn ok<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        match r {
            Ok(v) => v,
            Err(e) => panic!("unexpected error: {e:?}"),
        }
    }

    #[test]
    fn bta_wires_par_fork_gamma_mismatch_and_settled_scrutinee() {
        let mut interner = Interner::new();
        let name = interner.intern("par_gamma_fn");
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let port = interner.intern("sys_clock");
        let st_f = EdgeFact::typed(ZirType::State(port));
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (_fid, body, params) = ok(b.begin_function(
            name,
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        ));
        let (_, c10) = ok(b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp));
        let (_, port_outs) = ok(b.emit_port_call(
            body,
            port,
            zed_zir::PortOp::Read,
            &[params[3]],
            &[int_f.clone(), st_f],
            sp,
        ));
        let (b0, p0) = ok(b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        ));
        ok(b.set_region_results(b0, &[p0[0]]));
        let (b1, p1) = ok(b.create_region(
            RegionKind::ParForkBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        ));
        ok(b.set_region_results(b1, &[p1[1]]));
        let q = WorkQuantum::default();
        let (_, pf_outs) = ok(b.emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[c10, params[1]],
                branches: &[b0, b1],
                branch_quanta: vec![q, q],
                out_facts: &[int_f.clone(), int_f.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        ));
        let (g0, gp0) = ok(b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        ));
        ok(b.set_region_results(g0, &[gp0[0], gp0[1], params[0]]));
        let (g1, gp1) = ok(b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        ));
        ok(b.set_region_results(g1, &[gp1[1], gp1[1], params[0]]));
        let (_, g_outs) = ok(b.emit_gamma(
            body,
            params[0],
            &[c10, pf_outs[0]],
            &[g0, g1],
            &[int_f.clone(), int_f, bool_f],
            sp,
        ));
        ok(b.set_region_results(body, &[g_outs[1]]));
        let module = b.finish();
        let mut seeds = BtaSeeds::default();
        seeds.settled_values.insert(port_outs[0], StageLevel(0));
        let bta = ok(analyze_bta(
            &module,
            &seeds,
            &interner,
            BtaConfig::default(),
        ));
        assert!(bta.is_static(pf_outs[0]));
        assert!(!bta.is_static(pf_outs[1]));
        assert!(bta.is_static(g_outs[1]));
        assert!(!bta.is_static(g_outs[2]));
    }
}

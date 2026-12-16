//! Iterative `O(V + E)` structural region-preservation verifier for non-SCC
//! functions during mutual tail-call SCC contification (`zed-opt::contify_scc`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{IdSpan, NodeKind, RegionId, ValueId, ZirModule};

use crate::contify_scc_check::ContifySccCheckError;

const BODY_CHANGED_REASON: &str = "non-SCC function body changed during contify-scc";

fn mismatch() -> ContifySccCheckError {
    ContifySccCheckError::TransitionMismatch {
        reason: BODY_CHANGED_REASON,
    }
}

/// Reusable `O(V)` scratch buffers shared across all non-SCC function checks in
/// one module so verification stays strictly linear in bytes and instructions.
pub(crate) struct RegionEquivScratch {
    val_map: Vec<(u32, ValueId)>,
    gen_stamp: u32,
    stack: Vec<(RegionId, RegionId)>,
}

impl RegionEquivScratch {
    pub(crate) fn new(value_count: usize) -> Self {
        Self {
            val_map: vec![(0, ValueId(0)); value_count],
            gen_stamp: 0,
            stack: Vec::new(),
        }
    }

    fn bind(&mut self, b: ValueId, a: ValueId) {
        if let Some(slot) = self.val_map.get_mut(b.index()) {
            *slot = (self.gen_stamp, a);
        }
    }

    fn matches(&self, b: ValueId, a: ValueId) -> bool {
        self.val_map
            .get(b.index())
            .is_some_and(|&(g, mapped)| g == self.gen_stamp && mapped == a)
    }
}

/// Verifies that `before_body` and `after_body` are structurally identical
/// up to arena re-indexing (`ValueId`, `RegionId`, `ConstId`), preserving every
/// opcode, constant payload, direct callee, SSA dataflow edge, and child region.
pub(crate) fn verify_region_equiv(
    before: &ZirModule,
    after: &ZirModule,
    before_body: RegionId,
    after_body: RegionId,
    scratch: &mut RegionEquivScratch,
) -> Result<(), ContifySccCheckError> {
    scratch.gen_stamp += 1;
    scratch.stack.clear();
    scratch.stack.push((before_body, after_body));

    while let Some((brid, arid)) = scratch.stack.pop() {
        let (breg, areg) = match (before.regions.get(brid), after.regions.get(arid)) {
            (Some(b), Some(a)) => (b, a),
            _ => return Err(mismatch()),
        };
        if breg.kind != areg.kind
            || breg.params.len() != areg.params.len()
            || breg.nodes.len() != areg.nodes.len()
            || breg.results.len() != areg.results.len()
        {
            return Err(mismatch());
        }
        for (&bp, &ap) in breg.params.iter().zip(areg.params.iter()) {
            scratch.bind(bp, ap);
        }
        for (&bnid, &anid) in breg.nodes.iter().zip(areg.nodes.iter()) {
            let (bn, an, bins, ains, bouts, aouts) = match (
                before.nodes.get(bnid),
                after.nodes.get(anid),
                before.node_inputs(bnid),
                after.node_inputs(anid),
                before.node_outputs(bnid),
                after.node_outputs(anid),
            ) {
                (Some(bn), Some(an), Some(bi), Some(ai), Some(bo), Some(ao)) => {
                    (bn, an, bi, ai, bo, ao)
                }
                _ => return Err(mismatch()),
            };
            if bins.len() != ains.len()
                || bouts.len() != aouts.len()
                || bins
                    .iter()
                    .zip(ains.iter())
                    .any(|(&bi, &ai)| !scratch.matches(bi, ai))
            {
                return Err(mismatch());
            }
            verify_node_kind(before, after, bn.kind, an.kind, &mut scratch.stack)?;
            for (&bo, &ao) in bouts.iter().zip(aouts.iter()) {
                scratch.bind(bo, ao);
            }
        }
        if breg
            .results
            .iter()
            .zip(areg.results.iter())
            .any(|(&br, &ar)| !scratch.matches(br, ar))
        {
            return Err(mismatch());
        }
    }
    Ok(())
}

fn push_region_slice_pairs(
    bs: Option<&[RegionId]>,
    as_: Option<&[RegionId]>,
    stack: &mut Vec<(RegionId, RegionId)>,
) -> Result<(), ContifySccCheckError> {
    let (Some(b), Some(a)) = (bs, as_) else {
        return Err(mismatch());
    };
    if b.len() != a.len() {
        return Err(mismatch());
    }
    stack.extend(b.iter().copied().zip(a.iter().copied()));
    Ok(())
}

fn verify_else_handle(
    before: &ZirModule,
    after: &ZirModule,
    b_parts: (RegionId, IdSpan, Option<RegionId>),
    a_parts: (RegionId, IdSpan, Option<RegionId>),
    stack: &mut Vec<(RegionId, RegionId)>,
) -> Result<(), ContifySccCheckError> {
    let (bb, ba, bd) = b_parts;
    let (ab, aa, ad) = a_parts;
    stack.push((bb, ab));
    let (Some(bs), Some(as_)) = (before.else_arms(ba), after.else_arms(aa)) else {
        return Err(mismatch());
    };
    if bs.len() != as_.len() || bd.is_some() != ad.is_some() {
        return Err(mismatch());
    }
    for (x, y) in bs.iter().zip(as_.iter()) {
        if x.atom != y.atom {
            return Err(mismatch());
        }
        stack.push((x.handler, y.handler));
    }
    if let (Some(bd_r), Some(ad_r)) = (bd, ad) {
        stack.push((bd_r, ad_r));
    }
    Ok(())
}

fn par_branches(bk: NodeKind, ak: NodeKind) -> Option<(zed_zir::IdSpan, zed_zir::IdSpan)> {
    use NodeKind::{DagSchedule as Ds, ParBool as Pb, ParFork as Pf};
    match (bk, ak) {
        (
            Pb {
                op: bo,
                full_scan: bf,
                branches: bb,
            },
            Pb {
                op: ao,
                full_scan: af,
                branches: ab,
            },
        ) if bo == ao && bf == af => Some((bb, ab)),
        (
            Pf {
                join_mode: bj,
                fork_mode: bf,
                spec_arm_mask: bm,
                branches: bb,
            },
            Pf {
                join_mode: aj,
                fork_mode: af,
                spec_arm_mask: am,
                branches: ab,
            },
        ) if bj == aj && bf == af && bm == am => Some((bb, ab)),
        (
            Ds {
                fork_mode: bf,
                chunks: bc,
                schedule_idx: bs,
            },
            Ds {
                fork_mode: af,
                chunks: ac,
                schedule_idx: as_,
            },
        ) if bf == af && bs == as_ => Some((bc, ac)),
        _ => None,
    }
}

fn verify_node_kind(
    before: &ZirModule,
    after: &ZirModule,
    bk: NodeKind,
    ak: NodeKind,
    stack: &mut Vec<(RegionId, RegionId)>,
) -> Result<(), ContifySccCheckError> {
    match (bk, ak) {
        (NodeKind::Const(bc), NodeKind::Const(ac))
            if before.const_val(bc) == after.const_val(ac) => {}
        (NodeKind::Theta { body: bb }, NodeKind::Theta { body: ab }) => stack.push((bb, ab)),
        (NodeKind::Gamma { branches: bb }, NodeKind::Gamma { branches: ab }) => {
            push_region_slice_pairs(before.gamma_branches(bb), after.gamma_branches(ab), stack)?;
        }
        (
            NodeKind::Lambda {
                body: bb,
                param_count: bp,
                result_count: br,
            },
            NodeKind::Lambda {
                body: ab,
                param_count: ap,
                result_count: ar,
            },
        ) if bp == ap && br == ar => stack.push((bb, ab)),
        (NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }, _) => {
            let (bb, ab) = par_branches(bk, ak).ok_or_else(mismatch)?;
            push_region_slice_pairs(before.gamma_branches(bb), after.gamma_branches(ab), stack)?;
        }
        (
            NodeKind::ElseHandle {
                body: bb,
                arms: ba,
                default_arm: bd,
            },
            NodeKind::ElseHandle {
                body: ab,
                arms: aa,
                default_arm: ad,
            },
        ) => verify_else_handle(before, after, (bb, ba, bd), (ab, aa, ad), stack)?,
        _ if bk != ak => return Err(mismatch()),
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode,
        JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind,
        WorkQuantum, ZirType,
    };

    fn rich_module(
        interner: &mut Interner,
        flip_atom: bool,
        drop_default: bool,
    ) -> (ZirModule, RegionId) {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let one_int = std::slice::from_ref(&int_f);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let atom_a = interner.intern(if flip_atom { "b" } else { "a" });
        let mut mb = ModuleBuilder::new();
        let (_f, r, p) = mb
            .begin_function(
                interner.intern("rich"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .expect("fn");
        let (_, btrue) = mb
            .emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)
            .expect("c");
        // Theta
        let (tb, tp) = mb
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
            .expect("tb");
        let (_, tc) = mb
            .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)
            .expect("tc");
        mb.set_region_results(tb, &[tc, tp[0]]).expect("tr");
        let (_, to) = mb.emit_theta(r, tb, &[p[0]], one_int, sp).expect("th");
        // Gamma
        let (g0, gp0) = mb
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("g0");
        mb.set_region_results(g0, &[gp0[0]]).expect("gr0");
        let (g1, gp1) = mb
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("g1");
        mb.set_region_results(g1, &[gp1[0]]).expect("gr1");
        let (_, go) = mb
            .emit_gamma(r, btrue, &[to[0]], &[g0, g1], one_int, sp)
            .expect("gm");
        // Lambda
        let (lb, lp) = mb
            .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
            .expect("lb");
        mb.set_region_results(lb, &[lp[0]]).expect("lr");
        let (_, _lo) = mb
            .emit_lambda(r, lb, 1, 1, &[], EdgeFact::unknown(), sp)
            .expect("lm");
        // ParBool
        let (pb0, _) = mb
            .create_region(RegionKind::ParBoolBranch, &[])
            .expect("pb0");
        let (_, pbc0) = mb
            .emit_const(pb0, ConstVal::Bool(true), bool_f.clone(), sp)
            .expect("pbc0");
        mb.set_region_results(pb0, &[pbc0]).expect("pbr0");
        let (pb1, _) = mb
            .create_region(RegionKind::ParBoolBranch, &[])
            .expect("pb1");
        let (_, pbc1) = mb
            .emit_const(pb1, ConstVal::Bool(false), bool_f.clone(), sp)
            .expect("pbc1");
        mb.set_region_results(pb1, &[pbc1]).expect("pbr1");
        let (_, _pbo) = mb
            .emit_par_bool(r, ParBoolOp::And, false, &[], &[pb0, pb1], bool_f, sp)
            .expect("pb");
        // ParFork
        let (pf0, pfp0) = mb
            .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])
            .expect("pf0");
        mb.set_region_results(pf0, &[pfp0[0]]).expect("pfr0");
        let (pf1, pfp1) = mb
            .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])
            .expect("pf1");
        mb.set_region_results(pf1, &[pfp1[0]]).expect("pfr1");
        let (_, pfo) = mb
            .emit_par_fork(
                r,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[go[0]],
                    branches: &[pf0, pf1],
                    branch_quanta: vec![
                        WorkQuantum::constant(1, 1, 0),
                        WorkQuantum::constant(1, 1, 0),
                    ],
                    out_facts: &[int_f.clone(), int_f.clone()],
                    cryptosafe: false,
                    spec_mem_headroom_pct: 0,
                },
                sp,
            )
            .expect("pf");
        // DagSchedule
        let (dc0, dcp0) = mb
            .create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])
            .expect("dc0");
        mb.set_region_results(dc0, &[dcp0[0]]).expect("dcr0");
        let (dc1, dcp1) = mb
            .create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])
            .expect("dc1");
        mb.set_region_results(dc1, &[dcp1[0]]).expect("dcr1");
        let mk_chunk = |region| DagChunkMeta {
            region,
            quantum: WorkQuantum::constant(1, 1, 0),
            heft_rank: 0,
            lpt_rank: 0,
            heft_lane: 0,
            input_sources: vec![DagInputSource::OuterInput(0)],
            result_count: 1,
        };
        let (_, dco) = mb
            .emit_dag_schedule(
                r,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[pfo[0]],
                    chunks: vec![mk_chunk(dc0), mk_chunk(dc1)],
                    edges: Vec::new(),
                    output_sources: vec![(0, 0)],
                    out_facts: one_int,
                },
                sp,
            )
            .expect("dag");
        // ElseHandle
        let (eb, ep) = mb
            .create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])
            .expect("eb");
        mb.set_region_results(eb, &[ep[0]]).expect("er");
        let (eh, ehp) = mb
            .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f.clone())])
            .expect("eh");
        mb.set_region_results(eh, &[ehp[0]]).expect("ehr");
        let def_arm = if drop_default {
            None
        } else {
            let (ed, edp) = mb
                .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f.clone())])
                .expect("ed");
            mb.set_region_results(ed, &[edp[0]]).expect("edr");
            Some(ed)
        };
        let (_, eo) = mb
            .emit_else_handle(
                r,
                eb,
                &[ElseArm {
                    atom: atom_a,
                    handler: eh,
                }],
                def_arm,
                &[dco[0]],
                one_int,
                sp,
            )
            .expect("eh");
        let (_, k) = mb
            .emit_const(r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .expect("k");
        let (_, res) = mb
            .emit_prim(r, PrimOp::Add, &[eo[0], k], int_f, sp)
            .expect("add");
        mb.set_region_results(r, &[res]).expect("res");
        (mb.finish(), r)
    }

    #[test]
    fn verify_region_equiv_covers_all_structured_nodes_and_mismatch_paths() {
        let mut interner = Interner::new();
        let (m1, r1) = rich_module(&mut interner, false, false);
        let (m2, r2) = rich_module(&mut interner, false, false);
        let mut sc = RegionEquivScratch::new(m1.values.len());
        assert!(verify_region_equiv(&m1, &m2, r1, r2, &mut sc).is_ok());

        let (m_atom, r_atom) = rich_module(&mut interner, true, false);
        assert!(verify_region_equiv(&m1, &m_atom, r1, r_atom, &mut sc).is_err());
        let (m_def, r_def) = rich_module(&mut interner, false, true);
        assert!(verify_region_equiv(&m1, &m_def, r1, r_def, &mut sc).is_err());

        assert!(verify_region_equiv(&m1, &m2, RegionId(999), r2, &mut sc).is_err());
        let mut m_shape = m2.clone();
        m_shape.regions.get_mut(r2).expect("r2").nodes.pop();
        assert!(verify_region_equiv(&m1, &m_shape, r1, r2, &mut sc).is_err());

        let mut m_bad_node = m2.clone();
        m_bad_node.regions.get_mut(r2).expect("r2").nodes[0] = zed_zir::NodeId(999);
        assert!(verify_region_equiv(&m1, &m_bad_node, r1, r2, &mut sc).is_err());

        let mut m_bad_kind = m2.clone();
        let last_nid = *m_bad_kind
            .regions
            .get(r2)
            .expect("r2")
            .nodes
            .last()
            .expect("last");
        m_bad_kind.nodes.get_mut(last_nid).expect("n").kind = NodeKind::Prim(PrimOp::Sub);
        assert!(verify_region_equiv(&m1, &m_bad_kind, r1, r2, &mut sc).is_err());

        let mut m_bad_in = m2.clone();
        let in_start = m_bad_in.nodes.get(last_nid).expect("n").inputs.start as usize;
        m_bad_in.value_pool[in_start] = ValueId(999);
        assert!(verify_region_equiv(&m1, &m_bad_in, r1, r2, &mut sc).is_err());

        let mut m_bad_res = m2.clone();
        m_bad_res.regions.get_mut(r2).expect("r2").results[0] = ValueId(999);
        assert!(verify_region_equiv(&m1, &m_bad_res, r1, r2, &mut sc).is_err());

        let mut stk = Vec::new();
        assert!(push_region_slice_pairs(None, Some(&[]), &mut stk).is_err());
        assert!(push_region_slice_pairs(Some(&[r1]), Some(&[]), &mut stk).is_err());
        let bad_span = IdSpan { start: 999, len: 1 };
        let empty_span = IdSpan { start: 0, len: 0 };
        assert!(
            verify_else_handle(
                &m1,
                &m2,
                (r1, bad_span, None),
                (r2, empty_span, None),
                &mut stk
            )
            .is_err()
        );
    }
}

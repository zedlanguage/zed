//! Iterative `O(V + E)` port-state typing and single-consumption linearity validation.
//! Ensures every [`NodeKind::PortCall`] uses linear state tokens without forking,
//! aliasing, packing, or replaying across `Gamma`, `ElseHandle`, `Theta`, `Lambda`,
//! direct/indirect `Apply`, `LoadParam`, `Prim`, `Return`, and root `ConstVal::Unit`
//! minting.

pub(crate) mod consume;
mod consume_ctrl;
mod consume_graph;
mod linearity;
mod par_fork;
mod par_fork_consume;
pub(crate) mod state_graph;
mod summary;
mod summary_check;
mod type_check;

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use self::state_graph::{CallableIndex, canon_val, type_has_state};
use self::summary::{CallableSummary, ParametricSolver, PortViolation};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeId, NodeKind, PortOp, RegionId, ValueId, ValueOrigin, ZirModule};

pub(super) const MSG_BAD_IN: &str =
    "port call input 0 must have type State(_) or root Unit constant";
pub(super) const MSG_GAMMA_PRED: &str = "gamma predicate input 0 must not be a port state token";
pub(super) const MSG_OPAQUE_FN_STATE: &str =
    "opaque indirect call requires explicit Function type matching State positions";
pub(super) const MSG_ESC_LAM_SIG: &str =
    "escaping lambda carrying or matching State must have concrete matching Function type";
pub(super) const MSG_BAD_OUT: &str = "port call state output must have type State(port)";
pub(super) const MSG_STATE_ORIGIN: &str = "linear port state token cannot originate from a Prim, Lambda, Const, ElseHandler atom, or port data output";
pub(super) const MSG_FORK: &str =
    "linear port state token consumed more than once on an executable path";
pub(super) const MSG_ROOT_DUP: &str =
    "root Unit port state token minted more than once on an executable path";
pub(super) const MSG_ROOT_MULTI: &str = "called function mints root port state tokens for more than one port \
     (mint in the uncalled entry function, or use one function per port)";
pub(super) const MSG_ALIAS_CHILD: &str =
    "aliased linear port state token consumed twice in child region";
pub(super) const MSG_RET_USED: &str = "region returns an already-consumed linear port state token";
pub(super) const MSG_RET_DUP: &str = "region returns duplicate linear port state token";
pub(super) const MSG_PRIM_PACK: &str =
    "linear port state token cannot be packed or operated on by data primitives";
pub(super) const MSG_THETA_OUTER: &str =
    "loop body cannot consume or alias outer linear port state token";
pub(super) const MSG_THETA_DUP: &str = "linear port state token consumed more than once by theta";
pub(super) const MSG_LAM_OUTER: &str =
    "lambda body cannot consume or return captured outer linear port state token";
pub(super) const MSG_LAM_CAP: &str = "lambda closure cannot capture a linear port state token";
pub(super) const MSG_ELSE_BOTH: &str =
    "linear port state token consumed by both else-handle body and handler arm";

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum LinearToken {
    Val(ValueId),
    RootPort(SymId),
}

impl LinearToken {
    pub(super) const fn error_val(self) -> ValueId {
        match self {
            Self::Val(v) => v,
            Self::RootPort(_) => ValueId(u32::MAX),
        }
    }
}

pub(super) const fn port_err(r: RegionId, n: NodeId, v: ValueId, reason: &'static str) -> ZirError {
    ZirError::PortStateViolation {
        region: r,
        node: n,
        value: v,
        reason,
    }
}

/// Validates port-specific state operand/result types on a single [`NodeKind::PortCall`].
pub(crate) fn check_port_call_types(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if !is_valid_port_state_input(module, port, inputs[0]) {
        return Err(port_err(rid, nid, inputs[0], MSG_BAD_IN));
    }
    let st_out = outputs[usize::from(matches!(op, PortOp::Read))];
    if !module
        .edge_fact(st_out)
        .is_some_and(|f| f.ty == ZirType::State(port))
    {
        return Err(port_err(rid, nid, st_out, MSG_BAD_OUT));
    }
    Ok(())
}

pub(super) fn is_root_unit_const(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| f.ty == ZirType::Unit)
        && matches!(
            module.values.get(vid).map(|v| v.origin),
            Some(ValueOrigin::NodeOutput { node, .. })
                if matches!(
                    module.nodes.get(node).map(|n| n.kind),
                    Some(NodeKind::Const(cid))
                        if matches!(module.const_val(cid), Some(ConstVal::Unit))
                )
        )
}

fn is_valid_port_state_input(module: &ZirModule, port: SymId, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.ty == ZirType::State(port))
        || is_root_unit_const(module, vid)
}

#[derive(Default)]
pub(super) struct TokenSummary {
    pub(super) consumed_outer: FastHashSet<LinearToken>,
    pub(super) consumed_param_indices: Vec<usize>,
    pub(super) returned_outer: FastHashSet<LinearToken>,
    pub(super) returned_param_indices: Vec<usize>,
}

#[derive(Default)]
pub(super) struct RegionStateSummary {
    pub(super) fixed: TokenSummary,
    pub(super) poly: TokenSummary,
}

/// Validates linear single-consumption of port state tokens across every
/// executable path in `m` via iterative `O(V + E)` parametric summaries.
pub(crate) fn validate_port_linearity(m: &ZirModule) -> Result<(), ZirError> {
    let has_port_state = m
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::PortCall { .. }))
        || m.edge_facts.iter().any(|f| type_has_state(&f.ty));
    if !has_port_state {
        return Ok(());
    }
    ParametricSolver::new(m).solve_all()
}

#[derive(Clone, Copy)]
struct LinCtx<'a> {
    m: &'a ZirModule,
    idx: &'a CallableIndex,
    summaries: &'a [CallableSummary<'a>],
    state: &'a [bool],
    val_poly: &'a [u32],
    rid: RegionId,
    nid: NodeId,
}

impl LinCtx<'_> {
    const fn err(self, value: ValueId, reason: &'static str) -> ZirError {
        port_err(self.rid, self.nid, value, reason)
    }

    fn consume(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        tok: LinearToken,
        err_val: ValueId,
        reason: &'static str,
    ) -> Result<(), ZirError> {
        if !consumed.insert(tok) {
            return Err(self.err(err_val, reason));
        }
        Ok(())
    }

    fn consume_all(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        mut toks: FastHashSet<LinearToken>,
        reason: &'static str,
    ) -> Result<(), ZirError> {
        if consumed.is_empty() {
            *consumed = toks;
            return Ok(());
        }
        if toks.len() > consumed.len() {
            std::mem::swap(consumed, &mut toks);
        }
        for tok in toks {
            self.consume(consumed, tok, tok.error_val(), reason)?;
        }
        Ok(())
    }

    fn record_poly_viol(
        self,
        poly_viols: &mut [Option<PortViolation>],
        v: ValueId,
        reason: &'static str,
    ) {
        let pk = self.val_poly[v.index()];
        if pk != u32::MAX && poly_viols[pk as usize].is_none() {
            poly_viols[pk as usize] = Some(PortViolation {
                region: self.rid,
                node: self.nid,
                value: v,
                reason,
            });
        }
    }

    fn consume_poly(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        poly_viols: &mut [Option<PortViolation>],
        v: ValueId,
        reason: &'static str,
    ) {
        if !consumed.insert(LinearToken::Val(canon_val(self.m, v))) {
            self.record_poly_viol(poly_viols, v, reason);
        }
    }

    fn consume_poly_all(
        self,
        consumed: &mut FastHashSet<LinearToken>,
        mut toks: FastHashSet<LinearToken>,
        poly_viols: &mut [Option<PortViolation>],
        reason: &'static str,
    ) {
        if consumed.is_empty() {
            *consumed = toks;
            return;
        }
        if toks.len() > consumed.len() {
            std::mem::swap(consumed, &mut toks);
        }
        for tok in toks {
            if !consumed.insert(tok)
                && let LinearToken::Val(v) = tok
            {
                self.record_poly_viol(poly_viols, v, reason);
            }
        }
    }
}

pub(super) fn union_sets(dst: &mut FastHashSet<LinearToken>, mut src: FastHashSet<LinearToken>) {
    if dst.is_empty() {
        *dst = src;
        return;
    }
    if src.len() > dst.len() {
        std::mem::swap(dst, &mut src);
    }
    dst.extend(src);
}

pub(super) fn build_token_summary(
    module: &ZirModule,
    rid: RegionId,
    params: &[ValueId],
    consumed: FastHashSet<LinearToken>,
    returned: FastHashSet<LinearToken>,
) -> TokenSummary {
    let (consumed_param_indices, consumed_outer) =
        partition_region_states(module, rid, params, consumed);
    let (returned_param_indices, returned_outer) =
        partition_region_states(module, rid, params, returned);
    TokenSummary {
        consumed_outer,
        consumed_param_indices,
        returned_outer,
        returned_param_indices,
    }
}

fn partition_region_states(
    module: &ZirModule,
    rid: RegionId,
    params: &[ValueId],
    mut states: FastHashSet<LinearToken>,
) -> (Vec<usize>, FastHashSet<LinearToken>) {
    let param_indices = params
        .iter()
        .enumerate()
        .filter_map(|(i, &pv)| states.contains(&LinearToken::Val(pv)).then_some(i))
        .collect();
    let reg = &module.regions.as_slice()[rid.index()];
    if states.len() <= reg.params.len() + reg.nodes.len() {
        let outer = states
            .into_iter()
            .filter(|tok| match *tok {
                LinearToken::RootPort(_) => true,
                LinearToken::Val(v) => module.values.as_slice()[v.index()].region != rid,
            })
            .collect();
        return (param_indices, outer);
    }
    for &pv in &reg.params {
        states.remove(&LinearToken::Val(pv));
    }
    for &nid in &reg.nodes {
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            states.remove(&LinearToken::Val(ov));
        }
    }
    (param_indices, states)
}

impl<'a> ParametricSolver<'a> {
    pub(super) fn assign_poly_slots(&mut self, comp: &[usize]) -> summary::PolySlotAssign<'a> {
        self.stamp += 1;
        let cur_stamp = self.stamp;
        let mut poly_violations: Vec<Option<PortViolation>> = Vec::new();
        let mut slot_maps = Vec::with_capacity(comp.len());
        for &cid in comp {
            let info = self.idx.callables[cid];
            let reg = &self.m.regions.as_slice()[info.body.index()];
            let p_slots = reg
                .params
                .iter()
                .take(info.call_param_count)
                .map(|&v| self.classify_interface_val(v, cur_stamp, &mut poly_violations))
                .collect();
            let r_slots = reg
                .results
                .iter()
                .take(info.result_count)
                .map(|&v| self.classify_interface_val(v, cur_stamp, &mut poly_violations))
                .collect();
            slot_maps.push((p_slots, r_slots));
        }
        self.mark_scc_poly_values(comp, cur_stamp, &mut poly_violations);
        summary::PolySlotAssign {
            violations: poly_violations,
            slots: slot_maps,
        }
    }

    fn mark_scc_poly_values(
        &mut self,
        comp: &[usize],
        cur_stamp: u64,
        poly_violations: &mut [Option<PortViolation>],
    ) {
        for &cid in comp {
            for ri in 0..self.idx.callable_regions[cid].len() {
                let rid = self.idx.callable_regions[cid][ri];
                let reg = &self.m.regions.as_slice()[rid.index()];
                for &pv in &reg.params {
                    let r = self.find(pv);
                    if self.root_poly[r].0 == cur_stamp {
                        self.val_poly_slot[pv.index()] = self.root_poly[r].1;
                    }
                }
                for &nid in &reg.nodes {
                    for &ov in self.m.node_outputs(nid).unwrap_or(&[]) {
                        let r = self.find(ov);
                        if self.root_poly[r].0 == cur_stamp {
                            self.val_poly_slot[ov.index()] = self.root_poly[r].1;
                        }
                    }
                }
            }
            let info = self.idx.callables[cid];
            if let Some(lam_nid) = info.owner_lambda {
                let lam_reg = self.m.nodes.as_slice()[lam_nid.index()].region;
                let breg = &self.m.regions.as_slice()[info.body.index()];
                for &cap_pv in breg.params.get(info.call_param_count..).unwrap_or(&[]) {
                    let pk = self.val_poly_slot[cap_pv.index()];
                    if pk != u32::MAX && poly_violations[pk as usize].is_none() {
                        poly_violations[pk as usize] = Some(PortViolation {
                            region: lam_reg,
                            node: lam_nid,
                            value: cap_pv,
                            reason: MSG_LAM_CAP,
                        });
                    }
                }
            }
        }
    }

    fn classify_interface_val(
        &mut self,
        v: ValueId,
        cur_stamp: u64,
        poly_violations: &mut Vec<Option<PortViolation>>,
    ) -> summary::SlotClass<'a> {
        let r = self.find(v);
        if self.cls_fixed_state[r] {
            return summary::SlotClass::FixedState(self.cls_state_ty[r]);
        }
        if self.cls_concrete_non_state[r] {
            return summary::SlotClass::ConcreteNonState;
        }
        if self.root_poly[r].0 == cur_stamp {
            return summary::SlotClass::Poly(self.root_poly[r].1);
        }
        let k = u32::try_from(poly_violations.len()).unwrap_or(u32::MAX);
        self.root_poly[r] = (cur_stamp, k);
        poly_violations.push(self.cls_violation[r]);
        summary::SlotClass::Poly(k)
    }
}

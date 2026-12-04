//! Iterative `O(V + E)` port-state typing and single-consumption linearity validation.
//! Ensures every [`NodeKind::PortCall`] uses linear state tokens without forking,
//! aliasing, packing, or replaying across `Gamma`, `ElseHandle`, `Theta`, `Lambda`,
//! direct/indirect `Apply`, `LoadParam`, `Prim`, `Return`, and root `ConstVal::Unit`
//! minting.

pub(crate) mod consume;
mod consume_ctrl;
mod consume_graph;
mod linearity;
mod state_graph;
mod summary;
mod summary_check;

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use self::state_graph::{canon_val, is_state_value_ty, type_has_state};
use self::summary::{ParametricSolver, PortViolation};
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
pub(super) const MSG_FORK: &str =
    "linear port state token consumed more than once on an executable path";
pub(super) const MSG_ROOT_DUP: &str =
    "root Unit port state token minted more than once on an executable path";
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
    if !is_valid_port_state_input(module, inputs[0]) {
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

fn is_valid_port_state_input(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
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
pub(crate) fn validate_port_linearity(m: &ZirModule, _roots: &[RegionId]) -> Result<(), ZirError> {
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
pub(super) struct LinCtx<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) state: &'a [bool],
    pub(super) val_poly: &'a [u32],
    pub(super) rid: RegionId,
    pub(super) nid: NodeId,
}

impl LinCtx<'_> {
    pub(super) const fn err(self, value: ValueId, reason: &'static str) -> ZirError {
        port_err(self.rid, self.nid, value, reason)
    }

    pub(super) fn consume(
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

    pub(super) fn consume_all(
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
    states: FastHashSet<LinearToken>,
) -> (Vec<usize>, FastHashSet<LinearToken>) {
    let param_indices = params
        .iter()
        .enumerate()
        .filter_map(|(i, &pv)| states.contains(&LinearToken::Val(pv)).then_some(i))
        .collect();
    let outer = states
        .into_iter()
        .filter(|tok| match *tok {
            LinearToken::RootPort(_) => true,
            LinearToken::Val(v) => module.values.as_slice()[v.index()].region != rid,
        })
        .collect();
    (param_indices, outer)
}

/// Returns `true` iff `ty` contains a [`ZirType::Function`] (directly or nested
/// inside `Union`, `Tuple`, `Record`, `Array`, `Map`, `Set`, or `Range`) whose
/// signature mentions [`ZirType::State`] anywhere.
pub(super) fn fn_type_has_state(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Function { .. } if type_has_state(cur) => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Returns `true` iff `val_ty` disagrees with a concrete `State`-bearing `slot_ty`
/// (e.g. `State(io)` vs `Union([State(io), Int])`, `Unknown` vs a mixed state `Union`,
/// or mismatched port tags `State(a)` vs `State(b)`).
pub(super) fn state_slot_type_mismatch(val_ty: Option<&ZirType>, slot_ty: &ZirType) -> bool {
    !matches!(slot_ty, ZirType::Unknown)
        && val_ty.is_some_and(|vt| {
            let mismatch_concrete = !matches!(vt, ZirType::Unknown)
                && (is_state_value_ty(vt) || is_state_value_ty(slot_ty))
                && vt != slot_ty;
            let unk_into_union = matches!(vt, ZirType::Unknown)
                && matches!(slot_ty, ZirType::Union(_))
                && is_state_value_ty(slot_ty);
            mismatch_concrete || unk_into_union
        })
}

/// Returns `true` iff any parameter or result type of a function signature is `Unknown`.
pub(super) fn fn_sig_has_unknown(params: &[ZirType], results: &[ZirType]) -> bool {
    params
        .iter()
        .chain(results.iter())
        .any(|t| matches!(t, ZirType::Unknown))
}

/// Returns `true` iff two types have compatible `State`-bearing `Function` signatures.
pub(super) fn fn_state_types_compatible(a: &ZirType, b: &ZirType) -> bool {
    let mut stack = vec![(a, b)];
    while let Some((ta, tb)) = stack.pop() {
        match (ta, tb) {
            (
                ZirType::Function {
                    params: pa,
                    results: ra,
                },
                ZirType::Function {
                    params: pb,
                    results: rb,
                },
            ) => {
                if pa.len() != pb.len() || ra.len() != rb.len() {
                    return false;
                }
                for (x, y) in pa.iter().zip(pb).chain(ra.iter().zip(rb)) {
                    if fn_type_has_state(x) || fn_type_has_state(y) {
                        stack.push((x, y));
                    } else if (type_has_state(x) || type_has_state(y)) && x != y {
                        return false;
                    }
                }
            }
            (ZirType::Union(ua), ZirType::Union(ub)) => {
                if ua != ub {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

impl ParametricSolver<'_> {
    pub(super) fn check_escaping_lambda_state(&self, cid: usize) -> Result<(), ZirError> {
        let info = self.idx.callables[cid];
        let Some(lam_nid) = info.owner_lambda else {
            return Ok(());
        };
        if !self.idx.lambda_escapes[lam_nid.index()] {
            return Ok(());
        }
        let Some(&lam_val) = self.m.node_outputs(lam_nid).and_then(|o| o.first()) else {
            return Ok(());
        };
        let lam_reg = self.m.nodes.as_slice()[lam_nid.index()].region;
        let breg = &self.m.regions.as_slice()[info.body.index()];
        let body_has_state = breg
            .params
            .iter()
            .take(info.call_param_count)
            .chain(breg.results.iter().take(info.result_count))
            .any(|&v| self.state[v.index()]);
        match self.m.edge_fact(lam_val).map(|f| &f.ty) {
            Some(ty @ ZirType::Function { params, results }) => {
                if (body_has_state || fn_type_has_state(ty))
                    && (fn_sig_has_unknown(params, results)
                        || params.len() != info.call_param_count
                        || results.len() != info.result_count)
                {
                    return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
                }
            }
            _ if body_has_state => {
                return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn assign_poly_slots(&mut self, comp: &[usize]) -> summary::PolySlotAssign {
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
    ) -> summary::SlotClass {
        let r = self.find(v);
        if self.cls_fixed_state[r] {
            return summary::SlotClass::FixedState;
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

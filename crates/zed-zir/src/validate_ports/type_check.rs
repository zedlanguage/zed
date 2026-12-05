//! `State`-bearing `Function` signature compatibility, slot-type equality, and
//! escaping-lambda signature checks for [`super::validate_port_linearity`].

use zed_ds::Id;
use zed_intern::SymId;

use super::state_graph::{is_non_token_output, is_state_value_ty, type_has_state};
use super::summary::{CallableSummary, ParametricSolver, PolySlotAssign, PortViolation};
use super::{MSG_BAD_IN, MSG_ESC_LAM_SIG, MSG_STATE_ORIGIN, port_err};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{NodeId, NodeKind, RegionKind, ValueId, ValueOrigin, ZirModule};

/// Returns `true` iff `ty` contains a [`ZirType::Function`] (directly or nested
/// inside `Union`, `Tuple`, `Record`, `Array`, `Map`, `Set`, or `Range`) whose
/// signature mentions [`ZirType::State`] anywhere.
pub(super) fn fn_type_has_state(ty: &ZirType) -> bool {
    if !matches!(
        ty,
        ZirType::Function { .. }
            | ZirType::Array(_)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Map(_, _)
            | ZirType::Tuple(_)
            | ZirType::Union(_)
            | ZirType::Record(_)
    ) {
        return false;
    }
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

/// Returns `true` iff any parameter or result type of a function signature (or
/// nested `Function` / container inside it) is `Unknown`.
pub(super) fn fn_sig_has_unknown(params: &[ZirType], results: &[ZirType]) -> bool {
    let mut stack: Vec<&ZirType> = params.iter().chain(results).collect();
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown => return true,
            ZirType::Function {
                params: ps,
                results: rs,
            } => {
                stack.extend(ps);
                stack.extend(rs);
            }
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Marks non-token outputs (`Prim`, `Lambda`, `Const`, `PortCall` data results) and
/// `ElseHandler` exception-atom parameters (`params[0]`) as concrete non-state roots
/// when they are not already fixed-state values.
pub(super) fn mark_initial_non_token_origins(
    m: &ZirModule,
    cls_fixed_state: &[bool],
    cls_concrete_non_state: &mut [bool],
) {
    for (nid, _) in m.nodes.iter_enumerated() {
        for (slot, &ov) in m.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
            if !cls_fixed_state[ov.index()] && is_non_token_output(m, nid, slot) {
                cls_concrete_non_state[ov.index()] = true;
            }
        }
    }
    for (_, reg) in m.regions.iter_enumerated() {
        if reg.kind == RegionKind::ElseHandler
            && let Some(&p0) = reg.params.first()
            && !cls_fixed_state[p0.index()]
        {
            cls_concrete_non_state[p0.index()] = true;
        }
    }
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
            (
                ZirType::Union(_)
                | ZirType::Array(_)
                | ZirType::Set(_)
                | ZirType::Range(_)
                | ZirType::Map(_, _)
                | ZirType::Tuple(_)
                | ZirType::Record(_),
                _,
            ) => {
                if ta != tb {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

impl<'a> ParametricSolver<'a> {
    pub(super) fn merge_state_ty(&mut self, root: usize, ty: Option<&'a ZirType>, blame: ValueId) {
        let Some(new_ty) = ty else {
            return;
        };
        match self.cls_state_ty[root] {
            None => self.cls_state_ty[root] = Some(new_ty),
            Some(old_ty) if old_ty != new_ty => {
                if self.cls_violation[root].is_none() {
                    let vdef = self.m.values.as_slice()[blame.index()];
                    let nid = match vdef.origin {
                        ValueOrigin::NodeOutput { node, .. } => node,
                        ValueOrigin::RegionParam { .. } => self.m.regions.as_slice()
                            [vdef.region.index()]
                        .nodes
                        .first()
                        .copied()
                        .unwrap_or(NodeId(0)),
                    };
                    self.cls_violation[root] = Some(PortViolation {
                        region: vdef.region,
                        node: nid,
                        value: blame,
                        reason: MSG_BAD_IN,
                    });
                }
            }
            Some(_) => {}
        }
    }

    pub(super) fn mark_fixed_state(&mut self, v: ValueId, ty: Option<&'a ZirType>) {
        let r = self.find(v);
        self.cls_fixed_state[r] = true;
        self.merge_state_ty(r, ty, v);
    }

    pub(super) fn mark_concrete_non_state(&mut self, v: ValueId) {
        let r = self.find(v);
        self.cls_concrete_non_state[r] = true;
    }

    pub(super) fn attach_violation(&mut self, v: ValueId, viol: PortViolation) {
        let r = self.find(v);
        if self.cls_violation[r].is_none() {
            self.cls_violation[r] = Some(viol);
        }
    }

    pub(super) fn check_non_token_origins(&self) -> Result<(), ZirError> {
        for (nid, _) in self.m.nodes.iter_enumerated() {
            for (slot, &ov) in self.m.node_outputs(nid).unwrap_or(&[]).iter().enumerate() {
                if self.state[ov.index()] && is_non_token_output(self.m, nid, slot) {
                    let rid = self.m.values.as_slice()[ov.index()].region;
                    return Err(port_err(rid, nid, ov, MSG_STATE_ORIGIN));
                }
            }
        }
        for (rid, reg) in self.m.regions.iter_enumerated() {
            if reg.kind == RegionKind::ElseHandler
                && let Some(&p0) = reg.params.first()
                && (self.state[p0.index()]
                    || self.m.edge_fact(p0).is_some_and(|f| type_has_state(&f.ty)))
            {
                let nid = reg.nodes.first().copied().unwrap_or(NodeId(0));
                return Err(port_err(rid, nid, p0, MSG_STATE_ORIGIN));
            }
        }
        Ok(())
    }

    pub(super) fn scc_has_internal_call(&self, scc_idx: usize, comp: &[usize]) -> bool {
        for &cid in comp {
            for &rid in &self.idx.callable_regions[cid] {
                for &nid in &self.m.regions.as_slice()[rid.index()].nodes {
                    if let NodeKind::Apply { target } = self.m.nodes.as_slice()[nid.index()].kind {
                        let ins = self.m.node_inputs(nid).unwrap_or(&[]);
                        if self
                            .idx
                            .resolve_apply_callable(self.m, target, ins)
                            .is_some_and(|c| self.idx.sccs.component_of[c] as usize == scc_idx)
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    pub(super) fn store_scc_summaries(
        &mut self,
        scc_idx: usize,
        comp: &[usize],
        assign: PolySlotAssign<'a>,
        root_minted_ports: Vec<SymId>,
    ) {
        self.scc_poly_violations[scc_idx] = assign.violations;
        for (&cid, (param_slots, result_slots)) in comp.iter().zip(assign.slots) {
            self.summaries[cid] = CallableSummary {
                param_slots,
                result_slots,
                root_minted_ports: root_minted_ports.clone(),
            };
        }
    }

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
            .any(|&v| {
                self.state[v.index()] || self.m.edge_fact(v).is_some_and(|f| type_has_state(&f.ty))
            });
        let lam_ty = self.m.edge_fact(lam_val).map(|f| &f.ty);
        match lam_ty {
            Some(ty @ ZirType::Function { params, results }) => {
                if (body_has_state || fn_type_has_state(ty))
                    && (fn_sig_has_unknown(params, results)
                        || params.len() != info.call_param_count
                        || results.len() != info.result_count)
                {
                    return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
                }
            }
            _ if body_has_state || lam_ty.is_some_and(fn_type_has_state) => {
                return Err(port_err(lam_reg, lam_nid, lam_val, MSG_ESC_LAM_SIG));
            }
            _ => {}
        }
        Ok(())
    }
}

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

use self::state_graph::{canon_val, type_has_state};
use self::summary::{ParametricSolver, PortViolation};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{ConstVal, NodeId, NodeKind, PortOp, RegionId, ValueId, ValueOrigin, ZirModule};

pub(super) const MSG_BAD_IN: &str =
    "port call input 0 must have type State(_) or root Unit constant";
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
    pub(super) outer_refs: FastHashSet<ValueId>,
}

/// Validates linear single-consumption of port state tokens across every
/// executable path in `m` via iterative `O(V + E)` parametric summaries.
pub(crate) fn validate_port_linearity(m: &ZirModule, roots: &[RegionId]) -> Result<(), ZirError> {
    let has_port_state = m
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::PortCall { .. }))
        || m.edge_facts.iter().any(|f| type_has_state(&f.ty));
    if !has_port_state {
        return Ok(());
    }
    ParametricSolver::new(m, roots).solve_all()
}

#[derive(Clone, Copy)]
pub(super) struct LinCtx<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) state: &'a [bool],
    pub(super) val_poly: &'a [u32],
    pub(super) sums: &'a [RegionStateSummary],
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
        toks: FastHashSet<LinearToken>,
        reason: &'static str,
    ) -> Result<(), ZirError> {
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

pub(super) fn record_outer_refs(
    module: &ZirModule,
    rid: RegionId,
    vals: &[ValueId],
    outer: &mut FastHashSet<ValueId>,
) {
    for &raw_v in vals {
        let v = canon_val(module, raw_v);
        if module.values.as_slice()[v.index()].region != rid {
            outer.insert(v);
        }
    }
}

pub(super) fn merge_child_outer_refs(
    c: LinCtx<'_>,
    child: RegionId,
    dst: &mut FastHashSet<ValueId>,
) {
    for &v in &c.sums[child.index()].outer_refs {
        if c.m.values.as_slice()[v.index()].region != c.rid {
            dst.insert(v);
        }
    }
}

//! Node and structural region arity checks for [`crate::ZirModule`] validation.

use std::collections::BTreeSet;

use zed_intern::SymId;

use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{
    ApplyTarget, Node, NodeId, NodeKind, PortOp, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};
use crate::validate_ports::check_port_call_types;

/// Validates operand counts, output counts, and child-region parameter/result arities
/// for every node across every region in `module`.
pub(crate) fn validate_all_arities(module: &ZirModule) -> Result<(), ZirError> {
    for (rid, region) in module.regions.iter_enumerated() {
        let mut seen_return = false;
        for &nid in &region.nodes {
            let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                node: nid,
                count: module.nodes.len(),
            })?;
            if matches!(node.kind, NodeKind::Return) {
                if seen_return {
                    return Err(ZirError::DuplicateReturn {
                        region: rid,
                        node: nid,
                    });
                }
                seen_return = true;
            }
            let inputs = module
                .node_inputs(nid)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "value_pool",
                    start: node.inputs.start,
                    len: node.inputs.len,
                    pool_len: module.value_pool.len(),
                })?;
            let outputs = module
                .node_outputs(nid)
                .ok_or(ZirError::PoolRangeOutOfBounds {
                    pool: "value_pool",
                    start: node.outputs.start,
                    len: node.outputs.len,
                    pool_len: module.value_pool.len(),
                })?;
            validate_node_arity(module, rid, region, nid, node, inputs, outputs)?;
        }
    }
    Ok(())
}

fn validate_node_arity(
    module: &ZirModule,
    rid: RegionId,
    region: &Region,
    nid: NodeId,
    node: &Node,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match node.kind {
        NodeKind::Const(_) => {
            expect_in(rid, nid, 0, inputs.len())?;
            expect_out(rid, nid, 1, outputs.len())
        }
        NodeKind::Prim(op) => check_prim_arity(rid, nid, op, inputs, outputs),
        NodeKind::LoadParam { index } => {
            expect_in(rid, nid, 0, inputs.len())?;
            expect_out(rid, nid, 1, outputs.len())?;
            if (index as usize) >= region.params.len() {
                return Err(ZirError::ParamIndexOutOfBounds {
                    region: rid,
                    node: nid,
                    index,
                    param_count: region.params.len(),
                });
            }
            Ok(())
        }
        NodeKind::Return => {
            expect_out(rid, nid, 0, outputs.len())?;
            expect_in(rid, nid, region.results.len(), inputs.len())?;
            for (slot, (&got, &expected)) in inputs.iter().zip(region.results.iter()).enumerate() {
                if got != expected {
                    return Err(ZirError::ReturnResultMismatch {
                        region: rid,
                        node: nid,
                        slot,
                        expected,
                        got,
                    });
                }
            }
            Ok(())
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => check_lambda(
            module,
            rid,
            nid,
            body,
            param_count,
            result_count,
            inputs,
            outputs,
        ),
        NodeKind::Apply { target } => check_apply(module, rid, nid, target, inputs, outputs),
        NodeKind::Gamma { branches } => check_gamma(module, rid, nid, branches, inputs, outputs),
        NodeKind::ParBool { branches, .. } => {
            crate::par_bool::check_par_bool_arity(module, rid, nid, branches, inputs, outputs)
        }
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            crate::par_fork_validate::check_par_fork_or_dag_arity(
                module, rid, nid, node.kind, inputs, outputs,
            )
        }
        NodeKind::Theta { body } => check_theta(module, rid, nid, body, inputs, outputs),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_handle(module, rid, nid, body, arms, default_arm, inputs, outputs),
        NodeKind::PortCall { port, op } => {
            check_port_call(module, rid, nid, port, op, inputs, outputs)
        }
    }
}

fn check_prim_arity(
    rid: RegionId,
    nid: NodeId,
    op: crate::ir::PrimOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let arity = op.arity();
    if !arity.matches(inputs.len()) {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: arity.expected_count(),
            got: inputs.len(),
        });
    }
    if matches!(
        op,
        crate::ir::PrimOp::MapMake | crate::ir::PrimOp::RecordMake
    ) && !inputs.len().is_multiple_of(2)
    {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: inputs.len() + 1,
            got: inputs.len(),
        });
    }
    if matches!(op, crate::ir::PrimOp::Reindex) && inputs.len() > 3 {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: 3,
            got: inputs.len(),
        });
    }
    expect_out(rid, nid, 1, outputs.len())
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda validation needs module, region, node, body, arities, inputs, and outputs"
)]
fn check_lambda(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    param_count: u32,
    result_count: u32,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    expect_out(rid, nid, 1, outputs.len())?;
    let body_reg = get_region(module, body)?;
    let expected_params = (param_count as usize).saturating_add(inputs.len());
    check_reg_arity(
        body,
        "lambda params",
        expected_params,
        body_reg.params.len(),
    )?;
    check_reg_arity(
        body,
        "lambda results",
        result_count as usize,
        body_reg.results.len(),
    )
}

fn check_apply(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    target: ApplyTarget,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match target {
        ApplyTarget::Direct(fid) => {
            let func = module.funcs.get(fid).ok_or(ZirError::FuncOutOfBounds {
                func: fid,
                count: module.funcs.len(),
            })?;
            let body = get_region(module, func.body)?;
            expect_in(rid, nid, body.params.len(), inputs.len())?;
            expect_out(rid, nid, body.results.len(), outputs.len())
        }
        ApplyTarget::Indirect => {
            let Some(&callee_val) = inputs.first() else {
                return Err(ZirError::ArityMismatch {
                    region: rid,
                    node: nid,
                    expected: 1,
                    got: 0,
                });
            };
            let arg_count = inputs.len() - 1;
            if let Some(fact) = module.edge_fact(callee_val)
                && let ZirType::Function { params, results } = &fact.ty
            {
                expect_in(rid, nid, params.len() + 1, inputs.len())?;
                expect_out(rid, nid, results.len(), outputs.len())?;
            }
            if let Some(def) = module.values.get(callee_val)
                && let ValueOrigin::NodeOutput { node: lam_nid, .. } = def.origin
                && let Some(lam_node) = module.nodes.get(lam_nid)
                && let NodeKind::Lambda {
                    param_count,
                    result_count,
                    ..
                } = lam_node.kind
            {
                if arg_count != param_count as usize {
                    return Err(ZirError::ArityMismatch {
                        region: rid,
                        node: nid,
                        expected: param_count as usize + 1,
                        got: inputs.len(),
                    });
                }
                expect_out(rid, nid, result_count as usize, outputs.len())?;
            }
            Ok(())
        }
    }
}

fn check_gamma(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    branches: crate::ir::IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    if inputs.is_empty() {
        return Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected: 1,
            got: 0,
        });
    }
    let br_ids = module
        .gamma_branches(branches)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        })?;
    if br_ids.is_empty() {
        return Err(ZirError::RegionArityMismatch {
            region: rid,
            role: "gamma branches",
            expected: 1,
            got: 0,
        });
    }
    let forwarded = inputs.len() - 1;
    for &br_id in br_ids {
        let br = get_region(module, br_id)?;
        check_reg_arity(br_id, "gamma branch params", forwarded, br.params.len())?;
        check_reg_arity(
            br_id,
            "gamma branch results",
            outputs.len(),
            br.results.len(),
        )?;
    }
    Ok(())
}

fn check_theta(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let carried = inputs.len();
    expect_out(rid, nid, carried, outputs.len())?;
    let body_reg = get_region(module, body)?;
    check_reg_arity(body, "theta body params", carried, body_reg.params.len())?;
    check_reg_arity(
        body,
        "theta body results",
        carried + 1,
        body_reg.results.len(),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle validation checks body, arms, default arm, inputs, and outputs"
)]
fn check_else_handle(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    let body_reg = get_region(module, body)?;
    check_reg_arity(
        body,
        "else-handle body params",
        inputs.len(),
        body_reg.params.len(),
    )?;
    check_reg_arity(
        body,
        "else-handle body results",
        outputs.len(),
        body_reg.results.len(),
    )?;
    let arm_slice = module
        .else_arms(arms)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "else_arm_pool",
            start: arms.start,
            len: arms.len,
            pool_len: module.else_arm_pool.len(),
        })?;
    let mut seen_atoms: BTreeSet<SymId> = BTreeSet::new();
    for arm in arm_slice {
        if !seen_atoms.insert(arm.atom) {
            return Err(ZirError::DuplicateElseAtom {
                region: rid,
                node: nid,
                atom: arm.atom,
            });
        }
        let h_reg = get_region(module, arm.handler)?;
        check_reg_arity(
            arm.handler,
            "else-handle arm params",
            inputs.len() + 1,
            h_reg.params.len(),
        )?;
        check_reg_arity(
            arm.handler,
            "else-handle arm results",
            outputs.len(),
            h_reg.results.len(),
        )?;
    }
    if let Some(def_id) = default_arm {
        let def_reg = get_region(module, def_id)?;
        check_reg_arity(
            def_id,
            "else-handle default params",
            inputs.len() + 1,
            def_reg.params.len(),
        )?;
        check_reg_arity(
            def_id,
            "else-handle default results",
            outputs.len(),
            def_reg.results.len(),
        )?;
    }
    Ok(())
}

fn check_port_call(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<(), ZirError> {
    match op {
        PortOp::Read => {
            expect_in(rid, nid, 1, inputs.len())?;
            expect_out(rid, nid, 2, outputs.len())?;
        }
        PortOp::Push => {
            expect_in(rid, nid, 2, inputs.len())?;
            expect_out(rid, nid, 1, outputs.len())?;
        }
        PortOp::Sync => {
            if inputs.is_empty() {
                return Err(ZirError::ArityMismatch {
                    region: rid,
                    node: nid,
                    expected: 1,
                    got: 0,
                });
            }
            if outputs.is_empty() {
                return Err(ZirError::OutputArityMismatch {
                    region: rid,
                    node: nid,
                    expected: 1,
                    got: 0,
                });
            }
        }
    }
    check_port_call_types(module, rid, nid, port, op, inputs, outputs)
}

fn get_region(module: &ZirModule, rid: RegionId) -> Result<&Region, ZirError> {
    module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })
}

fn expect_in(rid: RegionId, nid: NodeId, expected: usize, got: usize) -> Result<(), ZirError> {
    if got == expected {
        Ok(())
    } else {
        Err(ZirError::ArityMismatch {
            region: rid,
            node: nid,
            expected,
            got,
        })
    }
}

fn expect_out(rid: RegionId, nid: NodeId, expected: usize, got: usize) -> Result<(), ZirError> {
    if got == expected {
        Ok(())
    } else {
        Err(ZirError::OutputArityMismatch {
            region: rid,
            node: nid,
            expected,
            got,
        })
    }
}

fn check_reg_arity(
    region: RegionId,
    role: &'static str,
    expected: usize,
    got: usize,
) -> Result<(), ZirError> {
    if got == expected {
        Ok(())
    } else {
        Err(ZirError::RegionArityMismatch {
            region,
            role,
            expected,
            got,
        })
    }
}

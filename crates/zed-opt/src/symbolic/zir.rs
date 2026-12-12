//! Iterative lifting from pure numeric/Boolean RVSDG ZIR regions into
//! hash-consed [`SymArena`] DAGs (`§9.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, ConstVal, JvpMathCatalog, JvpMathOp, NodeId, NodeKind, PrimOp, Purity, RegionId,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::arena::SymArena;
use super::{BinderAssumptions, BinderSpec, SymCarrier, SymId, SymRefusal};

/// Output of lifting a single-result pure ZIR region into [`SymArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirSymBundle {
    /// Root symbolic expression handle inside the [`SymArena`].
    pub expr: SymId,
    /// Positional binder assumptions extracted from region parameter [`zed_zir::EdgeFact`]s.
    pub assumptions: BinderAssumptions,
    /// Scalar carrier of the region's result value.
    pub result_carrier: SymCarrier,
}

/// Lifts the pure single-result numeric/Boolean subgraph of `region` into `arena`.
pub fn from_zir_region(
    module: &ZirModule,
    region: RegionId,
    arena: &mut SymArena,
) -> Result<ZirSymBundle, SymRefusal> {
    from_zir_region_with_math(module, region, arena, &JvpMathCatalog::new())
}

/// Lifts the pure single-result numeric/Boolean subgraph of `region` into `arena`,
/// recognizing elementary transcendental calls (`exp`, `log`, `sin`, `cos`) in `math`.
pub fn from_zir_region_with_math(
    module: &ZirModule,
    region: RegionId,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<ZirSymBundle, SymRefusal> {
    let reg = module
        .regions
        .get(region)
        .ok_or(SymRefusal::UnsupportedZirRegion {
            region,
            reason: "region out of bounds",
        })?;
    if reg.results.len() != 1 {
        return Err(SymRefusal::UnsupportedZirRegion {
            region,
            reason: "symbolic lift requires exactly one region result",
        });
    }
    let mut assumptions = BinderAssumptions::new();
    for &pvid in &reg.params {
        let fact = module.edge_fact(pvid).cloned().unwrap_or_default();
        let (carrier, may_fail) =
            extract_param_carrier(&fact.ty).ok_or(SymRefusal::UnsupportedZirRegion {
                region,
                reason: "parameter type is outside numeric/Boolean scalar carriers",
            })?;
        let mut spec = BinderSpec::new(carrier).with_may_fail(may_fail);
        if let Some(dom) = fact.domain {
            spec = spec.with_domain(dom);
        }
        if let Some(name) = module.values.get(pvid).and_then(|v| v.name) {
            spec = spec.with_name_hint(name);
        }
        assumptions.push(spec);
    }

    let root_vid = reg.results[0];
    let expr = lift_value_dag(module, region, root_vid, &mut assumptions, arena, math)?;
    let result_carrier = arena.carrier(expr).unwrap_or(SymCarrier::Int);
    Ok(ZirSymBundle {
        expr,
        assumptions,
        result_carrier,
    })
}

fn extract_param_carrier(ty: &ZirType) -> Option<(SymCarrier, bool)> {
    if let Some(c) = SymCarrier::from_zir_type(ty) {
        return Some((c, false));
    }
    if let ZirType::Union(arms) = ty {
        let mut scalar: Option<SymCarrier> = None;
        let mut saw_atom = false;
        for arm in arms {
            match arm {
                ZirType::Atom(_) => saw_atom = true,
                other => {
                    let c = SymCarrier::from_zir_type(other)?;
                    if scalar.is_some_and(|prev| prev != c) {
                        return None;
                    }
                    scalar = Some(c);
                }
            }
        }
        return scalar.map(|c| (c, saw_atom));
    }
    None
}

fn lift_value_dag(
    module: &ZirModule,
    region: RegionId,
    root: ValueId,
    assumptions: &mut BinderAssumptions,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let mut state: FastHashMap<ValueId, bool> = FastHashMap::default();
    let mut stack = vec![(root, false)];
    let mut lifted: FastHashMap<ValueId, SymId> = FastHashMap::default();

    while let Some((vid, ready)) = stack.pop() {
        if ready {
            let sym = lift_single_value(module, region, vid, assumptions, &lifted, arena, math)?;
            lifted.insert(vid, sym);
            continue;
        }
        if state.insert(vid, true).is_some() {
            continue;
        }
        stack.push((vid, true));
        if let Some(vdef) = module.values.get(vid)
            && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            && let Some(inputs) = module.node_inputs(node)
        {
            for &inp in inputs.iter().rev() {
                stack.push((inp, false));
            }
        }
    }
    Ok(lifted.remove(&root).unwrap_or(SymId(0)))
}

fn lift_single_value(
    module: &ZirModule,
    region: RegionId,
    vid: ValueId,
    assumptions: &mut BinderAssumptions,
    lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let fact = module.edge_fact(vid).cloned().unwrap_or_default();
    if fact.purity != Purity::Pure {
        return Err(SymRefusal::UnsupportedZirRegion {
            region,
            reason: "impure value cannot enter pure symbolic algebra",
        });
    }
    match module.values.get(vid).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam { region: pr, index }) if pr == region => {
            let carrier = assumptions
                .get(index)
                .map_or(SymCarrier::Int, |s| s.carrier);
            Ok(arena.var(index, carrier))
        }
        Some(ValueOrigin::NodeOutput { node, .. }) => lift_node(
            module,
            region,
            region,
            node,
            assumptions,
            lifted,
            arena,
            math,
        ),
        _ => Err(SymRefusal::UnsupportedZirRegion {
            region,
            reason: "captured outer-region or invalid value handle",
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "node lifting carries module, root/current regions, assumptions, memo map, arena, and math catalog"
)]
fn lift_node(
    module: &ZirModule,
    root_region: RegionId,
    region: RegionId,
    nid: NodeId,
    assumptions: &mut BinderAssumptions,
    lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let Some(node) = module.nodes.get(nid).filter(|n| n.region == region) else {
        return Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "node missing or belongs to a different region",
        });
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::LoadParam { index } => {
            let spec = assumptions
                .get_mut(index)
                .ok_or(SymRefusal::UnsupportedZirNode {
                    node: nid,
                    reason: "LoadParam index outside parameter table",
                })?;
            let (carrier, may_fail) = module
                .node_outputs(nid)
                .and_then(|o| o.first())
                .and_then(|v| module.edge_fact(*v))
                .and_then(|f| extract_param_carrier(&f.ty))
                .ok_or(SymRefusal::UnsupportedZirNode {
                    node: nid,
                    reason: "unsupported LoadParam carrier",
                })?;
            if spec.carrier != carrier {
                return Err(SymRefusal::UnsupportedZirNode {
                    node: nid,
                    reason: "LoadParam type disagrees with parameter",
                });
            }
            spec.may_fail |= may_fail;
            Ok(arena.var(index, carrier))
        }
        NodeKind::Const(cid) => match module.consts.get(cid) {
            Some(ConstVal::Int(n)) => Ok(arena.int(n.clone())),
            Some(ConstVal::Rat(r)) => Ok(arena.rat(r.clone())),
            Some(ConstVal::F64(f)) => Ok(arena.f64(*f)),
            Some(ConstVal::F32(f)) => Ok(arena.f32(*f)),
            Some(ConstVal::Bool(b)) => Ok(arena.bool(*b)),
            _ => Err(SymRefusal::UnsupportedZirNode {
                node: nid,
                reason: "non-numeric/non-Boolean constant",
            }),
        },
        NodeKind::Prim(op) => lift_prim_op(nid, op, inputs, lifted, arena),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => lift_math_apply(nid, fid, inputs, lifted, arena, math),
        NodeKind::Gamma { branches } => lift_bool_shortcircuit_gamma(
            module,
            root_region,
            nid,
            branches,
            inputs,
            assumptions,
            lifted,
            arena,
            math,
        ),
        _ => Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "control/port node outside pure symbolic fragment",
        }),
    }
}

fn lift_math_apply(
    nid: NodeId,
    fid: zed_zir::FuncId,
    inputs: &[ValueId],
    lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let Some(op) = math.lookup_func(fid) else {
        return Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "direct call outside elementary symbolic math catalog",
        });
    };
    let Some(&arg) = inputs.first().and_then(|v| lifted.get(v)) else {
        return Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "elementary math call missing unary argument",
        });
    };
    match op {
        JvpMathOp::Exp => Ok(arena.exp(arg)),
        JvpMathOp::Log => Ok(arena.log(arg)),
        JvpMathOp::Sin => Ok(arena.sin(arg)),
        JvpMathOp::Cos => Ok(arena.cos(arg)),
        _ => Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "math op outside symbolic elementary fragment",
        }),
    }
}

fn lift_prim_op(
    nid: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
) -> Result<SymId, SymRefusal> {
    let args: Vec<SymId> = inputs
        .iter()
        .filter_map(|vid| lifted.get(vid).copied())
        .collect();
    match (op, args.as_slice()) {
        (PrimOp::Neg, &[a]) => Ok(arena.neg(a)),
        (PrimOp::Add, &[a, b]) => Ok(arena.add(a, b)),
        (PrimOp::Sub, &[a, b]) => Ok(arena.sub(a, b)),
        (PrimOp::Mul, &[a, b]) => Ok(arena.mul(a, b)),
        (PrimOp::Div, &[a, b]) => Ok(arena.div(a, b)),
        (PrimOp::Mod, &[a, b]) => Ok(arena.rem(a, b)),
        (PrimOp::Pow, &[a, b]) => Ok(arena.pow(a, b)),
        (PrimOp::Not | PrimOp::BitNot, &[a]) => Ok(arena.not(a)),
        (PrimOp::And | PrimOp::BitAnd, &[a, b]) => Ok(arena.and(a, b)),
        (PrimOp::Or | PrimOp::BitOr, &[a, b]) => Ok(arena.or(a, b)),
        (PrimOp::Xor | PrimOp::BitXor, &[a, b]) => Ok(arena.xor(a, b)),
        _ => Err(SymRefusal::UnsupportedZirNode {
            node: nid,
            reason: "primitive op outside symbolic fragment",
        }),
    }
}

/// Lifts pure short-circuit Boolean `Gamma` nodes (`a && b` = `if a { b } else { false }`,
/// `a || b` = `if a { true } else { b }`) into `SymNode::And` / `SymNode::Or`.
#[expect(
    clippy::too_many_arguments,
    reason = "mirrors lift_node context for inspecting Gamma branch sub-regions"
)]
fn lift_bool_shortcircuit_gamma(
    module: &ZirModule,
    outer_region: RegionId,
    nid: NodeId,
    branches_span: zed_zir::IdSpan,
    inputs: &[ValueId],
    assumptions: &mut BinderAssumptions,
    lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let bad = || SymRefusal::UnsupportedZirNode {
        node: nid,
        reason: "control/port node outside pure symbolic fragment",
    };
    let Some(branches) = module.gamma_branches(branches_span) else {
        return Err(bad());
    };
    let ([else_rid, then_rid], Some(&pred_vid)) = (branches, inputs.first()) else {
        return Err(bad());
    };
    let Some(&pred_sym) = lifted.get(&pred_vid) else {
        return Err(bad());
    };
    if arena.carrier(pred_sym) != Some(SymCarrier::Bool) {
        return Err(bad());
    }
    let (rhs_rid, is_and) = match (
        region_const_bool(module, *else_rid),
        region_const_bool(module, *then_rid),
    ) {
        (Some(false), None) => (*then_rid, true),
        (None, Some(true)) => (*else_rid, false),
        _ => return Err(bad()),
    };
    let rhs = lift_gamma_branch(
        module,
        outer_region,
        rhs_rid,
        &inputs[1..],
        assumptions,
        lifted,
        arena,
        math,
    )?;
    if arena.carrier(rhs) != Some(SymCarrier::Bool) {
        return Err(bad());
    }
    Ok(if is_and {
        arena.and(pred_sym, rhs)
    } else {
        arena.or(pred_sym, rhs)
    })
}

fn region_const_bool(module: &ZirModule, rid: RegionId) -> Option<bool> {
    let reg = module.regions.get(rid)?;
    let &[res] = reg.results.as_slice() else {
        return None;
    };
    let vdef = module.values.get(res)?;
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.consts.get(cid) {
        Some(ConstVal::Bool(b)) => Some(*b),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lifts a Gamma branch region with forwarded parent inputs into SymArena"
)]
fn lift_gamma_branch(
    module: &ZirModule,
    outer_region: RegionId,
    branch_rid: RegionId,
    forwarded_inputs: &[ValueId],
    assumptions: &mut BinderAssumptions,
    outer_lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    let reg = module
        .regions
        .get(branch_rid)
        .ok_or(SymRefusal::UnsupportedZirRegion {
            region: branch_rid,
            reason: "gamma branch region out of bounds",
        })?;
    let &[root] = reg.results.as_slice() else {
        return Err(SymRefusal::UnsupportedZirRegion {
            region: branch_rid,
            reason: "gamma branch must return single boolean value",
        });
    };
    let mut local_lifted = outer_lifted.clone();
    for (pidx, &pvid) in reg.params.iter().enumerate() {
        if let Some(&outer_vid) = forwarded_inputs.get(pidx)
            && let Some(&sym) = outer_lifted.get(&outer_vid)
        {
            local_lifted.insert(pvid, sym);
        }
    }
    let mut state: FastHashMap<ValueId, bool> = FastHashMap::default();
    let mut stack = vec![(root, false)];
    while let Some((vid, ready)) = stack.pop() {
        if local_lifted.contains_key(&vid) {
            continue;
        }
        if ready {
            let sym = match module.values.get(vid).map(|v| v.origin) {
                Some(ValueOrigin::RegionParam { region: pr, index }) if pr == outer_region => {
                    let carrier = assumptions
                        .get(index)
                        .map_or(SymCarrier::Bool, |s| s.carrier);
                    arena.var(index, carrier)
                }
                Some(ValueOrigin::NodeOutput { node, .. }) => {
                    let node_reg = module.nodes.get(node).map_or(branch_rid, |n| n.region);
                    lift_node(
                        module,
                        outer_region,
                        node_reg,
                        node,
                        assumptions,
                        &local_lifted,
                        arena,
                        math,
                    )?
                }
                _ => {
                    return Err(SymRefusal::UnsupportedZirRegion {
                        region: branch_rid,
                        reason: "unsupported value in boolean gamma branch",
                    });
                }
            };
            local_lifted.insert(vid, sym);
            continue;
        }
        if state.insert(vid, true).is_some() {
            continue;
        }
        stack.push((vid, true));
        if let Some(vdef) = module.values.get(vid)
            && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            && let Some(inps) = module.node_inputs(node)
        {
            for &inp in inps.iter().rev() {
                if !local_lifted.contains_key(&inp) {
                    stack.push((inp, false));
                }
            }
        }
    }
    local_lifted
        .get(&root)
        .copied()
        .ok_or(SymRefusal::UnsupportedZirRegion {
            region: branch_rid,
            reason: "missing lifted gamma branch root",
        })
}

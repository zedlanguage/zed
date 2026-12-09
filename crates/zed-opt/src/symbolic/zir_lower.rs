//! Iterative lowering from [`SymArena`] DAGs back into validated RVSDG
//! [`ZirModule`] graphs (`to_zir_region`, `§9.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId as InternSymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, ValueId, ZirModule,
};

use super::arena::{SymArena, SymNode};
use super::{BinderAssumptions, SymCarrier, SymId, SymRefusal};

/// Hard upper bound on positional parameter table width during ZIR lowering,
/// preventing allocation panics on sparse variable indices (e.g. `u32::MAX`).
const MAX_ZIR_PARAMS: usize = 65_536;

/// Lowers `root` from `arena` back into a validated single-function [`ZirModule`].
pub fn to_zir_region(
    arena: &SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    func_name: InternSymId,
    span: Span,
) -> Result<ZirModule, SymRefusal> {
    let order = postorder_sym(arena, root)?;
    let (max_var, var_carriers) = collect_var_carriers(&order, assumptions)?;
    let var_span = match max_var {
        Some(m) => usize::try_from(m)
            .ok()
            .and_then(|v| v.checked_add(1))
            .unwrap_or(usize::MAX),
        None => 0,
    };
    let param_count = assumptions.specs().len().max(var_span);
    if param_count > MAX_ZIR_PARAMS {
        return Err(SymRefusal::BudgetExceeded {
            operation: "to_zir_region",
            predicted: param_count,
            limit: MAX_ZIR_PARAMS,
        });
    }

    let mut params = Vec::with_capacity(param_count);
    for idx in 0..param_count {
        let idx_u32 = u32::try_from(idx).unwrap_or(u32::MAX);
        if let Some(spec) = assumptions.get(idx_u32) {
            let scalar = spec.carrier.to_zir_type();
            let mut fact = EdgeFact::typed(if spec.may_fail {
                zed_zir::ZirType::Union(vec![scalar, zed_zir::ZirType::Atom(None)])
            } else {
                scalar
            });
            if let Some(dom) = &spec.domain {
                fact = fact.with_domain(dom.clone());
            }
            let pspec = match spec.name_hint {
                Some(name) => ParamSpec::named(name, fact),
                None => ParamSpec::new(fact),
            };
            params.push(pspec);
        } else {
            let carrier = var_carriers
                .get(&idx_u32)
                .copied()
                .unwrap_or(SymCarrier::Int);
            params.push(ParamSpec::new(EdgeFact::typed(carrier.to_zir_type())));
        }
    }

    let mut builder = ModuleBuilder::new();
    let (fid, rid, param_vals) = builder.begin_function(func_name, &params, true, span)?;
    builder.set_entry(fid);

    let mut lowered: FastHashMap<SymId, ValueId> = FastHashMap::default();
    for (id, node) in order {
        let carrier = arena.carrier(id).unwrap_or(SymCarrier::Int);
        let fact = EdgeFact::typed(carrier.to_zir_type());
        let vid = emit_sym_node(
            &mut builder,
            rid,
            &node,
            carrier,
            fact,
            &param_vals,
            &lowered,
            span,
        )?;
        lowered.insert(id, vid);
    }

    let result_vid = lowered.get(&root).copied().unwrap_or(ValueId(0));
    builder.set_region_results(rid, &[result_vid])?;
    Ok(builder.finish())
}

fn postorder_sym(arena: &SymArena, root: SymId) -> Result<Vec<(SymId, SymNode)>, SymRefusal> {
    let mut state: FastHashMap<SymId, bool> = FastHashMap::default();
    let mut stack: Vec<(SymId, Option<SymNode>)> = vec![(root, None)];
    let mut order = Vec::new();
    let mut children = Vec::with_capacity(2);
    while let Some((id, ready)) = stack.pop() {
        if let Some(node) = ready {
            order.push((id, node));
            continue;
        }
        if state.insert(id, true).is_some() {
            continue;
        }
        let node = arena
            .get(id)
            .cloned()
            .ok_or(SymRefusal::InvalidSymId { id })?;
        children.clear();
        node.push_children(&mut children);
        stack.push((id, Some(node)));
        for &ch in children.iter().rev() {
            stack.push((ch, None));
        }
    }
    Ok(order)
}

fn collect_var_carriers(
    order: &[(SymId, SymNode)],
    assumptions: &BinderAssumptions,
) -> Result<(Option<u32>, FastHashMap<u32, SymCarrier>), SymRefusal> {
    let mut max_idx: Option<u32> = None;
    let mut carriers: FastHashMap<u32, SymCarrier> = FastHashMap::default();
    for (_, node) in order {
        if let SymNode::Var { index, carrier } = *node {
            if let Some(spec) = assumptions.get(index)
                && spec.carrier != carrier
            {
                return Err(SymRefusal::CarrierMismatch {
                    expected: spec.carrier,
                    found: carrier,
                });
            }
            if let Some(prev) = carriers.insert(index, carrier)
                && prev != carrier
            {
                return Err(SymRefusal::CarrierMismatch {
                    expected: prev,
                    found: carrier,
                });
            }
            max_idx = Some(max_idx.map_or(index, |m| m.max(index)));
        }
    }
    Ok((max_idx, carriers))
}

#[expect(
    clippy::too_many_arguments,
    reason = "ZIR node lowering threads builder, region, carrier, edge fact, params, memo table, and span"
)]
fn emit_sym_node(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    node: &SymNode,
    carrier: SymCarrier,
    fact: EdgeFact,
    param_vals: &[ValueId],
    lowered: &FastHashMap<SymId, ValueId>,
    span: Span,
) -> Result<ValueId, SymRefusal> {
    let bit_mode = carrier == SymCarrier::Int;
    match node {
        SymNode::Var { index, .. } => Ok(param_vals
            .get(*index as usize)
            .copied()
            .unwrap_or(ValueId(0))),
        SymNode::ConstInt(_)
        | SymNode::ConstRat(_)
        | SymNode::ConstF64(_)
        | SymNode::ConstF32(_)
        | SymNode::ConstBool(_) => {
            let cval = match node {
                SymNode::ConstInt(n) => ConstVal::Int(n.clone()),
                SymNode::ConstRat(r) => ConstVal::Rat(r.clone()),
                SymNode::ConstF64(f) => ConstVal::F64(*f),
                SymNode::ConstF32(f) => ConstVal::F32(*f),
                _ => ConstVal::Bool(matches!(node, SymNode::ConstBool(true))),
            };
            Ok(builder.emit_const(rid, cval, fact, span)?.1)
        }
        SymNode::Exp(_) | SymNode::Log(_) | SymNode::Sin(_) | SymNode::Cos(_) => {
            Err(SymRefusal::UnsupportedZirNode {
                node: NodeId(u32::MAX),
                reason: "transcendental symbolic leaves require R6 AD/math lowering",
            })
        }
        SymNode::Neg(a) | SymNode::Not(a) => {
            let op = match node {
                SymNode::Neg(_) => PrimOp::Neg,
                _ if bit_mode => PrimOp::BitNot,
                _ => PrimOp::Not,
            };
            let v = lowered.get(a).copied().unwrap_or(ValueId(0));
            emit_prim_val(builder, rid, op, &[v], fact, span)
        }
        SymNode::Add(a, b)
        | SymNode::Sub(a, b)
        | SymNode::Mul(a, b)
        | SymNode::Div(a, b)
        | SymNode::Mod(a, b)
        | SymNode::Pow(a, b)
        | SymNode::And(a, b)
        | SymNode::Or(a, b)
        | SymNode::Xor(a, b) => {
            let op = binary_prim_op(node, bit_mode);
            let va = lowered.get(a).copied().unwrap_or(ValueId(0));
            let vb = lowered.get(b).copied().unwrap_or(ValueId(0));
            emit_prim_val(builder, rid, op, &[va, vb], fact, span)
        }
    }
}

fn emit_prim_val(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    args: &[ValueId],
    fact: EdgeFact,
    span: Span,
) -> Result<ValueId, SymRefusal> {
    Ok(builder.emit_prim(rid, op, args, fact, span)?.1)
}

const fn binary_prim_op(node: &SymNode, bit_mode: bool) -> PrimOp {
    match *node {
        SymNode::Add(_, _) => PrimOp::Add,
        SymNode::Sub(_, _) => PrimOp::Sub,
        SymNode::Mul(_, _) => PrimOp::Mul,
        SymNode::Div(_, _) => PrimOp::Div,
        SymNode::Mod(_, _) => PrimOp::Mod,
        SymNode::Pow(_, _) => PrimOp::Pow,
        SymNode::And(_, _) => {
            if bit_mode {
                PrimOp::BitAnd
            } else {
                PrimOp::And
            }
        }
        SymNode::Or(_, _) => {
            if bit_mode {
                PrimOp::BitOr
            } else {
                PrimOp::Or
            }
        }
        _ => {
            if bit_mode {
                PrimOp::BitXor
            } else {
                PrimOp::Xor
            }
        }
    }
}

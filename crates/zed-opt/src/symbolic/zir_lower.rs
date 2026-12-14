//! Iterative lowering from [`SymArena`] DAGs back into validated RVSDG
//! [`ZirModule`] graphs (`to_zir_region`, `§9.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId as InternSymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, JvpMathCatalog, JvpMathOp, ModuleBuilder, NodeId,
    ParamSpec, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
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
    to_zir_region_with_math(
        arena,
        root,
        assumptions,
        func_name,
        span,
        &JvpMathCatalog::new(),
    )
    .map(|(m, _)| m)
}

/// Lowers `root` from `arena` back into a validated [`ZirModule`], resolving
/// elementary transcendental leaves (`exp`, `log`, `sin`, `cos`) through stub
/// [`FuncId`]s mapped back to `math` catalog entries in the destination module.
pub fn to_zir_region_with_math(
    arena: &SymArena,
    root: SymId,
    assumptions: &BinderAssumptions,
    func_name: InternSymId,
    span: Span,
    math: &JvpMathCatalog,
) -> Result<(ZirModule, Vec<(FuncId, FuncId)>), SymRefusal> {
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

    let params = build_param_specs(param_count, assumptions, &var_carriers);

    let mut builder = ModuleBuilder::new();
    let (fid, rid, param_vals) = builder.begin_function(func_name, &params, true, span)?;
    builder.set_entry(fid);
    let mut math_stubs: FastHashMap<JvpMathOp, FuncId> = FastHashMap::default();
    let mut extern_map: Vec<(FuncId, FuncId)> = Vec::new();

    let mut lowered: FastHashMap<SymId, ValueId> = FastHashMap::default();
    for (id, node) in order {
        let carrier = arena.carrier(id).unwrap_or(SymCarrier::Int);
        let fact = EdgeFact::typed(carrier.to_zir_type());
        let vid = emit_sym_node(
            &mut builder,
            rid,
            arena,
            &node,
            carrier,
            fact,
            &param_vals,
            &lowered,
            math,
            &mut math_stubs,
            &mut extern_map,
            span,
        )?;
        lowered.insert(id, vid);
    }

    let result_vid = lowered.get(&root).copied().unwrap_or(ValueId(0));
    builder.set_region_results(rid, &[result_vid])?;
    Ok((builder.finish(), extern_map))
}

fn build_param_specs(
    param_count: usize,
    assumptions: &BinderAssumptions,
    var_carriers: &FastHashMap<u32, SymCarrier>,
) -> Vec<ParamSpec> {
    let mut params = Vec::with_capacity(param_count);
    for idx in 0..param_count {
        let idx_u32 = u32::try_from(idx).unwrap_or(u32::MAX);
        if let Some(spec) = assumptions.get(idx_u32) {
            let scalar = spec.carrier.to_zir_type();
            let mut fact = EdgeFact::typed(if spec.may_fail {
                ZirType::Union(vec![scalar, ZirType::Atom(None)])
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
    params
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
    reason = "ZIR node lowering threads builder, region, carrier, fact, params, memo, catalog, and span"
)]
fn emit_sym_node(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    arena: &SymArena,
    node: &SymNode,
    carrier: SymCarrier,
    fact: EdgeFact,
    param_vals: &[ValueId],
    lowered: &FastHashMap<SymId, ValueId>,
    math: &JvpMathCatalog,
    math_stubs: &mut FastHashMap<JvpMathOp, FuncId>,
    extern_map: &mut Vec<(FuncId, FuncId)>,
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
        SymNode::Exp(a) | SymNode::Log(a) | SymNode::Sin(a) | SymNode::Cos(a) => {
            emit_transcendental_node(
                builder, rid, node, *a, fact, lowered, math, math_stubs, extern_map, span,
            )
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
        SymNode::Pow(a, b) => emit_pow_node(builder, rid, arena, *a, *b, fact, lowered, span),
        SymNode::Add(a, b)
        | SymNode::Sub(a, b)
        | SymNode::Mul(a, b)
        | SymNode::Div(a, b)
        | SymNode::Mod(a, b)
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

#[expect(
    clippy::too_many_arguments,
    reason = "transcendental stub emission threads builder, region, node, operand, fact, tables, and span"
)]
fn emit_transcendental_node(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    node: &SymNode,
    arg: SymId,
    fact: EdgeFact,
    lowered: &FastHashMap<SymId, ValueId>,
    math: &JvpMathCatalog,
    math_stubs: &mut FastHashMap<JvpMathOp, FuncId>,
    extern_map: &mut Vec<(FuncId, FuncId)>,
    span: Span,
) -> Result<ValueId, SymRefusal> {
    let op = match node {
        SymNode::Exp(_) => JvpMathOp::Exp,
        SymNode::Log(_) => JvpMathOp::Log,
        SymNode::Sin(_) => JvpMathOp::Sin,
        _ => JvpMathOp::Cos,
    };
    let Some(dst_fid) = math.lookup_op(op) else {
        return Err(SymRefusal::UnsupportedZirNode {
            node: NodeId(u32::MAX),
            reason: "transcendental symbolic leaves require R6 AD/math lowering",
        });
    };
    let stub_fid = if let Some(&existing) = math_stubs.get(&op) {
        existing
    } else {
        let (sfid, srid, sparams) = builder.begin_function(
            InternSymId(u32::MAX - (op as u32)),
            &[ParamSpec::new(fact.clone())],
            false,
            span,
        )?;
        builder.set_region_results(srid, &[sparams[0]])?;
        math_stubs.insert(op, sfid);
        extern_map.push((sfid, dst_fid));
        sfid
    };
    let v = lowered.get(&arg).copied().unwrap_or(ValueId(0));
    let (_, outs) = builder.emit_apply(rid, ApplyTarget::Direct(stub_fid), &[v], &[fact], span)?;
    Ok(outs[0])
}

#[expect(
    clippy::too_many_arguments,
    reason = "symbolic power lowering threads builder, region, arena, operands, fact, memo table, and span"
)]
fn emit_pow_node(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    arena: &SymArena,
    a: SymId,
    b: SymId,
    fact: EdgeFact,
    lowered: &FastHashMap<SymId, ValueId>,
    span: Span,
) -> Result<ValueId, SymRefusal> {
    let va = lowered.get(&a).copied().unwrap_or(ValueId(0));
    if let Some(exp) = exact_int_exp(arena, b) {
        if !matches!(fact.ty, ZirType::F64 | ZirType::F32)
            && let Some(n) = exp.to_i64()
            && (2..=16).contains(&n)
        {
            return emit_small_pow_mul(builder, rid, va, n as u32, fact, span);
        }
        let vb_int = builder
            .emit_const(rid, ConstVal::Int(exp), EdgeFact::typed(ZirType::Int), span)?
            .1;
        return emit_prim_val(builder, rid, PrimOp::Pow, &[va, vb_int], fact, span);
    }
    let vb = lowered.get(&b).copied().unwrap_or(ValueId(0));
    emit_prim_val(builder, rid, PrimOp::Pow, &[va, vb], fact, span)
}

fn exact_int_exp(arena: &SymArena, id: SymId) -> Option<Int> {
    match arena.get(id)? {
        SymNode::ConstInt(n) => Some(n.clone()),
        SymNode::ConstRat(r) if r.is_integer() => Some(r.num()),
        SymNode::ConstF64(f) => {
            let v = f.get();
            if v.is_finite()
                && v.fract() == 0.0
                && (-9_007_199_254_740_992.0..=9_007_199_254_740_992.0).contains(&v)
            {
                Some(Int::from(v as i64))
            } else {
                None
            }
        }
        SymNode::ConstF32(f) => {
            let v = f64::from(f.get());
            if v.is_finite() && v.fract() == 0.0 && (-16_777_216.0..=16_777_216.0).contains(&v) {
                Some(Int::from(v as i64))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn emit_small_pow_mul(
    builder: &mut ModuleBuilder,
    rid: RegionId,
    base: ValueId,
    mut exp: u32,
    fact: EdgeFact,
    span: Span,
) -> Result<ValueId, SymRefusal> {
    let mut cur = base;
    let mut acc: Option<ValueId> = None;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = Some(match acc {
                None => cur,
                Some(prev) => {
                    emit_prim_val(builder, rid, PrimOp::Mul, &[prev, cur], fact.clone(), span)?
                }
            });
        }
        exp >>= 1;
        if exp > 0 {
            cur = emit_prim_val(builder, rid, PrimOp::Mul, &[cur, cur], fact.clone(), span)?;
        }
    }
    Ok(acc.unwrap_or(base))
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

#[expect(
    clippy::too_many_arguments,
    reason = "lifts one value inside a boolean Gamma branch"
)]
pub(super) fn lift_gamma_val(
    module: &ZirModule,
    outer_region: RegionId,
    branch_rid: RegionId,
    vid: ValueId,
    assumptions: &mut BinderAssumptions,
    local_lifted: &FastHashMap<ValueId, SymId>,
    arena: &mut SymArena,
    math: &JvpMathCatalog,
) -> Result<SymId, SymRefusal> {
    match module.values.get(vid).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam { region: pr, index }) if pr == outer_region => {
            let carrier = assumptions
                .get(index)
                .map_or(SymCarrier::Bool, |s| s.carrier);
            Ok(arena.var(index, carrier))
        }
        Some(ValueOrigin::NodeOutput { node, .. }) => {
            let node_reg = module.nodes.get(node).map_or(branch_rid, |n| n.region);
            super::zir::lift_node(
                module,
                outer_region,
                node_reg,
                node,
                assumptions,
                local_lifted,
                arena,
                math,
            )
        }
        _ => Err(SymRefusal::UnsupportedZirRegion {
            region: branch_rid,
            reason: "unsupported value in boolean gamma branch",
        }),
    }
}

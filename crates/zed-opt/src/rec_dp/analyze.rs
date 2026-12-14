//! Fail-closed eligibility analysis for naive recursion -> bottom-up DP
//! lowering (`Wave O22A`): pure single-result functions with `d >= 1`
//! integer recursion indices shifted by constant affine offsets in `>= 2`
//! direct self-calls, invariant parameters forwarded unchanged, and an acyclic
//! dependence cone certified by [`super::affine_wf`].

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, IdSpan, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use super::affine_wf::{AffineWavefrontShape, solve_affine_wavefront};
use super::analyze_domain::{DomainInput, ParamDomain, path_conditions, plan_domain};
use super::guard::{GuardArena, GuardCtx, const_int_of};
pub(crate) use super::special_func_mask;

/// Maximum number of recursion indices lowered.
pub(crate) const MAX_REC_DIMS: usize = 6;
/// Maximum absolute dependence component (ring / register lag).
pub(crate) const MAX_LAG: i64 = 8;
/// Maximum number of direct self-call sites analyzed per function.
const MAX_SELF_CALLS: usize = 64;
/// Maximum value-resolution chain length (`LoadParam` / `Gamma` forwarding).
const MAX_RESOLVE_STEPS: usize = 64;

/// Fail-closed rejection reasons (counted in [`super::RecDpStats`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reject {
    /// `@cryptosafe`, `@memoized`, FFI, intrinsic, AD, or tier-variant function.
    Special,
    /// Not a single-`int`-result function body or malformed structure.
    Shape,
    /// Disallowed node (ports, closures, loops, effects, foreign calls).
    Impure,
    /// Fewer than two direct self-calls.
    NotRecursive,
    /// Non-affine / non-constant / permuted recursion arguments.
    Params,
    /// Zero, oversized, or too many dependence vectors.
    Deps,
    /// No separating hyperplane (cyclic dependence cone).
    Cyclic,
    /// Base cases do not provably bound the dependence region.
    Domain,
}

/// One recursion index lowered to a DP loop axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DimPlan {
    /// Function parameter position of this index.
    pub(crate) param: usize,
    /// `+1` when every dependence component is `>= 0` (index decreases along
    /// recursion, loop ascends), `-1` when every component is `<= 0`.
    pub(crate) sigma: i64,
    /// Constant far-side bound proven by base cases (`lo` for `+1`, `hi` for `-1`).
    pub(crate) anchor: Option<i64>,
    /// `max_k |d_{k,r}|`.
    pub(crate) max_lag: i64,
}

/// How inputs outside the anchored DP domain are evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ElseKind {
    /// Provably a base case: the body is evaluated with dead self-calls.
    BaseDirect,
    /// Exact original semantics: the body is evaluated with real self-calls.
    Fallback,
}

/// Linear constant-coefficient 1D recurrence `f(n) = sum a_l f(n - l) + c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MatrixPlan {
    /// `a_1 ..= a_L`.
    pub(crate) coeffs: Vec<i64>,
    /// Affine constant `c`.
    pub(crate) constant: i64,
    /// First index `n0` taking the recursive branch (`n0 - L ..= n0 - 1` are base).
    pub(crate) n0: i64,
}

/// Selected lowering strategy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DpMode {
    /// `O(L^3 log n)` repeated matrix squaring (`d == 1`, linear).
    Matrix(MatrixPlan),
    /// `O(n)`-time `L`-register rolling `Theta` (`d == 1`).
    Rolling,
    /// `d >= 2` nested `Theta` with an outer-axis slab ring.
    Slab,
}

/// Complete certified lowering plan for one recursive function.
#[derive(Clone, Debug)]
pub(crate) struct RecDpPlan {
    pub(crate) func: FuncId,
    pub(crate) body: RegionId,
    /// Self-call node and its dependence index.
    pub(crate) calls: Vec<(NodeId, usize)>,
    /// Deduplicated dependence vectors (`d_k = p - p_src`) in index order.
    pub(crate) deps: Vec<Vec<i64>>,
    pub(crate) dims: Vec<DimPlan>,
    pub(crate) shape: AffineWavefrontShape,
    pub(crate) mode: DpMode,
    pub(crate) else_kind: ElseKind,
    /// Declared result fact of the function.
    pub(crate) result_fact: EdgeFact,
}

/// Region-tree facts collected by [`scan_body`].
pub(crate) struct BodyScan {
    /// `Gamma` branch region -> `(gamma node, branch index)`.
    pub(crate) parent: DenseMap<RegionId, (NodeId, usize)>,
    /// `ElseHandle` child region -> enclosing `ElseHandle` node.
    pub(crate) else_parent: DenseMap<RegionId, NodeId>,
    /// Direct self-call nodes.
    pub(crate) calls: Vec<NodeId>,
    /// Maximum simultaneously live direct self-calls along any single execution path.
    pub(crate) max_path_calls: usize,
}

/// Analyzes `fid`, returning a certified plan or a fail-closed rejection.
pub(crate) fn analyze_func(
    module: &ZirModule,
    fid: FuncId,
    special: &[bool],
) -> Result<RecDpPlan, Reject> {
    if special.get(fid.index()).copied().unwrap_or(true) {
        return Err(Reject::Special);
    }
    let body = module.funcs.get(fid).ok_or(Reject::Shape)?.body;
    let reg = module.regions.get(body).ok_or(Reject::Shape)?;
    let params = reg.params.clone();
    let result_fact = match reg.results.as_slice() {
        [r] => module.edge_fact(*r).cloned().ok_or(Reject::Shape)?,
        _ => return Err(Reject::Shape),
    };
    if result_fact.ty != ZirType::Int
        || params.iter().any(|&p| {
            module
                .edge_fact(p)
                .is_none_or(|f| matches!(f.ty, ZirType::State(_)))
        })
    {
        return Err(Reject::Shape);
    }
    let scan = scan_body(module, fid, body)?;
    if scan.max_path_calls < 2 {
        return Err(Reject::NotRecursive);
    }
    if scan.calls.len() > MAX_SELF_CALLS {
        return Err(Reject::Deps);
    }
    let resolve = |v: ValueId| resolve_value(module, body, &scan.parent, v);
    let (rec_pos, raw_deps) = extract_deps(module, &params, &scan.calls, &resolve)?;
    let (deps, calls) = dedup_deps(&scan.calls, raw_deps);
    let shape = solve_affine_wavefront(rec_pos.len(), &deps).map_err(|_| Reject::Cyclic)?;
    let rec_params: Vec<ValueId> = rec_pos.iter().map(|&j| params[j]).collect();
    let doms = rec_params
        .iter()
        .map(|&p| ParamDomain::of_fact(module.edge_fact(p)))
        .collect::<Option<Vec<_>>>()
        .ok_or(Reject::Params)?;
    let ctx = GuardCtx {
        module,
        rec_params: &rec_params,
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    let pcs = path_conditions(&ctx, &mut arena, &scan, body, &calls);
    let input = DomainInput {
        body,
        parent: &scan.parent,
        pcs: &pcs,
        calls: &calls,
        deps: &deps,
        rec_pos: &rec_pos,
        doms: &doms,
    };
    let dom_plan = plan_domain(&ctx, &mut arena, &input)?;
    Ok(RecDpPlan {
        func: fid,
        body,
        calls,
        deps,
        dims: dom_plan.dims,
        shape,
        mode: dom_plan.mode,
        else_kind: dom_plan.else_kind,
        result_fact,
    })
}

enum ChildGroup {
    Gamma(IdSpan),
    Else(RegionId, IdSpan, Option<RegionId>),
}

/// Walks the body region tree, admitting only pure scalar/collection-query
/// primitives, constants, parameter loads, `Gamma`, and direct self-calls.
pub(crate) fn scan_body(
    module: &ZirModule,
    fid: FuncId,
    body: RegionId,
) -> Result<BodyScan, Reject> {
    let mut scan = BodyScan {
        parent: DenseMap::with_capacity(module.regions.len()),
        else_parent: DenseMap::with_capacity(module.regions.len()),
        calls: Vec::new(),
        max_path_calls: 0,
    };
    let mut order: Vec<(RegionId, usize, Vec<ChildGroup>)> = Vec::new();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let reg = module.regions.get(rid).ok_or(Reject::Shape)?;
        let (mut local_calls, mut groups) = (0usize, Vec::new());
        for &nid in &reg.nodes {
            let node = module.nodes.get(nid).ok_or(Reject::Shape)?;
            match node.kind {
                NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
                NodeKind::Return if rid == body => {}
                NodeKind::Prim(op) if prim_allowed(op) => {}
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if callee == fid => {
                    if module.node_outputs(nid).unwrap_or(&[]).len() != 1 {
                        return Err(Reject::Shape);
                    }
                    scan.calls.push(nid);
                    local_calls += 1;
                    continue;
                }
                NodeKind::Gamma { branches } => {
                    let brs = module.gamma_branches(branches).ok_or(Reject::Shape)?;
                    for (b, &br) in brs.iter().enumerate() {
                        scan.parent.insert(br, (nid, b));
                        stack.push(br);
                    }
                    groups.push(ChildGroup::Gamma(branches));
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    let arm_slice = module.else_arms(arms).ok_or(Reject::Shape)?;
                    scan.else_parent.insert(eb, nid);
                    stack.push(eb);
                    for arm in arm_slice {
                        scan.else_parent.insert(arm.handler, nid);
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        scan.else_parent.insert(d, nid);
                        stack.push(d);
                    }
                    groups.push(ChildGroup::Else(eb, arms, default_arm));
                }
                _ => return Err(Reject::Impure),
            }
            let impure = module
                .node_outputs(nid)
                .unwrap_or(&[])
                .iter()
                .any(|&v| module.edge_fact(v).is_none_or(|f| f.purity != Purity::Pure));
            if impure {
                return Err(Reject::Impure);
            }
        }
        order.push((rid, local_calls, groups));
    }
    scan.calls.sort_unstable();
    scan.max_path_calls = max_path_self_calls(module, body, order);
    Ok(scan)
}

/// Maximum direct self-calls executed along any single path through `body`.
fn max_path_self_calls(
    module: &ZirModule,
    body: RegionId,
    order: Vec<(RegionId, usize, Vec<ChildGroup>)>,
) -> usize {
    let mut live: DenseMap<RegionId, usize> = DenseMap::with_capacity(module.regions.len());
    for (rid, mut count, groups) in order.into_iter().rev() {
        for g in groups {
            count += match g {
                ChildGroup::Gamma(brs) => module
                    .gamma_branches(brs)
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|&r| live.get(r).copied())
                    .max()
                    .unwrap_or(0),
                ChildGroup::Else(eb, arms, def) => {
                    let arm_max = module
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .map(|a| a.handler)
                        .chain(def)
                        .filter_map(|r| live.get(r).copied())
                        .max()
                        .unwrap_or(0);
                    live.get(eb).copied().unwrap_or(0) + arm_max
                }
            };
        }
        live.insert(rid, count);
    }
    live.get(body).copied().unwrap_or(0)
}

/// Pure, effect-free primitives admitted in a lowered body (no closures,
/// no in-place mutation, no unbounded-growth `Pow`/`Shl`).
const fn prim_allowed(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Div
            | P::Mod
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::Shr
            | P::TupleMake
            | P::TupleGet(_)
            | P::ArrayMake
            | P::ArrayGet
            | P::ArrayLen
            | P::AtomTag
            | P::AtomPayload
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::RecordMake
            | P::RecordGet(_)
            | P::MapGet
            | P::MapLen
            | P::MapContains
            | P::SetContains
            | P::SetLen
            | P::BytesLen
            | P::BytesGet
            | P::StrCharAt
            | P::StrByteAt
            | P::StrLen
            | P::StrByteLen
            | P::CastToInt
            | P::CastToF64
    )
}

/// Follows root `LoadParam` outputs and `Gamma` branch parameters back to the
/// forwarded source value (bounded, fail-safe: returns the last value reached).
pub(crate) fn resolve_value(
    module: &ZirModule,
    body: RegionId,
    parent: &DenseMap<RegionId, (NodeId, usize)>,
    mut v: ValueId,
) -> ValueId {
    for _ in 0..MAX_RESOLVE_STEPS {
        let Some(def) = module.values.get(v) else {
            return v;
        };
        let next = match def.origin {
            ValueOrigin::NodeOutput { node, .. } => module.nodes.get(node).and_then(|n| {
                let NodeKind::LoadParam { index } = n.kind else {
                    return None;
                };
                module
                    .regions
                    .get(n.region)?
                    .params
                    .get(index as usize)
                    .copied()
            }),
            ValueOrigin::RegionParam { region, index } if region != body => parent
                .get(region)
                .and_then(|&(g, _)| module.node_inputs(g)?.get(1 + index as usize).copied()),
            ValueOrigin::RegionParam { .. } => None,
        };
        match next {
            Some(n) if n != v => v = n,
            _ => return v,
        }
    }
    v
}

/// `Some((param, d))` when `v == params[param] - d` with constant `d`.
fn affine_arg(
    module: &ZirModule,
    params: &[ValueId],
    resolve: &dyn Fn(ValueId) -> ValueId,
    v: ValueId,
) -> Option<(usize, i64)> {
    let v = resolve(v);
    if let Some(j) = params.iter().position(|&p| p == v) {
        return Some((j, 0));
    }
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(v)?.origin else {
        return None;
    };
    let ins = module.node_inputs(node)?;
    let (a, b) = (resolve(*ins.first()?), resolve(*ins.get(1)?));
    let param_of = |x: ValueId| params.iter().position(|&p| p == x);
    match module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::Sub) => Some((param_of(a)?, const_int_of(module, b)?)),
        NodeKind::Prim(PrimOp::Add) => match (param_of(a), param_of(b)) {
            (Some(j), None) => Some((j, const_int_of(module, b)?.checked_neg()?)),
            (None, Some(j)) => Some((j, const_int_of(module, a)?.checked_neg()?)),
            _ => None,
        },
        _ => None,
    }
}

/// Classifies parameters and extracts one dependence vector per self-call.
/// Returns the recursion parameter positions and per-call vectors.
fn extract_deps(
    module: &ZirModule,
    params: &[ValueId],
    calls: &[NodeId],
    resolve: &dyn Fn(ValueId) -> ValueId,
) -> Result<(Vec<usize>, Vec<Vec<i64>>), Reject> {
    let mut offsets: Vec<Vec<i64>> = Vec::with_capacity(calls.len());
    for &call in calls {
        let args = module.node_inputs(call).ok_or(Reject::Shape)?;
        if args.len() != params.len() {
            return Err(Reject::Params);
        }
        let mut row = Vec::with_capacity(args.len());
        for (j, &a) in args.iter().enumerate() {
            match affine_arg(module, params, resolve, a) {
                Some((pj, d)) if pj == j && d.abs() <= MAX_LAG => row.push(d),
                _ => return Err(Reject::Params),
            }
        }
        offsets.push(row);
    }
    let rec_pos: Vec<usize> = (0..params.len())
        .filter(|&j| offsets.iter().any(|row| row[j] != 0))
        .collect();
    if rec_pos.is_empty() || rec_pos.len() > MAX_REC_DIMS {
        return Err(Reject::Params);
    }
    let int_typed = rec_pos.iter().all(|&j| {
        module
            .edge_fact(params[j])
            .is_some_and(|f| f.ty == ZirType::Int)
    });
    if !int_typed {
        return Err(Reject::Params);
    }
    let deps: Vec<Vec<i64>> = offsets
        .iter()
        .map(|row| rec_pos.iter().map(|&j| row[j]).collect())
        .collect();
    if deps.iter().any(|d: &Vec<i64>| d.iter().all(|&c| c == 0)) {
        return Err(Reject::Deps);
    }
    Ok((rec_pos, deps))
}

/// Deduplicates dependence vectors (sorted) and maps every call to its index.
fn dedup_deps(calls: &[NodeId], raw: Vec<Vec<i64>>) -> (Vec<Vec<i64>>, Vec<(NodeId, usize)>) {
    let mut uniq = raw.clone();
    uniq.sort();
    uniq.dedup();
    let mapped = calls
        .iter()
        .zip(&raw)
        .map(|(&c, d)| (c, uniq.binary_search(d).unwrap_or(0)))
        .collect();
    (uniq, mapped)
}

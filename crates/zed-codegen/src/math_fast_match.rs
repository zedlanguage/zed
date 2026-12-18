//! Strict guard-only structural recognition for prelude scalar `f64 -> f64`
//! fast-math functions (`exp`, `sin`, `cos`, `log`, `sqrt`) and inlined 2-arg
//! prelude helpers (`alg_trig_cw(x, 0.0|1.0)`, `alg_ln_r(x, 0.0)`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, IntrinsicId, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::math_fast::FastMathOp;

pub(crate) struct FuncScan {
    pub(crate) consts: FastHashSet<u64>,
    pub(crate) unique_callees: Vec<FuncId>,
    pub(crate) total_callees: usize,
    pub(crate) self_calls: usize,
    pub(crate) single_call: Option<NodeId>,
    pub(crate) has_non_guard_prim: bool,
    pub(crate) has_extra_ctrl: bool,
    pub(crate) has_gamma: bool,
    pub(crate) has_theta: bool,
    pub(crate) parent_gamma: FastHashMap<RegionId, NodeId>,
}

fn is_const_only_value(zir: &ZirModule, vid: ValueId, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) = zir.values.get(vid).map(|d| d.origin)
    else {
        return false;
    };
    match zir.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Const(_)) => true,
        Some(NodeKind::Prim(PrimOp::Div | PrimOp::Neg)) => zir
            .node_inputs(node)
            .is_some_and(|ins| ins.iter().all(|&v| is_const_only_value(zir, v, depth - 1))),
        _ => false,
    }
}

fn is_guard_only_prim(zir: &ZirModule, nid: NodeId, op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
    ) || (matches!(op, PrimOp::Div | PrimOp::Neg)
        && zir
            .node_inputs(nid)
            .is_some_and(|ins| ins.iter().all(|&v| is_const_only_value(zir, v, 3))))
}

#[cfg(test)]
pub(crate) fn scan_func_shape(zir: &ZirModule, body: RegionId) -> FuncScan {
    scan_func_shape_with_self(zir, body, None)
}

pub(crate) fn scan_func_shape_with_self(
    zir: &ZirModule,
    body: RegionId,
    self_fid: Option<FuncId>,
) -> FuncScan {
    let (mut stack, mut visited, mut tmp) = (vec![body], FastHashSet::default(), Vec::new());
    let (mut consts, mut seen_callees, mut unique_callees) =
        (FastHashSet::default(), FastHashSet::default(), Vec::new());
    let (mut total_callees, mut self_calls, mut single_call) = (0usize, 0usize, None);
    let (mut has_non_guard_prim, mut has_extra_ctrl, mut has_gamma, mut has_theta) =
        (false, false, false, false);
    let mut parent_gamma = FastHashMap::default();
    while let Some(rid) = stack.pop() {
        if !visited.insert(rid) {
            continue;
        }
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Const(cid) => {
                    if let Some(ConstVal::F64(f)) = zir.const_val(cid) {
                        consts.insert(f.get().to_bits());
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    total_callees += 1;
                    if self_fid == Some(callee) {
                        self_calls += 1;
                    } else {
                        single_call = (total_callees == 1).then_some(nid);
                        if seen_callees.insert(callee) {
                            unique_callees.push(callee);
                        }
                    }
                }
                NodeKind::Prim(op) => has_non_guard_prim |= !is_guard_only_prim(zir, nid, op),
                NodeKind::Gamma { branches } => {
                    has_gamma = true;
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        parent_gamma.insert(br, nid);
                    }
                }
                NodeKind::Theta { .. } => {
                    has_theta = true;
                    has_extra_ctrl = true;
                }
                NodeKind::LoadParam { .. } | NodeKind::Return => {}
                _ => has_extra_ctrl = true,
            }
            tmp.clear();
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut tmp);
            stack.extend(tmp.iter().copied());
        }
    }
    FuncScan {
        consts,
        unique_callees,
        total_callees,
        self_calls,
        single_call,
        has_non_guard_prim,
        has_extra_ctrl,
        has_gamma,
        has_theta,
        parent_gamma,
    }
}

fn has_f64(scan: &FuncScan, v: f64) -> bool {
    scan.consts.contains(&v.to_bits())
}

fn all_consts_allowed(scan: &FuncScan, allowed: &[f64]) -> bool {
    scan.consts
        .iter()
        .all(|&bits| f64::from_bits(bits).is_nan() || allowed.iter().any(|&a| a.to_bits() == bits))
}

fn call_arg0_is_raw_param(
    zir: &ZirModule,
    body: RegionId,
    scan: &FuncScan,
    call_nid: NodeId,
) -> bool {
    let Some(body_param0) = zir
        .regions
        .get(body)
        .and_then(|r| r.params.first().copied())
    else {
        return false;
    };
    let Some(mut cur) = zir.node_inputs(call_nid).and_then(|i| i.first().copied()) else {
        return false;
    };
    for _ in 0..32 {
        if cur == body_param0 {
            return true;
        }
        let Some(def) = zir.values.get(cur) else {
            return false;
        };
        cur = match def.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => {
                let Some(NodeKind::LoadParam { index }) = zir.nodes.get(node).map(|n| n.kind)
                else {
                    return false;
                };
                let Some(&p) = zir
                    .regions
                    .get(def.region)
                    .and_then(|r| r.params.get(index as usize))
                else {
                    return false;
                };
                p
            }
            ValueOrigin::RegionParam { region, index } => {
                let Some(&gnid) = scan.parent_gamma.get(&region) else {
                    return false;
                };
                let Some(&cap) = zir
                    .node_inputs(gnid)
                    .and_then(|i| i.get(1 + index as usize))
                else {
                    return false;
                };
                cap
            }
            _ => return false,
        };
    }
    false
}

fn call_returns_directly(
    zir: &ZirModule,
    body: RegionId,
    scan: &FuncScan,
    call_nid: NodeId,
) -> bool {
    let Some([mut cur]) = zir
        .node_outputs(call_nid)
        .and_then(|o| <[ValueId; 1]>::try_from(o).ok())
    else {
        return false;
    };
    for _ in 0..32 {
        let Some(owner_rid) = zir.values.get(cur).map(|d| d.region) else {
            return false;
        };
        let Some(reg) = zir.regions.get(owner_rid) else {
            return false;
        };
        if reg.results != [cur] {
            return false;
        }
        let used_in_body = reg.nodes.iter().any(|&nid| {
            !matches!(zir.nodes.get(nid).map(|n| n.kind), Some(NodeKind::Return))
                && zir.node_inputs(nid).is_some_and(|ins| ins.contains(&cur))
        });
        if used_in_body {
            return false;
        }
        if owner_rid == body {
            return true;
        }
        let Some(&gnid) = scan.parent_gamma.get(&owner_rid) else {
            return false;
        };
        let Some([gout]) = zir
            .node_outputs(gnid)
            .and_then(|o| <[ValueId; 1]>::try_from(o).ok())
        else {
            return false;
        };
        cur = gout;
    }
    false
}

fn any_callee_has_all(zir: &ZirModule, callees: &[FuncId], vals: &[f64]) -> bool {
    callees.iter().any(|&c| {
        zir.funcs.get(c).is_some_and(|fd| {
            let s = scan_func_shape_with_self(zir, fd.body, None);
            vals.iter().all(|&v| has_f64(&s, v))
        })
    })
}

fn resolve_const_f64(zir: &ZirModule, vid: ValueId) -> Option<f64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::F64(f) => Some(f.get()),
        _ => None,
    }
}

fn classify_transparent_wrapper(zir: &ZirModule, scan: &FuncScan) -> Option<FastMathOp> {
    const GUARD_FLOATS: [f64; 5] = [0.0, -0.0, 1.0, f64::INFINITY, f64::NEG_INFINITY];
    if has_f64(scan, 709.782_712_893_384)
        && has_f64(scan, -745.133_219_101_941_2)
        && all_consts_allowed(
            scan,
            &[
                709.782_712_893_384,
                -745.133_219_101_941_2,
                0.0,
                -0.0,
                1.0,
                f64::INFINITY,
                f64::NEG_INFINITY,
            ],
        )
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[11.090_354_888_959_125, 0.346_573_590_279_972_64],
        )
    {
        return Some(FastMathOp::Exp);
    }
    if !scan.has_gamma
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[
                1.570_796_310_901_641_8,
                1.589_325_471_229_585_7e-8,
                6.123_233_932_053_594e-17,
            ],
        )
    {
        if has_f64(scan, 0.0) && all_consts_allowed(scan, &[0.0]) {
            return Some(FastMathOp::Sin);
        }
        if has_f64(scan, 1.0) && all_consts_allowed(scan, &[1.0]) {
            return Some(FastMathOp::Cos);
        }
    }
    if has_f64(scan, 0.0)
        && all_consts_allowed(scan, &GUARD_FLOATS)
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[
                16_777_216.0,
                core::f64::consts::SQRT_2,
                core::f64::consts::FRAC_1_SQRT_2,
                core::f64::consts::LN_2,
            ],
        )
    {
        return Some(FastMathOp::Ln);
    }
    (has_f64(scan, 0.0)
        && has_f64(scan, 1.0)
        && all_consts_allowed(scan, &GUARD_FLOATS)
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[16_777_216.0, 1.0 / 16_777_216.0, 4096.0, 0.000_244_140_625],
        ))
    .then_some(FastMathOp::Sqrt)
}

const TRIG_ALLOWED_CONSTS: &[f64] = &[
    core::f64::consts::FRAC_PI_2,
    core::f64::consts::PI,
    core::f64::consts::FRAC_PI_4,
    core::f64::consts::TAU,
    0.0,
    -0.0,
    1.0,
    -1.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
];

const SQRT_INLINED_REQUIRED_CONSTS: &[f64] =
    &[16_777_216.0, 1.0 / 16_777_216.0, 4096.0, 0.000_244_140_625];

const SQRT_INLINED_ALLOWED_CONSTS: &[f64] = &[
    0.0,
    -0.0,
    1.0,
    f64::INFINITY,
    f64::NEG_INFINITY,
    16_777_216.0,
    1.0 / 16_777_216.0,
    4096.0,
    0.000_244_140_625,
];

/// Structurally recognizes prelude `exp`, `sin`, `cos`, `log` (`ln`), and `sqrt`
/// in `zir` without relying on symbol names, requiring strict guard-only wrapper
/// semantics so user functions wrapping or inlining prelude math are never hijacked.
pub(crate) fn classify_prelude_math_func(zir: &ZirModule, fid: FuncId) -> Option<FastMathOp> {
    let fdef = zir.funcs.get(fid)?;
    let reg = zir.regions.get(fdef.body)?;
    if reg.params.len() != 1 || reg.results.len() != 1 {
        return None;
    }
    let is_float = |v: ValueId| {
        zir.edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::F64 | ZirType::F32))
    };
    if !is_float(reg.params[0]) || !is_float(reg.results[0]) {
        return None;
    }
    if zir
        .intrinsics
        .iter()
        .any(|t| t.func == fid && t.id == IntrinsicId::MathSqrt)
    {
        return Some(FastMathOp::Sqrt);
    }
    let scan = scan_func_shape_with_self(zir, fdef.body, Some(fid));
    if scan.has_non_guard_prim || scan.has_extra_ctrl {
        return None;
    }
    let is_transparent = scan.total_callees == 1
        && scan.self_calls == 0
        && scan.single_call.is_some_and(|nid| {
            call_arg0_is_raw_param(zir, fdef.body, &scan, nid)
                && call_returns_directly(zir, fdef.body, &scan, nid)
        });
    if is_transparent && let Some(op) = classify_transparent_wrapper(zir, &scan) {
        return Some(op);
    }
    let is_trig = has_f64(&scan, core::f64::consts::FRAC_PI_2)
        && has_f64(&scan, core::f64::consts::PI)
        && has_f64(&scan, core::f64::consts::FRAC_PI_4)
        && all_consts_allowed(&scan, TRIG_ALLOWED_CONSTS)
        && scan.self_calls > 0
        && any_callee_has_all(zir, &scan.unique_callees, &[core::f64::consts::TAU]);
    if is_trig {
        return match scan.self_calls {
            1 => Some(FastMathOp::Cos),
            2 => Some(FastMathOp::Sin),
            _ => None,
        };
    }
    let is_inlined_sqrt = scan.total_callees == 0
        && scan.self_calls == 0
        && has_f64(&scan, 0.0)
        && has_f64(&scan, 1.0)
        && SQRT_INLINED_REQUIRED_CONSTS
            .iter()
            .all(|&v| has_f64(&scan, v))
        && all_consts_allowed(&scan, SQRT_INLINED_ALLOWED_CONSTS);
    is_inlined_sqrt.then_some(FastMathOp::Sqrt)
}

/// Recognizes an inlined 2-argument prelude Cody-Waite trig call
/// `alg_trig_cw(x, 0.0)` (`Sin`) / `alg_trig_cw(x, 1.0)` (`Cos`) or inlined
/// positive-domain `alg_ln_r(x, 0.0)` (`Ln`).
pub(crate) fn classify_prelude_trig_cw_call(
    zir: &ZirModule,
    fid: FuncId,
    selector_vid: ValueId,
) -> Option<FastMathOp> {
    let fdef = zir.funcs.get(fid)?;
    let reg = zir.regions.get(fdef.body)?;
    if reg.params.len() != 2 || reg.results.len() != 1 {
        return None;
    }
    let is_f64 = |v: ValueId| zir.edge_fact(v).is_some_and(|f| f.ty == ZirType::F64);
    if !is_f64(reg.params[0]) || !is_f64(reg.params[1]) || !is_f64(reg.results[0]) {
        return None;
    }
    let sel = resolve_const_f64(zir, selector_vid)?;
    let scan = scan_func_shape_with_self(zir, fdef.body, Some(fid));
    let cw_ok = [
        1.570_796_310_901_641_8,
        1.589_325_471_229_585_7e-8,
        6.123_233_932_053_594e-17,
    ]
    .iter()
    .all(|&v| has_f64(&scan, v));
    if cw_ok {
        return if sel.to_bits() == 0.0f64.to_bits() {
            Some(FastMathOp::Sin)
        } else if sel.to_bits() == 1.0f64.to_bits() {
            Some(FastMathOp::Cos)
        } else {
            None
        };
    }
    let ln_r_ok = sel.to_bits() == 0.0f64.to_bits()
        && (scan.self_calls > 0 || scan.has_theta)
        && [
            16_777_216.0,
            24.0,
            core::f64::consts::SQRT_2,
            core::f64::consts::FRAC_1_SQRT_2,
            core::f64::consts::LN_2,
        ]
        .iter()
        .all(|&v| has_f64(&scan, v));
    ln_r_ok.then_some(FastMathOp::Ln)
}

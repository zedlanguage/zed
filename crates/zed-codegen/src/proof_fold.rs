//! Domain interval arithmetic and compile-time scalar folding helpers for
//! [`crate::proof_opts`].

use zed_ds::{DenseMap, Id};
use zed_num::{CanonF32, Int};
use zed_zir::{ConstVal, DomainSummary, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::proof_opts::{ConstScalar, NodeOptInfo, OptStats};
use crate::rt_arith::{zed_jit_i64_div_euclid, zed_jit_i64_rem_pos};

pub(crate) fn domain_fits_signed_i64(dom: &DomainSummary) -> bool {
    domain_i128_bounds(dom)
        .is_some_and(|(lo, hi)| lo >= i128::from(i64::MIN) && hi <= i128::from(i64::MAX))
}

pub(crate) fn domain_i128_bounds(dom: &DomainSummary) -> Option<(i128, i128)> {
    if dom.is_bottom {
        return None;
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
        && let Some(v) = cong.rem.to_i128()
    {
        return Some((v, v));
    }
    if let Some(vals) = &dom.finite_set
        && !vals.is_empty()
    {
        let (mut lo, mut hi, mut ok) = (i128::MAX, i128::MIN, true);
        for v in vals {
            if let Some(x) = v.to_i128() {
                lo = lo.min(x);
                hi = hi.max(x);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((lo, hi));
        }
    }
    if let Some(iv) = &dom.interval
        && let (Some(lo), Some(hi)) = (
            iv.lo.as_ref().and_then(Int::to_i128),
            iv.hi.as_ref().and_then(Int::to_i128),
        )
        && lo <= hi
    {
        return Some((lo, hi));
    }
    None
}

pub(crate) fn domain_singleton_i64(dom: &DomainSummary) -> Option<i64> {
    let (lo, hi) = domain_i128_bounds(dom)?;
    if lo == hi {
        i64::try_from(lo).ok()
    } else {
        None
    }
}

pub(crate) fn record_const_val(
    cv: &ConstVal,
    out: ValueId,
    known_consts: &mut DenseMap<ValueId, Option<ConstScalar>>,
    known_bounds: &mut DenseMap<ValueId, Option<(i128, i128)>>,
) {
    match cv {
        ConstVal::Unit => {
            known_consts.insert(out, Some(ConstScalar::Unit));
        }
        ConstVal::Bool(b) => {
            known_consts.insert(out, Some(ConstScalar::Bool(*b)));
        }
        ConstVal::Int(n) => {
            if let Some(k) = n.to_i64() {
                known_consts.insert(out, Some(ConstScalar::Int(k)));
            }
            if let Some(x) = n.to_i128() {
                known_bounds.insert(out, Some((x, x)));
            }
        }
        ConstVal::F64(f) => {
            known_consts.insert(out, Some(ConstScalar::F64Bits(f.get().to_bits())));
        }
        ConstVal::F32(f) => {
            known_consts.insert(out, Some(ConstScalar::F32Bits(f.get().to_bits())));
        }
        _ => {}
    }
}

pub(crate) fn check_arith_traps(
    op: PrimOp,
    inputs: &[ValueId],
    out: ValueId,
    known_bounds: &mut DenseMap<ValueId, Option<(i128, i128)>>,
    info: &mut NodeOptInfo,
    stats: &mut OptStats,
) {
    let (min64, max64) = (i128::from(i64::MIN), i128::from(i64::MAX));
    let fits = |lo: i128, hi: i128| lo >= min64 && hi <= max64;
    match (op, inputs) {
        (PrimOp::Neg, [a]) => {
            if let Some((lo, hi)) = known_bounds.get(*a).copied().flatten()
                && let (Some(nlo), Some(nhi)) = (hi.checked_neg(), lo.checked_neg())
            {
                known_bounds.insert(out, Some((nlo, nhi)));
                if fits(nlo, nhi) {
                    info.elide_overflow = true;
                    stats.elided_overflow_checks += 1;
                }
            }
        }
        (PrimOp::Abs, [a]) => {
            if let Some((lo, hi)) = known_bounds.get(*a).copied().flatten()
                && lo > min64
                && hi <= max64
            {
                let nhi = lo.abs().max(hi.abs());
                known_bounds.insert(out, Some((0, nhi)));
                info.elide_overflow = true;
                stats.elided_overflow_checks += 1;
            }
        }
        (PrimOp::Add | PrimOp::Sub | PrimOp::Mul, [a, b]) => {
            if let (Some((alo, ahi)), Some((blo, bhi))) = (
                known_bounds.get(*a).copied().flatten(),
                known_bounds.get(*b).copied().flatten(),
            ) && let Some((rlo, rhi)) = interval_binop(op, alo, ahi, blo, bhi)
            {
                known_bounds.insert(out, Some((rlo, rhi)));
                if fits(rlo, rhi) {
                    info.elide_overflow = true;
                    stats.elided_overflow_checks += 1;
                }
            }
        }
        (PrimOp::Div, [a, b]) => {
            if let Some((blo, bhi)) = known_bounds.get(*b).copied().flatten()
                && (blo > 0 || bhi < 0)
            {
                info.elide_div_zero = true;
                stats.elided_div_zero_checks += 1;
                let a_safe = known_bounds
                    .get(*a)
                    .copied()
                    .flatten()
                    .is_some_and(|(alo, _)| alo > min64)
                    || blo > -1
                    || bhi < -1;
                if a_safe {
                    info.elide_overflow = true;
                    stats.elided_overflow_checks += 1;
                }
            }
        }
        (PrimOp::Mod, [_, b]) => {
            if let Some((blo, _)) = known_bounds.get(*b).copied().flatten()
                && blo >= 1
            {
                info.elide_div_zero = true;
                info.elide_overflow = true;
                stats.elided_div_zero_checks += 1;
            }
        }
        _ => {}
    }
}

fn interval_binop(op: PrimOp, alo: i128, ahi: i128, blo: i128, bhi: i128) -> Option<(i128, i128)> {
    match op {
        PrimOp::Add => alo.checked_add(blo).zip(ahi.checked_add(bhi)),
        PrimOp::Sub => alo.checked_sub(bhi).zip(ahi.checked_sub(blo)),
        _ => {
            let (mut lo, mut hi) = (i128::MAX, i128::MIN);
            for (x, y) in [(alo, blo), (alo, bhi), (ahi, blo), (ahi, bhi)] {
                let p = x.checked_mul(y)?;
                lo = lo.min(p);
                hi = hi.max(p);
            }
            Some((lo, hi))
        }
    }
}

pub(crate) fn try_fold_prim(
    op: PrimOp,
    inputs: &[ValueId],
    consts: &DenseMap<ValueId, Option<ConstScalar>>,
) -> Option<ConstScalar> {
    match inputs {
        [a] => match (op, consts.get(*a).copied().flatten()?) {
            (PrimOp::Neg, ConstScalar::Int(x)) => x.checked_neg().map(ConstScalar::Int),
            (PrimOp::Abs, ConstScalar::Int(x)) => x.checked_abs().map(ConstScalar::Int),
            (PrimOp::Neg, ConstScalar::F32Bits(b)) => Some(ConstScalar::F32Bits(
                CanonF32::new(-f32::from_bits(b)).get().to_bits(),
            )),
            (PrimOp::Abs, ConstScalar::F32Bits(b)) => Some(ConstScalar::F32Bits(
                CanonF32::new(f32::from_bits(b).abs()).get().to_bits(),
            )),
            (PrimOp::Not, ConstScalar::Bool(b)) => Some(ConstScalar::Bool(!b)),
            (PrimOp::BitNot, ConstScalar::Int(x)) => Some(ConstScalar::Int(!x)),
            _ => None,
        },
        [a, b] => {
            let (ca, cb) = (
                consts.get(*a).copied().flatten()?,
                consts.get(*b).copied().flatten()?,
            );
            fold_binary_scalar(op, ca, cb)
        }
        _ => None,
    }
}

fn fold_binary_scalar(op: PrimOp, ca: ConstScalar, cb: ConstScalar) -> Option<ConstScalar> {
    match (ca, cb) {
        (ConstScalar::Int(x), ConstScalar::Int(y)) => match op {
            PrimOp::Add => x.checked_add(y).map(ConstScalar::Int),
            PrimOp::Sub => x.checked_sub(y).map(ConstScalar::Int),
            PrimOp::Mul => x.checked_mul(y).map(ConstScalar::Int),
            PrimOp::Div if y != 0 && !(x == i64::MIN && y == -1) => {
                Some(ConstScalar::Int(zed_jit_i64_div_euclid(x, y)))
            }
            PrimOp::Mod if y >= 1 => Some(ConstScalar::Int(zed_jit_i64_rem_pos(x, y))),
            PrimOp::Eq => Some(ConstScalar::Bool(x == y)),
            PrimOp::Ne => Some(ConstScalar::Bool(x != y)),
            PrimOp::Lt => Some(ConstScalar::Bool(x < y)),
            PrimOp::Le => Some(ConstScalar::Bool(x <= y)),
            PrimOp::Gt => Some(ConstScalar::Bool(x > y)),
            PrimOp::Ge => Some(ConstScalar::Bool(x >= y)),
            PrimOp::BitAnd => Some(ConstScalar::Int(x & y)),
            PrimOp::BitOr => Some(ConstScalar::Int(x | y)),
            PrimOp::BitXor => Some(ConstScalar::Int(x ^ y)),
            _ => None,
        },
        (ConstScalar::F32Bits(xb), ConstScalar::F32Bits(yb)) => {
            let (x, y) = (f32::from_bits(xb), f32::from_bits(yb));
            match op {
                PrimOp::Add => Some(ConstScalar::F32Bits(CanonF32::new(x + y).get().to_bits())),
                PrimOp::Sub => Some(ConstScalar::F32Bits(CanonF32::new(x - y).get().to_bits())),
                PrimOp::Mul => Some(ConstScalar::F32Bits(CanonF32::new(x * y).get().to_bits())),
                PrimOp::Div => Some(ConstScalar::F32Bits(CanonF32::new(x / y).get().to_bits())),
                PrimOp::Eq => Some(ConstScalar::Bool(x == y)),
                PrimOp::Ne => Some(ConstScalar::Bool(x != y)),
                PrimOp::Lt => Some(ConstScalar::Bool(x < y)),
                PrimOp::Le => Some(ConstScalar::Bool(x <= y)),
                PrimOp::Gt => Some(ConstScalar::Bool(x > y)),
                PrimOp::Ge => Some(ConstScalar::Bool(x >= y)),
                _ => None,
            }
        }
        (ConstScalar::Bool(x), ConstScalar::Bool(y)) => match op {
            PrimOp::And => Some(ConstScalar::Bool(x && y)),
            PrimOp::Or => Some(ConstScalar::Bool(x || y)),
            PrimOp::Xor => Some(ConstScalar::Bool(x ^ y)),
            PrimOp::Eq => Some(ConstScalar::Bool(x == y)),
            PrimOp::Ne => Some(ConstScalar::Bool(x != y)),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn static_gamma_choice(
    consts: &DenseMap<ValueId, Option<ConstScalar>>,
    sel: ValueId,
    br_count: usize,
) -> Option<usize> {
    match consts.get(sel).copied().flatten()? {
        ConstScalar::Bool(b) => {
            let idx = usize::from(b);
            (idx < br_count).then_some(idx)
        }
        ConstScalar::Int(k) => usize::try_from(k).ok().filter(|&i| i < br_count),
        _ => None,
    }
}

pub(crate) fn region_preorder(module: &ZirModule) -> Vec<RegionId> {
    let mut visited = vec![false; module.regions.len()];
    let mut order = Vec::with_capacity(module.regions.len());
    let mut stack = Vec::new();
    for (_, func) in module.funcs.iter_enumerated() {
        stack.push(func.body);
        drain_region_dfs(module, &mut visited, &mut stack, &mut order);
    }
    for (rid, _) in module.regions.iter_enumerated() {
        stack.push(rid);
        drain_region_dfs(module, &mut visited, &mut stack, &mut order);
    }
    order
}

fn drain_region_dfs(
    module: &ZirModule,
    visited: &mut [bool],
    stack: &mut Vec<RegionId>,
    order: &mut Vec<RegionId>,
) {
    while let Some(rid) = stack.pop() {
        if visited.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        visited[rid.index()] = true;
        order.push(rid);
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| &r.nodes)
            .iter()
            .rev()
        {
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, stack);
            }
        }
    }
}

pub(crate) fn compute_region_has_calls(module: &ZirModule, order: &[RegionId]) -> Vec<bool> {
    let mut has_calls = vec![false; module.regions.len()];
    for &rid in order.iter().rev() {
        let found = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes.iter().any(|&nid| {
                module
                    .nodes
                    .get(nid)
                    .is_some_and(|n| node_has_calls(module, n.kind, &has_calls))
            })
        });
        has_calls[rid.index()] = found;
    }
    has_calls
}

fn node_has_calls(module: &ZirModule, kind: NodeKind, region_calls: &[bool]) -> bool {
    let reg_call = |r: RegionId| region_calls.get(r.index()).copied().unwrap_or(true);
    match kind {
        NodeKind::Apply { .. } => true,
        NodeKind::Gamma { branches } => module
            .gamma_branches(branches)
            .is_none_or(|brs| brs.iter().any(|&br| reg_call(br))),
        NodeKind::ParBool { branches, .. } => module
            .par_bool_branches(branches)
            .is_none_or(|brs| brs.iter().any(|&br| reg_call(br))),
        NodeKind::Theta { body } => reg_call(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            reg_call(body)
                || module
                    .else_arms(arms)
                    .is_none_or(|list| list.iter().any(|a| reg_call(a.handler)))
                || default_arm.is_some_and(reg_call)
        }
        _ => false,
    }
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                stack.push(br);
            }
        }
        NodeKind::ParBool { branches, .. } => {
            for &br in module
                .par_bool_branches(branches)
                .unwrap_or(&[])
                .iter()
                .rev()
            {
                stack.push(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(def) = default_arm {
                stack.push(def);
            }
            for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                stack.push(arm.handler);
            }
            stack.push(body);
        }
        _ => {}
    }
}

//! General-purpose `LoopBodyProgram` local CSE, critical-path reassociation, and
//! peephole Cranelift SSA emission (`smin`/`smax`, fused `icmp+select`, `icmp+uextend`,
//! immediate folds) for 2D wavefront tile kernels (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;

use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyProgram, compute_loop_body_digest,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::wavefront_tiled) enum MinMaxKind {
    Min,
    Max,
}

/// Returns `true` iff `prog` has no `GuardFail`, `Div`, or `Mod` (safe for 4x unrolling).
pub(in crate::wavefront_tiled) fn body_can_fast_emit(prog: &LoopBodyProgram) -> bool {
    !prog.has_guard_fail
        && !prog.insts.iter().any(|i| {
            matches!(
                i,
                BodyInst::GuardFail { .. } | BodyInst::Bin(BodyBinOp::Div | BodyBinOp::Mod, _, _)
            )
        })
}

/// Returns `true` iff `prog` references parameter slot `param_idx`.
pub(in crate::wavefront_tiled) fn body_uses_param(prog: &LoopBodyProgram, param_idx: u32) -> bool {
    prog.insts
        .iter()
        .any(|i| matches!(i, BodyInst::Param(p) if *p == param_idx))
}

fn cmp_to_intcc(op: BodyBinOp) -> Option<IntCC> {
    match op {
        BodyBinOp::Eq => Some(IntCC::Equal),
        BodyBinOp::Ne => Some(IntCC::NotEqual),
        BodyBinOp::Lt => Some(IntCC::SignedLessThan),
        BodyBinOp::Le => Some(IntCC::SignedLessThanOrEqual),
        BodyBinOp::Gt => Some(IntCC::SignedGreaterThan),
        BodyBinOp::Ge => Some(IntCC::SignedGreaterThanOrEqual),
        _ => None,
    }
}

fn invert_intcc(cc: IntCC) -> IntCC {
    match cc {
        IntCC::Equal => IntCC::NotEqual,
        IntCC::NotEqual => IntCC::Equal,
        IntCC::SignedLessThan => IntCC::SignedGreaterThanOrEqual,
        IntCC::SignedLessThanOrEqual => IntCC::SignedGreaterThan,
        IntCC::SignedGreaterThan => IntCC::SignedLessThanOrEqual,
        IntCC::SignedGreaterThanOrEqual => IntCC::SignedLessThan,
        other => other,
    }
}

/// Local value numbering (CSE) over pure `BodyInst` slots so duplicated subexpressions
/// (e.g. `up + 1` computed before and inside a `Gamma` branch) share one slot and expose
/// `smin`/`smax` patterns to `match_minmax_select`.
pub(in crate::wavefront_tiled) fn dedup_body_insts(body: &LoopBodyProgram) -> LoopBodyProgram {
    let mut out: Vec<BodyInst> = Vec::with_capacity(body.insts.len());
    let mut remap: Vec<u32> = Vec::with_capacity(body.insts.len());
    let mut changed = false;
    for &inst in &body.insts {
        let mapped = match inst {
            BodyInst::Un(op, a) => BodyInst::Un(op, remap[a as usize]),
            BodyInst::Bin(op, a, b) => BodyInst::Bin(op, remap[a as usize], remap[b as usize]),
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => BodyInst::Select {
                cond: remap[cond as usize],
                then_val: remap[then_val as usize],
                else_val: remap[else_val as usize],
            },
            BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            } => BodyInst::GuardFail {
                cond: remap[cond as usize],
                fail_on_true,
                atom_id,
            },
            other => other,
        };
        if !matches!(mapped, BodyInst::GuardFail { .. })
            && let Some(prev) = out.iter().position(|&x| x == mapped)
        {
            remap.push(prev as u32);
            changed = true;
        } else {
            let idx = out.len() as u32;
            out.push(mapped);
            remap.push(idx);
        }
    }
    if !changed {
        return body.clone();
    }
    let result_slot = remap[body.result_slot as usize];
    let digest = compute_loop_body_digest(
        body.kind,
        body.param_count,
        &out,
        result_slot,
        body.has_guard_fail,
        body.module_alpha_digest,
    );
    LoopBodyProgram {
        kind: body.kind,
        param_count: body.param_count,
        insts: out,
        result_slot,
        has_guard_fail: body.has_guard_fail,
        module_alpha_digest: body.module_alpha_digest,
        digest,
    }
}

/// Recognizes a `BodyInst::Select` that computes `smin(x, y)` or `smax(x, y)`.
pub(in crate::wavefront_tiled) fn match_minmax_select(
    insts: &[BodyInst],
    slot: u32,
) -> Option<(MinMaxKind, u32, u32)> {
    let BodyInst::Select {
        cond,
        then_val,
        else_val,
    } = *insts.get(slot as usize)?
    else {
        return None;
    };
    let BodyInst::Bin(op, x, y) = *insts.get(cond as usize)? else {
        return None;
    };
    let is_lt = matches!(op, BodyBinOp::Lt | BodyBinOp::Le);
    let is_gt = matches!(op, BodyBinOp::Gt | BodyBinOp::Ge);
    if !is_lt && !is_gt {
        return None;
    }
    if then_val == x && else_val == y {
        Some((
            if is_lt {
                MinMaxKind::Min
            } else {
                MinMaxKind::Max
            },
            x,
            y,
        ))
    } else if then_val == y && else_val == x {
        Some((
            if is_lt {
                MinMaxKind::Max
            } else {
                MinMaxKind::Min
            },
            x,
            y,
        ))
    } else {
        None
    }
}

fn push_minmax(insts: &mut Vec<BodyInst>, kind: MinMaxKind, a: u32, b: u32) -> u32 {
    let cmp_op = match kind {
        MinMaxKind::Min => BodyBinOp::Lt,
        MinMaxKind::Max => BodyBinOp::Gt,
    };
    let c = insts.len() as u32;
    insts.push(BodyInst::Bin(cmp_op, a, b));
    let s = insts.len() as u32;
    insts.push(BodyInst::Select {
        cond: c,
        then_val: a,
        else_val: b,
    });
    s
}

/// Deduplicates pure subexpressions and reassociates chained `min`/`max` trees
/// (`smin(smin(a, b), c)`) so that operands transitively depending on `Param(3)` (`left`)
/// sit at the outermost `min`/`max`, shortening the loop-carried dependency chain for any
/// 2D DP recurrence.
pub(in crate::wavefront_tiled) fn reassociate_left_critical_path(
    body: &LoopBodyProgram,
) -> LoopBodyProgram {
    let body = dedup_body_insts(body);
    let n = body.insts.len();
    let mut left_dep = vec![false; n];
    for (i, &inst) in body.insts.iter().enumerate() {
        left_dep[i] = match inst {
            BodyInst::Param(3) => true,
            BodyInst::Un(_, a) => left_dep[a as usize],
            BodyInst::Bin(_, a, b) => left_dep[a as usize] || left_dep[b as usize],
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                left_dep[cond as usize]
                    || left_dep[then_val as usize]
                    || left_dep[else_val as usize]
            }
            BodyInst::GuardFail { cond, .. } => left_dep[cond as usize],
            BodyInst::Param(_) | BodyInst::ConstInt(_) | BodyInst::ConstBool(_) => false,
        };
    }

    let mut out = body.insts.clone();
    let mut remap: Vec<u32> = (0..n as u32).collect();
    let mut changed = false;

    for i in 0..n {
        let Some((kind, lhs, rhs)) = match_minmax_select(&body.insts, i as u32) else {
            continue;
        };
        let try_inner = |inner_slot: u32, outer_indep: u32| -> Option<(u32, u32, u32)> {
            if left_dep[outer_indep as usize] {
                return None;
            }
            let (ikind, a, b) = match_minmax_select(&body.insts, inner_slot)?;
            if ikind != kind {
                return None;
            }
            match (left_dep[a as usize], left_dep[b as usize]) {
                (true, false) => Some((b, outer_indep, a)),
                (false, true) => Some((a, outer_indep, b)),
                _ => None,
            }
        };
        let rew = try_inner(lhs, rhs).or_else(|| try_inner(rhs, lhs));
        if let Some((indep0, indep1, dep)) = rew {
            let off_path = push_minmax(
                &mut out,
                kind,
                remap[indep0 as usize],
                remap[indep1 as usize],
            );
            let combined = push_minmax(&mut out, kind, off_path, remap[dep as usize]);
            remap[i] = combined;
            changed = true;
        }
    }

    if !changed {
        return body;
    }
    let result_slot = remap[body.result_slot as usize];
    let digest = compute_loop_body_digest(
        body.kind,
        body.param_count,
        &out,
        result_slot,
        body.has_guard_fail,
        body.module_alpha_digest,
    );
    LoopBodyProgram {
        kind: body.kind,
        param_count: body.param_count,
        insts: out,
        result_slot,
        has_guard_fail: body.has_guard_fail,
        module_alpha_digest: body.module_alpha_digest,
        digest,
    }
}

fn mark_live_and_fused(prog: &LoopBodyProgram) -> (Vec<bool>, Vec<bool>) {
    let n = prog.insts.len();
    let mut live = vec![false; n];
    let mut uses = vec![0u32; n];
    let mut stack = vec![prog.result_slot as usize];
    while let Some(i) = stack.pop() {
        if i >= n || live[i] {
            continue;
        }
        live[i] = true;
        match prog.insts[i] {
            BodyInst::Un(_, a) => {
                uses[a as usize] += 1;
                stack.push(a as usize);
            }
            BodyInst::Bin(_, a, b) => {
                uses[a as usize] += 1;
                uses[b as usize] += 1;
                stack.push(a as usize);
                stack.push(b as usize);
            }
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                uses[cond as usize] += 1;
                uses[then_val as usize] += 1;
                uses[else_val as usize] += 1;
                stack.push(cond as usize);
                stack.push(then_val as usize);
                stack.push(else_val as usize);
            }
            BodyInst::GuardFail { cond, .. } => {
                uses[cond as usize] += 1;
                stack.push(cond as usize);
            }
            BodyInst::Param(_) | BodyInst::ConstInt(_) | BodyInst::ConstBool(_) => {}
        }
    }
    let mut fused_cmp = vec![false; n];
    for (i, &inst) in prog.insts.iter().enumerate() {
        if live[i]
            && let BodyInst::Select { cond, .. } = inst
            && uses[cond as usize] == 1
            && matches!(
                prog.insts[cond as usize],
                BodyInst::Bin(
                    BodyBinOp::Eq
                        | BodyBinOp::Ne
                        | BodyBinOp::Lt
                        | BodyBinOp::Le
                        | BodyBinOp::Gt
                        | BodyBinOp::Ge,
                    _,
                    _
                )
            )
        {
            fused_cmp[cond as usize] = true;
        }
    }
    (live, fused_cmp)
}

fn emit_select_fast(
    b: &mut FunctionBuilder<'_>,
    prog: &LoopBodyProgram,
    slot: u32,
    vals: &[Value],
) -> Value {
    if let Some((kind, x, y)) = match_minmax_select(&prog.insts, slot) {
        return match kind {
            MinMaxKind::Min => b.ins().smin(vals[x as usize], vals[y as usize]),
            MinMaxKind::Max => b.ins().smax(vals[x as usize], vals[y as usize]),
        };
    }
    let BodyInst::Select {
        cond,
        then_val,
        else_val,
    } = prog.insts[slot as usize]
    else {
        return b.ins().iconst(types::I64, 0);
    };
    if let BodyInst::Bin(op, x, y) = prog.insts[cond as usize]
        && let Some(cc) = cmp_to_intcc(op)
    {
        if let (BodyInst::ConstInt(tv), BodyInst::ConstInt(ev)) =
            (prog.insts[then_val as usize], prog.insts[else_val as usize])
        {
            if tv == 1 && ev == 0 {
                let c = b.ins().icmp(cc, vals[x as usize], vals[y as usize]);
                return b.ins().uextend(types::I64, c);
            }
            if tv == 0 && ev == 1 {
                let c = b
                    .ins()
                    .icmp(invert_intcc(cc), vals[x as usize], vals[y as usize]);
                return b.ins().uextend(types::I64, c);
            }
        }
        let c = b.ins().icmp(cc, vals[x as usize], vals[y as usize]);
        return b
            .ins()
            .select(c, vals[then_val as usize], vals[else_val as usize]);
    }
    let c = b.ins().icmp_imm_s(IntCC::NotEqual, vals[cond as usize], 0);
    b.ins()
        .select(c, vals[then_val as usize], vals[else_val as usize])
}

/// Emits peephole-optimized Cranelift SSA for a guard-free `LoopBodyProgram`:
/// fuses `Select(cmp)` into `smin`/`smax`, `icmp+uextend`, or direct `icmp+select`,
/// and folds constant `Add`/`Sub` into `iadd_imm_s`.
pub(in crate::wavefront_tiled) fn emit_wavefront_body_ssa(
    b: &mut FunctionBuilder<'_>,
    prog: &LoopBodyProgram,
    args: &[Value],
) -> Value {
    let (live, fused_cmp) = mark_live_and_fused(prog);
    let zero = b.ins().iconst(types::I64, 0);
    let mut vals = vec![zero; prog.insts.len()];
    for (idx, &inst) in prog.insts.iter().enumerate() {
        if !live[idx] || fused_cmp[idx] {
            continue;
        }
        vals[idx] = match inst {
            BodyInst::Param(p) => args[p as usize],
            BodyInst::ConstInt(v) => b.ins().iconst(types::I64, v),
            BodyInst::ConstBool(flag) => b.ins().iconst(types::I64, i64::from(flag)),
            BodyInst::Un(op, a) => {
                let va = vals[a as usize];
                match op {
                    BodyUnOp::Neg => b.ins().ineg(va),
                    BodyUnOp::Abs => b.ins().iabs(va),
                    BodyUnOp::Not => {
                        let c = b.ins().icmp_imm_s(IntCC::Equal, va, 0);
                        b.ins().uextend(types::I64, c)
                    }
                    BodyUnOp::BitNot => b.ins().bnot(va),
                }
            }
            BodyInst::Bin(op, a, b_idx) => emit_bin_fast(b, prog, op, a, b_idx, &vals),
            BodyInst::Select { .. } => emit_select_fast(b, prog, idx as u32, &vals),
            BodyInst::GuardFail { .. } => zero,
        };
    }
    vals[prog.result_slot as usize]
}

fn emit_bin_fast(
    b: &mut FunctionBuilder<'_>,
    prog: &LoopBodyProgram,
    op: BodyBinOp,
    a: u32,
    b_idx: u32,
    vals: &[Value],
) -> Value {
    let (va, vb) = (vals[a as usize], vals[b_idx as usize]);
    match op {
        BodyBinOp::Add => match prog.insts[b_idx as usize] {
            BodyInst::ConstInt(k) => b.ins().iadd_imm_s(va, k),
            _ => b.ins().iadd(va, vb),
        },
        BodyBinOp::Sub => match prog.insts[b_idx as usize] {
            BodyInst::ConstInt(k) if k != i64::MIN => b.ins().iadd_imm_s(va, -k),
            _ => b.ins().isub(va, vb),
        },
        BodyBinOp::Mul => b.ins().imul(va, vb),
        BodyBinOp::And => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, va, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, vb, 0);
            let r = b.ins().band(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::Or => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, va, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, vb, 0);
            let r = b.ins().bor(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::Xor => {
            let ca = b.ins().icmp_imm_s(IntCC::NotEqual, va, 0);
            let cb = b.ins().icmp_imm_s(IntCC::NotEqual, vb, 0);
            let r = b.ins().bxor(ca, cb);
            b.ins().uextend(types::I64, r)
        }
        BodyBinOp::BitAnd => b.ins().band(va, vb),
        BodyBinOp::BitOr => b.ins().bor(va, vb),
        BodyBinOp::BitXor => b.ins().bxor(va, vb),
        BodyBinOp::Shl => b.ins().ishl(va, vb),
        BodyBinOp::Shr => b.ins().sshr(va, vb),
        other => {
            if let Some(cc) = cmp_to_intcc(other) {
                let c = b.ins().icmp(cc, va, vb);
                b.ins().uextend(types::I64, c)
            } else {
                b.ins().iconst(types::I64, 0)
            }
        }
    }
}

#[cfg(test)]
#[path = "o33_cov_tests_b.rs"]
mod o33_cov_tests_b;

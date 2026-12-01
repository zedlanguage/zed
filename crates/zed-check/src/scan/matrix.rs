//! Coupled multi-variable linear and tropical recurrence lifting to homogeneous
//! semiring matrix prefix scans (`AtomicCombiner::MatrixAffine`, `R3-02b2`).

use zed_syntax::ast::{BinOp, Expr, ExprId, UnaryOp};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, MAX_MATRIX_DIM, ScanIdentity, ScanMonoidOp,
    ScanScalarCarrier, ScanSemiring, is_valid_semiring_carrier,
};

use crate::infer::CheckInputs;
use crate::scan::ast_util::{AccRef, extract_extremum_pair, resolve_alias};
use crate::scan::synth::ScanRefusalReason;
use crate::scan::tupling::{
    SlotAliases, SlotSchema, TupledSynthesis, collect_slot_deps, slot_ref_of_expr,
};

/// Lifts a coupled multi-slot recurrence (e.g. Fibonacci, double prefix sum, or
/// 2-state Kadane) into an exact `(dim + 1) x (dim + 1)` homogeneous
/// `MatrixAffine` combiner, rejecting bilinear/non-linear coupling soundly.
pub(crate) fn synthesize_coupled_matrix(
    inputs: &CheckInputs<'_>,
    acc: AccRef,
    slots: &[SlotSchema],
    slot_exprs: &[Option<ExprId>],
    aliases: &SlotAliases,
) -> Result<TupledSynthesis, ScanRefusalReason> {
    if slots.len() > MAX_MATRIX_DIM as usize {
        return Err(ScanRefusalReason::OpaqueAccTransform);
    }
    let common_carrier = slots
        .first()
        .and_then(|s| s.carrier)
        .ok_or(ScanRefusalReason::UnsupportedCarrier)?;
    if !common_carrier.is_exact() {
        return Err(ScanRefusalReason::FloatNonAssociative);
    }
    if slots.iter().any(|s| s.carrier != Some(common_carrier)) {
        return Err(ScanRefusalReason::UnsupportedCarrier);
    }
    let mut chosen_sr: Option<ScanSemiring> = None;
    for expr_opt in slot_exprs {
        let Some(raw) = *expr_opt else {
            continue;
        };
        let eid = resolve_alias(inputs, raw, &aliases.expr_subst);
        if slot_ref_of_expr(inputs, eid, acc, slots, aliases).is_some()
            || collect_slot_deps(inputs, eid, acc, slots, aliases).is_empty()
        {
            continue;
        }
        let sr = classify_vector_expr_semiring(inputs, eid, acc, slots, common_carrier, aliases)?
            .ok_or(ScanRefusalReason::NonLinearCoupling)?;
        match chosen_sr {
            None => chosen_sr = Some(sr),
            Some(prev) if prev == sr => {}
            Some(_) => return Err(ScanRefusalReason::NonLinearCoupling),
        }
    }
    let semiring = chosen_sr.unwrap_or(if common_carrier == ScanScalarCarrier::Bool {
        ScanSemiring::OrAnd
    } else {
        ScanSemiring::AddMul
    });
    if !is_valid_semiring_carrier(semiring, common_carrier) {
        return Err(ScanRefusalReason::UnsupportedCarrier);
    }
    let dim = slots.len() as u8;
    Ok(TupledSynthesis {
        combiner: AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring,
            carrier: common_carrier,
            dim,
        }),
        identity: ScanIdentity::MatrixIdentity { dim, semiring },
        exact_assoc: true,
        commutative: false,
        idempotent: false,
        rationale: format!(
            "lifted coupled {dim}-variable recurrence to {semiring:?} homogeneous matrix prefix scan"
        ),
    })
}

/// Classifies whether `root` is vector-linear in `slots` over one exact semiring.
pub(crate) fn classify_vector_expr_semiring(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    carrier: ScanScalarCarrier,
    aliases: &SlotAliases,
) -> Result<Option<ScanSemiring>, ScanRefusalReason> {
    if matches!(carrier, ScanScalarCarrier::Int | ScanScalarCarrier::Rat) {
        if check_tropical_vector_linear(inputs, root, acc, slots, ScanMonoidOp::Max, aliases) {
            return Ok(Some(ScanSemiring::MaxAdd));
        }
        if check_tropical_vector_linear(inputs, root, acc, slots, ScanMonoidOp::Min, aliases) {
            return Ok(Some(ScanSemiring::MinAdd));
        }
        if check_add_mul_vector_linear(inputs, root, acc, slots, aliases)? {
            return Ok(Some(ScanSemiring::AddMul));
        }
    }
    if carrier == ScanScalarCarrier::Bool
        && check_bool_vector_linear(inputs, root, acc, slots, aliases)
    {
        return Ok(Some(ScanSemiring::OrAnd));
    }
    Ok(None)
}

fn check_add_mul_vector_linear(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    aliases: &SlotAliases,
) -> Result<bool, ScanRefusalReason> {
    enum Step {
        Visit(ExprId),
        Binary(BinOp),
    }
    let mut work = vec![Step::Visit(root)];
    let mut has_slot: Vec<bool> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Binary(op) => {
                let r = has_slot.pop().unwrap_or(true);
                let l = has_slot.pop().unwrap_or(true);
                match op {
                    BinOp::Add | BinOp::Sub => has_slot.push(l || r),
                    BinOp::Mul => {
                        if l && r {
                            return Err(ScanRefusalReason::NonLinearCoupling);
                        }
                        has_slot.push(l || r);
                    }
                    BinOp::Div | BinOp::IntDiv | BinOp::Mod => {
                        return Err(ScanRefusalReason::NonAssociativeOp);
                    }
                    BinOp::Pow => return Err(ScanRefusalReason::NonLinearRecurrence),
                    _ => return Ok(false),
                }
            }
            Step::Visit(raw) => {
                let eid = resolve_alias(inputs, raw, &aliases.expr_subst);
                if slot_ref_of_expr(inputs, eid, acc, slots, aliases).is_some() {
                    has_slot.push(true);
                    continue;
                }
                if collect_slot_deps(inputs, eid, acc, slots, aliases).is_empty() {
                    has_slot.push(false);
                    continue;
                }
                match inputs.ast.expr(eid) {
                    Some(Expr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                    }) => work.push(Step::Visit(*operand)),
                    Some(Expr::Binary { op, lhs, rhs }) => {
                        work.push(Step::Binary(*op));
                        work.push(Step::Visit(*rhs));
                        work.push(Step::Visit(*lhs));
                    }
                    _ => return Ok(false),
                }
            }
        }
    }
    Ok(has_slot.pop().is_some())
}

fn check_tropical_vector_linear(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    ext_op: ScanMonoidOp,
    aliases: &SlotAliases,
) -> bool {
    let mut stack = vec![root];
    let mut saw_ext = false;
    while let Some(raw) = stack.pop() {
        let eid = resolve_alias(inputs, raw, &aliases.expr_subst);
        if slot_ref_of_expr(inputs, eid, acc, slots, aliases).is_some()
            || collect_slot_deps(inputs, eid, acc, slots, aliases).is_empty()
        {
            continue;
        }
        if let Some((op, a0, a1)) = extract_extremum_pair(inputs, eid, &aliases.expr_subst, true)
            && op == ext_op
        {
            saw_ext = true;
            stack.push(a0);
            stack.push(a1);
            continue;
        }
        if let Some(Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            lhs,
            rhs,
        }) = inputs.ast.expr(eid)
        {
            let l_pure = collect_slot_deps(inputs, *lhs, acc, slots, aliases).is_empty();
            let r_pure = collect_slot_deps(inputs, *rhs, acc, slots, aliases).is_empty();
            let is_add = matches!(
                inputs.ast.expr(eid),
                Some(Expr::Binary { op: BinOp::Add, .. })
            );
            if r_pure {
                stack.push(*lhs);
                continue;
            }
            if l_pure && is_add {
                stack.push(*rhs);
                continue;
            }
        }
        return false;
    }
    saw_ext
}

fn check_bool_vector_linear(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    slots: &[SlotSchema],
    aliases: &SlotAliases,
) -> bool {
    let mut stack = vec![root];
    while let Some(raw) = stack.pop() {
        let eid = resolve_alias(inputs, raw, &aliases.expr_subst);
        if slot_ref_of_expr(inputs, eid, acc, slots, aliases).is_some()
            || collect_slot_deps(inputs, eid, acc, slots, aliases).is_empty()
        {
            continue;
        }
        match inputs.ast.expr(eid) {
            Some(Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            }) => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Some(Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            }) => {
                let l_pure = collect_slot_deps(inputs, *lhs, acc, slots, aliases).is_empty();
                let r_pure = collect_slot_deps(inputs, *rhs, acc, slots, aliases).is_empty();
                if l_pure {
                    stack.push(*rhs);
                } else if r_pure {
                    stack.push(*lhs);
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

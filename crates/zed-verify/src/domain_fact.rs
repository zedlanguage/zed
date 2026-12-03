//! Semantic IR binding verifier for [`DomainFactKind`] steps.
//!
//! Independently verifies in `O(|step.matched|)` time that every matched node
//! has a matching primitive opcode and that the step's [`LinearWitness`] proves
//! the exact [`LinearProblem`] derived from sound IR facts (never trusting
//! forged `EdgeFact` intervals over literal constants or literal collections).

use zed_num::Int;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::cert::{DomainFactKind, LinearWitness, RewriteStep};
use crate::cert_replay::CombinedReplayError;
use crate::cert_validate::verify_linear_witness;
use crate::domain_fact_problems::{
    bounds_check_problem, congruence_mod_problem, congruence_neq_problem, derived_arith_bounds,
    overflow_check_problem, slice_bounds_problem,
};
use crate::farkas::FarkasConclusion;
use crate::law_replay::{in_half_open_range_problem, nonzero_int_problem};
use crate::linear::LinearProblem;

/// Validates `step.matched` bounds/order on `before` and delegates to
/// [`verify_domain_fact_nodes`].
pub(crate) fn verify_domain_fact_step(
    before: &ZirModule,
    step: &RewriteStep,
    kind: DomainFactKind,
    witness: &LinearWitness,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let bad = |reason| CombinedReplayError::InvalidDomainFactMatched {
        step: step_idx,
        reason,
    };
    if step.matched.is_empty() {
        return Err(bad("domain-fact step has an empty matched node set"));
    }
    if !step.matched.windows(2).all(|w| w[0] < w[1]) {
        return Err(bad(
            "domain-fact matched node ids must be strictly ascending",
        ));
    }
    let count = before.nodes.len();
    let mut matched_nodes = Vec::with_capacity(step.matched.len());
    for &node in &step.matched {
        if (node as usize) >= count {
            return Err(bad("domain-fact matched node id is out of bounds"));
        }
        matched_nodes.push(NodeId(node));
    }
    verify_domain_fact_nodes(before, step, &matched_nodes, kind, witness, step_idx)
}

/// Verifies a [`StepJustification::DomainFact`] step against pre-step IR nodes.
pub(crate) fn verify_domain_fact_nodes(
    before: &ZirModule,
    step: &RewriteStep,
    matched_nodes: &[NodeId],
    kind: DomainFactKind,
    witness: &LinearWitness,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let conclusion = verify_linear_witness(witness).map_err(|source| {
        CombinedReplayError::InvalidDomainFactWitness {
            step: step_idx,
            source,
        }
    })?;
    if conclusion != FarkasConclusion::EntailsGoal {
        return Err(mismatch(
            step_idx,
            kind,
            "domain-fact witness must entail a goal obligation, not only refute premises",
        ));
    }
    if step.before != step.after {
        return Err(CombinedReplayError::DomainFactStateChange { step: step_idx });
    }
    for &nid in matched_nodes {
        verify_single_node(before, nid, kind, &witness.problem, step_idx)?;
    }
    Ok(())
}

fn mismatch(step: usize, kind: DomainFactKind, reason: &'static str) -> CombinedReplayError {
    CombinedReplayError::DomainFactBindingMismatch { step, kind, reason }
}

fn verify_single_node(
    module: &ZirModule,
    nid: NodeId,
    kind: DomainFactKind,
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return Err(mismatch(
            step_idx,
            kind,
            "matched node is not a primitive operation",
        ));
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match kind {
        DomainFactKind::BoundsCheck => verify_bounds(module, op, inputs, problem, step_idx),
        DomainFactKind::DivByZeroCheck => verify_div_by_zero(module, op, inputs, problem, step_idx),
        DomainFactKind::OverflowCheck => verify_overflow(module, op, inputs, problem, step_idx),
        DomainFactKind::CongruenceElision => {
            verify_congruence(module, op, inputs, problem, step_idx)
        }
    }
}

fn verify_bounds(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let kind = DomainFactKind::BoundsCheck;
    if !matches!(
        op,
        PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::RangeGet | PrimOp::ArraySlice
    ) {
        return Err(mismatch(
            step_idx,
            kind,
            "opcode is not a bounds-checked op",
        ));
    }
    let Some(coll) = inputs.first().copied() else {
        return Err(mismatch(step_idx, kind, "missing collection operand"));
    };
    let Some(len) = sound_coll_len(module, coll) else {
        return Err(mismatch(
            step_idx,
            kind,
            "collection length is not statically proved",
        ));
    };
    if op == PrimOp::ArraySlice {
        return verify_slice_bounds(module, inputs, &len, problem, step_idx);
    }
    let Some(&idx_v) = inputs.get(1) else {
        return Err(mismatch(step_idx, kind, "missing index operand"));
    };
    let Some((Some(lo), Some(hi))) = sound_int_bounds(module, idx_v) else {
        return Err(mismatch(
            step_idx,
            kind,
            "index operand lacks a sound finite integer interval",
        ));
    };
    if lo.is_negative() || hi >= len {
        return Err(mismatch(
            step_idx,
            kind,
            "index interval is not contained in [0, len)",
        ));
    }
    let exact = bounds_check_problem(&lo, &hi, &len);
    let const_compat = (lo == hi)
        .then(|| in_half_open_range_problem(&hi, &Int::zero(), &len))
        .flatten();
    if problem == &exact || const_compat.as_ref() == Some(problem) {
        Ok(())
    } else {
        Err(mismatch(
            step_idx,
            kind,
            "linear problem does not match derived bounds obligation",
        ))
    }
}

fn verify_slice_bounds(
    module: &ZirModule,
    inputs: &[ValueId],
    len: &Int,
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let kind = DomainFactKind::BoundsCheck;
    let (Some(&s_v), Some(&e_v)) = (inputs.get(1), inputs.get(2)) else {
        return Err(mismatch(step_idx, kind, "missing slice bounds operands"));
    };
    let (Some((Some(s_lo), Some(s_hi))), Some((Some(e_lo), Some(e_hi)))) =
        (sound_int_bounds(module, s_v), sound_int_bounds(module, e_v))
    else {
        return Err(mismatch(
            step_idx,
            kind,
            "slice bounds lack sound finite intervals",
        ));
    };
    let expected = (s_lo >= Int::zero() && s_hi <= e_lo && e_hi <= *len)
        .then(|| slice_bounds_problem(&s_lo, &s_hi, &e_lo, &e_hi, len));
    if expected.as_ref() == Some(problem) {
        Ok(())
    } else {
        Err(mismatch(
            step_idx,
            kind,
            "linear problem does not match derived slice bounds obligation",
        ))
    }
}

fn verify_div_by_zero(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let kind = DomainFactKind::DivByZeroCheck;
    if !matches!(op, PrimOp::Div | PrimOp::Mod) {
        return Err(mismatch(step_idx, kind, "opcode is not Div or Mod"));
    }
    let Some(&rhs) = inputs.get(1) else {
        return Err(mismatch(step_idx, kind, "missing divisor operand"));
    };
    let nz = sound_int_bounds(module, rhs).and_then(|(lo, hi)| {
        if let Some(l) = lo
            && l.is_positive()
        {
            return Some(l);
        }
        if let Some(h) = hi
            && h.is_negative()
        {
            return Some(h);
        }
        None
    });
    let expected = nz.and_then(|v| nonzero_int_problem(&v));
    if expected.as_ref() == Some(problem) {
        Ok(())
    } else {
        Err(mismatch(
            step_idx,
            kind,
            "linear problem does not match derived nonzero-divisor obligation",
        ))
    }
}

fn verify_overflow(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let kind = DomainFactKind::OverflowCheck;
    if !matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Div
            | PrimOp::Mod
    ) {
        return Err(mismatch(
            step_idx,
            kind,
            "opcode is not an integer arithmetic op",
        ));
    }
    let Some((out_lo, out_hi)) = derived_arith_bounds(module, op, inputs) else {
        return Err(mismatch(
            step_idx,
            kind,
            "operands lack sound finite integer intervals",
        ));
    };
    if out_lo < Int::from(i64::MIN) || out_hi > Int::from(i64::MAX) {
        return Err(mismatch(
            step_idx,
            kind,
            "derived result interval exceeds signed 64-bit bounds",
        ));
    }
    let upper = overflow_check_problem(&out_lo, &out_hi, true);
    let lower = overflow_check_problem(&out_lo, &out_hi, false);
    if problem == &upper || problem == &lower {
        Ok(())
    } else {
        Err(mismatch(
            step_idx,
            kind,
            "linear problem does not match derived overflow obligation",
        ))
    }
}

fn verify_congruence(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    problem: &LinearProblem,
    step_idx: usize,
) -> Result<(), CombinedReplayError> {
    let kind = DomainFactKind::CongruenceElision;
    if !matches!(
        op,
        PrimOp::Mod | PrimOp::Div | PrimOp::BitAnd | PrimOp::Eq | PrimOp::Ne
    ) {
        return Err(mismatch(
            step_idx,
            kind,
            "opcode is not eligible for congruence elision",
        ));
    }
    let (Some(&lhs), Some(&rhs)) = (inputs.first(), inputs.get(1)) else {
        return Err(mismatch(step_idx, kind, "missing congruence operands"));
    };
    let Some(rhs_int) = literal_int(module, rhs) else {
        return Err(mismatch(
            step_idx,
            kind,
            "congruence RHS must be a literal integer",
        ));
    };
    let Some((rem, modulus)) = sound_congruence(module, lhs, op, &rhs_int) else {
        return Err(mismatch(
            step_idx,
            kind,
            "LHS lacks a sound congruence matching RHS",
        ));
    };
    let expected = match op {
        PrimOp::Mod | PrimOp::Div => (rhs_int.is_positive()
            && modulus
                .rem_euclid(&rhs_int)
                .ok()
                .is_some_and(|r| r.is_zero()))
        .then(|| congruence_mod_problem(&rem, &modulus)),
        PrimOp::BitAnd => {
            let m = rhs_int.add(&Int::one());
            let is_pow2 = m
                .to_i64()
                .is_some_and(|v| v > 0 && (v as u64).is_power_of_two());
            (is_pow2 && modulus.rem_euclid(&m).ok().is_some_and(|r| r.is_zero()))
                .then(|| congruence_mod_problem(&rem, &modulus))
        }
        _ => {
            let rhs_rem = rhs_int.rem_euclid(&modulus).ok();
            let lhs_rem = rem.rem_euclid(&modulus).ok();
            (rhs_rem.is_some() && rhs_rem != lhs_rem)
                .then(|| congruence_neq_problem(&rem, &modulus, &rhs_int))
        }
    };
    if expected.as_ref() == Some(problem) {
        Ok(())
    } else {
        Err(mismatch(
            step_idx,
            kind,
            "linear problem does not match derived congruence obligation",
        ))
    }
}

fn producer_of(module: &ZirModule, vid: ValueId) -> Option<NodeId> {
    match module.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

fn literal_int(module: &ZirModule, vid: ValueId) -> Option<Int> {
    let prod = producer_of(module, vid)?;
    let Some(NodeKind::Const(cid)) = module.nodes.get(prod).map(|n| n.kind) else {
        return None;
    };
    match module.const_val(cid) {
        Some(ConstVal::Int(n)) => Some(n.clone()),
        _ => None,
    }
}

fn sound_coll_len(module: &ZirModule, coll: ValueId) -> Option<Int> {
    let prod = producer_of(module, coll)?;
    let kind = module.nodes.get(prod).map(|n| n.kind)?;
    let ins = module.node_inputs(prod).unwrap_or(&[]);
    match kind {
        NodeKind::Prim(PrimOp::ArrayMake | PrimOp::SeqMake) => Some(Int::from(ins.len() as i64)),
        NodeKind::Prim(PrimOp::RangeMake { inclusive }) if ins.len() == 2 => {
            let (lo, hi) = (literal_int(module, ins[0])?, literal_int(module, ins[1])?);
            lo.to_i64()?;
            hi.to_i64()?;
            let hi_excl = if inclusive { hi.add(&Int::one()) } else { hi };
            let diff = hi_excl.sub(&lo);
            Some(if diff.is_positive() {
                diff
            } else {
                Int::zero()
            })
        }
        _ => None,
    }
}

/// Derives sound `(lo, hi)` integer bounds for `vid`. Literal constants and
/// literal `ArrayLen`/`RangeLen` decide directly without trusting `EdgeFact`.
pub(crate) fn sound_int_bounds(
    module: &ZirModule,
    vid: ValueId,
) -> Option<(Option<Int>, Option<Int>)> {
    if let Some(prod) = producer_of(module, vid)
        && let Some(node) = module.nodes.get(prod)
    {
        match node.kind {
            NodeKind::Const(cid) => {
                return match module.const_val(cid) {
                    Some(ConstVal::Int(n)) => Some((Some(n.clone()), Some(n.clone()))),
                    _ => None,
                };
            }
            NodeKind::Prim(PrimOp::ArrayLen | PrimOp::RangeLen) => {
                if let Some(&coll) = module.node_inputs(prod).and_then(|ins| ins.first())
                    && let Some(len) = sound_coll_len(module, coll)
                {
                    return Some((Some(len.clone()), Some(len)));
                }
            }
            _ => {}
        }
    }
    let fact = module.edge_fact(vid)?;
    if fact.ty != ZirType::Int {
        return None;
    }
    let dom = fact.domain.as_ref()?;
    if dom.is_bottom {
        return None;
    }
    let iv = dom.interval.as_ref()?;
    if let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
        && lo > hi
    {
        return None;
    }
    Some((iv.lo.clone(), iv.hi.clone()))
}

fn sound_congruence(module: &ZirModule, lhs: ValueId, op: PrimOp, rhs: &Int) -> Option<(Int, Int)> {
    if let Some(prod) = producer_of(module, lhs)
        && let Some(NodeKind::Const(cid)) = module.nodes.get(prod).map(|n| n.kind)
    {
        let ConstVal::Int(n) = module.const_val(cid)? else {
            return None;
        };
        let modulus = match op {
            PrimOp::Mod | PrimOp::Div if rhs.is_positive() => rhs.clone(),
            PrimOp::BitAnd if !rhs.is_negative() => rhs.add(&Int::one()),
            _ => return None,
        };
        let rem = n.rem_euclid(&modulus).ok()?;
        return Some((rem, modulus));
    }
    let fact = module.edge_fact(lhs)?;
    if fact.ty != ZirType::Int {
        return None;
    }
    let dom = fact.domain.as_ref()?;
    if dom.is_bottom {
        return None;
    }
    let cg = dom.congruence.as_ref()?;
    if !cg.modulus.is_positive() || cg.rem.is_negative() || cg.rem >= cg.modulus {
        return None;
    }
    Some((cg.rem.clone(), cg.modulus.clone()))
}

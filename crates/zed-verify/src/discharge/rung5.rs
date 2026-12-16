//! Rung 5: ordered decision-list `O(n log n)` bypass and non-explosive
//! conditional splitting (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::SymId;

use crate::discharge::expr_util::RungOutcome;
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung4_5::{discharge_subgoal, negate_cond, rung_cert};
use crate::discharge::types::{
    DecisionClause, DecisionListClaim, DecisionListSpec, DischargeConfig, ObligationBinder,
    RefusalClass, RewriteLawSpec, RungId, StructuralRefusal,
};
use crate::proof_kernel::{BinOp, ProofExpr, UnOp, expr_digest};

/// Executes Rung 5: ordered decision-list `O(n log n)` bypass and non-explosive
/// conditional splitting (halting immediately if BOTH halves remain open).
pub(super) fn run_rung5(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    decision_list: Option<&DecisionListSpec>,
    rewrite_laws: &[RewriteLawSpec],
    config: &DischargeConfig,
) -> RungOutcome {
    if let Some(dl) = decision_list {
        return decide_ordered_decision_list(dl, goal);
    }

    let mut cur_premises = premises.to_vec();
    let mut cur_goal = goal.clone();

    for _depth in 0..config.max_split_depth {
        let Some((cond, then_goal, else_goal)) = split_earliest_if_iter(&cur_goal) else {
            return RungOutcome::Open;
        };
        let mut then_prems = cur_premises.clone();
        then_prems.push(cond.clone());
        let mut else_prems = cur_premises.clone();
        else_prems.push(negate_cond(&cond));

        let then_out = discharge_subgoal(binders, &then_prems, &then_goal, rewrite_laws, config);
        if let RungOutcome::Refuted(mut ce) = then_out {
            ce.rung = RungId::Rung5;
            return RungOutcome::Refuted(ce);
        }
        let else_out = discharge_subgoal(binders, &else_prems, &else_goal, rewrite_laws, config);
        if let RungOutcome::Refuted(mut ce) = else_out {
            ce.rung = RungId::Rung5;
            return RungOutcome::Refuted(ce);
        }

        match (then_out, else_out) {
            (RungOutcome::Proved { .. }, RungOutcome::Proved { .. }) => {
                return RungOutcome::Proved {
                    grade: ObligationGrade::Proved {
                        cert_digest: rung_cert("rung5_split", goal, &cond),
                    },
                    witness: None,
                };
            }
            (RungOutcome::Proved { .. }, _) => {
                cur_premises = else_prems;
                cur_goal = else_goal;
            }
            (_, RungOutcome::Proved { .. }) => {
                cur_premises = then_prems;
                cur_goal = then_goal;
            }
            _ => {
                return RungOutcome::Refused(StructuralRefusal {
                    rung: RungId::Rung5,
                    class: RefusalClass::SplitBothHalvesOpen {
                        split_digest: expr_digest(&cond),
                    },
                    detail:
                        "conditional split left both branches open; halted without exponential branching"
                            .to_owned(),
                });
            }
        }
    }
    RungOutcome::Open
}

/// Decides associativity, commutativity, idempotence, and identity on an ordered
/// decision list in `O(n log n)` by sorting clauses by `(key_rank, outcome)`.
fn decide_ordered_decision_list(dl: &DecisionListSpec, goal: &ProofExpr) -> RungOutcome {
    if !goal_matches_claim(goal, dl.op, dl.claim) {
        return RungOutcome::Open;
    }
    let mut sorted = dl.clauses.clone();
    sorted.sort_unstable_by_key(|c| (c.key_rank, c.outcome.raw()));

    let mut has_tie_conflict = false;
    for pair in sorted.windows(2) {
        if pair[0].key_rank == pair[1].key_rank && pair[0].outcome != pair[1].outcome {
            has_tie_conflict = true;
            break;
        }
    }

    let ok = !sorted.is_empty()
        && match dl.claim {
            DecisionListClaim::Associative | DecisionListClaim::Idempotent => true,
            DecisionListClaim::Commutative => !has_tie_conflict,
            DecisionListClaim::Identity { identity_rank } => {
                sorted.last().is_some_and(|c| c.key_rank < identity_rank)
            }
        };

    if ok {
        RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: decision_list_cert_digest(dl.op, dl.claim, &sorted, goal),
            },
            witness: None,
        }
    } else {
        RungOutcome::Open
    }
}

fn decision_list_cert_digest(
    op: SymId,
    claim: DecisionListClaim,
    sorted: &[DecisionClause],
    goal: &ProofExpr,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung5_decision_list.v2");
    h.write_u32(op.raw());
    match claim {
        DecisionListClaim::Associative => h.write_u8(0),
        DecisionListClaim::Commutative => h.write_u8(1),
        DecisionListClaim::Idempotent => h.write_u8(2),
        DecisionListClaim::Identity { identity_rank } => {
            h.write_u8(3);
            h.write_u64(identity_rank.cast_unsigned());
        }
    }
    h.write_u64(sorted.len() as u64);
    for c in sorted {
        h.write_u64(c.key_rank.cast_unsigned());
        h.write_u32(c.outcome.raw());
    }
    h.write_digest(expr_digest(goal));
    h.finish()
}

fn as_bin_op_call(expr: &ProofExpr, op: SymId) -> Option<(&ProofExpr, &ProofExpr)> {
    match expr {
        ProofExpr::Call { func, args } if *func == op && args.len() == 2 => {
            Some((&args[0], &args[1]))
        }
        _ => None,
    }
}

fn match_identity_eq(expr: &ProofExpr, op: SymId) -> Option<(ProofExpr, SymId, bool)> {
    let (lhs, rhs) = as_eq(expr)?;
    let (a, b) = as_bin_op_call(lhs, op)?;
    let ProofExpr::Var(rv) = rhs else {
        return None;
    };
    if matches!(b, ProofExpr::Var(bv) if bv == rv) && matches!(a, ProofExpr::Val(_)) {
        return Some((a.clone(), *rv, true));
    }
    if matches!(a, ProofExpr::Var(av) if av == rv) && matches!(b, ProofExpr::Val(_)) {
        return Some((b.clone(), *rv, false));
    }
    None
}

fn as_eq(expr: &ProofExpr) -> Option<(&ProofExpr, &ProofExpr)> {
    match expr {
        ProofExpr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => Some((lhs, rhs)),
        _ => None,
    }
}

fn goal_matches_claim(goal: &ProofExpr, op: SymId, claim: DecisionListClaim) -> bool {
    match claim {
        DecisionListClaim::Associative => {
            let Some((lhs, rhs)) = as_eq(goal) else {
                return false;
            };
            let (Some((l0, l1)), Some((r0, r1))) =
                (as_bin_op_call(lhs, op), as_bin_op_call(rhs, op))
            else {
                return false;
            };
            let check = |ab: &ProofExpr, c: &ProofExpr, a: &ProofExpr, bc: &ProofExpr| -> bool {
                matches!(
                    (as_bin_op_call(ab, op), as_bin_op_call(bc, op), a, c),
                    (
                        Some((ProofExpr::Var(a1), ProofExpr::Var(b1))),
                        Some((ProofExpr::Var(b2), ProofExpr::Var(c2))),
                        ProofExpr::Var(a2),
                        ProofExpr::Var(c1),
                    ) if a1 == a2 && b1 == b2 && c1 == c2 && a1 != b1 && b1 != c1 && a1 != c1
                )
            };
            check(l0, l1, r0, r1) || check(r0, r1, l0, l1)
        }
        DecisionListClaim::Commutative => as_eq(goal).is_some_and(|(lhs, rhs)| {
            matches!(
                (as_bin_op_call(lhs, op), as_bin_op_call(rhs, op)),
                (
                    Some((ProofExpr::Var(a1), ProofExpr::Var(b1))),
                    Some((ProofExpr::Var(b2), ProofExpr::Var(a2))),
                ) if a1 == a2 && b1 == b2 && a1 != b1
            )
        }),
        DecisionListClaim::Idempotent => as_eq(goal).is_some_and(|(lhs, rhs)| {
            let is_idem = |call: &ProofExpr, v: &ProofExpr| {
                matches!(
                    (as_bin_op_call(call, op), v),
                    (Some((ProofExpr::Var(a), ProofExpr::Var(b))), ProofExpr::Var(c))
                        if a == b && b == c
                )
            };
            is_idem(lhs, rhs) || is_idem(rhs, lhs)
        }),
        DecisionListClaim::Identity { .. } => match goal {
            ProofExpr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => matches!(
                (match_identity_eq(lhs, op), match_identity_eq(rhs, op)),
                (Some((e1, v1, s1)), Some((e2, v2, s2))) if e1 == e2 && v1 == v2 && s1 != s2
            ),
            _ => match_identity_eq(goal, op).is_some(),
        },
    }
}

enum SplitStep<'a> {
    Visit(&'a ProofExpr),
    RebuildUnary(UnOp),
    RebuildBinary(BinOp),
    RebuildCall(SymId, usize),
}

fn push_if_visit_node<'a>(
    node: &'a ProofExpr,
    found_cond: &mut Option<ProofExpr>,
    stack: &mut Vec<SplitStep<'a>>,
    out_then: &mut Vec<ProofExpr>,
    out_else: &mut Vec<ProofExpr>,
) {
    if found_cond.is_some() {
        out_then.push(node.clone());
        out_else.push(node.clone());
        return;
    }
    match node {
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            *found_cond = Some((**cond).clone());
            out_then.push((**then_branch).clone());
            out_else.push((**else_branch).clone());
        }
        ProofExpr::Unary { op, arg } => {
            stack.push(SplitStep::RebuildUnary(*op));
            stack.push(SplitStep::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            stack.push(SplitStep::RebuildBinary(*op));
            stack.push(SplitStep::Visit(rhs));
            stack.push(SplitStep::Visit(lhs));
        }
        ProofExpr::Call { func, args } => {
            stack.push(SplitStep::RebuildCall(*func, args.len()));
            for a in args.iter().rev() {
                stack.push(SplitStep::Visit(a));
            }
        }
        _ => {
            out_then.push(node.clone());
            out_else.push(node.clone());
        }
    }
}

/// Strictly iterative left-to-right search for the earliest `ProofExpr::If`,
/// returning `(cond, expr_with_then, expr_with_else)`.
fn split_earliest_if_iter(root: &ProofExpr) -> Option<(ProofExpr, ProofExpr, ProofExpr)> {
    let mut found_cond: Option<ProofExpr> = None;
    let mut stack = vec![SplitStep::Visit(root)];
    let mut out_then: Vec<ProofExpr> = Vec::new();
    let mut out_else: Vec<ProofExpr> = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            SplitStep::Visit(node) => {
                push_if_visit_node(
                    node,
                    &mut found_cond,
                    &mut stack,
                    &mut out_then,
                    &mut out_else,
                );
            }
            SplitStep::RebuildUnary(op) => {
                let (Some(t), Some(e)) = (out_then.pop(), out_else.pop()) else {
                    return None;
                };
                out_then.push(ProofExpr::unary(op, t));
                out_else.push(ProofExpr::unary(op, e));
            }
            SplitStep::RebuildBinary(op) => {
                let (Some(tr), Some(tl), Some(er), Some(el)) = (
                    out_then.pop(),
                    out_then.pop(),
                    out_else.pop(),
                    out_else.pop(),
                ) else {
                    return None;
                };
                out_then.push(ProofExpr::binary(op, tl, tr));
                out_else.push(ProofExpr::binary(op, el, er));
            }
            SplitStep::RebuildCall(func, n) => {
                let st = out_then.len().saturating_sub(n);
                let se = out_else.len().saturating_sub(n);
                let at = out_then.split_off(st);
                let ae = out_else.split_off(se);
                out_then.push(ProofExpr::Call { func, args: at });
                out_else.push(ProofExpr::Call { func, args: ae });
            }
        }
    }

    let cond = found_cond?;
    let (Some(t), Some(e)) = (out_then.pop(), out_else.pop()) else {
        return None;
    };
    Some((cond, t, e))
}

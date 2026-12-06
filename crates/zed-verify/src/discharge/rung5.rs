//! Rung 5: ordered decision-list `O(n log n)` bypass and non-explosive
//! conditional splitting (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::discharge::expr_util::RungOutcome;
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung4_5::{discharge_subgoal, negate_cond, rung_cert};
use crate::discharge::types::{
    CounterexampleWitness, DecisionListClaim, DecisionListSpec, DischargeConfig, ObligationBinder,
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
    let mut sorted = dl.clauses.clone();
    sorted.sort_unstable_by_key(|c| (c.key_rank, c.outcome.raw()));

    let mut has_tie_conflict = false;
    for pair in sorted.windows(2) {
        if pair[0].key_rank == pair[1].key_rank && pair[0].outcome != pair[1].outcome {
            has_tie_conflict = true;
            break;
        }
    }

    let ok = match dl.claim {
        DecisionListClaim::Associative | DecisionListClaim::Idempotent => true,
        DecisionListClaim::Commutative => !has_tie_conflict,
        DecisionListClaim::Identity { identity_rank } => {
            !sorted.is_empty() && sorted.last().is_some_and(|c| c.key_rank < identity_rank)
        }
    };

    if ok {
        RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung_cert("rung5_decision_list", goal, goal),
            },
            witness: None,
        }
    } else {
        RungOutcome::Refuted(CounterexampleWitness {
            rung: RungId::Rung5,
            bindings: Vec::new(),
            shrink_steps: 0,
            detail: "ordered decision-list tie conflict or identity violation".to_owned(),
        })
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

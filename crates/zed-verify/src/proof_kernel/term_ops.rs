//! Strictly iterative `Drop`, `Clone`, and `PartialEq` implementations for
//! [`ProofTerm`], preventing native stack overflow on arbitrarily deep proof
//! trees.

use zed_intern::SymId;

use crate::proof_kernel::expr::{ProofExpr, ProofVal};
use crate::proof_kernel::term::{CaseArm, CaseDomain, ChainKind, ProofTerm};

impl Drop for ProofTerm {
    fn drop(&mut self) {
        let mut stack: Vec<Self> = Vec::new();
        drain_proof_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_proof_children(&mut node, &mut stack);
        }
    }
}

fn drain_proof_children(term: &mut ProofTerm, stack: &mut Vec<ProofTerm>) {
    match term {
        ProofTerm::Eval { .. }
        | ProofTerm::Domain { .. }
        | ProofTerm::Rewrite { .. }
        | ProofTerm::Use { .. }
        | ProofTerm::Reflect { .. }
        | ProofTerm::Assume { .. } => {}
        ProofTerm::Chain { steps, .. } => stack.extend(std::mem::take(steps)),
        ProofTerm::Cases { arms, .. } => {
            for arm in std::mem::take(arms) {
                stack.push(arm.proof);
            }
        }
        ProofTerm::Induction { base, step, .. } => {
            stack.push(std::mem::replace(
                base,
                ProofTerm::Assume { why: String::new() },
            ));
            stack.push(std::mem::replace(
                step,
                ProofTerm::Assume { why: String::new() },
            ));
        }
        ProofTerm::Implies { then, .. } => {
            stack.push(std::mem::replace(
                then,
                ProofTerm::Assume { why: String::new() },
            ));
        }
    }
}

enum TermCloneTask<'a> {
    Visit(&'a ProofTerm),
    BuildChain {
        kind: ChainKind,
        claims: Vec<ProofExpr>,
        step_count: usize,
    },
    BuildCases {
        on: ProofExpr,
        domain: CaseDomain,
        vals: Vec<ProofVal>,
    },
    BuildInduction(SymId),
    BuildImplies(ProofExpr),
}

impl Clone for ProofTerm {
    fn clone(&self) -> Self {
        let mut tasks = vec![TermCloneTask::Visit(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                TermCloneTask::Visit(node) => push_term_clone(node, &mut tasks, &mut out),
                TermCloneTask::BuildChain {
                    kind,
                    claims,
                    step_count,
                } => {
                    let start = out.len().saturating_sub(step_count);
                    let steps = out.split_off(start);
                    out.push(Self::Chain {
                        kind,
                        claims,
                        steps,
                    });
                }
                TermCloneTask::BuildCases { on, domain, vals } => {
                    let start = out.len().saturating_sub(vals.len());
                    let proofs = out.split_off(start);
                    let arms = vals
                        .into_iter()
                        .zip(proofs)
                        .map(|(value, proof)| CaseArm { value, proof })
                        .collect();
                    out.push(Self::Cases {
                        on: Box::new(on),
                        domain,
                        arms,
                    });
                }
                TermCloneTask::BuildInduction(on) => {
                    let step = pop_term(&mut out);
                    let base = pop_term(&mut out);
                    out.push(Self::Induction {
                        on,
                        base: Box::new(base),
                        step: Box::new(step),
                    });
                }
                TermCloneTask::BuildImplies(assume) => {
                    let then = pop_term(&mut out);
                    out.push(Self::Implies {
                        assume: Box::new(assume),
                        then: Box::new(then),
                    });
                }
            }
        }
        pop_term(&mut out)
    }
}

fn push_term_clone<'a>(
    node: &'a ProofTerm,
    tasks: &mut Vec<TermCloneTask<'a>>,
    out: &mut Vec<ProofTerm>,
) {
    if let Some(cloned) = clone_leaf_term(node) {
        out.push(cloned);
        return;
    }
    push_branch_clone(node, tasks);
}

fn clone_leaf_term(node: &ProofTerm) -> Option<ProofTerm> {
    match node {
        ProofTerm::Eval {
            domains,
            max_points,
        } => Some(ProofTerm::Eval {
            domains: domains.clone(),
            max_points: *max_points,
        }),
        ProofTerm::Domain {
            var_map,
            problem,
            cert,
        } => Some(ProofTerm::Domain {
            var_map: var_map.clone(),
            problem: problem.clone(),
            cert: cert.clone(),
        }),
        ProofTerm::Rewrite {
            rule,
            direction,
            at,
            bindings,
        } => Some(ProofTerm::Rewrite {
            rule: *rule,
            direction: *direction,
            at: at.clone(),
            bindings: bindings.clone(),
        }),
        ProofTerm::Use { rule, args } => Some(ProofTerm::Use {
            rule: *rule,
            args: args.clone(),
        }),
        ProofTerm::Reflect {
            sound,
            formula,
            formula_digest,
        } => Some(ProofTerm::Reflect {
            sound: *sound,
            formula: Box::new(formula.as_ref().clone()),
            formula_digest: *formula_digest,
        }),
        ProofTerm::Assume { why } => Some(ProofTerm::Assume { why: why.clone() }),
        _ => None,
    }
}

fn push_branch_clone<'a>(node: &'a ProofTerm, tasks: &mut Vec<TermCloneTask<'a>>) {
    match node {
        ProofTerm::Chain {
            kind,
            claims,
            steps,
        } => {
            tasks.push(TermCloneTask::BuildChain {
                kind: *kind,
                claims: claims.clone(),
                step_count: steps.len(),
            });
            for s in steps.iter().rev() {
                tasks.push(TermCloneTask::Visit(s));
            }
        }
        ProofTerm::Cases { on, domain, arms } => {
            let vals = arms.iter().map(|arm| arm.value.clone()).collect();
            tasks.push(TermCloneTask::BuildCases {
                on: on.as_ref().clone(),
                domain: domain.clone(),
                vals,
            });
            for arm in arms.iter().rev() {
                tasks.push(TermCloneTask::Visit(&arm.proof));
            }
        }
        ProofTerm::Induction { on, base, step } => {
            tasks.push(TermCloneTask::BuildInduction(*on));
            tasks.push(TermCloneTask::Visit(step));
            tasks.push(TermCloneTask::Visit(base));
        }
        ProofTerm::Implies { assume, then } => {
            tasks.push(TermCloneTask::BuildImplies(assume.as_ref().clone()));
            tasks.push(TermCloneTask::Visit(then));
        }
        _ => {}
    }
}

fn pop_term(out: &mut Vec<ProofTerm>) -> ProofTerm {
    match out.pop() {
        Some(term) => term,
        None => ProofTerm::Assume { why: String::new() },
    }
}

impl PartialEq for ProofTerm {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if !proof_node_eq(a, b, &mut stack) {
                return false;
            }
        }
        true
    }
}

fn proof_node_eq<'a>(
    a: &'a ProofTerm,
    b: &'a ProofTerm,
    stack: &mut Vec<(&'a ProofTerm, &'a ProofTerm)>,
) -> bool {
    if let Some(res) = proof_leaf_eq(a, b) {
        return res;
    }
    proof_branch_eq(a, b, stack)
}

fn proof_leaf_eq(a: &ProofTerm, b: &ProofTerm) -> Option<bool> {
    match (a, b) {
        (
            ProofTerm::Eval {
                domains: d1,
                max_points: m1,
            },
            ProofTerm::Eval {
                domains: d2,
                max_points: m2,
            },
        ) => Some(d1 == d2 && m1 == m2),
        (
            ProofTerm::Domain {
                var_map: v1,
                problem: p1,
                cert: c1,
            },
            ProofTerm::Domain {
                var_map: v2,
                problem: p2,
                cert: c2,
            },
        ) => Some(v1 == v2 && p1 == p2 && c1 == c2),
        (
            ProofTerm::Rewrite {
                rule: r1,
                direction: d1,
                at: a1,
                bindings: b1,
            },
            ProofTerm::Rewrite {
                rule: r2,
                direction: d2,
                at: a2,
                bindings: b2,
            },
        ) => Some(r1 == r2 && d1 == d2 && a1 == a2 && b1 == b2),
        (ProofTerm::Use { rule: r1, args: a1 }, ProofTerm::Use { rule: r2, args: a2 }) => {
            Some(r1 == r2 && a1 == a2)
        }
        (
            ProofTerm::Reflect {
                sound: s1,
                formula: f1,
                formula_digest: d1,
            },
            ProofTerm::Reflect {
                sound: s2,
                formula: f2,
                formula_digest: d2,
            },
        ) => Some(s1 == s2 && f1 == f2 && d1 == d2),
        (ProofTerm::Assume { why: w1 }, ProofTerm::Assume { why: w2 }) => Some(w1 == w2),
        _ => None,
    }
}

fn proof_branch_eq<'a>(
    a: &'a ProofTerm,
    b: &'a ProofTerm,
    stack: &mut Vec<(&'a ProofTerm, &'a ProofTerm)>,
) -> bool {
    match (a, b) {
        (
            ProofTerm::Chain {
                kind: k1,
                claims: c1,
                steps: s1,
            },
            ProofTerm::Chain {
                kind: k2,
                claims: c2,
                steps: s2,
            },
        ) => chain_eq(*k1, *k2, c1, c2, s1, s2, stack),
        (
            ProofTerm::Cases {
                on: o1,
                domain: d1,
                arms: a1,
            },
            ProofTerm::Cases {
                on: o2,
                domain: d2,
                arms: a2,
            },
        ) => cases_eq(o1, o2, d1, d2, a1, a2, stack),
        (
            ProofTerm::Induction {
                on: o1,
                base: b1,
                step: s1,
            },
            ProofTerm::Induction {
                on: o2,
                base: b2,
                step: s2,
            },
        ) => {
            if o1 != o2 {
                return false;
            }
            stack.push((b1, b2));
            stack.push((s1, s2));
            true
        }
        (
            ProofTerm::Implies {
                assume: a1,
                then: t1,
            },
            ProofTerm::Implies {
                assume: a2,
                then: t2,
            },
        ) => {
            if a1 != a2 {
                return false;
            }
            stack.push((t1, t2));
            true
        }
        _ => false,
    }
}

fn chain_eq<'a>(
    k1: ChainKind,
    k2: ChainKind,
    c1: &[ProofExpr],
    c2: &[ProofExpr],
    s1: &'a [ProofTerm],
    s2: &'a [ProofTerm],
    stack: &mut Vec<(&'a ProofTerm, &'a ProofTerm)>,
) -> bool {
    if k1 != k2 || c1 != c2 || s1.len() != s2.len() {
        return false;
    }
    for (x, y) in s1.iter().zip(s2.iter()) {
        stack.push((x, y));
    }
    true
}

fn cases_eq<'a>(
    o1: &ProofExpr,
    o2: &ProofExpr,
    d1: &CaseDomain,
    d2: &CaseDomain,
    a1: &'a [CaseArm],
    a2: &'a [CaseArm],
    stack: &mut Vec<(&'a ProofTerm, &'a ProofTerm)>,
) -> bool {
    if o1 != o2 || d1 != d2 || a1.len() != a2.len() {
        return false;
    }
    for (x, y) in a1.iter().zip(a2.iter()) {
        if x.value != y.value {
            return false;
        }
        stack.push((&x.proof, &y.proof));
    }
    true
}

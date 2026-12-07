#![forbid(unsafe_code)]

//! Strictly iterative bounded pattern matcher for caller-authorized
//! [`super::VerifiedCustomRule`]s (`R7-02a/egraph-cert`).

use zed_hash::{FastHashMap, FastHashSet};

use super::MAX_CERT_ARITY;
use super::analysis::TermAnalysis;
use super::policy::{CertPat, CertPatNode, VerifiedCustomRule};
use super::term::{CertNode, CertTermId, CertUnaryOp, TotalityFact};

const MAX_CUSTOM_MATCH_FRAMES: usize = 64;

/// Result of attempting to match a caller-authorized [`VerifiedCustomRule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CustomMatchOutcome {
    /// Both sides matched without discarding any `Wipe`, non-total, or non-finite operand.
    Matched,
    /// Structural match existed only by discarding/introducing a `Wipe` barrier.
    WipeElided,
    /// Structural match existed only by discarding/introducing a potentially faulting operand.
    NonTotalElided,
    /// Structural match existed only by discarding/introducing a potentially non-finite float operand.
    NonFiniteElided,
    /// Pattern did not match `(src, dst)`.
    NoMatch,
}

struct MatchFrame {
    work: Vec<(bool, u32, CertTermId)>,
    env: FastHashMap<u32, CertTermId>,
}

/// Strictly iterative matcher checking `(rule.lhs, rule.rhs)` against `(src, dst)`
/// under a shared pattern-variable substitution, with bounded explicit-stack
/// backtracking for 2-operand `AcMulti` symmetry and `Wipe`/totality/finiteness checks.
pub(crate) fn match_custom_rule(
    terms: &[CertNode],
    ta: &TermAnalysis,
    rule: &VerifiedCustomRule,
    src: CertTermId,
    dst: CertTermId,
) -> CustomMatchOutcome {
    if !is_valid_pat(&rule.lhs) || !is_valid_pat(&rule.rhs) {
        return CustomMatchOutcome::NoMatch;
    }
    let (lhs_vars, lhs_wipes) = collect_pat_vars_and_wipes(&rule.lhs);
    let (rhs_vars, rhs_wipes) = collect_pat_vars_and_wipes(&rule.rhs);
    let mut frames = vec![MatchFrame {
        work: vec![(true, rule.rhs.root, dst), (false, rule.lhs.root, src)],
        env: FastHashMap::default(),
    }];
    let mut spawned = 1usize;
    let mut saw_wipe = false;
    let mut saw_non_total = false;
    let mut saw_non_finite = false;
    while let Some(mut frame) = frames.pop() {
        if run_match_frame(terms, rule, &mut frame, &mut frames, &mut spawned) {
            if lhs_wipes != rhs_wipes
                || sym_diff_var_matches(&frame.env, &lhs_vars, &rhs_vars, |i| ta.has_wipe[i])
            {
                saw_wipe = true;
                continue;
            }
            if sym_diff_var_matches(&frame.env, &lhs_vars, &rhs_vars, |i| {
                ta.totality[i] == TotalityFact::MayFault
            }) {
                saw_non_total = true;
                continue;
            }
            if sym_diff_var_matches(&frame.env, &lhs_vars, &rhs_vars, |i| {
                ta.may_be_nan_or_inf[i]
            }) {
                saw_non_finite = true;
                continue;
            }
            return CustomMatchOutcome::Matched;
        }
    }
    if saw_wipe {
        CustomMatchOutcome::WipeElided
    } else if saw_non_total {
        CustomMatchOutcome::NonTotalElided
    } else if saw_non_finite {
        CustomMatchOutcome::NonFiniteElided
    } else {
        CustomMatchOutcome::NoMatch
    }
}

fn sym_diff_var_matches(
    env: &FastHashMap<u32, CertTermId>,
    lhs_vars: &FastHashSet<u32>,
    rhs_vars: &FastHashSet<u32>,
    pred: impl Fn(usize) -> bool,
) -> bool {
    env.iter()
        .any(|(v, &tid)| lhs_vars.contains(v) != rhs_vars.contains(v) && pred(tid.0 as usize))
}

fn collect_pat_vars_and_wipes(pat: &CertPat) -> (FastHashSet<u32>, usize) {
    let mut vars = FastHashSet::default();
    let mut wipes = 0usize;
    let mut stack = vec![pat.root];
    while let Some(pid) = stack.pop() {
        match &pat.nodes[pid as usize] {
            CertPatNode::Var(v) => {
                vars.insert(*v);
            }
            CertPatNode::Unary(op, a) => {
                if *op == CertUnaryOp::Wipe {
                    wipes += 1;
                }
                stack.push(*a);
            }
            CertPatNode::Binary(_, a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            CertPatNode::CtSelect {
                cond,
                then_val,
                else_val,
            } => {
                stack.push(*cond);
                stack.push(*then_val);
                stack.push(*else_val);
            }
            CertPatNode::AcMulti(_, args) | CertPatNode::Op { args, .. } => {
                for &c in args {
                    stack.push(c);
                }
            }
            CertPatNode::ConstInt(_)
            | CertPatNode::ConstRat(_)
            | CertPatNode::ConstF64(_)
            | CertPatNode::ConstF32(_)
            | CertPatNode::ConstBool(_) => {}
        }
    }
    (vars, wipes)
}

fn run_match_frame(
    terms: &[CertNode],
    rule: &VerifiedCustomRule,
    frame: &mut MatchFrame,
    frames: &mut Vec<MatchFrame>,
    spawned: &mut usize,
) -> bool {
    while let Some((is_rhs, pid, tid)) = frame.work.pop() {
        let pat = if is_rhs { &rule.rhs } else { &rule.lhs };
        let pnode = &pat.nodes[pid as usize];
        let tnode = &terms[tid.0 as usize];
        if !step_match_pair(is_rhs, pnode, tnode, tid, frame, frames, spawned) {
            return false;
        }
    }
    true
}

fn step_match_pair(
    is_rhs: bool,
    pnode: &CertPatNode,
    tnode: &CertNode,
    tid: CertTermId,
    frame: &mut MatchFrame,
    frames: &mut Vec<MatchFrame>,
    spawned: &mut usize,
) -> bool {
    match (pnode, tnode) {
        (CertPatNode::Var(v), _) => {
            if let Some(&bound) = frame.env.get(v) {
                bound == tid
            } else {
                frame.env.insert(*v, tid);
                true
            }
        }
        (CertPatNode::ConstInt(a), CertNode::ConstInt(b)) => a == b,
        (CertPatNode::ConstRat(a), CertNode::ConstRat(b)) => a == b,
        (CertPatNode::ConstF64(a), CertNode::ConstF64(b)) => a == b,
        (CertPatNode::ConstF32(a), CertNode::ConstF32(b)) => a == b,
        (CertPatNode::ConstBool(a), CertNode::ConstBool(b)) => a == b,
        (CertPatNode::Unary(po, pa), CertNode::Unary(to, ta)) if po == to => {
            frame.work.push((is_rhs, *pa, *ta));
            true
        }
        (CertPatNode::Binary(po, pa, pb), CertNode::Binary(to, ta, tb)) if po == to => {
            frame.work.push((is_rhs, *pb, *tb));
            frame.work.push((is_rhs, *pa, *ta));
            true
        }
        (
            CertPatNode::CtSelect {
                cond: pc,
                then_val: pt,
                else_val: pe,
            },
            CertNode::CtSelect {
                cond: tc,
                then_val: tt,
                else_val: te,
            },
        ) => {
            frame.work.push((is_rhs, *pe, *te));
            frame.work.push((is_rhs, *pt, *tt));
            frame.work.push((is_rhs, *pc, *tc));
            true
        }
        (CertPatNode::Op { tag: pt, args: pa }, CertNode::Op { tag: tt, args: ta })
            if pt == tt && pa.len() == ta.len() =>
        {
            for (&pc, &tc) in pa.iter().zip(ta.iter()).rev() {
                frame.work.push((is_rhs, pc, tc));
            }
            true
        }
        (CertPatNode::AcMulti(po, pa), CertNode::AcMulti(to, ta))
            if po == to && pa.len() == ta.len() =>
        {
            if pa.len() == 2 && *spawned < MAX_CUSTOM_MATCH_FRAMES {
                let mut alt_work = frame.work.clone();
                alt_work.push((is_rhs, pa[1], ta[0]));
                alt_work.push((is_rhs, pa[0], ta[1]));
                frames.push(MatchFrame {
                    work: alt_work,
                    env: frame.env.clone(),
                });
                *spawned += 1;
            }
            for (&pc, &tc) in pa.iter().zip(ta.iter()).rev() {
                frame.work.push((is_rhs, pc, tc));
            }
            true
        }
        _ => false,
    }
}

fn is_valid_pat(pat: &CertPat) -> bool {
    if pat.nodes.is_empty() || (pat.root as usize) >= pat.nodes.len() {
        return false;
    }
    for (i, node) in pat.nodes.iter().enumerate() {
        let ok = match node {
            CertPatNode::Unary(_, a) => (*a as usize) < i,
            CertPatNode::Binary(_, a, b) => (*a as usize) < i && (*b as usize) < i,
            CertPatNode::CtSelect {
                cond,
                then_val,
                else_val,
            } => (*cond as usize) < i && (*then_val as usize) < i && (*else_val as usize) < i,
            CertPatNode::AcMulti(_, args) => {
                !args.is_empty()
                    && args.len() <= MAX_CERT_ARITY
                    && args.iter().all(|&c| (c as usize) < i)
            }
            CertPatNode::Op { args, .. } => {
                args.len() <= MAX_CERT_ARITY && args.iter().all(|&c| (c as usize) < i)
            }
            CertPatNode::Var(_)
            | CertPatNode::ConstInt(_)
            | CertPatNode::ConstRat(_)
            | CertPatNode::ConstF64(_)
            | CertPatNode::ConstF32(_)
            | CertPatNode::ConstBool(_) => true,
        };
        if !ok {
            return false;
        }
    }
    true
}

//! Iterative `O(1)`-stack expression analysis walkers for PEG grammar verification.

use super::PegExpr;
use super::verify::RuleIndex;

/// Collects every nonterminal reference inside `expr` iteratively.
pub(super) fn collect_refs<'a>(expr: &'a PegExpr, out: &mut Vec<&'a str>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            PegExpr::Choice(xs) | PegExpr::Seq(xs) => {
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            PegExpr::SepList { item, sep } => {
                stack.push(sep);
                stack.push(item);
            }
            PegExpr::ZeroOrMore(e)
            | PegExpr::OneOrMore(e)
            | PegExpr::Optional(e)
            | PegExpr::AndPred(e)
            | PegExpr::NotPred(e)
            | PegExpr::Wrapper { inner: e, .. } => stack.push(e),
            PegExpr::Transparent(name) | PegExpr::Ref(name) => out.push(name.as_str()),
            PegExpr::Literal(_) | PegExpr::CharClass(_) => {}
        }
    }
}

/// Evaluates whether `expr` can match the empty string iteratively (`O(1)` stack).
pub(super) fn expr_nullable(expr: &PegExpr, index: &RuleIndex, nullable: &[bool]) -> bool {
    enum Frame<'a> {
        Choice(&'a [PegExpr], usize),
        Seq(&'a [PegExpr], usize),
    }
    let mut frames: Vec<Frame<'_>> = Vec::new();
    let mut cur = expr;
    'eval: loop {
        let val = loop {
            match cur {
                PegExpr::ZeroOrMore(_)
                | PegExpr::Optional(_)
                | PegExpr::AndPred(_)
                | PegExpr::NotPred(_) => break true,
                PegExpr::Literal(s) => break s.is_empty(),
                PegExpr::CharClass(_) => break false,
                PegExpr::OneOrMore(e)
                | PegExpr::Wrapper { inner: e, .. }
                | PegExpr::SepList { item: e, .. } => cur = e,
                PegExpr::Ref(name) | PegExpr::Transparent(name) => {
                    break index.lookup_rule(name).is_some_and(|i| nullable[i]);
                }
                PegExpr::Choice(xs) => {
                    if let Some(first) = xs.first() {
                        if xs.len() > 1 {
                            frames.push(Frame::Choice(xs, 1));
                        }
                        cur = first;
                    } else {
                        break false;
                    }
                }
                PegExpr::Seq(xs) => {
                    if let Some(first) = xs.first() {
                        if xs.len() > 1 {
                            frames.push(Frame::Seq(xs, 1));
                        }
                        cur = first;
                    } else {
                        break true;
                    }
                }
            }
        };
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Choice(xs, next_idx) => {
                    if val {
                        continue;
                    }
                    cur = &xs[next_idx];
                    if next_idx + 1 < xs.len() {
                        frames.push(Frame::Choice(xs, next_idx + 1));
                    }
                    continue 'eval;
                }
                Frame::Seq(xs, next_idx) => {
                    if !val {
                        continue;
                    }
                    cur = &xs[next_idx];
                    if next_idx + 1 < xs.len() {
                        frames.push(Frame::Seq(xs, next_idx + 1));
                    }
                    continue 'eval;
                }
            }
        }
        return val;
    }
}

/// Collects every nonterminal reachable at offset 0 of `expr` iteratively.
pub(super) fn collect_first_refs(
    expr: &PegExpr,
    index: &RuleIndex,
    nullable: &[bool],
    seen_stamp: &mut [u32],
    stamp: u32,
    out: &mut Vec<usize>,
) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            PegExpr::Choice(xs) => {
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            PegExpr::Seq(xs) => {
                let mut prefix_len = 0usize;
                for x in xs {
                    prefix_len += 1;
                    if !expr_nullable(x, index, nullable) {
                        break;
                    }
                }
                for x in xs[..prefix_len].iter().rev() {
                    stack.push(x);
                }
            }
            PegExpr::SepList { item, sep } => {
                if expr_nullable(item, index, nullable) {
                    stack.push(sep);
                }
                stack.push(item);
            }
            PegExpr::ZeroOrMore(e)
            | PegExpr::OneOrMore(e)
            | PegExpr::Optional(e)
            | PegExpr::AndPred(e)
            | PegExpr::NotPred(e)
            | PegExpr::Wrapper { inner: e, .. } => stack.push(e),
            PegExpr::Ref(name) | PegExpr::Transparent(name) => {
                if let Some(target) = index.lookup_rule(name)
                    && seen_stamp[target] != stamp
                {
                    seen_stamp[target] = stamp;
                    out.push(target);
                }
            }
            PegExpr::Literal(_) | PegExpr::CharClass(_) => {}
        }
    }
}

enum NonLrFrame<'a> {
    Choice(&'a [PegExpr], usize),
    Seq(&'a [PegExpr], usize),
}

fn eval_non_lr_leaf<'a>(
    mut cur: &'a PegExpr,
    index: &RuleIndex,
    scc_stamp: &[u32],
    cur_scc: u32,
    frames: &mut Vec<NonLrFrame<'a>>,
) -> bool {
    loop {
        match cur {
            PegExpr::Literal(_)
            | PegExpr::CharClass(_)
            | PegExpr::ZeroOrMore(_)
            | PegExpr::Optional(_) => return true,
            PegExpr::Ref(name) | PegExpr::Transparent(name) => {
                return index
                    .lookup_rule(name)
                    .is_none_or(|t| scc_stamp[t] != cur_scc);
            }
            PegExpr::SepList { item: e, .. }
            | PegExpr::OneOrMore(e)
            | PegExpr::AndPred(e)
            | PegExpr::NotPred(e)
            | PegExpr::Wrapper { inner: e, .. } => cur = e,
            PegExpr::Choice(xs) => {
                let Some(first) = xs.first() else {
                    return false;
                };
                if xs.len() > 1 {
                    frames.push(NonLrFrame::Choice(xs, 1));
                }
                cur = first;
            }
            PegExpr::Seq(xs) => {
                let Some(first) = xs.first() else {
                    return true;
                };
                frames.push(NonLrFrame::Seq(xs, 0));
                cur = first;
            }
        }
    }
}

/// True iff `expr` admits at least one productive derivation path that does not
/// enter an SCC member at position 0 (iterative `O(1)` stack).
pub(super) fn expr_has_non_lr_path(
    expr: &PegExpr,
    index: &RuleIndex,
    nullable: &[bool],
    scc_stamp: &[u32],
    cur_scc: u32,
) -> bool {
    let mut frames: Vec<NonLrFrame<'_>> = Vec::new();
    let mut cur = expr;
    'eval: loop {
        let mut val = eval_non_lr_leaf(cur, index, scc_stamp, cur_scc, &mut frames);
        while let Some(frame) = frames.pop() {
            match frame {
                NonLrFrame::Choice(xs, next_idx) => {
                    if val {
                        continue;
                    }
                    cur = &xs[next_idx];
                    if next_idx + 1 < xs.len() {
                        frames.push(NonLrFrame::Choice(xs, next_idx + 1));
                    }
                    continue 'eval;
                }
                NonLrFrame::Seq(xs, done_idx) => {
                    if !val {
                        continue;
                    }
                    if !expr_nullable(&xs[done_idx], index, nullable) {
                        val = true;
                        continue;
                    }
                    let next_idx = done_idx + 1;
                    if next_idx < xs.len() {
                        frames.push(NonLrFrame::Seq(xs, next_idx));
                        cur = &xs[next_idx];
                        continue 'eval;
                    }
                    val = true;
                }
            }
        }
        return val;
    }
}

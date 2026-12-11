//! Rung 3: Strictly iterative weakly term-acyclic rewrite saturation with
//! canonical AC operand sorting (`design/04-06 §3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::SymId;

use crate::discharge::expr_util::{RungOutcome, expr_ast_size, subst_expr};
use crate::discharge::lattice::ObligationGrade;
use crate::discharge::rung2::run_rung2;
use crate::discharge::types::{
    DischargeConfig, ObligationBinder, RefusalClass, RewriteLawSpec, RungId, StructuralRefusal,
};
use crate::proof_kernel::{BinOp, ProofExpr, ProofVal, UnOp, expr_digest};

/// Executes Rung 3: verifies static weak term-acyclicity over `rewrite_laws`,
/// then runs bounded iterative rewrite normalization + AC operand sorting.
pub(super) fn run_rung3(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
    rewrite_laws: &[RewriteLawSpec],
    config: &DischargeConfig,
) -> RungOutcome {
    if rewrite_laws.is_empty() {
        return RungOutcome::Open;
    }
    if !is_weakly_term_acyclic(rewrite_laws) {
        return RungOutcome::Refused(StructuralRefusal {
            rung: RungId::Rung3,
            class: RefusalClass::CyclicRewriteSystem,
            detail: "rewrite rule set failed static weak term-acyclicity check".to_owned(),
        });
    }

    let mut cur = canonicalize_ac(goal);
    for _step in 0..config.max_rewrite_steps {
        if let Some(next) = apply_one_rewrite_iter(&cur, rewrite_laws) {
            cur = canonicalize_ac(&next);
        } else {
            break;
        }
        if is_merged_true(&cur) {
            return RungOutcome::Proved {
                grade: ObligationGrade::Proved {
                    cert_digest: rung3_cert(goal, &cur),
                },
                witness: None,
            };
        }
    }

    if is_merged_true(&cur) {
        return RungOutcome::Proved {
            grade: ObligationGrade::Proved {
                cert_digest: rung3_cert(goal, &cur),
            },
            witness: None,
        };
    }

    if cur != *goal {
        return run_rung2(binders, premises, &cur, config);
    }
    RungOutcome::Open
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum HeadOp {
    Call(SymId),
    Bin(u8),
    Un(u8),
}

fn bin_tag(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 1,
        BinOp::Sub => 2,
        BinOp::Mul => 3,
        BinOp::DivEuclid => 4,
        BinOp::ModEuclid => 5,
        BinOp::Eq => 6,
        BinOp::Ne => 7,
        BinOp::Lt => 8,
        BinOp::Le => 9,
        BinOp::Gt => 10,
        BinOp::Ge => 11,
        BinOp::And => 12,
        BinOp::Or => 13,
        BinOp::Implies => 14,
    }
}

fn head_of(expr: &ProofExpr) -> Option<HeadOp> {
    match expr {
        ProofExpr::Call { func, .. } => Some(HeadOp::Call(*func)),
        ProofExpr::Binary { op, .. } => Some(HeadOp::Bin(bin_tag(*op))),
        ProofExpr::Unary { op, .. } => Some(HeadOp::Un(match op {
            crate::proof_kernel::UnOp::Neg => 1,
            crate::proof_kernel::UnOp::Not => 2,
            crate::proof_kernel::UnOp::Abs => 3,
        })),
        _ => None,
    }
}

fn var_multiplicity(root: &ProofExpr) -> FastHashMap<SymId, usize> {
    enum Frame<'a> {
        Enter(&'a ProofExpr),
        Shadow(SymId),
        Unshadow(SymId),
    }
    let mut counts: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut shadowed: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut stack = vec![Frame::Enter(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Shadow(sym) => *shadowed.entry(sym).or_insert(0) += 1,
            Frame::Unshadow(sym) => {
                if let Some(c) = shadowed.get_mut(&sym) {
                    *c -= 1;
                    if *c == 0 {
                        shadowed.remove(&sym);
                    }
                }
            }
            Frame::Enter(ProofExpr::Var(s)) => {
                if !shadowed.contains_key(s) {
                    *counts.entry(*s).or_insert(0) += 1;
                }
            }
            Frame::Enter(ProofExpr::Unary { arg, .. }) => stack.push(Frame::Enter(arg)),
            Frame::Enter(ProofExpr::Binary { lhs, rhs, .. }) => {
                stack.push(Frame::Enter(lhs));
                stack.push(Frame::Enter(rhs));
            }
            Frame::Enter(ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            }) => {
                stack.push(Frame::Enter(cond));
                stack.push(Frame::Enter(then_branch));
                stack.push(Frame::Enter(else_branch));
            }
            Frame::Enter(ProofExpr::Tuple(es) | ProofExpr::Call { args: es, .. }) => {
                stack.extend(es.iter().map(Frame::Enter));
            }
            Frame::Enter(ProofExpr::Let { name, value, body }) => {
                stack.push(Frame::Unshadow(*name));
                stack.push(Frame::Enter(body));
                stack.push(Frame::Shadow(*name));
                stack.push(Frame::Enter(value));
            }
            Frame::Enter(ProofExpr::Val(_)) => {}
        }
    }
    counts
}

/// Static weak term-acyclicity check via iterative Kahn topological sort (`O(V + E)`).
fn is_weakly_term_acyclic(rules: &[RewriteLawSpec]) -> bool {
    let mut adj: FastHashMap<HeadOp, Vec<HeadOp>> = FastHashMap::default();
    let mut indeg: FastHashMap<HeadOp, usize> = FastHashMap::default();

    for rule in rules {
        let lhs_sz = expr_ast_size(&rule.lhs);
        let rhs_sz = expr_ast_size(&rule.rhs);
        if rule.lhs == rule.rhs || rhs_sz > lhs_sz {
            return false;
        }
        let lhs_counts = var_multiplicity(&rule.lhs);
        let rhs_counts = var_multiplicity(&rule.rhs);
        if rhs_counts
            .iter()
            .any(|(v, &rc)| rc > lhs_counts.get(v).copied().unwrap_or(0))
        {
            return false;
        }
        let Some(lhs_head) = head_of(&rule.lhs) else {
            if rhs_sz >= lhs_sz {
                return false;
            }
            continue;
        };
        indeg.entry(lhs_head).or_insert(0);
        for rhs_head in collect_all_heads(&rule.rhs) {
            if rhs_head == lhs_head {
                if rhs_sz >= lhs_sz {
                    return false;
                }
                continue;
            }
            adj.entry(lhs_head).or_default().push(rhs_head);
            *indeg.entry(rhs_head).or_insert(0) += 1;
        }
    }

    let mut queue: Vec<HeadOp> = indeg
        .iter()
        .filter_map(|(&op, &deg)| (deg == 0).then_some(op))
        .collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        if let Some(nbrs) = adj.get(&u) {
            for &v in nbrs {
                if let Some(d) = indeg.get_mut(&v) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push(v);
                    }
                }
            }
        }
    }
    visited == indeg.len()
}

fn collect_all_heads(root: &ProofExpr) -> FastHashSet<HeadOp> {
    let mut out = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        if let Some(h) = head_of(node) {
            out.insert(h);
        }
        match node {
            ProofExpr::Call { args, .. } | ProofExpr::Tuple(args) => stack.extend(args.iter()),
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            ProofExpr::Let { value, body, .. } => {
                stack.push(value);
                stack.push(body);
            }
            ProofExpr::Val(_) | ProofExpr::Var(_) => {}
        }
    }
    out
}

enum ExprStep<'a> {
    Visit(&'a ProofExpr),
    RebuildUnary(UnOp),
    RebuildBinary(BinOp),
    RebuildCall(SymId, usize),
    RebuildTuple(usize),
    RebuildIf,
}

fn apply_rebuild_step(step: ExprStep<'_>, sort_comm: bool, out: &mut Vec<ProofExpr>) {
    match step {
        ExprStep::Visit(_) => {}
        ExprStep::RebuildUnary(op) => {
            if let Some(a) = out.pop() {
                out.push(ProofExpr::unary(op, a));
            }
        }
        ExprStep::RebuildBinary(op) => {
            if let (Some(r), Some(l)) = (out.pop(), out.pop()) {
                let comm = sort_comm
                    && matches!(
                        op,
                        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne
                    );
                if comm && expr_digest(&r) < expr_digest(&l) {
                    out.push(ProofExpr::binary(op, r, l));
                } else {
                    out.push(ProofExpr::binary(op, l, r));
                }
            }
        }
        ExprStep::RebuildCall(func, n) => {
            let start = out.len().saturating_sub(n);
            let args = out.split_off(start);
            out.push(ProofExpr::Call { func, args });
        }
        ExprStep::RebuildTuple(n) => {
            let start = out.len().saturating_sub(n);
            let elems = out.split_off(start);
            out.push(ProofExpr::Tuple(elems));
        }
        ExprStep::RebuildIf => {
            if let (Some(e), Some(t), Some(c)) = (out.pop(), out.pop(), out.pop()) {
                out.push(ProofExpr::If {
                    cond: Box::new(c),
                    then_branch: Box::new(t),
                    else_branch: Box::new(e),
                });
            }
        }
    }
}

/// Strictly iterative canonical AC operand ordering (`Add`/`Mul`/`And`/`Or`/`Eq`/`Ne`).
fn canonicalize_ac(root: &ProofExpr) -> ProofExpr {
    let mut stack = vec![ExprStep::Visit(root)];
    let mut out: Vec<ProofExpr> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            ExprStep::Visit(node) => push_expr_visit(node, &mut stack, &mut out),
            other => apply_rebuild_step(other, true, &mut out),
        }
    }
    if let Some(res) = out.pop() {
        res
    } else {
        root.clone()
    }
}

fn push_expr_visit<'a>(
    node: &'a ProofExpr,
    stack: &mut Vec<ExprStep<'a>>,
    out: &mut Vec<ProofExpr>,
) {
    match node {
        ProofExpr::Val(_) | ProofExpr::Var(_) | ProofExpr::Let { .. } => out.push(node.clone()),
        ProofExpr::Unary { op, arg } => {
            stack.push(ExprStep::RebuildUnary(*op));
            stack.push(ExprStep::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            stack.push(ExprStep::RebuildBinary(*op));
            stack.push(ExprStep::Visit(rhs));
            stack.push(ExprStep::Visit(lhs));
        }
        ProofExpr::Call { func, args } => {
            stack.push(ExprStep::RebuildCall(*func, args.len()));
            for a in args.iter().rev() {
                stack.push(ExprStep::Visit(a));
            }
        }
        ProofExpr::Tuple(es) => {
            stack.push(ExprStep::RebuildTuple(es.len()));
            for e in es.iter().rev() {
                stack.push(ExprStep::Visit(e));
            }
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(ExprStep::RebuildIf);
            stack.push(ExprStep::Visit(else_branch));
            stack.push(ExprStep::Visit(then_branch));
            stack.push(ExprStep::Visit(cond));
        }
    }
}

/// Strictly iterative first-match single-step rewrite across `root`.
fn apply_one_rewrite_iter(root: &ProofExpr, rules: &[RewriteLawSpec]) -> Option<ProofExpr> {
    let mut applied = false;
    let mut stack = vec![ExprStep::Visit(root)];
    let mut out: Vec<ProofExpr> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            ExprStep::Visit(node) => {
                if !applied {
                    for rule in rules {
                        if let Some(binding) = match_pattern(&rule.lhs, node, &rule.binders) {
                            let next = subst_expr(&rule.rhs, &binding);
                            if next != *node {
                                applied = true;
                                out.push(next);
                                break;
                            }
                        }
                    }
                    if applied {
                        continue;
                    }
                }
                push_expr_visit(node, &mut stack, &mut out);
            }
            other => apply_rebuild_step(other, false, &mut out),
        }
    }
    if applied { out.pop() } else { None }
}

fn match_pattern(
    pat: &ProofExpr,
    target: &ProofExpr,
    binders: &[SymId],
) -> Option<FastHashMap<SymId, ProofExpr>> {
    let binder_set: FastHashSet<SymId> = binders.iter().copied().collect();
    let mut env: FastHashMap<SymId, ProofExpr> = FastHashMap::default();
    let mut stack = vec![(pat, target)];
    while let Some((p, t)) = stack.pop() {
        match p {
            ProofExpr::Var(sym) if binder_set.contains(sym) => {
                if let Some(prev) = env.get(sym) {
                    if prev != t {
                        return None;
                    }
                } else {
                    env.insert(*sym, t.clone());
                }
            }
            ProofExpr::Var(s1) => match t {
                ProofExpr::Var(s2) if s1 == s2 => {}
                _ => return None,
            },
            ProofExpr::Val(v1) => match t {
                ProofExpr::Val(v2) if v1 == v2 => {}
                _ => return None,
            },
            ProofExpr::Unary { op: o1, arg: a1 } => match t {
                ProofExpr::Unary { op: o2, arg: a2 } if o1 == o2 => stack.push((a1, a2)),
                _ => return None,
            },
            ProofExpr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            } => match t {
                ProofExpr::Binary {
                    op: o2,
                    lhs: l2,
                    rhs: r2,
                } if o1 == o2 => {
                    stack.push((l1, l2));
                    stack.push((r1, r2));
                }
                _ => return None,
            },
            ProofExpr::Call { func: f1, args: a1 } => match t {
                ProofExpr::Call { func: f2, args: a2 } if f1 == f2 && a1.len() == a2.len() => {
                    for (x, y) in a1.iter().zip(a2.iter()) {
                        stack.push((x, y));
                    }
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    Some(env)
}

fn is_merged_true(expr: &ProofExpr) -> bool {
    matches!(expr, ProofExpr::Val(ProofVal::Bool(true)))
        || matches!(
            expr,
            ProofExpr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } if lhs == rhs
        )
}

fn rung3_cert(orig: &ProofExpr, norm: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung3.v1");
    h.write_digest(expr_digest(orig));
    h.write_digest(expr_digest(norm));
    h.finish()
}

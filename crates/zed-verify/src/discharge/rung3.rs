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

struct CompiledRule<'a> {
    spec: &'a RewriteLawSpec,
    binder_set: FastHashSet<SymId>,
}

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
    let compiled: Vec<CompiledRule<'_>> = rewrite_laws
        .iter()
        .map(|spec| CompiledRule {
            spec,
            binder_set: spec.binders.iter().copied().collect(),
        })
        .collect();

    let mut cur = canonicalize_ac(goal);
    for _step in 0..config.max_rewrite_steps {
        if is_merged_true(&cur) {
            break;
        }
        let Some(next) = apply_one_rewrite_iter(&cur, &compiled) else {
            break;
        };
        cur = canonicalize_ac(&next);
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
    Bin(BinOp),
    Un(UnOp),
}

const BIN_TAG_ORDER: [BinOp; 14] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::DivEuclid,
    BinOp::ModEuclid,
    BinOp::Eq,
    BinOp::Ne,
    BinOp::Lt,
    BinOp::Le,
    BinOp::Gt,
    BinOp::Ge,
    BinOp::And,
    BinOp::Or,
    BinOp::Implies,
];

fn bin_tag(op: BinOp) -> u8 {
    BIN_TAG_ORDER
        .iter()
        .position(|&x| x == op)
        .map_or(0, |i| (i + 1) as u8)
}

const fn un_tag(op: UnOp) -> u8 {
    match op {
        UnOp::Neg => 1,
        UnOp::Not => 2,
        UnOp::Abs => 3,
    }
}

const fn head_of(expr: &ProofExpr) -> Option<HeadOp> {
    match expr {
        ProofExpr::Call { func, .. } => Some(HeadOp::Call(*func)),
        ProofExpr::Binary { op, .. } => Some(HeadOp::Bin(*op)),
        ProofExpr::Unary { op, .. } => Some(HeadOp::Un(*op)),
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
                stack.extend([Frame::Enter(lhs), Frame::Enter(rhs)]);
            }
            Frame::Enter(ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            }) => stack.extend([
                Frame::Enter(cond),
                Frame::Enter(then_branch),
                Frame::Enter(else_branch),
            ]),
            Frame::Enter(ProofExpr::Tuple(es) | ProofExpr::Call { args: es, .. }) => {
                stack.extend(es.iter().map(Frame::Enter));
            }
            Frame::Enter(ProofExpr::Let { name, value, body }) => stack.extend([
                Frame::Unshadow(*name),
                Frame::Enter(body),
                Frame::Shadow(*name),
                Frame::Enter(value),
            ]),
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
        let (lhs_sz, rhs_sz) = (expr_ast_size(&rule.lhs), expr_ast_size(&rule.rhs));
        if rule.lhs == rule.rhs || rhs_sz > lhs_sz {
            return false;
        }
        let (lhs_counts, rhs_counts) = (var_multiplicity(&rule.lhs), var_multiplicity(&rule.rhs));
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
    let (mut out, mut stack) = (FastHashSet::default(), vec![root]);
    while let Some(node) = stack.pop() {
        if let Some(h) = head_of(node) {
            out.insert(h);
        }
        match node {
            ProofExpr::Call { args, .. } | ProofExpr::Tuple(args) => stack.extend(args.iter()),
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => stack.extend([lhs.as_ref(), rhs.as_ref()]),
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => stack.extend([cond.as_ref(), then_branch.as_ref(), else_branch.as_ref()]),
            ProofExpr::Let { value, body, .. } => stack.extend([value.as_ref(), body.as_ref()]),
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

fn merkle_step(tag: u8, meta: u64, children: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(tag);
    h.write_u64(meta);
    for d in children {
        h.write_digest(*d);
    }
    h.finish()
}

fn apply_rebuild_step(step: ExprStep<'_>, sort_ac: bool, out: &mut Vec<(ProofExpr, Digest)>) {
    let zero_d = Digest::ZERO;
    match step {
        ExprStep::Visit(_) => {}
        ExprStep::RebuildUnary(op) => {
            if let Some((a, da)) = out.pop() {
                let d = if sort_ac {
                    merkle_step(1, u64::from(un_tag(op)), &[da])
                } else {
                    zero_d
                };
                out.push((ProofExpr::unary(op, a), d));
            }
        }
        ExprStep::RebuildBinary(op) => {
            if let (Some((r, dr)), Some((l, dl))) = (out.pop(), out.pop()) {
                let comm = sort_ac
                    && matches!(
                        op,
                        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Eq | BinOp::Ne
                    );
                let (a, d0, b, d1) = if comm && dr < dl {
                    (r, dr, l, dl)
                } else {
                    (l, dl, r, dr)
                };
                let d = if sort_ac {
                    merkle_step(2, u64::from(bin_tag(op)), &[d0, d1])
                } else {
                    zero_d
                };
                out.push((ProofExpr::binary(op, a, b), d));
            }
        }
        ExprStep::RebuildCall(func, n) => {
            let pairs = out.split_off(out.len().saturating_sub(n));
            let (args, digests): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
            let d = if sort_ac {
                merkle_step(3, u64::from(func.raw()), &digests)
            } else {
                zero_d
            };
            out.push((ProofExpr::Call { func, args }, d));
        }
        ExprStep::RebuildTuple(n) => {
            let pairs = out.split_off(out.len().saturating_sub(n));
            let (elems, digests): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
            let d = if sort_ac {
                merkle_step(4, n as u64, &digests)
            } else {
                zero_d
            };
            out.push((ProofExpr::Tuple(elems), d));
        }
        ExprStep::RebuildIf => {
            if let (Some((e, de)), Some((t, dt)), Some((c, dc))) = (out.pop(), out.pop(), out.pop())
            {
                let d = if sort_ac {
                    merkle_step(5, 3, &[dc, dt, de])
                } else {
                    zero_d
                };
                out.push((
                    ProofExpr::If {
                        cond: Box::new(c),
                        then_branch: Box::new(t),
                        else_branch: Box::new(e),
                    },
                    d,
                ));
            }
        }
    }
}

/// Strictly `O(|expr|)` bottom-up Merkle AC operand ordering (`Add`/`Mul`/`And`/`Or`/`Eq`/`Ne`).
fn canonicalize_ac(root: &ProofExpr) -> ProofExpr {
    let (mut stack, mut out) = (vec![ExprStep::Visit(root)], Vec::new());
    while let Some(step) = stack.pop() {
        match step {
            ExprStep::Visit(node) => {
                if let Some(leaf) = push_children_or_leaf(node, &mut stack) {
                    out.push((leaf.clone(), expr_digest(leaf)));
                }
            }
            other => apply_rebuild_step(other, true, &mut out),
        }
    }
    out.pop().map_or_else(|| root.clone(), |(res, _)| res)
}

fn push_children_or_leaf<'a>(
    node: &'a ProofExpr,
    stack: &mut Vec<ExprStep<'a>>,
) -> Option<&'a ProofExpr> {
    match node {
        ProofExpr::Val(_) | ProofExpr::Var(_) | ProofExpr::Let { .. } => return Some(node),
        ProofExpr::Unary { op, arg } => {
            stack.extend([ExprStep::RebuildUnary(*op), ExprStep::Visit(arg)]);
        }
        ProofExpr::Binary { op, lhs, rhs } => stack.extend([
            ExprStep::RebuildBinary(*op),
            ExprStep::Visit(rhs),
            ExprStep::Visit(lhs),
        ]),
        ProofExpr::Call { func, args } => {
            stack.push(ExprStep::RebuildCall(*func, args.len()));
            stack.extend(args.iter().rev().map(ExprStep::Visit));
        }
        ProofExpr::Tuple(es) => {
            stack.push(ExprStep::RebuildTuple(es.len()));
            stack.extend(es.iter().rev().map(ExprStep::Visit));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => stack.extend([
            ExprStep::RebuildIf,
            ExprStep::Visit(else_branch),
            ExprStep::Visit(then_branch),
            ExprStep::Visit(cond),
        ]),
    }
    None
}

/// Strictly iterative first-match single-step rewrite across `root`.
fn apply_one_rewrite_iter(root: &ProofExpr, rules: &[CompiledRule<'_>]) -> Option<ProofExpr> {
    let (mut applied, mut stack, mut out) = (false, vec![ExprStep::Visit(root)], Vec::new());
    while let Some(step) = stack.pop() {
        match step {
            ExprStep::Visit(node) => {
                if !applied {
                    for rule in rules {
                        if let Some(binding) = match_pattern(&rule.spec.lhs, node, &rule.binder_set)
                        {
                            let next = subst_expr(&rule.spec.rhs, &binding);
                            if next != *node {
                                applied = true;
                                out.push((next, Digest::ZERO));
                                break;
                            }
                        }
                    }
                    if applied {
                        continue;
                    }
                }
                if let Some(leaf) = push_children_or_leaf(node, &mut stack) {
                    out.push((leaf.clone(), Digest::ZERO));
                }
            }
            other => apply_rebuild_step(other, false, &mut out),
        }
    }
    applied.then(|| out.pop().map(|(e, _)| e)).flatten()
}

fn match_pattern(
    pat: &ProofExpr,
    target: &ProofExpr,
    binder_set: &FastHashSet<SymId>,
) -> Option<FastHashMap<SymId, ProofExpr>> {
    let (mut env, mut stack) = (FastHashMap::default(), vec![(pat, target)]);
    while let Some((p, t)) = stack.pop() {
        match (p, t) {
            (ProofExpr::Var(sym), _) if binder_set.contains(sym) => {
                if env.get(sym).is_some_and(|prev| prev != t) {
                    return None;
                }
                env.entry(*sym).or_insert_with(|| t.clone());
            }
            (ProofExpr::Var(s1), ProofExpr::Var(s2)) if s1 == s2 => {}
            (ProofExpr::Val(v1), ProofExpr::Val(v2)) if v1 == v2 => {}
            (ProofExpr::Unary { op: o1, arg: a1 }, ProofExpr::Unary { op: o2, arg: a2 })
                if o1 == o2 =>
            {
                stack.push((a1, a2));
            }
            (
                ProofExpr::Binary {
                    op: o1,
                    lhs: l1,
                    rhs: r1,
                },
                ProofExpr::Binary {
                    op: o2,
                    lhs: l2,
                    rhs: r2,
                },
            ) if o1 == o2 => {
                stack.extend([(l1.as_ref(), l2.as_ref()), (r1.as_ref(), r2.as_ref())]);
            }
            (ProofExpr::Call { func: f1, args: a1 }, ProofExpr::Call { func: f2, args: a2 })
                if f1 == f2 && a1.len() == a2.len() =>
            {
                stack.extend(a1.iter().zip(a2.iter()));
            }
            _ => return None,
        }
    }
    Some(env)
}

fn is_merged_true(expr: &ProofExpr) -> bool {
    matches!(expr, ProofExpr::Val(ProofVal::Bool(true)))
        || matches!(expr, ProofExpr::Binary { op: BinOp::Eq, lhs, rhs } if lhs == rhs)
}

fn rung3_cert(orig: &ProofExpr, norm: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.discharge.rung3.v1");
    h.write_digest(expr_digest(orig));
    h.write_digest(expr_digest(norm));
    h.finish()
}

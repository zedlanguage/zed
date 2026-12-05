//! Strictly iterative canonical `Domain::Cert` BLAKE3 hashing and free-variable
//! collection for [`ProofExpr`].

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::SymId;

use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal, UnOp};

const EXPR_HASH_TAG: &str = "zed.verify.proof_kernel.expr.v1";

enum DigestItem<'a> {
    Expr(&'a ProofExpr),
    Val(&'a ProofVal),
}

/// Computes a canonical framed `Domain::Cert` BLAKE3 digest of `expr` strictly
/// iteratively.
#[must_use]
pub fn expr_digest(expr: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(EXPR_HASH_TAG);
    let mut stack = vec![DigestItem::Expr(expr)];
    while let Some(item) = stack.pop() {
        match item {
            DigestItem::Val(val) => hash_val(&mut h, val, &mut stack),
            DigestItem::Expr(node) => hash_expr_node(&mut h, node, &mut stack),
        }
    }
    h.finish()
}

fn hash_val<'a>(h: &mut Hasher, val: &'a ProofVal, stack: &mut Vec<DigestItem<'a>>) {
    match val {
        ProofVal::Bool(b) => {
            h.write_tag(0);
            h.write_tag(u8::from(*b));
        }
        ProofVal::Int(n) => {
            h.write_tag(1);
            let bytes = n.to_bigint().to_signed_bytes_le();
            h.write_bytes(&bytes);
        }
        ProofVal::Atom(a) => {
            h.write_tag(2);
            h.write_u64(u64::from(a.raw()));
        }
        ProofVal::Tuple(xs) => {
            h.write_tag(3);
            h.write_u64(xs.len() as u64);
            for x in xs.iter().rev() {
                stack.push(DigestItem::Val(x));
            }
        }
    }
}

fn hash_expr_node<'a>(h: &mut Hasher, node: &'a ProofExpr, stack: &mut Vec<DigestItem<'a>>) {
    match node {
        ProofExpr::Val(v) => {
            h.write_tag(10);
            stack.push(DigestItem::Val(v));
        }
        ProofExpr::Var(v) => {
            h.write_tag(11);
            h.write_u64(u64::from(v.raw()));
        }
        ProofExpr::Unary { op, arg } => {
            h.write_tag(12);
            h.write_tag(unop_tag(*op));
            stack.push(DigestItem::Expr(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            h.write_tag(13);
            h.write_tag(binop_tag(*op));
            stack.push(DigestItem::Expr(rhs));
            stack.push(DigestItem::Expr(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(14);
            stack.push(DigestItem::Expr(else_branch));
            stack.push(DigestItem::Expr(then_branch));
            stack.push(DigestItem::Expr(cond));
        }
        ProofExpr::Tuple(elems) => {
            h.write_tag(15);
            h.write_u64(elems.len() as u64);
            for e in elems.iter().rev() {
                stack.push(DigestItem::Expr(e));
            }
        }
        ProofExpr::Call { func, args } => {
            h.write_tag(16);
            h.write_u64(u64::from(func.raw()));
            h.write_u64(args.len() as u64);
            for a in args.iter().rev() {
                stack.push(DigestItem::Expr(a));
            }
        }
        ProofExpr::Let { name, value, body } => {
            h.write_tag(17);
            h.write_u64(u64::from(name.raw()));
            stack.push(DigestItem::Expr(body));
            stack.push(DigestItem::Expr(value));
        }
    }
}

pub(crate) const fn unop_tag(op: UnOp) -> u8 {
    match op {
        UnOp::Neg => 0,
        UnOp::Not => 1,
        UnOp::Abs => 2,
    }
}

pub(crate) const fn binop_tag(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0,
        BinOp::Sub => 1,
        BinOp::Mul => 2,
        BinOp::DivEuclid => 3,
        BinOp::ModEuclid => 4,
        BinOp::Eq => 5,
        BinOp::Ne => 6,
        BinOp::Lt => 7,
        BinOp::Le => 8,
        BinOp::Gt => 9,
        BinOp::Ge => 10,
        BinOp::And => 11,
        BinOp::Or => 12,
        BinOp::Implies => 13,
    }
}

/// Collects all free variables of `expr` into `out` iteratively (respecting `Let`).
pub(crate) fn collect_free_vars(expr: &ProofExpr, out: &mut FastHashSet<SymId>) {
    enum Action<'a> {
        Visit(&'a ProofExpr),
        PushShadow(SymId),
        PopShadow(SymId),
    }

    let mut bound: FastHashMap<SymId, u32> = FastHashMap::default();
    let mut stack = vec![Action::Visit(expr)];
    while let Some(action) = stack.pop() {
        match action {
            Action::PushShadow(sym) => *bound.entry(sym).or_insert(0) += 1,
            Action::PopShadow(sym) => {
                if let Some(count) = bound.get_mut(&sym) {
                    *count -= 1;
                    if *count == 0 {
                        bound.remove(&sym);
                    }
                }
            }
            Action::Visit(node) => match node {
                ProofExpr::Val(_) => {}
                ProofExpr::Var(sym) => {
                    if !bound.contains_key(sym) {
                        out.insert(*sym);
                    }
                }
                ProofExpr::Unary { arg, .. } => stack.push(Action::Visit(arg)),
                ProofExpr::Binary { lhs, rhs, .. } => {
                    stack.push(Action::Visit(rhs));
                    stack.push(Action::Visit(lhs));
                }
                ProofExpr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    stack.push(Action::Visit(else_branch));
                    stack.push(Action::Visit(then_branch));
                    stack.push(Action::Visit(cond));
                }
                ProofExpr::Tuple(elems) | ProofExpr::Call { args: elems, .. } => {
                    for e in elems.iter().rev() {
                        stack.push(Action::Visit(e));
                    }
                }
                ProofExpr::Let { name, value, body } => {
                    stack.push(Action::PopShadow(*name));
                    stack.push(Action::Visit(body));
                    stack.push(Action::PushShadow(*name));
                    stack.push(Action::Visit(value));
                }
            },
        }
    }
}

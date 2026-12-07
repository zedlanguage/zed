//! Strictly iterative bottom-up `O(N log N)` commutative-monoid AC normalizer
//! for [`TheoryExpr`].
//!
//! Computes an `O(1)` per-node structural hash during a single post-order
//! traversal, flattens nested associative-commutative spines once in `O(N)`,
//! drops identity elements, sorts leaves in `O(N log N)`, and rebuilds a
//! canonical right-associated spine in `O(N)` with `O(1)` native call stack.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_intern::SymId;

use super::expr::{TheoryBinOp, TheoryExpr, TheoryUnOp, TheoryVal};

#[derive(Clone, Debug)]
struct NormNode {
    expr: TheoryExpr,
    hash: u64,
    ac_leaves: Option<Vec<(u64, TheoryExpr)>>,
}

impl NormNode {
    const fn leaf(expr: TheoryExpr, hash: u64) -> Self {
        Self {
            expr,
            hash,
            ac_leaves: None,
        }
    }
}

enum NormStep<'a> {
    Enter(&'a TheoryExpr),
    FinishUnary(TheoryUnOp),
    FinishBinary(TheoryBinOp),
    FinishIf,
    FinishTuple(usize),
    FinishCall { func: SymId, arity: usize },
    FinishLet(SymId),
}

/// Normalizes `expr` modulo associativity, commutativity, and optional
/// `identity` constant of binary operation `op` in strictly `O(N log N)` time.
#[must_use]
pub fn normalize_comm_monoid_expr(
    expr: &TheoryExpr,
    op: SymId,
    identity: Option<SymId>,
) -> TheoryExpr {
    let mut work = vec![NormStep::Enter(expr)];
    let mut vals: Vec<NormNode> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            NormStep::Enter(node) => enter_node(node, &mut work, &mut vals),
            NormStep::FinishUnary(uop) => finish_unary(uop, op, identity, &mut vals),
            NormStep::FinishBinary(bop) => finish_binary(bop, op, identity, &mut vals),
            NormStep::FinishIf => finish_if(op, identity, &mut vals),
            NormStep::FinishTuple(len) => finish_tuple(len, op, identity, &mut vals),
            NormStep::FinishCall { func, arity } => {
                finish_call(func, arity, op, identity, &mut vals);
            }
            NormStep::FinishLet(name) => finish_let(name, op, identity, &mut vals),
        }
    }

    materialize_with_hash(pop_norm(&mut vals), op, identity).0
}

fn pop_norm(vals: &mut Vec<NormNode>) -> NormNode {
    vals.pop()
        .unwrap_or_else(|| NormNode::leaf(TheoryExpr::Val(TheoryVal::Bool(false)), 0))
}

fn enter_node<'a>(node: &'a TheoryExpr, work: &mut Vec<NormStep<'a>>, vals: &mut Vec<NormNode>) {
    match node {
        TheoryExpr::Val(v) => vals.push(NormNode::leaf(TheoryExpr::Val(v.clone()), hash_val(v))),
        TheoryExpr::Var(sym) => vals.push(NormNode::leaf(
            TheoryExpr::Var(*sym),
            mix64(0x11u64 ^ (u64::from(sym.raw()) << 8)),
        )),
        TheoryExpr::Unary { op, arg } => {
            work.push(NormStep::FinishUnary(*op));
            work.push(NormStep::Enter(arg));
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            work.push(NormStep::FinishBinary(*op));
            work.push(NormStep::Enter(rhs));
            work.push(NormStep::Enter(lhs));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(NormStep::FinishIf);
            work.push(NormStep::Enter(else_branch));
            work.push(NormStep::Enter(then_branch));
            work.push(NormStep::Enter(cond));
        }
        TheoryExpr::Tuple(items) => {
            work.push(NormStep::FinishTuple(items.len()));
            for item in items.iter().rev() {
                work.push(NormStep::Enter(item));
            }
        }
        TheoryExpr::Call { func, args } => {
            work.push(NormStep::FinishCall {
                func: *func,
                arity: args.len(),
            });
            for arg in args.iter().rev() {
                work.push(NormStep::Enter(arg));
            }
        }
        TheoryExpr::Let { name, value, body } => {
            work.push(NormStep::FinishLet(*name));
            work.push(NormStep::Enter(body));
            work.push(NormStep::Enter(value));
        }
    }
}

fn finish_unary(op: TheoryUnOp, ac_op: SymId, identity: Option<SymId>, vals: &mut Vec<NormNode>) {
    let (arg_expr, arg_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let h = mix64(0x21u64 ^ ((op as u64) << 8) ^ arg_hash.rotate_left(7));
    vals.push(NormNode::leaf(TheoryExpr::unary(op, arg_expr), h));
}

fn finish_binary(op: TheoryBinOp, ac_op: SymId, identity: Option<SymId>, vals: &mut Vec<NormNode>) {
    let (rhs_expr, rhs_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let (lhs_expr, lhs_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let h =
        mix64(0x31u64 ^ ((op as u64) << 8) ^ lhs_hash.rotate_left(5) ^ rhs_hash.rotate_left(19));
    vals.push(NormNode::leaf(
        TheoryExpr::binary(op, lhs_expr, rhs_expr),
        h,
    ));
}

fn finish_if(ac_op: SymId, identity: Option<SymId>, vals: &mut Vec<NormNode>) {
    let (el_expr, el_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let (th_expr, th_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let (c_expr, c_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let h = mix64(0x41u64 ^ c_hash ^ th_hash.rotate_left(11) ^ el_hash.rotate_left(23));
    vals.push(NormNode::leaf(
        TheoryExpr::If {
            cond: Box::new(c_expr),
            then_branch: Box::new(th_expr),
            else_branch: Box::new(el_expr),
        },
        h,
    ));
}

fn finish_tuple(len: usize, ac_op: SymId, identity: Option<SymId>, vals: &mut Vec<NormNode>) {
    let start = vals.len().saturating_sub(len);
    let mut h = 0x51u64 ^ (len as u64);
    let mut items = Vec::with_capacity(len);
    for raw in vals.drain(start..) {
        let (item_expr, item_hash) = materialize_with_hash(raw, ac_op, identity);
        h = mix64(h.rotate_left(9) ^ item_hash);
        items.push(item_expr);
    }
    vals.push(NormNode::leaf(TheoryExpr::Tuple(items), h));
}

fn finish_call(
    func: SymId,
    arity: usize,
    ac_op: SymId,
    identity: Option<SymId>,
    vals: &mut Vec<NormNode>,
) {
    if func == ac_op && arity == 2 {
        let rhs = pop_norm(vals);
        let lhs = pop_norm(vals);
        let mut leaves = take_ac_leaves(lhs, identity);
        let right = take_ac_leaves(rhs, identity);
        if right.len() > leaves.len() {
            let mut big = right;
            big.extend(leaves);
            leaves = big;
        } else {
            leaves.extend(right);
        }
        vals.push(NormNode {
            expr: TheoryExpr::Val(TheoryVal::Bool(false)),
            hash: 0,
            ac_leaves: Some(leaves),
        });
        return;
    }
    let start = vals.len().saturating_sub(arity);
    let mut h = mix64(0x61u64 ^ (u64::from(func.raw()) << 8) ^ (arity as u64));
    let mut args = Vec::with_capacity(arity);
    for raw_arg in vals.drain(start..) {
        let (arg_expr, arg_hash) = materialize_with_hash(raw_arg, ac_op, identity);
        h = mix64(h.rotate_left(13) ^ arg_hash);
        args.push(arg_expr);
    }
    vals.push(NormNode::leaf(TheoryExpr::Call { func, args }, h));
}

fn finish_let(name: SymId, ac_op: SymId, identity: Option<SymId>, vals: &mut Vec<NormNode>) {
    let (body_expr, body_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let (val_expr, val_hash) = materialize_with_hash(pop_norm(vals), ac_op, identity);
    let nk = 0x71u64 ^ (u64::from(name.raw()) << 8);
    let h = mix64(nk ^ val_hash.rotate_left(7) ^ body_hash.rotate_left(17));
    vals.push(NormNode::leaf(
        TheoryExpr::Let {
            name,
            value: Box::new(val_expr),
            body: Box::new(body_expr),
        },
        h,
    ));
}

fn take_ac_leaves(node: NormNode, identity: Option<SymId>) -> Vec<(u64, TheoryExpr)> {
    if let Some(leaves) = node.ac_leaves {
        return leaves;
    }
    if identity.is_some_and(|id| is_id_expr(&node.expr, id)) {
        return Vec::new();
    }
    vec![(node.hash, node.expr)]
}

fn sort_ac_leaves(leaves: &mut Vec<(u64, TheoryExpr)>) {
    if leaves.len() < 64 {
        leaves.sort_unstable_by(|a, b| match a.0.cmp(&b.0) {
            Ordering::Equal => cmp_theory_expr_total(&a.1, &b.1),
            ord => ord,
        });
        return;
    }
    let n = leaves.len();
    let mut keys: Vec<(u64, usize)> = leaves
        .iter()
        .enumerate()
        .map(|(i, (h, _))| (*h, i))
        .collect();
    let mut scratch = vec![(0u64, 0usize); n];
    for shift in (0..64).step_by(8) {
        let mut counts = [0usize; 256];
        for &(h, _) in &keys {
            counts[((h >> shift) & 0xff) as usize] += 1;
        }
        let mut sum = 0usize;
        for c in &mut counts {
            let v = *c;
            *c = sum;
            sum += v;
        }
        for &(h, idx) in &keys {
            let b = ((h >> shift) & 0xff) as usize;
            scratch[counts[b]] = (h, idx);
            counts[b] += 1;
        }
        std::mem::swap(&mut keys, &mut scratch);
    }
    let mut slots: Vec<Option<(u64, TheoryExpr)>> = leaves.drain(..).map(Some).collect();
    for (_, orig_idx) in keys {
        if let Some(entry) = slots[orig_idx].take() {
            leaves.push(entry);
        }
    }
    let mut i = 0;
    while i < leaves.len() {
        let mut j = i + 1;
        while j < leaves.len() && leaves[j].0 == leaves[i].0 {
            j += 1;
        }
        if j - i > 1 {
            leaves[i..j].sort_unstable_by(|a, b| cmp_theory_expr_total(&a.1, &b.1));
        }
        i = j;
    }
}

fn materialize_with_hash(node: NormNode, op: SymId, identity: Option<SymId>) -> (TheoryExpr, u64) {
    let Some(mut leaves) = node.ac_leaves else {
        return (node.expr, node.hash);
    };
    sort_ac_leaves(&mut leaves);
    let opk = 0x61u64 ^ (u64::from(op.raw()) << 8);
    let mut acc_opt: Option<(u64, TheoryExpr)> = None;
    for (lh, leaf) in leaves.into_iter().rev() {
        acc_opt = match acc_opt {
            None => Some((lh, leaf)),
            Some((acc_h, acc)) => {
                let next = TheoryExpr::call(op, vec![leaf, acc]);
                let next_h = mix64(opk ^ lh.rotate_left(13) ^ acc_h.rotate_left(29));
                Some((next_h, next))
            }
        };
    }
    if let Some((acc_h, acc)) = acc_opt {
        return (acc, acc_h);
    }
    let id = identity.unwrap_or(op);
    let h = mix64(0x61u64 ^ (u64::from(id.raw()) << 8));
    (TheoryExpr::call(id, Vec::new()), h)
}

fn is_id_expr(expr: &TheoryExpr, id: SymId) -> bool {
    matches!(expr, TheoryExpr::Call { func, args } if *func == id && args.is_empty())
}

/// Strictly iterative total structural ordering over [`TheoryExpr`], used for
/// canonical hash-tie resolution in [`normalize_comm_monoid_expr`].
#[must_use]
pub fn cmp_theory_expr_total(a: &TheoryExpr, b: &TheoryExpr) -> Ordering {
    let mut stack = vec![(a, b)];
    while let Some((lhs, rhs)) = stack.pop() {
        let ord = cmp_expr_step(lhs, rhs, &mut stack);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

fn cmp_expr_step<'a>(
    lhs: &'a TheoryExpr,
    rhs: &'a TheoryExpr,
    stack: &mut Vec<(&'a TheoryExpr, &'a TheoryExpr)>,
) -> Ordering {
    use TheoryExpr as E;
    match (lhs, rhs) {
        (E::Val(va), E::Val(vb)) => cmp_val_total(va, vb),
        (E::Var(sa), E::Var(sb)) => sa.raw().cmp(&sb.raw()),
        (E::Unary { op: oa, arg: aa }, E::Unary { op: ob, arg: ab }) => {
            stack.push((aa, ab));
            (*oa as u8).cmp(&(*ob as u8))
        }
        (
            E::Binary {
                op: oa,
                lhs: la,
                rhs: ra,
            },
            E::Binary {
                op: ob,
                lhs: lb,
                rhs: rb,
            },
        ) => {
            stack.push((ra, rb));
            stack.push((la, lb));
            (*oa as u8).cmp(&(*ob as u8))
        }
        (
            E::If {
                cond: ca,
                then_branch: ta,
                else_branch: ea,
            },
            E::If {
                cond: cb,
                then_branch: tb,
                else_branch: eb,
            },
        ) => {
            stack.push((ea, eb));
            stack.push((ta, tb));
            stack.push((ca, cb));
            Ordering::Equal
        }
        (E::Tuple(xs), E::Tuple(ys)) => push_rev(xs, ys, stack),
        (E::Call { func: fa, args: aa }, E::Call { func: fb, args: ab }) => {
            let ord = fa.raw().cmp(&fb.raw());
            if ord == Ordering::Equal {
                push_rev(aa, ab, stack)
            } else {
                ord
            }
        }
        (
            E::Let {
                name: na,
                value: va,
                body: ba,
            },
            E::Let {
                name: nb,
                value: vb,
                body: bb,
            },
        ) => {
            stack.push((ba, bb));
            stack.push((va, vb));
            na.raw().cmp(&nb.raw())
        }
        _ => expr_rank(lhs).cmp(&expr_rank(rhs)),
    }
}

fn push_rev<'a, T>(xs: &'a [T], ys: &'a [T], stack: &mut Vec<(&'a T, &'a T)>) -> Ordering {
    let lo = xs.len().cmp(&ys.len());
    if lo == Ordering::Equal {
        for (x, y) in xs.iter().zip(ys.iter()).rev() {
            stack.push((x, y));
        }
    }
    lo
}

fn cmp_val_total(a: &TheoryVal, b: &TheoryVal) -> Ordering {
    use TheoryVal as V;
    let mut stack = vec![(a, b)];
    while let Some((lhs, rhs)) = stack.pop() {
        let ord = match (lhs, rhs) {
            (V::Bool(x), V::Bool(y)) => x.cmp(y),
            (V::Int(x), V::Int(y)) => x.cmp(y),
            (V::Atom(x), V::Atom(y)) => x.raw().cmp(&y.raw()),
            (V::Tuple(xs), V::Tuple(ys)) => push_rev(xs, ys, &mut stack),
            _ => val_rank(lhs).cmp(&val_rank(rhs)),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

const fn val_rank(v: &TheoryVal) -> u8 {
    match v {
        TheoryVal::Bool(_) => 0,
        TheoryVal::Int(_) => 1,
        TheoryVal::Atom(_) => 2,
        TheoryVal::Tuple(_) => 3,
    }
}

const fn expr_rank(e: &TheoryExpr) -> u8 {
    match e {
        TheoryExpr::Val(_) => 0,
        TheoryExpr::Var(_) => 1,
        TheoryExpr::Unary { .. } => 2,
        TheoryExpr::Binary { .. } => 3,
        TheoryExpr::If { .. } => 4,
        TheoryExpr::Tuple(_) => 5,
        TheoryExpr::Call { .. } => 6,
        TheoryExpr::Let { .. } => 7,
    }
}

fn hash_val(v: &TheoryVal) -> u64 {
    let mut stack = vec![v];
    let mut h = 0x05u64;
    while let Some(cur) = stack.pop() {
        match cur {
            TheoryVal::Bool(b) => h = mix64(h ^ (0x100 | u64::from(*b))),
            TheoryVal::Int(n) => {
                let bytes = n.to_bigint().to_signed_bytes_le();
                h = mix64(h.rotate_left(7) ^ 0x200 ^ (bytes.len() as u64));
                for &b in &bytes {
                    h = mix64(h.rotate_left(5) ^ u64::from(b));
                }
            }
            TheoryVal::Atom(s) => h = mix64(h.rotate_left(7) ^ 0x300 ^ u64::from(s.raw())),
            TheoryVal::Tuple(xs) => {
                h = mix64(h.rotate_left(7) ^ 0x400 ^ (xs.len() as u64));
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
        }
    }
    h
}

#[inline]
const fn mix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

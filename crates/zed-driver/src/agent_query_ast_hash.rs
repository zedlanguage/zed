//! Strictly iterative `O(nodes)` de Bruijn α-invariant AST structural hasher
//! supporting `--by-hash` and `--duplicates` on declarations without ZIR bodies.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param, Stmt, StmtId};
use zed_syntax::format::format_type;

#[derive(Default)]
struct AlphaEnv {
    len: usize,
    slots: FastHashMap<SymId, usize>,
    undo: Vec<(SymId, Option<usize>)>,
}

impl AlphaEnv {
    fn len(&self) -> usize {
        self.len
    }

    fn push(&mut self, sym: SymId) {
        let prev = self.slots.insert(sym, self.len);
        self.undo.push((sym, prev));
        self.len += 1;
    }

    fn extend(&mut self, syms: impl IntoIterator<Item = SymId>) {
        for sym in syms {
            self.push(sym);
        }
    }

    fn truncate(&mut self, saved: usize) {
        while self.len > saved {
            self.len -= 1;
            if let Some((sym, prev)) = self.undo.pop() {
                match prev {
                    Some(slot) => {
                        self.slots.insert(sym, slot);
                    }
                    None => {
                        self.slots.remove(&sym);
                    }
                }
            }
        }
    }

    fn lookup_debruijn(&self, sym: SymId) -> Option<usize> {
        self.slots.get(&sym).map(|&slot| self.len - 1 - slot)
    }
}

enum HashFrame {
    Expr(ExprId),
    Stmt(StmtId),
    PushBinders(Vec<SymId>),
    PopScope(usize),
}

/// Strictly iterative `O(nodes)` de Bruijn α-invariant AST structural hasher.
#[must_use]
pub fn alpha_hash_ast_decl_iter(arena: &AstArena, decl_id: DeclId, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Ast);
    h.write_str("alpha_ast_decl_v1");
    let (mut env, mut work) = (AlphaEnv::default(), Vec::new());
    seed_decl_hash(arena, decl_id, interner, &mut h, &mut env, &mut work);
    while let Some(frame) = work.pop() {
        match frame {
            HashFrame::PopScope(saved) => env.truncate(saved),
            HashFrame::PushBinders(syms) => env.extend(syms),
            HashFrame::Stmt(sid) => {
                hash_stmt_step(arena, sid, interner, &mut h, &mut work);
            }
            HashFrame::Expr(eid) => hash_expr_step(arena, eid, interner, &mut h, &env, &mut work),
        }
    }
    h.finish()
}

fn seed_decl_hash(
    arena: &AstArena,
    decl_id: DeclId,
    interner: &Interner,
    h: &mut Hasher,
    env: &mut AlphaEnv,
    work: &mut Vec<HashFrame>,
) {
    match arena.decl(decl_id) {
        Some(Decl::Function {
            params,
            ret_ty,
            body,
            ..
        }) => {
            h.write_tag(0x01);
            hash_params_and_ret(arena, interner, params, *ret_ty, h, env);
            work.push(HashFrame::Expr(*body));
        }
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            body,
            ..
        }) => {
            h.write_tag(0x02);
            h.write_str(interner.resolve_or_empty(*receiver));
            hash_params_and_ret(arena, interner, params, *ret_ty, h, env);
            work.push(HashFrame::Expr(*body));
        }
        Some(Decl::Bind { ty, value, .. }) => {
            h.write_tag(0x03);
            if let Some(tid) = ty {
                h.write_str(&format_type(arena, interner, *tid));
            }
            work.push(HashFrame::Expr(*value));
        }
        Some(Decl::TypeAlias { ty, .. }) => {
            h.write_tag(0x04);
            h.write_str(&format_type(arena, interner, *ty));
        }
        _ => h.write_tag(0x0F),
    }
}

fn hash_params_and_ret(
    arena: &AstArena,
    interner: &Interner,
    params: &[Param],
    ret_ty: Option<zed_syntax::ast::TypeId>,
    h: &mut Hasher,
    env: &mut AlphaEnv,
) {
    h.write_u64(params.len() as u64);
    for p in params {
        env.push(p.name);
        if let Some(tid) = p.ty {
            h.write_str(&format_type(arena, interner, tid));
        }
    }
    if let Some(rt) = ret_ty {
        h.write_str(&format_type(arena, interner, rt));
    }
}

fn hash_stmt_step(
    arena: &AstArena,
    sid: StmtId,
    interner: &Interner,
    h: &mut Hasher,
    work: &mut Vec<HashFrame>,
) {
    match arena.stmt(sid) {
        Some(Stmt::Bind {
            targets, ty, value, ..
        }) => {
            h.write_tag(0x20);
            if let Some(tid) = ty {
                h.write_str(&format_type(arena, interner, *tid));
            }
            let syms: Vec<SymId> = targets
                .iter()
                .filter_map(|t| match *t {
                    BindTarget::Name(sym) => Some(sym),
                    BindTarget::Wild => None,
                })
                .collect();
            if !syms.is_empty() {
                work.push(HashFrame::PushBinders(syms));
            }
            work.push(HashFrame::Expr(*value));
        }
        Some(Stmt::Expr(e) | Stmt::While(e) | Stmt::Until(e)) => {
            h.write_tag(0x21);
            work.push(HashFrame::Expr(*e));
        }
        Some(Stmt::Return(es)) => {
            h.write_tag(0x22);
            work.extend(es.iter().rev().copied().map(HashFrame::Expr));
        }
        Some(Stmt::Break) => h.write_tag(0x23),
        _ => h.write_tag(0x2F),
    }
}

fn hash_expr_step(
    arena: &AstArena,
    eid: ExprId,
    interner: &Interner,
    h: &mut Hasher,
    env: &AlphaEnv,
    work: &mut Vec<HashFrame>,
) {
    match arena.expr(eid) {
        Some(Expr::Name(sym)) => match env.lookup_debruijn(*sym) {
            Some(idx) => {
                h.write_tag(0x30);
                h.write_u64(idx as u64);
            }
            None => {
                h.write_tag(0x31);
                h.write_str(interner.resolve_or_empty(*sym));
            }
        },
        Some(Expr::Int(s) | Expr::Float(s) | Expr::Rat(s) | Expr::String(s) | Expr::Atom(s)) => {
            let tag = match arena.expr(eid) {
                Some(Expr::Int(_)) => 0x32,
                Some(Expr::Float(_)) => 0x33,
                Some(Expr::String(_)) => 0x34,
                Some(Expr::Atom(_)) => 0x36,
                _ => 0x40,
            };
            h.write_tag(tag);
            h.write_str(interner.resolve_or_empty(*s));
        }
        Some(Expr::Bool(b)) => {
            h.write_tag(0x35);
            h.write_bool(*b);
        }
        Some(other) => hash_expr_compound(other, interner, h, env, work),
        None => h.write_tag(0x3F),
    }
}

fn hash_expr_compound(
    expr: &Expr,
    interner: &Interner,
    h: &mut Hasher,
    env: &AlphaEnv,
    work: &mut Vec<HashFrame>,
) {
    match expr {
        Expr::Unary { op, operand } => {
            h.write_tag(0x37);
            h.write_u8(*op as u8);
            work.push(HashFrame::Expr(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            h.write_tag(0x38);
            h.write_str(op.as_str());
            work.extend([HashFrame::Expr(*rhs), HashFrame::Expr(*lhs)]);
        }
        Expr::Call { callee, args } => {
            h.write_tag(0x39);
            push_call_args(args, h, work);
            work.push(HashFrame::Expr(*callee));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.write_tag(0x3A);
            h.write_bool(else_branch.is_some());
            work.extend(else_branch.map(HashFrame::Expr));
            work.extend([HashFrame::Expr(*then_branch), HashFrame::Expr(*cond)]);
        }
        Expr::Block { stmts, tail } => {
            h.write_tag(0x3B);
            h.write_u64(stmts.len() as u64);
            h.write_bool(tail.is_some());
            work.push(HashFrame::PopScope(env.len()));
            work.extend(tail.map(HashFrame::Expr));
            work.extend(stmts.iter().rev().copied().map(HashFrame::Stmt));
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            h.write_tag(if matches!(expr, Expr::Tuple(_)) {
                0x3C
            } else {
                0x3E
            });
            h.write_u64(items.len() as u64);
            work.extend(items.iter().rev().copied().map(HashFrame::Expr));
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            h.write_tag(0x3D);
            h.write_str(interner.resolve_or_empty(*field));
            work.push(HashFrame::Expr(*receiver));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            h.write_tag(0x41);
            h.write_str(interner.resolve_or_empty(*method));
            push_call_args(args, h, work);
            work.push(HashFrame::Expr(*receiver));
        }
        Expr::Index { receiver, index } => {
            h.write_tag(0x42);
            work.extend([HashFrame::Expr(*index), HashFrame::Expr(*receiver)]);
        }
        _ => h.write_tag(0x3F),
    }
}

fn push_call_args(args: &[zed_syntax::ast::CallArg], h: &mut Hasher, work: &mut Vec<HashFrame>) {
    h.write_u64(args.len() as u64);
    work.extend(
        args.iter()
            .rev()
            .filter_map(|a| a.value.map(HashFrame::Expr)),
    );
}

#[cfg(test)]
#[path = "agent_query_ast_hash_tests.rs"]
mod tests;

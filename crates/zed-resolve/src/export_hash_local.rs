//! SCC-ordered alpha-normalized hashing for top-level `local` declarations
//! backing [`crate::export_hash`].

use std::collections::BTreeMap;

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt, StmtId, StructField};

use crate::export_hash::{
    LocalHashEnv, decl_primary_sym, hash_decl_alpha, is_local_decl, strip_annots,
};

/// Computes alpha-normalized digests for all top-level `local` declarations in
/// callee-first SCC topological order (`O(V + E)`), keeping arbitrary multi-hop
/// and mutually recursive local helper chains invariant to renaming.
pub(crate) fn compute_local_helper_hashes(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> BTreeMap<SymId, Digest> {
    let mut sym_to_idx: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut local_syms: Vec<SymId> = Vec::new();
    let mut local_decls: Vec<Vec<DeclId>> = Vec::new();

    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        if is_local_decl(arena, inner)
            && let Some(sym) = decl_primary_sym(arena, inner)
        {
            let idx = if let Some(&existing) = sym_to_idx.get(&sym) {
                existing
            } else {
                let next = local_syms.len();
                sym_to_idx.insert(sym, next);
                local_syms.push(sym);
                local_decls.push(Vec::new());
                next
            };
            local_decls[idx].push(raw_id);
        }
    }
    if local_syms.is_empty() {
        return BTreeMap::new();
    }

    let mut builder = DiGraphBuilder::with_nodes(local_syms.len());
    let mut refs = Vec::new();
    for (u, decls) in local_decls.iter().enumerate() {
        refs.clear();
        for &d in decls {
            collect_decl_referenced_syms(arena, d, &mut refs);
        }
        for &sym in &refs {
            if let Some(&v) = sym_to_idx.get(&sym)
                && v != u
            {
                builder.add_edge(
                    NodeId(u32::try_from(u).unwrap_or(u32::MAX)),
                    NodeId(u32::try_from(v).unwrap_or(u32::MAX)),
                );
            }
        }
    }

    let scc = tarjan_scc(&builder.build());
    let mut resolved: BTreeMap<SymId, Digest> = BTreeMap::new();
    for comp in &scc.components {
        hash_local_scc(
            comp,
            &local_syms,
            &local_decls,
            arena,
            interner,
            &mut resolved,
        );
    }
    resolved
}

fn hash_local_scc(
    comp: &[NodeId],
    local_syms: &[SymId],
    local_decls: &[Vec<DeclId>],
    arena: &AstArena,
    interner: &StringInterner,
    resolved: &mut BTreeMap<SymId, Digest>,
) {
    if comp.len() == 1 {
        let u = comp[0].index();
        let sym = local_syms[u];
        let empty = BTreeMap::new();
        let env = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: &empty,
        };
        let digest = hash_local_decl_group(arena, &local_decls[u], interner, &env);
        resolved.insert(sym, digest);
        return;
    }

    // Mutually recursive local SCC: pass 1 marks self distinctly and anonymizes
    // all peer SCC references to slot 0, sorts by pass-1 digest to assign
    // tie-preserving canonical ranks, and pass 2 hashes with canonical slots.
    let mut anon_slots = BTreeMap::new();
    for &node in comp {
        anon_slots.insert(local_syms[node.index()], 0u32);
    }
    let mut ranked: Vec<(Digest, usize)> = comp
        .iter()
        .map(|&n| {
            let u = n.index();
            let env1 = LocalHashEnv {
                resolved,
                self_sym: Some(local_syms[u]),
                scc_slots: &anon_slots,
            };
            (
                hash_local_decl_group(arena, &local_decls[u], interner, &env1),
                u,
            )
        })
        .collect();
    ranked.sort_by_key(|&(d, _)| d);

    let mut canonical_slots = BTreeMap::new();
    let mut rank_slot = 0u32;
    for (pos, &(digest, u)) in ranked.iter().enumerate() {
        if pos > 0 && ranked[pos - 1].0 != digest {
            rank_slot = u32::try_from(pos).unwrap_or(u32::MAX);
        }
        canonical_slots.insert(local_syms[u], rank_slot);
    }
    let mut final_digests = Vec::with_capacity(ranked.len());
    for &(_, u) in &ranked {
        let sym = local_syms[u];
        let env2 = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: &canonical_slots,
        };
        final_digests.push((
            sym,
            hash_local_decl_group(arena, &local_decls[u], interner, &env2),
        ));
    }
    for (sym, d) in final_digests {
        resolved.insert(sym, d);
    }
}

fn hash_local_decl_group(
    arena: &AstArena,
    decls: &[DeclId],
    interner: &StringInterner,
    env: &LocalHashEnv<'_>,
) -> Digest {
    if decls.len() == 1 {
        return hash_decl_alpha(arena, decls[0], interner, env, false);
    }
    let mut parts: Vec<Digest> = decls
        .iter()
        .map(|&d| hash_decl_alpha(arena, d, interner, env, false))
        .collect();
    parts.sort();
    let mut h = Hasher::new(Domain::Ast);
    h.write_tag(0xE2);
    h.write_u64(u64::try_from(parts.len()).unwrap_or(u64::MAX));
    for d in parts {
        h.write_digest(d);
    }
    h.finish()
}

enum RefWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
}

/// Iteratively collects all identifier symbols referenced inside `root` for
/// local-helper dependency SCC construction (zero recursion).
fn collect_decl_referenced_syms(arena: &AstArena, root: DeclId, out: &mut Vec<SymId>) {
    let mut work = vec![RefWork::Decl(root)];
    while let Some(item) = work.pop() {
        match item {
            RefWork::Decl(id) => match arena.decl(id) {
                Some(Decl::Annotated { decl, .. }) => work.push(RefWork::Decl(*decl)),
                Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                    work.push(RefWork::Expr(*body));
                    for p in params {
                        if let Some(d) = p.default {
                            work.push(RefWork::Expr(d));
                        }
                    }
                }
                Some(Decl::Bind { value, .. } | Decl::Push { value, .. } | Decl::Expr(value)) => {
                    work.push(RefWork::Expr(*value));
                }
                Some(Decl::Struct { fields, .. }) => {
                    for f in fields {
                        if let StructField::Typed {
                            default: Some(d), ..
                        } = f
                        {
                            work.push(RefWork::Expr(*d));
                        }
                    }
                }
                _ => {}
            },
            RefWork::Stmt(id) => match arena.stmt(id) {
                Some(Stmt::Decl(d)) => work.push(RefWork::Decl(*d)),
                Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) => {
                    work.push(RefWork::Expr(*value));
                }
                Some(Stmt::Push { target, value }) => {
                    if let Some(&first) = target.path.first() {
                        out.push(first);
                    }
                    work.push(RefWork::Expr(*value));
                }
                Some(Stmt::Return(es)) => {
                    for &e in es {
                        work.push(RefWork::Expr(e));
                    }
                }
                _ => {}
            },
            RefWork::Expr(id) => {
                if let Some(e) = arena.expr(id) {
                    push_ref_expr(e, out, &mut work);
                }
            }
        }
    }
}

fn push_ref_expr(expr: &Expr, out: &mut Vec<SymId>, work: &mut Vec<RefWork>) {
    match expr {
        Expr::Name(s) => out.push(*s),
        Expr::InfixCall { op, lhs, rhs } => {
            out.push(*op);
            work.push(RefWork::Expr(*lhs));
            work.push(RefWork::Expr(*rhs));
        }
        Expr::Call { callee, args } => {
            work.push(RefWork::Expr(*callee));
            push_call_arg_refs(args, out, work);
        }
        Expr::MethodCall { receiver, args, .. } => {
            work.push(RefWork::Expr(*receiver));
            push_call_arg_refs(args, out, work);
        }
        Expr::Record(fields) => {
            for f in fields {
                if let Some(v) = f.value {
                    work.push(RefWork::Expr(v));
                } else {
                    out.push(f.name);
                }
            }
        }
        Expr::Block { stmts, tail } => {
            for &s in stmts {
                work.push(RefWork::Stmt(s));
            }
            if let Some(t) = tail {
                work.push(RefWork::Expr(*t));
            }
        }
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => work.push(RefWork::Expr(*operand)),
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            work.push(RefWork::Expr(*lhs));
            work.push(RefWork::Expr(*rhs));
        }
        other => push_ref_expr_ctrl(other, work),
    }
}

fn push_call_arg_refs(
    args: &[zed_syntax::ast::CallArg],
    out: &mut Vec<SymId>,
    work: &mut Vec<RefWork>,
) {
    for a in args {
        if let Some(v) = a.value {
            work.push(RefWork::Expr(v));
        } else if let Some(lbl) = a.label {
            out.push(lbl);
        }
    }
}

fn push_ref_expr_ctrl(expr: &Expr, work: &mut Vec<RefWork>) {
    match expr {
        Expr::Range { start, end, .. } => {
            work.push(RefWork::Expr(*start));
            if let Some(e) = end {
                work.push(RefWork::Expr(*e));
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            for &e in items {
                work.push(RefWork::Expr(e));
            }
        }
        Expr::Lambda { params, body } => {
            work.push(RefWork::Expr(*body));
            for p in params {
                if let Some(d) = p.default {
                    work.push(RefWork::Expr(d));
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(RefWork::Expr(*cond));
            work.push(RefWork::Expr(*then_branch));
            if let Some(eb) = else_branch {
                work.push(RefWork::Expr(*eb));
            }
        }
        Expr::Else { expr, arms } => {
            work.push(RefWork::Expr(*expr));
            for a in arms {
                work.push(RefWork::Expr(a.body));
            }
        }
        Expr::Match { scrutinee, arms } => {
            work.push(RefWork::Expr(*scrutinee));
            for a in arms {
                if let Some(g) = a.guard {
                    work.push(RefWork::Expr(g));
                }
                work.push(RefWork::Expr(a.body));
            }
        }
        Expr::With { base, updates } => {
            work.push(RefWork::Expr(*base));
            for u in updates {
                work.push(RefWork::Expr(u.value));
            }
        }
        Expr::For { gens, guard, body } => {
            work.push(RefWork::Expr(*body));
            if let Some(g) = guard {
                work.push(RefWork::Expr(*g));
            }
            for g in gens {
                work.push(RefWork::Expr(g.iter));
            }
        }
        _ => {}
    }
}

//! Strictly iterative Tarjan SCC condensation over unit function call graphs
//! and canonical `Domain::Cert` BLAKE3 subject hashing (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DisplayExpr, Expr, ExprId, Param, Stmt, StringPart};

/// Domain-separation tag for canonical function subject digests bound in `CostCert`.
const COST_SUBJECT_HASH_TAG: &str = "zed.check.cost.subject.v1";

/// Collects all unit-function, method, infix, and callback call edges from `body`
/// iteratively (`O(V_ast)`).
pub(super) fn collect_callee_indices(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    body: ExprId,
    def_to_idx: &FastHashMap<DefId, usize>,
) -> Vec<usize> {
    let mut out = Vec::new();
    let mut seen: FastHashSet<usize> = FastHashSet::default();
    let mut stack = vec![body];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Call { callee, .. } => {
                record_res_edges(resolved, *callee, def_to_idx, &mut seen, &mut out);
            }
            Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::InfixCall { .. }
            | Expr::Name(_) => {
                record_res_edges(resolved, eid, def_to_idx, &mut seen, &mut out);
            }
            Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }
                if !matches!(
                    resolved.expr_resolution(*receiver),
                    Some(Resolution::UnitQual(_))
                ) =>
            {
                record_res_edges(resolved, eid, def_to_idx, &mut seen, &mut out);
            }
            _ => {}
        }
        push_expr_children(ast, expr, &mut stack);
    }
    out
}

fn record_res_edges(
    resolved: &ResolvedUnit,
    eid: ExprId,
    def_to_idx: &FastHashMap<DefId, usize>,
    seen: &mut FastHashSet<usize>,
    out: &mut Vec<usize>,
) {
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(did)) => {
            if let Some(&target) = def_to_idx.get(did)
                && seen.insert(target)
            {
                out.push(target);
            }
        }
        Some(
            Resolution::Overload(set_id)
            | Resolution::Ufcs {
                candidates: set_id, ..
            },
        ) => {
            for &did in resolved.overload_candidates(*set_id) {
                if let Some(&target) = def_to_idx.get(&did)
                    && seen.insert(target)
                {
                    out.push(target);
                }
            }
        }
        _ => {}
    }
}

/// Pushes child `ExprId`s of `expr` onto `stack` without recursion.
pub(super) fn push_expr_children(ast: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand, .. } | Expr::Is { expr: operand, .. } => stack.push(*operand),
        Expr::Binary { lhs, rhs, .. } | Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(*rhs);
            stack.push(*lhs);
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                stack.push(*e);
            }
            stack.push(*start);
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(h) = p {
                    stack.push(*h);
                }
            }
        }
        Expr::Call { callee, args } => {
            stack.push(*callee);
            for a in args {
                if let Some(v) = a.value {
                    stack.push(v);
                }
            }
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            stack.push(*receiver);
            for a in args {
                if let Some(v) = a.value {
                    stack.push(v);
                }
            }
        }
        Expr::Field { receiver, .. }
        | Expr::SafeField { receiver, .. }
        | Expr::ReadFacet { receiver, .. } => stack.push(*receiver),
        Expr::Index { receiver, index } => {
            stack.push(*index);
            stack.push(*receiver);
        }
        Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
        other => push_compound_children(ast, other, stack),
    }
}

fn push_compound_children(ast: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Record(fs) => {
            for f in fs {
                if let Some(v) = f.value {
                    stack.push(v);
                }
            }
        }
        Expr::Display(d) => match d {
            DisplayExpr::Empty => {}
            DisplayExpr::Set(xs) => stack.extend(xs.iter().copied()),
            DisplayExpr::Map(pairs) => {
                for &(k, v) in pairs {
                    stack.push(v);
                    stack.push(k);
                }
            }
        },
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push(*t);
            }
            for &sid in stmts {
                push_stmt_children(ast, sid, stack);
            }
        }
        Expr::Lambda { body, .. } | Expr::Loop { body, .. } => stack.push(*body),
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(e) = else_branch {
                stack.push(*e);
            }
            stack.push(*then_branch);
            stack.push(*cond);
        }
        Expr::Else { expr: base, arms } => {
            for a in arms {
                stack.push(a.body);
            }
            stack.push(*base);
        }
        Expr::Match { scrutinee, arms } => {
            for a in arms {
                if let Some(g) = a.guard {
                    stack.push(g);
                }
                stack.push(a.body);
            }
            stack.push(*scrutinee);
        }
        Expr::With { base, updates } => {
            for u in updates {
                stack.push(u.value);
            }
            stack.push(*base);
        }
        Expr::WithFacet { base, args, .. } => {
            for a in args {
                if let Some(v) = a.value {
                    stack.push(v);
                }
            }
            stack.push(*base);
        }
        Expr::Without { base, args, .. } => {
            if let Some(xs) = args {
                for a in xs {
                    if let Some(v) = a.value {
                        stack.push(v);
                    }
                }
            }
            stack.push(*base);
        }
        Expr::ParBool { operands, .. } => stack.extend(operands.iter().copied()),
        Expr::Annotated { expr, .. } => stack.push(*expr),
        Expr::Remap(clause) => {
            if let Some(r) = clause.reducer {
                stack.push(r);
            }
            stack.push(clause.out_val);
            for k in &clause.out_keys {
                stack.push(k.expr);
            }
            stack.push(clause.source);
        }
        Expr::For { gens, guard, body } => {
            stack.push(*body);
            if let Some(g) = guard {
                stack.push(*g);
            }
            for g in gens {
                stack.push(g.iter);
            }
        }
        _ => {}
    }
}

fn push_stmt_children(ast: &AstArena, sid: zed_syntax::ast::StmtId, stack: &mut Vec<ExprId>) {
    let Some(stmt) = ast.stmt(sid) else { return };
    match stmt {
        Stmt::Bind { value, .. }
        | Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Push { value, .. }
        | Stmt::Emit { value, .. }
        | Stmt::Expr(value)
        | Stmt::IndexedDef { value, .. } => stack.push(*value),
        Stmt::Return(vs) => stack.extend(vs.iter().copied()),
        Stmt::Decl(did) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            if let Some(
                Decl::Expr(e)
                | Decl::Bind { value: e, .. }
                | Decl::Function { body: e, .. }
                | Decl::Method { body: e, .. }
                | Decl::IndexedDef { value: e, .. },
            ) = ast.decl(cur)
            {
                stack.push(*e);
            }
        }
        Stmt::Break | Stmt::Error => {}
    }
}

/// Strictly iterative Tarjan SCC condensation (`O(V + E)`).
/// Returns SCCs in topological dependency order (callees BEFORE callers).
#[must_use]
pub(super) fn tarjan_sccs(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n);
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut next_idx: u32 = 0;
    let mut frames: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        frames.push((start, 0));

        while let Some((v, ei)) = frames.pop() {
            if ei < adj[v].len() {
                let w = adj[v][ei];
                frames.push((v, ei + 1));
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    low[w] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
            }
        }
    }
    sccs
}

/// Computes a deterministic canonical `Domain::Cert` BLAKE3 subject digest for one function.
#[must_use]
pub(super) fn fn_subject_digest(
    fn_name: &str,
    params: &[Param],
    body: ExprId,
    ast: &AstArena,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(COST_SUBJECT_HASH_TAG);
    h.write_str(fn_name);
    h.write_u64(params.len() as u64);
    for p in params {
        h.write_str(interner.resolve(p.name).unwrap_or("_"));
    }
    let mut stack = vec![body];
    let mut count = 0u64;
    while let Some(eid) = stack.pop() {
        count += 1;
        let Some(expr) = ast.expr(eid) else { continue };
        hash_expr_tag(&mut h, expr, interner);
        push_expr_children(ast, expr, &mut stack);
    }
    h.write_u64(count);
    h.finish()
}

fn hash_expr_tag(h: &mut Hasher, expr: &Expr, interner: &Interner) {
    let tag: u8 = match expr {
        Expr::Int(s) => {
            h.write_tag(1);
            h.write_str(interner.resolve(*s).unwrap_or(""));
            return;
        }
        Expr::Name(s) => {
            h.write_tag(2);
            h.write_str(interner.resolve(*s).unwrap_or(""));
            return;
        }
        Expr::Binary { op, .. } => {
            h.write_tag(3);
            h.write_u32(*op as u32);
            return;
        }
        Expr::Call { args, .. } => {
            h.write_tag(4);
            h.write_u64(args.len() as u64);
            return;
        }
        Expr::MethodCall { method, args, .. } => {
            h.write_tag(5);
            h.write_str(interner.resolve(*method).unwrap_or(""));
            h.write_u64(args.len() as u64);
            return;
        }
        Expr::If { .. } => 6,
        Expr::Block { .. } => 7,
        Expr::For { .. } => 8,
        Expr::Loop { .. } => 9,
        Expr::Match { .. } => 10,
        Expr::Array(_) => 11,
        Expr::Tuple(_) => 12,
        Expr::Record(_) => 13,
        Expr::ReadFacet { facet, .. } => {
            h.write_tag(14);
            h.write_str(interner.resolve(*facet).unwrap_or(""));
            return;
        }
        _ => 15,
    };
    h.write_tag(tag);
}

/// Returns `true` iff `body` has at least one control-flow path that can exit
/// without invoking `self_def` (sound base-case check for `@cost` recurrences).
pub(super) fn body_has_non_recursive_base_case(
    ast: &AstArena,
    body: ExprId,
    self_def: DefId,
    resolved: &ResolvedUnit,
) -> bool {
    let mut memo: zed_hash::FastHashMap<ExprId, bool> = zed_hash::FastHashMap::default();
    let mut stack: Vec<(ExprId, bool)> = vec![(body, false)];
    while let Some((eid, expanded)) = stack.pop() {
        if memo.contains_key(&eid) {
            continue;
        }
        if !expanded {
            stack.push((eid, true));
            let mut kids = Vec::new();
            if let Some(ex) = ast.expr(eid) {
                push_expr_children(ast, ex, &mut kids);
            }
            for k in kids {
                if !memo.contains_key(&k) {
                    stack.push((k, false));
                }
            }
            continue;
        }
        let ok = eval_expr_has_base_case(ast, eid, self_def, resolved, &memo);
        memo.insert(eid, ok);
    }
    memo.get(&body).copied().unwrap_or(false)
}

fn eval_expr_has_base_case(
    ast: &AstArena,
    eid: ExprId,
    self_def: DefId,
    resolved: &ResolvedUnit,
    memo: &zed_hash::FastHashMap<ExprId, bool>,
) -> bool {
    let get = |id: ExprId| memo.get(&id).copied().unwrap_or(true);
    let Some(expr) = ast.expr(eid) else {
        return true;
    };
    match expr {
        Expr::Call { callee, args } => {
            if matches!(resolved.expr_resolution(*callee), Some(Resolution::Single(d)) if *d == self_def)
            {
                return false;
            }
            get(*callee) && args.iter().filter_map(|a| a.value).all(get)
        }
        Expr::Lambda { .. } => true,
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => get(*cond) && (get(*then_branch) || else_branch.is_none_or(get)),
        Expr::Match { scrutinee, arms } => get(*scrutinee) && arms.iter().any(|a| get(a.body)),
        Expr::Else { expr: inner, arms } => get(*inner) || arms.iter().any(|a| get(a.body)),
        Expr::Binary {
            op: zed_syntax::ast::BinOp::And | zed_syntax::ast::BinOp::Or,
            lhs,
            ..
        } => get(*lhs),
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                match ast.stmt(sid) {
                    Some(Stmt::Return(es)) => return es.iter().copied().all(get),
                    Some(Stmt::Expr(e)) if expr_may_early_return_without_self(ast, *e, memo) => {
                        return true;
                    }
                    Some(_) => {
                        let mut sk = Vec::new();
                        push_stmt_children(ast, sid, &mut sk);
                        if !sk.into_iter().all(get) {
                            return false;
                        }
                    }
                    None => {}
                }
            }
            tail.is_none_or(get)
        }
        _ => {
            let mut kids = Vec::new();
            if let Some(ex) = ast.expr(eid) {
                push_expr_children(ast, ex, &mut kids);
            }
            kids.into_iter().all(get)
        }
    }
}

fn expr_may_early_return_without_self(
    ast: &AstArena,
    eid: ExprId,
    memo: &zed_hash::FastHashMap<ExprId, bool>,
) -> bool {
    let get = |id: ExprId| memo.get(&id).copied().unwrap_or(true);
    let has_ret = |id: ExprId| {
        get(id)
            && matches!(ast.expr(id), Some(Expr::Block { stmts, .. })
                if stmts.iter().any(|&s| matches!(ast.stmt(s), Some(Stmt::Return(_)))))
    };
    match ast.expr(eid) {
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) if get(*cond) => has_ret(*then_branch) || else_branch.is_some_and(has_ret),
        Some(Expr::Match { scrutinee, arms }) if get(*scrutinee) => {
            arms.iter().any(|a| has_ret(a.body))
        }
        _ => false,
    }
}

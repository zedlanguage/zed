//! Iterative statement-level dependency graph construction backing
//! [`super::loop_fixpoint`] (`R4-R3-U5b`).

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, Stmt, StmtId, is_primed_name};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::push_expr_children;
use crate::gen_check::state::LoopBodyState;
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::infer_ctrl::bind_targets_to_type;
use crate::ty_lower::lower_type;

pub(super) struct LoopDepGraph {
    pub(super) stmts: Vec<StmtId>,
    pub(super) stmt_reads_gen: Vec<Vec<usize>>,
    pub(super) stmt_writes_gen: Vec<Vec<usize>>,
    pub(super) stmt_reads_local: Vec<Vec<SymId>>,
    pub(super) stmt_defs_local: Vec<Vec<SymId>>,
    pub(super) stmt_has_lookback: Vec<bool>,
    pub(super) stmt_reads_whole_frame: Vec<bool>,
    pub(super) whole_frame_stmts: Vec<usize>,
    pub(super) stmt_updates: Vec<Vec<usize>>,
    pub(super) var_updates: Vec<Vec<usize>>,
    pub(super) local_def_stmt: FastHashMap<SymId, usize>,
    pub(super) consumers_of_var: Vec<Vec<usize>>,
    pub(super) consumers_of_stmt: Vec<Vec<usize>>,
}

pub(super) fn build_loop_dep_graph(
    ast: &AstArena,
    interner: &Interner,
    state: &LoopBodyState,
) -> Option<LoopDepGraph> {
    let Some(Expr::Block { stmts, tail: None }) = ast.expr(state.body) else {
        return None;
    };
    let n_vars = state.summary.gen_vars.len();
    let gen_idx: FastHashMap<SymId, usize> = state
        .summary
        .gen_vars
        .iter()
        .enumerate()
        .map(|(i, &gv)| (gv, i))
        .collect();
    let (active_stmts, local_def_stmt, stmt_defs_local) =
        collect_active_stmts(ast, interner, stmts)?;
    let n_stmts = active_stmts.len();

    let mut stmt_reads_gen = vec![Vec::new(); n_stmts];
    let mut stmt_reads_local = vec![Vec::new(); n_stmts];
    let mut stmt_has_lookback = vec![false; n_stmts];
    let mut stmt_reads_whole_frame = vec![false; n_stmts];
    let mut whole_frame_stmts = Vec::new();
    let mut stmt_to_top: FastHashMap<StmtId, usize> = FastHashMap::default();
    let mut expr_to_top: FastHashMap<ExprId, usize> = FastHashMap::default();

    for (s_idx, &sid) in active_stmts.iter().enumerate() {
        let mut out = ScanOut {
            reads_gen: &mut stmt_reads_gen[s_idx],
            reads_local: &mut stmt_reads_local[s_idx],
            has_lookback: &mut stmt_has_lookback[s_idx],
            reads_whole_frame: &mut stmt_reads_whole_frame[s_idx],
            stmt_to_top: &mut stmt_to_top,
            expr_to_top: &mut expr_to_top,
        };
        if !scan_stmt_deps(
            ast,
            interner,
            sid,
            s_idx,
            &gen_idx,
            &local_def_stmt,
            &mut out,
        ) {
            return None;
        }
        if stmt_reads_whole_frame[s_idx] {
            whole_frame_stmts.push(s_idx);
        }
    }

    let (stmt_writes_gen, stmt_updates, var_updates) =
        map_gen_updates(state, n_stmts, n_vars, &gen_idx, &stmt_to_top, &expr_to_top)?;
    let (consumers_of_var, consumers_of_stmt) = build_consumer_lists(
        n_stmts,
        n_vars,
        &stmt_reads_gen,
        &stmt_reads_local,
        &local_def_stmt,
    );

    Some(LoopDepGraph {
        stmts: active_stmts,
        stmt_reads_gen,
        stmt_writes_gen,
        stmt_reads_local,
        stmt_defs_local,
        stmt_has_lookback,
        stmt_reads_whole_frame,
        whole_frame_stmts,
        stmt_updates,
        var_updates,
        local_def_stmt,
        consumers_of_var,
        consumers_of_stmt,
    })
}

pub(super) fn build_scc_digraph(dep: &LoopDepGraph, state: &LoopBodyState) -> DiGraph {
    let n_stmts = dep.stmts.len();
    let n_vars = state.summary.gen_vars.len();
    let has_hub = !dep.whole_frame_stmts.is_empty();
    let mut builder = DiGraphBuilder::with_nodes(n_stmts + n_vars + usize::from(has_hub));
    for s_idx in 0..n_stmts {
        let s_node = DsNodeId(u32::try_from(s_idx).unwrap_or(u32::MAX));
        for &v_idx in &dep.stmt_reads_gen[s_idx] {
            let v_node = DsNodeId(u32::try_from(n_stmts + v_idx).unwrap_or(u32::MAX));
            builder.add_edge(s_node, v_node);
        }
        for &lsym in &dep.stmt_reads_local[s_idx] {
            if let Some(&def_s) = dep.local_def_stmt.get(&lsym)
                && def_s != s_idx
            {
                let d_node = DsNodeId(u32::try_from(def_s).unwrap_or(u32::MAX));
                builder.add_edge(s_node, d_node);
            }
        }
        for &v_idx in &dep.stmt_writes_gen[s_idx] {
            let gv = state.summary.gen_vars[v_idx];
            if !state.declared_var_tys.contains_key(&gv) {
                let v_node = DsNodeId(u32::try_from(n_stmts + v_idx).unwrap_or(u32::MAX));
                builder.add_edge(v_node, s_node);
            }
        }
    }
    if has_hub {
        let hub = DsNodeId(u32::try_from(n_stmts + n_vars).unwrap_or(u32::MAX));
        for v_idx in 0..n_vars {
            let v_node = DsNodeId(u32::try_from(n_stmts + v_idx).unwrap_or(u32::MAX));
            builder.add_edge(hub, v_node);
        }
        for &s_idx in &dep.whole_frame_stmts {
            let s_node = DsNodeId(u32::try_from(s_idx).unwrap_or(u32::MAX));
            builder.add_edge(s_node, hub);
        }
    }
    builder.build()
}

type ActiveStmtsRes = (Vec<StmtId>, FastHashMap<SymId, usize>, Vec<Vec<SymId>>);

fn collect_active_stmts(
    ast: &AstArena,
    interner: &Interner,
    stmts: &[StmtId],
) -> Option<ActiveStmtsRes> {
    let mut active_stmts = Vec::new();
    let mut local_def_stmt: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut stmt_defs_local: Vec<Vec<SymId>> = Vec::new();

    for &sid in stmts {
        match ast.stmt(sid)? {
            Stmt::Initial { .. } | Stmt::While(_) | Stmt::Until(_) | Stmt::Break | Stmt::Error => {
                continue;
            }
            Stmt::Decl(_) | Stmt::IndexedDef { .. } | Stmt::Return(_) => return None,
            Stmt::Bind { targets, .. } => {
                let s_idx = active_stmts.len();
                active_stmts.push(sid);
                let mut defs = Vec::new();
                for t in targets {
                    if let BindTarget::Name(sym) = *t
                        && is_primed_name(interner, sym).is_none()
                    {
                        local_def_stmt.insert(sym, s_idx);
                        defs.push(sym);
                    }
                }
                stmt_defs_local.push(defs);
            }
            Stmt::Push { .. } | Stmt::Expr(_) => {
                active_stmts.push(sid);
                stmt_defs_local.push(Vec::new());
            }
        }
    }
    if active_stmts.is_empty() {
        return None;
    }
    Some((active_stmts, local_def_stmt, stmt_defs_local))
}

type UpdateMaps = (Vec<Vec<usize>>, Vec<Vec<usize>>, Vec<Vec<usize>>);

fn map_gen_updates(
    state: &LoopBodyState,
    n_stmts: usize,
    n_vars: usize,
    gen_idx: &FastHashMap<SymId, usize>,
    stmt_to_top: &FastHashMap<StmtId, usize>,
    expr_to_top: &FastHashMap<ExprId, usize>,
) -> Option<UpdateMaps> {
    let mut stmt_writes_gen = vec![Vec::new(); n_stmts];
    let mut stmt_updates = vec![Vec::new(); n_stmts];
    let mut var_updates = vec![Vec::new(); n_vars];
    for (u_idx, upd) in state.summary.gen_updates.iter().enumerate() {
        let top = upd
            .stmt
            .and_then(|s| stmt_to_top.get(&s).copied())
            .or_else(|| upd.expr.and_then(|e| expr_to_top.get(&e).copied()))?;
        stmt_updates[top].push(u_idx);
        if let Some(base) = upd.base_sym
            && let Some(&v_idx) = gen_idx.get(&base)
        {
            var_updates[v_idx].push(u_idx);
            if !stmt_writes_gen[top].contains(&v_idx) {
                stmt_writes_gen[top].push(v_idx);
            }
        }
    }
    Some((stmt_writes_gen, stmt_updates, var_updates))
}

fn build_consumer_lists(
    n_stmts: usize,
    n_vars: usize,
    stmt_reads_gen: &[Vec<usize>],
    stmt_reads_local: &[Vec<SymId>],
    local_def_stmt: &FastHashMap<SymId, usize>,
) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let mut consumers_of_var = vec![Vec::new(); n_vars];
    let mut consumers_of_stmt = vec![Vec::new(); n_stmts];
    for s_idx in 0..n_stmts {
        for &v_idx in &stmt_reads_gen[s_idx] {
            consumers_of_var[v_idx].push(s_idx);
        }
        for &lsym in &stmt_reads_local[s_idx] {
            if let Some(&def_s) = local_def_stmt.get(&lsym)
                && def_s != s_idx
                && !consumers_of_stmt[def_s].contains(&s_idx)
            {
                consumers_of_stmt[def_s].push(s_idx);
            }
        }
    }
    (consumers_of_var, consumers_of_stmt)
}

struct ScanOut<'a> {
    reads_gen: &'a mut Vec<usize>,
    reads_local: &'a mut Vec<SymId>,
    has_lookback: &'a mut bool,
    reads_whole_frame: &'a mut bool,
    stmt_to_top: &'a mut FastHashMap<StmtId, usize>,
    expr_to_top: &'a mut FastHashMap<ExprId, usize>,
}

fn match_frames_field_access(
    ast: &AstArena,
    interner: &Interner,
    recv: ExprId,
    field: SymId,
    gen_idx: &FastHashMap<SymId, usize>,
) -> Option<(usize, ExprId, ExprId, ExprId)> {
    let Some(Expr::Index {
        receiver: f_eid,
        index: idx_eid,
    }) = ast.expr(recv)
    else {
        return None;
    };
    let Some(Expr::ReadFacet {
        receiver: loop_recv,
        facet,
    }) = ast.expr(*f_eid)
    else {
        return None;
    };
    if interner.resolve(*facet) != Some("frames") {
        return None;
    }
    let &v_idx = gen_idx.get(&field)?;
    Some((v_idx, *f_eid, *idx_eid, *loop_recv))
}

fn scan_stmt_deps(
    ast: &AstArena,
    interner: &Interner,
    root_sid: StmtId,
    top_idx: usize,
    gen_idx: &FastHashMap<SymId, usize>,
    local_def_stmt: &FastHashMap<SymId, usize>,
    out: &mut ScanOut<'_>,
) -> bool {
    let mut stmt_work = vec![root_sid];
    let mut expr_work: Vec<ExprId> = Vec::new();
    let mut seen_gen: FastHashSet<usize> = FastHashSet::default();
    let mut seen_loc: FastHashSet<SymId> = FastHashSet::default();
    let mut kids = Vec::new();

    while !stmt_work.is_empty() || !expr_work.is_empty() {
        while let Some(sid) = stmt_work.pop() {
            out.stmt_to_top.insert(sid, top_idx);
            match ast.stmt(sid) {
                Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) => expr_work.push(*value),
                Some(Stmt::Push { target, value }) => {
                    expr_work.push(*value);
                    expr_work.extend(target.keys.iter().copied());
                }
                Some(Stmt::Decl(_) | Stmt::IndexedDef { .. } | Stmt::Return(_)) => return false,
                _ => {}
            }
        }
        while let Some(eid) = expr_work.pop() {
            out.expr_to_top.insert(eid, top_idx);
            let Some(expr) = ast.expr(eid) else {
                continue;
            };
            if !visit_dep_expr(
                ast,
                interner,
                expr,
                top_idx,
                gen_idx,
                local_def_stmt,
                &mut seen_gen,
                &mut seen_loc,
                &mut stmt_work,
                &mut expr_work,
                &mut kids,
                out,
            ) {
                return false;
            }
        }
    }
    out.reads_gen.sort_unstable();
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative dependency scan step threads AST, interner, lookup maps, worklists, and output accumulator"
)]
fn visit_dep_expr(
    ast: &AstArena,
    interner: &Interner,
    expr: &Expr,
    top_idx: usize,
    gen_idx: &FastHashMap<SymId, usize>,
    local_def_stmt: &FastHashMap<SymId, usize>,
    seen_gen: &mut FastHashSet<usize>,
    seen_loc: &mut FastHashSet<SymId>,
    stmt_work: &mut Vec<StmtId>,
    expr_work: &mut Vec<ExprId>,
    kids: &mut Vec<ExprId>,
    out: &mut ScanOut<'_>,
) -> bool {
    match expr {
        Expr::Loop { .. } => return false,
        Expr::Name(sym) => {
            if let Some(&v_idx) = gen_idx.get(sym)
                && seen_gen.insert(v_idx)
            {
                out.reads_gen.push(v_idx);
            }
            if local_def_stmt.contains_key(sym) && seen_loc.insert(*sym) {
                out.reads_local.push(*sym);
            }
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if let Some((v_idx, f_eid, idx_eid, loop_recv)) =
                match_frames_field_access(ast, interner, *receiver, *field, gen_idx)
            {
                *out.has_lookback = true;
                if seen_gen.insert(v_idx) {
                    out.reads_gen.push(v_idx);
                }
                out.expr_to_top.insert(*receiver, top_idx);
                out.expr_to_top.insert(f_eid, top_idx);
                expr_work.push(idx_eid);
                expr_work.push(loop_recv);
            } else {
                expr_work.push(*receiver);
            }
        }
        Expr::ReadFacet { receiver, facet } => {
            if interner.resolve(*facet) == Some("frames") {
                *out.has_lookback = true;
                *out.reads_whole_frame = true;
            }
            expr_work.push(*receiver);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push(*t);
            }
            stmt_work.extend(stmts.iter().copied());
        }
        _ => {
            kids.clear();
            push_expr_children(ast, expr, kids);
            expr_work.extend(kids.iter().copied());
        }
    }
    true
}

pub(super) fn snapshot_local_types(
    env: &TypeEnv,
    ast: &AstArena,
    sid: StmtId,
    locals: &[SymId],
) -> Vec<Option<TypeId>> {
    if locals.is_empty() {
        return Vec::new();
    }
    let span = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    locals
        .iter()
        .map(|&sym| {
            env.binder_def(sym, span)
                .and_then(|d| env.def_types.get(d).copied())
        })
        .collect()
}

pub(super) fn eval_single_body_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_ctx: FnContext,
    sid: StmtId,
) {
    let Some(stmt) = inputs.ast.stmt(sid) else {
        return;
    };
    let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind {
            targets, ty, value, ..
        } => {
            let lowered =
                ty.map(|tid| lower_type(env, inputs.ast, inputs.resolved, inputs.interner, tid));
            let mode = lowered.map_or(CheckMode::Synth, CheckMode::Check);
            let val_ty = check_expr_iter(env, inputs, *value, mode, fn_ctx);
            bind_targets_to_type(
                env,
                inputs,
                targets,
                lowered.unwrap_or(val_ty),
                Some(*value),
                span,
            );
        }
        Stmt::Push { target, value } => {
            for &k in &target.keys {
                let _ = check_expr_iter(env, inputs, k, CheckMode::Synth, fn_ctx);
            }
            let _ = check_expr_iter(env, inputs, *value, CheckMode::Synth, fn_ctx);
        }
        Stmt::Expr(e) => {
            let _ = check_expr_iter(env, inputs, *e, CheckMode::Synth, fn_ctx);
        }
        _ => {}
    }
}

//! Iterative AST collector driver and shared traversal context for
//! [`super::UnusedGraph`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, CallArg, Decl, DeclId, ExprId, IndexKey, Param, StmtId, StructField, TestCase,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::exprs::step_expr;
use super::stmts::handle_stmt;
use super::{ROOT_NODE, UnusedGraph};

/// Active enclosing `loop` frame mapping generation-variable names to their
/// primary [`DefId`] and dependency node.
pub(super) struct LoopFrame {
    pub(super) binding_sym: Option<SymId>,
    pub(super) binding_def: Option<DefId>,
    pub(super) loop_span: Span,
    pub(super) vars: FastHashMap<SymId, (DefId, u32)>,
}

/// Worklist item for strictly iterative traversal (zero native recursion).
pub(super) enum Work {
    Expr {
        id: ExprId,
        owner: u32,
        depth: u32,
        loop_bind: Option<(SymId, Option<DefId>)>,
    },
    Stmt {
        id: StmtId,
        owner: u32,
        depth: u32,
        block_has_bare_return: bool,
    },
    PopScope {
        undo_mark: usize,
    },
    PopLoop,
}

/// Mutable traversal state threaded across worklist steps.
pub(super) struct CollectCtx<'a> {
    pub(super) env: &'a TypeEnv,
    pub(super) inputs: &'a CheckInputs<'a>,
    pub(super) graph: &'a mut UnusedGraph,
    pub(super) work: Vec<Work>,
    pub(super) scope_syms: FastHashMap<SymId, DefId>,
    pub(super) scope_undo: Vec<(SymId, Option<DefId>)>,
    pub(super) loops: Vec<LoopFrame>,
    /// Loop variable tables keyed by enclosing binding `DefId` (for `r::frames[t].x`).
    pub(super) loop_def_vars: FastHashMap<DefId, FastHashMap<SymId, u32>>,
}

impl<'a> CollectCtx<'a> {
    pub(super) fn push_expr(&mut self, id: ExprId, owner: u32, depth: u32) {
        self.work.push(Work::Expr {
            id,
            owner,
            depth,
            loop_bind: None,
        });
    }

    pub(super) fn push_expr_with_loop_bind(
        &mut self,
        id: ExprId,
        owner: u32,
        depth: u32,
        loop_bind: Option<(SymId, Option<DefId>)>,
    ) {
        self.work.push(Work::Expr {
            id,
            owner,
            depth,
            loop_bind,
        });
    }

    pub(super) fn push_callable_parts(
        &mut self,
        params: &[Param],
        body: ExprId,
        tests: &[TestCase],
        owner: u32,
        depth: u32,
    ) {
        for tc in tests.iter().rev() {
            self.push_expr(tc.expected, owner, depth);
            self.push_expr(tc.input, owner, depth);
        }
        self.push_expr(body, owner, depth);
        for p in params.iter().rev() {
            if let Some(d) = p.default {
                self.push_expr(d, owner, depth);
            }
        }
    }

    pub(super) fn push_struct_defaults(&mut self, fields: &[StructField], owner: u32, depth: u32) {
        for f in fields.iter().rev() {
            if let StructField::Typed {
                default: Some(d), ..
            } = f
            {
                self.push_expr(*d, owner, depth);
            }
        }
    }

    pub(super) fn bind_scope_sym(&mut self, sym: SymId, def_id: DefId) {
        let prev = self.scope_syms.insert(sym, def_id);
        self.scope_undo.push((sym, prev));
    }

    pub(super) fn lookup_loop_var(&self, base_sym: SymId) -> Option<(DefId, u32)> {
        for frame in self.loops.iter().rev() {
            if let Some(&pair) = frame.vars.get(&base_sym) {
                return Some(pair);
            }
        }
        None
    }

    pub(super) fn lookup_loop_var_with_span(&self, base_sym: SymId) -> Option<(DefId, u32, Span)> {
        for frame in self.loops.iter().rev() {
            if let Some(&(def_id, node)) = frame.vars.get(&base_sym) {
                return Some((def_id, node, frame.loop_span));
            }
        }
        None
    }

    pub(super) fn record_resolution(&mut self, owner: u32, res: &Resolution) {
        match res {
            Resolution::Single(def_id) => self.graph.add_def_edge(self.inputs, owner, *def_id),
            Resolution::Overload(set_id)
            | Resolution::Ufcs {
                candidates: set_id, ..
            } => {
                for &cand in self.inputs.resolved.overload_candidates(*set_id) {
                    self.graph.add_def_edge(self.inputs, owner, cand);
                }
            }
            Resolution::UnitQual(_) | Resolution::Error => {}
        }
    }

    pub(super) fn push_annots(&mut self, annots: &[Annot], owner: u32, depth: u32) {
        for a in annots.iter().rev() {
            for arg in a.args.iter().rev() {
                if let Some(v) = arg.value {
                    self.push_expr(v, owner, depth);
                }
            }
        }
    }

    pub(super) fn push_index_keys(&mut self, keys: &[IndexKey], owner: u32, depth: u32) {
        for key in keys.iter().rev() {
            match key {
                IndexKey::Bound { iter, .. } | IndexKey::Expr { expr: iter, .. } => {
                    self.push_expr(*iter, owner, depth);
                }
            }
        }
    }

    pub(super) fn push_call_args(
        &mut self,
        call_id: ExprId,
        args: &[CallArg],
        owner: u32,
        depth: u32,
    ) {
        for (i, arg) in args.iter().enumerate().rev() {
            if let Some(v) = arg.value {
                self.push_expr(v, owner, depth);
            } else if let Some(res) = self.inputs.resolved.call_arg_pun_resolution(call_id, i) {
                self.record_resolution(owner, res);
            }
        }
    }

    fn unwind_scope(&mut self, mark: usize) {
        while self.scope_undo.len() > mark {
            if let Some((sym, prev)) = self.scope_undo.pop() {
                match prev {
                    Some(d) => {
                        self.scope_syms.insert(sym, d);
                    }
                    None => {
                        self.scope_syms.remove(&sym);
                    }
                }
            }
        }
    }
}

/// Populates `graph` for every top-level declaration in `top_decls`.
pub(super) fn collect_unit_graph(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    graph: &mut UnusedGraph,
) {
    let mut ctx = CollectCtx {
        env,
        inputs,
        graph,
        work: Vec::new(),
        scope_syms: FastHashMap::default(),
        scope_undo: Vec::new(),
        loops: Vec::new(),
        loop_def_vars: FastHashMap::default(),
    };
    for &raw_did in top_decls.iter().rev() {
        push_top_decl(&mut ctx, raw_did);
    }
    while let Some(item) = ctx.work.pop() {
        match item {
            Work::Expr {
                id,
                owner,
                depth,
                loop_bind,
            } => step_expr(&mut ctx, id, owner, depth, loop_bind),
            Work::Stmt {
                id,
                owner,
                depth,
                block_has_bare_return: has_bare,
            } => handle_stmt(&mut ctx, id, owner, depth, has_bare),
            Work::PopScope { undo_mark } => ctx.unwind_scope(undo_mark),
            Work::PopLoop => {
                if let Some(frame) = ctx.loops.pop()
                    && let Some(bdef) = frame.binding_def
                {
                    let map: FastHashMap<SymId, u32> =
                        frame.vars.into_iter().map(|(s, (_, n))| (s, n)).collect();
                    ctx.loop_def_vars.insert(bdef, map);
                }
            }
        }
    }
}

fn push_top_decl(ctx: &mut CollectCtx<'_>, mut did: DeclId) {
    while let Some(Decl::Annotated { annots, decl }) = ctx.inputs.ast.decl(did) {
        ctx.push_annots(annots, ROOT_NODE, 0);
        did = *decl;
    }
    let Some(decl) = ctx.inputs.ast.decl(did) else {
        return;
    };
    match decl {
        Decl::Function {
            params,
            body,
            tests,
            ..
        }
        | Decl::Method {
            params,
            body,
            tests,
            ..
        } => ctx.push_callable_parts(params, *body, tests, ROOT_NODE, 0),
        Decl::Bind { value, .. } | Decl::Expr(value) => ctx.push_expr(*value, ROOT_NODE, 0),
        Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        } => {
            for b in boundaries.iter().rev() {
                ctx.push_expr(b.value, ROOT_NODE, 0);
                ctx.push_index_keys(&b.keys, ROOT_NODE, 0);
            }
            ctx.push_expr(*value, ROOT_NODE, 0);
            ctx.push_index_keys(keys, ROOT_NODE, 0);
        }
        Decl::Push { target, value } => {
            ctx.push_expr(*value, ROOT_NODE, 0);
            for &k in target.keys.iter().rev() {
                ctx.push_expr(k, ROOT_NODE, 0);
            }
        }
        Decl::Struct { fields, .. } => ctx.push_struct_defaults(fields, ROOT_NODE, 0),
        _ => {}
    }
}

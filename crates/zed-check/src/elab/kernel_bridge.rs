//! Direct iterative typed-AST to [`zed_kernel::TermArena`] oracle translator (`R1-07b`).

use zed_ds::{DenseMap, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{Prim, Term, TermArena, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param};

use crate::elab::kernel_bridge_ops::{lower_compound_kexpr, run_k_ctrl_step};
use crate::elab::kernel_bridge_rec::{collect_direct_callees, emit_mutual_scc, wrap_z_combinator};
use crate::elab::kernel_bridge_step::{KStep, emit_kfloat, emit_kint, emit_krat, emit_kstr};
use crate::elab::{ElabError, KernelOracle, build_binder_index, unwrap_annotated};
use crate::env::TypedUnit;

pub(crate) const THIS_SYM: SymId = SymId(0x7FFF_FFFF);

#[inline]
pub(crate) const fn def_sym(def_id: DefId) -> SymId {
    SymId(0x8000_0000 | def_id.0)
}

/// Translates a typechecked R1 unit into a runnable [`KernelOracle`].
pub fn lower_unit_to_kernel(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<KernelOracle, ElabError> {
    let mut ctx = KernelLowerer::new(ast, resolved, typed, interner);
    ctx.collect_decls(top_decls);
    ctx.emit_top_binds()?;
    ctx.emit_functions_in_scc_order()?;
    let entry = ctx.build_entry(top_decls)?;
    Ok(KernelOracle {
        arena: ctx.arena,
        entry,
        functions: ctx.functions,
        preamble: ctx.preamble,
        def_terms: ctx.def_terms,
    })
}

pub(crate) struct KFuncInfo {
    pub(crate) name: SymId,
    pub(crate) params: Vec<Param>,
    pub(crate) is_method: bool,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
}

struct KTopBind {
    decl_id: DeclId,
    targets: Vec<BindTarget>,
    value: ExprId,
    span: Span,
}

pub(crate) struct KernelLowerer<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) arena: TermArena,
    pub(crate) binder_defs: FastHashMap<(SymId, Span), DefId>,
    pub(crate) func_infos: FastHashMap<DefId, KFuncInfo>,
    func_order: Vec<DefId>,
    top_binds: Vec<KTopBind>,
    pub(crate) functions: Vec<(SymId, DefId, SymId)>,
    pub(crate) preamble: Vec<(SymId, TermId)>,
    pub(crate) def_terms: DenseMap<DefId, TermId>,
    pub(crate) scope_syms: FastHashMap<SymId, SymId>,
    pub(crate) sym_undo: Vec<(SymId, Option<SymId>)>,
    pub(crate) scope_marks: Vec<usize>,
    pub(crate) non_tail_depth: u32,
    next_fresh: u32,
}

impl<'a> KernelLowerer<'a> {
    fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        typed: &'a TypedUnit,
        interner: &'a Interner,
    ) -> Self {
        Self {
            ast,
            resolved,
            typed,
            interner,
            arena: TermArena::new(),
            binder_defs: build_binder_index(resolved),
            func_infos: FastHashMap::default(),
            func_order: Vec::new(),
            top_binds: Vec::new(),
            functions: Vec::new(),
            preamble: Vec::new(),
            def_terms: DenseMap::with_capacity(resolved.defs.len()),
            scope_syms: FastHashMap::default(),
            sym_undo: Vec::new(),
            scope_marks: Vec::new(),
            non_tail_depth: 0,
            next_fresh: 0xC000_0000,
        }
    }

    pub(crate) fn fresh_sym(&mut self) -> SymId {
        let s = SymId(self.next_fresh);
        self.next_fresh = self.next_fresh.wrapping_add(1);
        s
    }

    pub(crate) fn binder_or_fresh(&mut self, name: SymId, span: Span) -> SymId {
        match self.binder_defs.get(&(name, span)).copied() {
            Some(d) => def_sym(d),
            None => self.fresh_sym(),
        }
    }

    pub(crate) fn bind_scope(&mut self, surface: SymId, synth: SymId) {
        let prev = self.scope_syms.insert(surface, synth);
        self.sym_undo.push((surface, prev));
    }

    pub(crate) fn rollback_scope(&mut self, mark: usize) {
        while self.sym_undo.len() > mark {
            if let Some((sym, prev)) = self.sym_undo.pop() {
                match prev {
                    Some(old) => {
                        self.scope_syms.insert(sym, old);
                    }
                    None => {
                        self.scope_syms.remove(&sym);
                    }
                }
            }
        }
    }

    pub(crate) fn bind_func_params(&mut self, params: &[Param], is_method: bool) -> Vec<SymId> {
        let mut syms = Vec::with_capacity(params.len() + usize::from(is_method));
        if is_method {
            syms.push(THIS_SYM);
        }
        for p in params {
            let s = self.binder_or_fresh(p.name, p.span);
            self.bind_scope(p.name, s);
            syms.push(s);
        }
        syms
    }

    fn collect_decls(&mut self, top_decls: &[DeclId]) {
        for &raw_id in top_decls {
            let decl_id = unwrap_annotated(self.ast, raw_id);
            let Some(decl) = self.ast.decl(decl_id) else {
                continue;
            };
            let span = self.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
            match decl {
                Decl::Function {
                    name, params, body, ..
                } => {
                    if let Some(def_id) = self.resolved.decl_def(decl_id) {
                        self.scope_syms.insert(*name, def_sym(def_id));
                        self.func_order.push(def_id);
                        self.func_infos.insert(
                            def_id,
                            KFuncInfo {
                                name: *name,
                                params: params.clone(),
                                is_method: false,
                                body: *body,
                                span,
                            },
                        );
                    }
                }
                Decl::Method {
                    name, params, body, ..
                } => {
                    if let Some(def_id) = self.resolved.decl_def(decl_id) {
                        self.func_order.push(def_id);
                        self.func_infos.insert(
                            def_id,
                            KFuncInfo {
                                name: *name,
                                params: params.clone(),
                                is_method: true,
                                body: *body,
                                span,
                            },
                        );
                    }
                }
                Decl::Bind { targets, value, .. } => {
                    self.top_binds.push(KTopBind {
                        decl_id,
                        targets: targets.clone(),
                        value: *value,
                        span,
                    });
                }
                _ => {}
            }
        }
    }

    fn emit_top_binds(&mut self) -> Result<(), ElabError> {
        let binds = std::mem::take(&mut self.top_binds);
        for b in binds {
            let val_term = self.lower_expr_iter(b.value)?;
            if b.targets.len() == 1 {
                if let BindTarget::Name(sym) = b.targets[0]
                    && let Some(d) = self.resolved.decl_def(b.decl_id)
                {
                    let s = def_sym(d);
                    self.preamble.push((s, val_term));
                    let _ = self.def_terms.insert(d, val_term);
                    self.bind_scope(sym, s);
                }
                continue;
            }
            let tmp = self.fresh_sym();
            self.preamble.push((tmp, val_term));
            for (i, target) in b.targets.iter().enumerate() {
                if let BindTarget::Name(sym) = *target
                    && let Some(&d) = self.binder_defs.get(&(sym, b.span))
                {
                    let tmp_ref = self.arena.alloc_spanned(Term::Var(tmp), b.span);
                    let idx_lit = self
                        .arena
                        .alloc_spanned(Term::Lit(Value::Int(Int::from(i as i64))), b.span);
                    let proj = self.arena.alloc_spanned(
                        Term::Prim {
                            prim: Prim::TupleGet,
                            args: vec![tmp_ref, idx_lit],
                        },
                        b.span,
                    );
                    let s = def_sym(d);
                    self.preamble.push((s, proj));
                    let _ = self.def_terms.insert(d, proj);
                    self.bind_scope(sym, s);
                }
            }
        }
        Ok(())
    }

    fn emit_functions_in_scc_order(&mut self) -> Result<(), ElabError> {
        let count = self.func_order.len();
        if count == 0 {
            return Ok(());
        }
        let mut idx_by_def: FastHashMap<DefId, u32> = FastHashMap::default();
        for (i, &def_id) in self.func_order.iter().enumerate() {
            idx_by_def.insert(def_id, u32::try_from(i).unwrap_or(u32::MAX));
        }
        let mut gb = DiGraphBuilder::with_nodes(count);
        for (i, &def_id) in self.func_order.iter().enumerate() {
            if let Some(info) = self.func_infos.get(&def_id) {
                let mut callees = Vec::new();
                collect_direct_callees(
                    self.ast,
                    self.resolved,
                    self.typed,
                    info.body,
                    &mut callees,
                );
                let src = DsNodeId(u32::try_from(i).unwrap_or(u32::MAX));
                for callee in callees {
                    if let Some(&dst_idx) = idx_by_def.get(&callee) {
                        gb.add_edge(src, DsNodeId(dst_idx));
                    }
                }
            }
        }
        let graph = gb.build();
        let sccs = tarjan_scc(&graph);
        for comp in &sccs.components {
            if comp.len() == 1 {
                let u = comp[0];
                let def_id = self.func_order[u.0 as usize];
                let self_rec = graph.successors(u).contains(&u);
                self.emit_single_func(def_id, self_rec)?;
            } else {
                let defs: Vec<DefId> = comp.iter().map(|u| self.func_order[u.0 as usize]).collect();
                emit_mutual_scc(self, &defs)?;
            }
        }
        Ok(())
    }

    fn emit_single_func(&mut self, def_id: DefId, self_rec: bool) -> Result<(), ElabError> {
        let (name, params, is_method, body_expr, span) = {
            let Some(info) = self.func_infos.get(&def_id) else {
                return Ok(());
            };
            (
                info.name,
                info.params.clone(),
                info.is_method,
                info.body,
                info.span,
            )
        };
        let mark = self.sym_undo.len();
        let param_syms = self.bind_func_params(&params, is_method);
        let body_term = self.lower_expr_iter(body_expr)?;
        self.rollback_scope(mark);

        let fn_sym = def_sym(def_id);
        let raw_lam = self.arena.alloc_spanned(
            Term::Lambda {
                params: param_syms.clone(),
                body: body_term,
            },
            span,
        );
        let final_term = if self_rec {
            wrap_z_combinator(self, fn_sym, raw_lam, param_syms.len(), span)
        } else {
            raw_lam
        };
        self.preamble.push((fn_sym, final_term));
        let _ = self.def_terms.insert(def_id, final_term);
        self.functions.push((name, def_id, fn_sym));
        Ok(())
    }

    fn build_entry(&mut self, top_decls: &[DeclId]) -> Result<Option<TermId>, ElabError> {
        let main_sym = self.interner.get("main");
        if let Some(&(_, def_id, fn_sym)) = self.functions.iter().find(|&&(n, d, _)| {
            Some(n) == main_sym
                && self
                    .func_infos
                    .get(&d)
                    .is_some_and(|i| i.params.is_empty() && !i.is_method)
        }) {
            let span = self
                .func_infos
                .get(&def_id)
                .map_or_else(Span::synthetic, |i| i.span);
            let callee = self.arena.alloc_spanned(Term::Var(fn_sym), span);
            let call = self.arena.alloc_spanned(
                Term::App {
                    callee,
                    args: Vec::new(),
                },
                span,
            );
            return Ok(Some(self.wrap_with_preamble(call)));
        }

        let mut last_expr = None;
        for &raw_id in top_decls {
            let decl_id = unwrap_annotated(self.ast, raw_id);
            if let Some(Decl::Expr(eid)) = self.ast.decl(decl_id) {
                last_expr = Some(self.lower_expr_iter(*eid)?);
            }
        }
        Ok(last_expr.map(|t| self.wrap_with_preamble(t)))
    }

    fn wrap_with_preamble(&mut self, mut body: TermId) -> TermId {
        for &(sym, val_term) in self.preamble.iter().rev() {
            body = self.arena.alloc(Term::Let {
                name: sym,
                value: val_term,
                body,
            });
        }
        body
    }

    pub(crate) fn lower_expr_iter(&mut self, root: ExprId) -> Result<TermId, ElabError> {
        let mut work = vec![KStep::EnterExpr(root)];
        let mut vals: Vec<TermId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                KStep::EnterExpr(eid) => self.enter_kexpr(eid, &mut work, &mut vals)?,
                other => run_k_ctrl_step(self, other, &mut work, &mut vals)?,
            }
        }
        vals.pop().ok_or(ElabError::MissingAstNode {
            kind: "expr",
            id: root.0,
        })
    }

    fn enter_kexpr(
        &mut self,
        eid: ExprId,
        work: &mut Vec<KStep>,
        vals: &mut Vec<TermId>,
    ) -> Result<(), ElabError> {
        let expr = self
            .ast
            .expr(eid)
            .ok_or(ElabError::MissingAstNode {
                kind: "expr",
                id: eid.0,
            })?
            .clone();
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Int(sym) => emit_kint(self, sym, span, vals),
            Expr::Rat(sym) => emit_krat(self, sym, span, vals),
            Expr::Float(sym) => emit_kfloat(self, sym, span, vals),
            Expr::String(sym) => emit_kstr(self, sym, span, vals),
            Expr::Bool(b) => {
                vals.push(self.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span));
                Ok(())
            }
            Expr::Atom(sym) => {
                vals.push(self.arena.alloc_spanned(Term::Lit(Value::atom(sym)), span));
                Ok(())
            }
            Expr::This => {
                vals.push(self.arena.alloc_spanned(Term::Var(THIS_SYM), span));
                Ok(())
            }
            Expr::Name(sym) => {
                let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(eid) else {
                    return Err(ElabError::UnresolvedBinding { name: sym, span });
                };
                vals.push(self.arena.alloc_spanned(Term::Var(def_sym(*def_id)), span));
                Ok(())
            }
            other => lower_compound_kexpr(self, eid, other, span, work, vals),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_module_source;
    use zed_span::FileId;

    #[test]
    fn kernel_bridge_rejects_non_r1_record_expr() {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), "f() -> int = { x: 1 };\n", &mut interner);
        let res = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &interner);
        assert!(matches!(res, Err(ElabError::UnsupportedExpr { .. })));

        // Direct kernel-bridge checks for non-tail return, unsupported prelude, and unsupported match pat.
        for bad in [
            "f(x: int) -> int = 1 + (if x < 0 { return -1; } else { x });\n",
            "f(x: int) -> Utf8String = show(x);\n",
            "f(x: [int]) -> int = match x { [a] -> a, _ -> 0, };\n",
            "f(x: int | Utf8String) -> bool = x is int;\n",
        ] {
            let mut i = Interner::new();
            let (p2, r2, t2) = check_module_source(FileId(0), bad, &mut i);
            let k_err = lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &i);
            assert!(matches!(k_err, Err(ElabError::UnsupportedExpr { .. })));
        }

        // Direct kernel-bridge check for atom/multi-payload/unit match patterns.
        let mut i3 = Interner::new();
        let (p3, r3, t3) = check_module_source(
            FileId(0),
            "f(x: any) -> int = match x { #a -> 1, #b(0) -> 2, #c(0, 1) -> 3, () -> 4, _ -> 5, };\n",
            &mut i3,
        );
        assert!(lower_unit_to_kernel(&p3.arena, &p3.top_decls, &r3, &t3, &i3).is_ok());
    }
}

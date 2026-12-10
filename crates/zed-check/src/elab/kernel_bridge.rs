//! Direct iterative typed-AST to [`zed_kernel::TermArena`] oracle translator (`R1-07b`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_kernel::{Prim, Term, TermArena, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param};
use zed_types::TypeNode;

use crate::elab::block_elab::{record_kexit0_main, wrap_kernel_implicit_exit0_main};
use crate::elab::kernel_bridge_flow::{
    drain_kgen_frames, order_gen_callees_first, try_enter_kgen_or_rec,
};
use crate::elab::kernel_bridge_ops::{lower_compound_kexpr, run_k_ctrl_step};
use crate::elab::kernel_bridge_rec::{emit_items_in_scc_order, wrap_z_combinator};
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
    crate::elab::lower_ffi::collect_kernel_decls_and_ffi(&mut ctx, top_decls);
    order_gen_callees_first(&mut ctx);
    emit_items_in_scc_order(&mut ctx)?;
    let entry = ctx.build_entry(top_decls)?;
    Ok(KernelOracle {
        arena: ctx.arena,
        entry,
        functions: ctx.functions,
        preamble: ctx.preamble,
        def_terms: ctx.def_terms,
    })
}

#[derive(Clone)]
pub(crate) struct KFuncInfo {
    pub(crate) name: SymId,
    pub(crate) params: Vec<Param>,
    pub(crate) is_method: bool,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
}

pub(crate) struct KTopBind {
    pub(crate) decl_id: DeclId,
    pub(crate) targets: Vec<BindTarget>,
    pub(crate) value: ExprId,
    pub(crate) span: Span,
}

pub(crate) use crate::elab::kernel_bridge_flow::gen_loop::{KGenFrame, KGenFrameKind, KGenState};

pub(crate) struct KernelLowerer<'a> {
    pub(crate) ast: &'a AstArena,
    pub(crate) resolved: &'a ResolvedUnit,
    pub(crate) typed: &'a TypedUnit,
    pub(crate) interner: &'a Interner,
    pub(crate) arena: TermArena,
    pub(crate) binder_defs: FastHashMap<(SymId, Span), DefId>,
    pub(crate) func_infos: FastHashMap<DefId, KFuncInfo>,
    pub(crate) func_order: Vec<DefId>,
    pub(crate) top_binds: Vec<KTopBind>,
    pub(crate) functions: Vec<(SymId, DefId, SymId)>,
    pub(crate) preamble: Vec<(SymId, TermId)>,
    pub(crate) def_terms: DenseMap<DefId, TermId>,
    pub(crate) scope_syms: FastHashMap<SymId, SymId>,
    pub(crate) sym_undo: Vec<(SymId, Option<SymId>)>,
    pub(crate) scope_marks: Vec<usize>,
    pub(crate) non_tail_depth: u32,
    pub(crate) overload_alias_defs: FastHashSet<DefId>,
    pub(crate) gen_state: KGenState,
    pub(crate) exit0_main_def: Option<DefId>,
    next_fresh: u32,
}

impl<'a> KernelLowerer<'a> {
    pub(crate) fn new(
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
            overload_alias_defs: FastHashSet::default(),
            gen_state: KGenState::default(),
            exit0_main_def: None,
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
                if let Some(old) = prev {
                    self.scope_syms.insert(sym, old);
                } else {
                    self.scope_syms.remove(&sym);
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

    pub(crate) fn collect_decls(&mut self, top_decls: &[DeclId]) {
        for &raw_id in top_decls {
            let decl_id = unwrap_annotated(self.ast, raw_id);
            let Some(decl) = self.ast.decl(decl_id) else {
                continue;
            };
            let span = self.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
            match decl {
                Decl::Function {
                    name,
                    params,
                    ret_ty,
                    body,
                    ..
                }
                | Decl::Method {
                    name,
                    params,
                    ret_ty,
                    body,
                    ..
                } => {
                    let is_method = matches!(decl, Decl::Method { .. });
                    if let Some(def_id) = self.resolved.decl_def(decl_id) {
                        if !is_method {
                            self.scope_syms.insert(*name, def_sym(def_id));
                            record_kexit0_main(self, def_id, *name, ret_ty.is_some(), *body);
                        }
                        self.func_order.push(def_id);
                        self.func_infos.insert(
                            def_id,
                            KFuncInfo {
                                name: *name,
                                params: params.clone(),
                                is_method,
                                body: *body,
                                span,
                            },
                        );
                    }
                }
                Decl::Bind { targets, value, .. } => {
                    let b = KTopBind {
                        decl_id,
                        targets: targets.clone(),
                        value: *value,
                        span,
                    };
                    self.register_bind_scope(&b);
                    self.top_binds.push(b);
                }
                _ => {}
            }
        }
    }

    fn is_overload_alias_type(&self, def_id: DefId) -> bool {
        let ty = self.typed.def_type(def_id);
        matches!(
            ty.and_then(|t| self.typed.arena.get(t)),
            Some(TypeNode::Inter(_) | TypeNode::Fn { .. })
        )
    }

    pub(crate) fn emit_single_bind(&mut self, b: KTopBind) -> Result<(), ElabError> {
        let alias_rhs = matches!(
            self.resolved.expr_resolution(b.value),
            Some(Resolution::Overload(_))
        ) || matches!(
            self.resolved.expr_resolution(b.value),
            Some(Resolution::Single(rd)) if self.overload_alias_defs.contains(rd)
        );
        if crate::elab::kernel_bridge_flow::try_emit_top_faceted_bind(self, &b)? {
            return Ok(());
        }
        let val_term = if alias_rhs
            && matches!(b.targets.as_slice(), [BindTarget::Name(_)])
            && self.typed.selected_call(b.value).is_none()
            && let Some(d) = self.resolved.decl_def(b.decl_id)
            && self.is_overload_alias_type(d)
        {
            self.overload_alias_defs.insert(d);
            self.arena.alloc_spanned(Term::Lit(Value::Unit), b.span)
        } else {
            self.lower_expr_iter(b.value)?
        };
        if b.targets.len() == 1 {
            if let BindTarget::Name(sym) = b.targets[0]
                && let Some(d) = self.resolved.decl_def(b.decl_id)
            {
                let s = def_sym(d);
                self.preamble.push((s, val_term));
                let _ = self.def_terms.insert(d, val_term);
                self.bind_scope(sym, s);
            }
            return Ok(());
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
        Ok(())
    }

    fn register_bind_scope(&mut self, b: &KTopBind) {
        let mut defs = Vec::new();
        self.bind_def_ids(b, &mut defs);
        let names = b.targets.iter().filter_map(|t| match *t {
            BindTarget::Name(sym) => Some(sym),
            BindTarget::Wild => None,
        });
        for (sym, d) in names.zip(defs) {
            self.scope_syms.insert(sym, def_sym(d));
        }
    }

    pub(crate) fn bind_def_ids(&self, b: &KTopBind, out: &mut Vec<DefId>) {
        if b.targets.len() == 1 {
            if let Some(d) = self.resolved.decl_def(b.decl_id) {
                out.push(d);
            }
            return;
        }
        for target in &b.targets {
            if let BindTarget::Name(sym) = *target
                && let Some(&d) = self.binder_defs.get(&(sym, b.span))
            {
                out.push(d);
            }
        }
    }

    pub(crate) fn emit_single_func(
        &mut self,
        def_id: DefId,
        self_rec: bool,
    ) -> Result<(), ElabError> {
        let Some(info) = self.func_infos.get(&def_id).cloned() else {
            return Ok(());
        };
        let (name, params, is_method, body_expr, span) =
            (info.name, info.params, info.is_method, info.body, info.span);
        let mark = self.sym_undo.len();
        let param_syms = self.bind_func_params(&params, is_method);
        let raw_body = self.lower_expr_iter(body_expr)?;
        let body_term = if self.exit0_main_def == Some(def_id) {
            wrap_kernel_implicit_exit0_main(self, body_expr, raw_body, span)
        } else {
            raw_body
        };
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
        let frame_base = self.gen_state.frames.len();
        let mut work = vec![KStep::EnterExpr(root)];
        let mut vals: Vec<TermId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                KStep::EnterExpr(eid) => self.enter_unit_rw(eid, &mut work, &mut vals)?,
                KStep::UnitRw(s) => self.run_unit_rw(s, &mut work, &mut vals)?,
                other => run_k_ctrl_step(self, other, &mut work, &mut vals)?,
            }
            drain_kgen_frames(self, frame_base, &mut work, &mut vals)?;
        }
        vals.pop().ok_or(ElabError::MissingAstNode {
            kind: "expr",
            id: root.0,
        })
    }

    pub(crate) fn enter_kexpr(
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
            Expr::StringInterp { parts, .. } => {
                crate::elab::lower_interp::enter_kernel_string_interp(self, eid, parts, span, work)
            }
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
                let def_id = match self.typed.selected_call(eid) {
                    Some(d) => d,
                    None => match self.resolved.expr_resolution(eid) {
                        Some(Resolution::Single(d)) if !self.overload_alias_defs.contains(d) => *d,
                        Some(Resolution::Single(_) | Resolution::Overload(_)) => {
                            let n = work.len();
                            if n >= 2
                                && matches!(work[n - 1], KStep::PopNonTail)
                                && let KStep::BindKStmt { targets, span: bs } = &work[n - 2]
                                && let [BindTarget::Name(bsym)] = targets.as_slice()
                                && let Some(&tdef) = self.binder_defs.get(&(*bsym, *bs))
                                && self.is_overload_alias_type(tdef)
                            {
                                self.overload_alias_defs.insert(tdef);
                                vals.push(self.arena.alloc_spanned(Term::Lit(Value::Unit), span));
                                return Ok(());
                            }
                            return Err(ElabError::UnsupportedExpr {
                                kind: "multi-arm overload value",
                                span,
                            });
                        }
                        _ => return Err(ElabError::UnresolvedBinding { name: sym, span }),
                    },
                };
                let sym_out = self
                    .gen_state
                    .def_rebinds
                    .get(&def_id)
                    .copied()
                    .unwrap_or_else(|| def_sym(def_id));
                vals.push(self.arena.alloc_spanned(Term::Var(sym_out), span));
                Ok(())
            }
            other => {
                if try_enter_kgen_or_rec(self, eid, &other, span, work, vals)? {
                    return Ok(());
                }
                lower_compound_kexpr(self, eid, other, span, work, vals)
            }
        }
    }
}

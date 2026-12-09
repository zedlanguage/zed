//! Obligations of `#evidence` and `#semantic` user facets (`design/04-04 §2.2`).
//!
//! For each such facet the pass derives, for every expression it meets, the
//! least lattice element known to describe the value: a parameter or binding
//! declared `with f(#a)` is `#a`; an integer literal is the first atom whose
//! `holds` accepts it; `e with f(#a)` is `#a`; an operator applies the
//! facet's transfer table; `if` and `match` join their branches; a call to a
//! function declared `-> T with f(#a)` is `#a`; anything else is top.
//! Names resolve to their definitions, so no scope is tracked, and each
//! expression's element is computed once.
//!
//! Obligations arise at `e with f(#a)`, at each call argument whose parameter
//! is declared `with f(#a)`, at the body of a function whose return type is,
//! and at the value of a binding whose type is. A literal is checked by
//! evaluating `holds(#a, literal)`. Any other value must be known to be at or
//! below `#a`; for `#semantic` facets an `e with f(#a)` on a value with no
//! known element attaches `#a`.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId, TypeId, UnaryOp,
};
use zed_types::{FacetKind, FacetOpBinary, FacetOpUnary, TypeArena};

use super::user_eval::{Eval, Val};
use super::user_spec::UserFacet;
use crate::elab::build_binder_index;
use crate::obligations::{E_OBLIGATION_REFUTED, E_OBLIGATION_UNPROVED};
use crate::unit_rewrite::{RwConst, RwProgram, UnitRewrite};

/// A function's declared elements: parameters by name and the result.
struct Sig {
    params: Vec<(SymId, u16)>,
    ret: u16,
}

struct Flow<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    resolved: &'a ResolvedUnit,
    types: &'a TypeArena,
    sym: SymId,
    f: &'a UserFacet,
    ev: Eval<'a>,
    declared: FastHashMap<DefId, u16>,
    values: FastHashMap<DefId, ExprId>,
    sigs: FastHashMap<DefId, Sig>,
    memo: FastHashMap<ExprId, u16>,
    /// `(value, required element, primary span, may attach)` sites.
    sites: Vec<(ExprId, u16, Span, bool)>,
    /// `(read_expr, receiver)` static `x::facet` reads.
    reads: Vec<(ExprId, ExprId)>,
    rewrites: Vec<(ExprId, UnitRewrite)>,
    diags: Vec<DiagDoc>,
}

/// Checks every obligation of each `#evidence` and `#semantic` user facet and
/// collects static `x::facet` read rewrites for all accepted user facets.
pub(super) fn check_user_facet_flow(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    types: &TypeArena,
    interner: &Interner,
    facets: &FastHashMap<SymId, UserFacet>,
) -> (Vec<DiagDoc>, Vec<(ExprId, UnitRewrite)>) {
    let mut order: Vec<(&SymId, &UserFacet)> = facets.iter().collect();
    order.sort_unstable_by_key(|(s, _)| s.0);
    let mut diags = Vec::new();
    let mut rewrites = Vec::new();
    for (&sym, f) in order {
        let mut flow = Flow {
            ast,
            interner,
            resolved,
            types,
            sym,
            f,
            ev: Eval::new(ast, interner),
            declared: FastHashMap::default(),
            values: FastHashMap::default(),
            sigs: FastHashMap::default(),
            memo: FastHashMap::default(),
            sites: Vec::new(),
            reads: Vec::new(),
            rewrites: Vec::new(),
            diags: Vec::new(),
        };
        flow.collect();
        flow.check();
        diags.append(&mut flow.diags);
        rewrites.append(&mut flow.rewrites);
    }
    (diags, rewrites)
}

fn span_of(ast: &AstArena, e: ExprId) -> Span {
    ast.expr_span(e).unwrap_or_else(Span::synthetic)
}

impl Flow<'_> {
    /// The element `with f(#a)` names among `facets`, or `None`.
    fn arg_elem(&self, args: &[CallArg]) -> Option<u16> {
        match args {
            [a] if a.label.is_none() => match a.value.and_then(|v| self.ast.expr(v)) {
                Some(Expr::Atom(s)) => self.f.elem(*s),
                _ => None,
            },
            _ => None,
        }
    }

    fn ty_elem(&self, ty: Option<TypeId>) -> Option<u16> {
        let facets = ty.and_then(|t| self.ast.type_facets(t)).unwrap_or_default();
        facets
            .iter()
            .filter(|tf| tf.facet == self.sym)
            .find_map(|tf| self.arg_elem(&tf.args))
    }

    /// Records declared elements, binding values, signatures, and the
    /// obligation sites of returns and annotated bindings.
    fn collect(&mut self) {
        let binders = build_binder_index(self.resolved);
        for raw in 0..self.ast.decl_count() {
            let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
            match self.ast.decl(did) {
                Some(
                    Decl::Function {
                        params,
                        ret_ty,
                        body,
                        ..
                    }
                    | Decl::Method {
                        params,
                        ret_ty,
                        body,
                        ..
                    },
                ) => {
                    let mut sig = Sig {
                        params: Vec::new(),
                        ret: self.f.top(),
                    };
                    for p in params {
                        let elem = self.ty_elem(p.ty).unwrap_or_else(|| self.f.top());
                        if let Some(&def) = binders.get(&(p.name, p.span)) {
                            self.declared.insert(def, elem);
                        }
                        sig.params.push((p.name, elem));
                    }
                    if let Some(ret) = self.ty_elem(*ret_ty) {
                        sig.ret = ret;
                        self.sites
                            .push((*body, ret, span_of(self.ast, *body), false));
                    }
                    if let Some(def) = self.resolved.decl_def(did) {
                        self.sigs.insert(def, sig);
                    }
                }
                Some(Decl::Bind {
                    targets, ty, value, ..
                }) => {
                    let def = self.resolved.decl_all_defs(did).first().copied();
                    self.binding(targets, *ty, *value, def);
                }
                _ => {}
            }
        }
        for raw in 0..self.ast.stmt_count() {
            let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
            if let (
                Some(Stmt::Bind {
                    targets, ty, value, ..
                }),
                Some(span),
            ) = (self.ast.stmt(sid), self.ast.stmt_span(sid))
            {
                let def = match targets.as_slice() {
                    [BindTarget::Name(n)] => binders.get(&(*n, span)).copied(),
                    _ => None,
                };
                self.binding(targets, *ty, *value, def);
            }
        }
    }

    fn binding(
        &mut self,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        value: ExprId,
        def: Option<DefId>,
    ) {
        let ([BindTarget::Name(_)], Some(def)) = (targets, def) else {
            return;
        };
        match self.ty_elem(ty) {
            Some(elem) => {
                self.declared.insert(def, elem);
                let attach = self.f.kind == FacetKind::Semantic;
                self.sites
                    .push((value, elem, span_of(self.ast, value), attach));
            }
            None => {
                self.values.insert(def, value);
            }
        }
    }

    fn check(&mut self) {
        let check_obligs = self.f.kind != FacetKind::Hint;
        for raw in 0..self.ast.expr_count() {
            let e = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
            match self.ast.expr(e) {
                Some(Expr::WithFacet { base, facet, args })
                    if *facet == self.sym && check_obligs =>
                {
                    if let Some(a) = self.arg_elem(args) {
                        let attach = self.f.kind == FacetKind::Semantic;
                        self.sites.push((*base, a, span_of(self.ast, e), attach));
                    }
                }
                Some(Expr::Call { callee, args }) if check_obligs => self.call_sites(*callee, args),
                Some(Expr::ReadFacet { receiver, facet }) if *facet == self.sym => {
                    self.reads.push((e, *receiver));
                }
                _ => {}
            }
        }
        if check_obligs {
            for (value, req, span, attach) in std::mem::take(&mut self.sites) {
                self.obligation(value, req, span, attach);
            }
        }
        for (read_eid, recv) in std::mem::take(&mut self.reads) {
            let elem = self.derive(recv);
            let atom = self.f.atoms[usize::from(elem)];
            let mut prog = RwProgram::default();
            prog.konst(RwConst::Atom(atom));
            let carrier = self.types.any_atom;
            self.rewrites
                .push((read_eid, UnitRewrite::Static { carrier, prog }));
        }
    }

    fn callee_def(&self, callee: ExprId) -> Option<DefId> {
        match self.resolved.expr_resolution(callee) {
            Some(Resolution::Single(def)) => Some(*def),
            _ => None,
        }
    }

    fn call_sites(&mut self, callee: ExprId, args: &[CallArg]) {
        let Some(sig) = self.callee_def(callee).and_then(|d| self.sigs.get(&d)) else {
            return;
        };
        let mut found = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let param = match a.label {
                Some(l) => sig.params.iter().find(|p| p.0 == l),
                None => sig.params.get(i),
            };
            if let (Some(&(_, req)), Some(v)) = (param, a.value)
                && req != self.f.top()
            {
                found.push((v, req, a.span, false));
            }
        }
        self.sites.extend(found);
    }

    /// The integer a literal (or negated literal) denotes.
    fn literal(&self, e: ExprId) -> Option<i64> {
        match self.ast.expr(e)? {
            Expr::Int(text) => self.interner.resolve(*text)?.replace('_', "").parse().ok(),
            Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            } => self.literal(*operand)?.checked_neg(),
            _ => None,
        }
    }

    fn holds(&mut self, a: u16, x: i64) -> bool {
        let Some(lam) = self.f.holds else {
            return false;
        };
        let atom = self
            .interner
            .resolve(self.f.atoms[usize::from(a)])
            .unwrap_or_default();
        matches!(
            self.ev.apply(lam, vec![Val::Atom(atom), Val::Int(x)]),
            Ok(Val::Bool(true))
        )
    }

    fn show(&self, a: u16) -> String {
        let facet = self.interner.resolve(self.sym).unwrap_or_default();
        let atom = self
            .interner
            .resolve(self.f.atoms[usize::from(a)])
            .unwrap_or_default();
        format!("{facet}(#{atom})")
    }

    fn obligation(&mut self, value: ExprId, req: u16, span: Span, attach: bool) {
        if let (Some(x), Some(_)) = (self.literal(value), self.f.holds) {
            if !self.holds(req, x) {
                let msg = format!(
                    "`{x}` does not satisfy `{}`: its `holds` is false for `{x}`",
                    self.show(req)
                );
                self.diags
                    .push(DiagDoc::error(E_OBLIGATION_REFUTED, span, msg));
            }
            return;
        }
        let got = self.derive(value);
        if self.f.le(got, req) || (attach && got == self.f.top()) {
            return;
        }
        let msg = format!(
            "cannot show `{}` here: the value is only known to be `{}`",
            self.show(req),
            self.show(got)
        );
        self.diags
            .push(DiagDoc::error(E_OBLIGATION_UNPROVED, span, msg));
    }

    /// The least element known to describe `root`'s value (strictly iterative).
    fn derive(&mut self, root: ExprId) -> u16 {
        let mut stack: Vec<(ExprId, bool)> = vec![(root, false)];
        while let Some((e, finish)) = stack.pop() {
            if !finish {
                if self.memo.contains_key(&e) {
                    continue;
                }
                // Cycle guard: cyclic bindings settle at top.
                self.memo.insert(e, self.f.top());
                stack.push((e, true));
                self.push_derive_children(e, &mut stack);
            } else {
                let v = self.eval_derived(e);
                self.memo.insert(e, v);
            }
        }
        self.memo
            .get(&root)
            .copied()
            .unwrap_or_else(|| self.f.top())
    }

    fn push_derive_children(&self, e: ExprId, stack: &mut Vec<(ExprId, bool)>) {
        match self.ast.expr(e) {
            Some(Expr::Name(_)) => {
                if let Some(def) = self.callee_def(e)
                    && !self.declared.contains_key(&def)
                    && let Some(&val) = self.values.get(&def)
                {
                    stack.push((val, false));
                }
            }
            Some(Expr::Unary { operand, .. }) if self.literal(e).is_none() => {
                stack.push((*operand, false));
            }
            Some(Expr::Binary { op, lhs, rhs }) if bin_op(*op).is_some() => {
                stack.push((*rhs, false));
                stack.push((*lhs, false));
            }
            Some(Expr::WithFacet { base, facet, .. }) if *facet != self.sym => {
                stack.push((*base, false));
            }
            Some(Expr::Without { base, facet, .. }) if *facet != self.sym => {
                stack.push((*base, false));
            }
            Some(Expr::Annotated { expr, .. }) => stack.push((*expr, false)),
            Some(Expr::Block { tail: Some(t), .. }) => stack.push((*t, false)),
            Some(Expr::If {
                then_branch,
                else_branch: Some(el),
                ..
            }) => {
                stack.push((*el, false));
                stack.push((*then_branch, false));
            }
            Some(Expr::Match { arms, .. }) => {
                for a in arms.iter().rev() {
                    stack.push((a.body, false));
                }
            }
            _ => {}
        }
    }

    fn eval_derived(&mut self, e: ExprId) -> u16 {
        let top = self.f.top();
        let at =
            |memo: &FastHashMap<ExprId, u16>, id: ExprId| memo.get(&id).copied().unwrap_or(top);
        match self.ast.expr(e) {
            Some(Expr::Int(_)) => self.literal(e).map_or(top, |x| self.literal_elem(x)),
            Some(Expr::Name(_)) => self.name_elem(e),
            Some(Expr::Unary { op, operand }) => match self.literal(e) {
                Some(x) => self.literal_elem(x),
                None => {
                    let a = at(&self.memo, *operand);
                    let op = if *op == UnaryOp::Neg {
                        FacetOpUnary::Neg
                    } else {
                        FacetOpUnary::Not
                    };
                    self.f.unary(op, a)
                }
            },
            Some(Expr::Binary { op, lhs, rhs }) => match bin_op(*op) {
                Some(op) => self
                    .f
                    .binary(op, at(&self.memo, *lhs), at(&self.memo, *rhs)),
                None => top,
            },
            Some(Expr::WithFacet { facet, args, .. }) if *facet == self.sym => {
                self.arg_elem(args).unwrap_or(top)
            }
            Some(Expr::WithFacet { base, .. }) => at(&self.memo, *base),
            Some(Expr::Without { base, facet, .. }) if *facet != self.sym => at(&self.memo, *base),
            Some(Expr::Annotated { expr, .. }) => at(&self.memo, *expr),
            Some(Expr::Block { tail: Some(t), .. }) => at(&self.memo, *t),
            Some(Expr::If {
                then_branch,
                else_branch: Some(el),
                ..
            }) => self
                .f
                .join(at(&self.memo, *then_branch), at(&self.memo, *el)),
            Some(Expr::Match { arms, .. }) => arms
                .iter()
                .map(|a| at(&self.memo, a.body))
                .reduce(|acc, x| self.f.join(acc, x))
                .unwrap_or(top),
            Some(Expr::Call { callee, .. }) => self
                .callee_def(*callee)
                .and_then(|d| self.sigs.get(&d))
                .map_or(top, |s| s.ret),
            _ => top,
        }
    }

    /// The first non-top atom whose `holds` accepts `x`, else top.
    fn literal_elem(&mut self, x: i64) -> u16 {
        let top = self.f.top();
        (0..top).find(|&a| self.holds(a, x)).unwrap_or(top)
    }

    fn name_elem(&self, e: ExprId) -> u16 {
        let top = self.f.top();
        let Some(def) = self.callee_def(e) else {
            return top;
        };
        if let Some(&elem) = self.declared.get(&def) {
            return elem;
        }
        self.values
            .get(&def)
            .and_then(|v| self.memo.get(v).copied())
            .unwrap_or(top)
    }
}

fn bin_op(op: BinOp) -> Option<FacetOpBinary> {
    Some(match op {
        BinOp::Add => FacetOpBinary::Add,
        BinOp::Sub => FacetOpBinary::Sub,
        BinOp::Mul => FacetOpBinary::Mul,
        BinOp::IntDiv => FacetOpBinary::Div,
        BinOp::Mod => FacetOpBinary::Mod,
        BinOp::And => FacetOpBinary::And,
        BinOp::Or => FacetOpBinary::Or,
        _ => return None,
    })
}

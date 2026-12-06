//! Strictly iterative AST structural, allocation, indirect-call, loop, and
//! callee metadata scanner feeding [`crate::rec_effects`] certificate
//! synthesis (`R4-02a/term-verify`).

#[path = "rec_effects_ast_scan.rs"]
mod scan;

use zed_check::TypedUnit;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, BinOp, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Stmt, StmtId,
};
use zed_types::Carrier;

use crate::ast_walk::{push_expr_children, unwrap_decl_id};

pub(crate) use scan::LoopVarInfo;
use scan::{
    analyze_loop_variant, count_bind_targets, count_pat_locals, is_builtin_allocating_combinator,
    is_builtin_allocating_method,
};

/// Static stack-frame word size in bytes (matches `zed-rt::Word` 16-byte ABI).
const WORD_BYTES: u64 = 16;

/// Per-callable AST structural, allocation, indirect-call, loop, and callee
/// summary used to synthesize an independent `TerminationCert` without trusting
/// checker flags.
pub(crate) struct DeclCertInfo {
    /// Formal parameter names in signature order (methods prepend receiver as slot 0).
    pub(crate) param_names: Vec<SymId>,
    /// True when the declaration is `Decl::Method`.
    pub(crate) is_method: bool,
    /// Root body expression handle for guard and call-argument extraction.
    pub(crate) body: ExprId,
    /// Computed static stack-frame footprint in bytes (`(params + locals + 1) * 16`).
    pub(crate) own_frame_bytes: u64,
    /// True iff the body performs any heap allocation.
    pub(crate) has_heap_alloc: bool,
    /// True iff the body performs an indirect call or passes an unproved callback.
    pub(crate) has_indirect_call: bool,
    /// Deduplicated resolved user callee `DefId`s invoked inside this body.
    pub(crate) callees: Vec<DefId>,
    /// Deduplicated user callable `DefId`s referenced anywhere in this body
    /// (direct calls, methods, infix ops, and first-class value-position refs).
    pub(crate) fn_refs: Vec<DefId>,
    /// Deduplicated user callable `DefId`s passed as callbacks inside this body.
    pub(crate) callback_defs: Vec<DefId>,
    /// `Expr::Loop` handles inside this body paired with extracted variant metadata.
    pub(crate) loops: Vec<(ExprId, LoopVarInfo)>,
    /// `Expr::For` handles inside this body.
    pub(crate) fors: Vec<ExprId>,
    /// `ExprId`s visited inside this body (maps `.fold`/`.map` sites to enclosing SCC).
    pub(crate) expr_ids_seen: FastHashSet<ExprId>,
}

struct BodyScan<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &'a Interner,
    seen_callees: FastHashSet<DefId>,
    callees: Vec<DefId>,
    seen_fn_refs: FastHashSet<DefId>,
    fn_refs: Vec<DefId>,
    seen_callbacks: FastHashSet<DefId>,
    callback_defs: Vec<DefId>,
    loops: Vec<(ExprId, LoopVarInfo)>,
    fors: Vec<ExprId>,
    expr_ids_seen: FastHashSet<ExprId>,
    callee_name_exprs: FastHashSet<ExprId>,
    local_bindings: usize,
    has_heap_alloc: bool,
    has_indirect_call: bool,
}

/// Scans all top-level callable declarations in `O(|AST|)` iteratively.
pub(crate) fn scan_callable_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> FastHashMap<DefId, DeclCertInfo> {
    let mut out = FastHashMap::default();
    for &raw_id in top_decls {
        let inner = unwrap_decl_id(ast, raw_id);
        let (param_names, is_method, body) = match ast.decl(inner) {
            Some(Decl::Function { params, body, .. }) => {
                (params.iter().map(|p| p.name).collect(), false, *body)
            }
            Some(Decl::Method {
                receiver,
                params,
                body,
                ..
            }) => {
                let mut names = Vec::with_capacity(params.len() + 1);
                names.push(*receiver);
                names.extend(params.iter().map(|p| p.name));
                (names, true, *body)
            }
            _ => continue,
        };
        if let Some(def_id) = resolved.decl_def(inner) {
            let mut scan = BodyScan {
                ast,
                resolved,
                typed,
                interner,
                seen_callees: FastHashSet::default(),
                callees: Vec::new(),
                seen_fn_refs: FastHashSet::default(),
                fn_refs: Vec::new(),
                seen_callbacks: FastHashSet::default(),
                callback_defs: Vec::new(),
                loops: Vec::new(),
                fors: Vec::new(),
                expr_ids_seen: FastHashSet::default(),
                callee_name_exprs: FastHashSet::default(),
                local_bindings: 0,
                has_heap_alloc: false,
                has_indirect_call: false,
            };
            scan.walk_root(body);
            let own_frame_bytes = ((param_names.len() + scan.local_bindings + 1) as u64)
                .saturating_mul(WORD_BYTES)
                .max(WORD_BYTES);
            out.insert(
                def_id,
                DeclCertInfo {
                    param_names,
                    is_method,
                    body,
                    own_frame_bytes,
                    has_heap_alloc: scan.has_heap_alloc,
                    has_indirect_call: scan.has_indirect_call,
                    callees: scan.callees,
                    fn_refs: scan.fn_refs,
                    callback_defs: scan.callback_defs,
                    loops: scan.loops,
                    fors: scan.fors,
                    expr_ids_seen: scan.expr_ids_seen,
                },
            );
        }
    }
    out
}

impl BodyScan<'_> {
    fn walk_root(&mut self, root: ExprId) {
        let mut stack = vec![root];
        while let Some(eid) = stack.pop() {
            self.expr_ids_seen.insert(eid);
            self.visit_expr(eid, &mut stack);
        }
    }

    fn visit_expr(&mut self, eid: ExprId, stack: &mut Vec<ExprId>) {
        if let Some(expr) = self.ast.expr(eid) {
            match expr {
                Expr::Array(_)
                | Expr::Display(DisplayExpr::Set(_) | DisplayExpr::Map(_))
                | Expr::With { .. }
                | Expr::String(_)
                | Expr::StringInterp { .. }
                | Expr::Range { .. }
                | Expr::Lambda { .. }
                | Expr::Binary {
                    op: BinOp::Concat, ..
                } => self.has_heap_alloc = true,
                Expr::Record(fields) => {
                    self.has_heap_alloc = true;
                    self.record_record_pun_fn_refs(eid, fields);
                }
                Expr::Tuple(elems) if !elems.is_empty() => self.has_heap_alloc = true,
                Expr::Call { callee, args } => {
                    if matches!(self.ast.expr(*callee), Some(Expr::Name(_))) {
                        self.callee_name_exprs.insert(*callee);
                    }
                    self.record_call(eid, *callee, args);
                    self.record_call_arg_pun_fn_refs(eid, args);
                }
                Expr::MethodCall { method, args, .. } => {
                    self.record_method_call(eid, *method, args);
                    self.record_call_arg_pun_fn_refs(eid, args);
                }
                Expr::MutMethodCall { args, .. } | Expr::WithFacet { args, .. } => {
                    self.record_call_arg_pun_fn_refs(eid, args);
                }
                Expr::Field { .. } | Expr::SafeField { .. } | Expr::InfixCall { .. } => {
                    if let Some(d) = self.typed.selected_call(eid)
                        && self.is_user_callable(d)
                    {
                        self.push_callee(d);
                    }
                }
                Expr::Loop { body, .. } => {
                    let info = analyze_loop_variant(self.ast, self.interner, *body);
                    self.loops.push((eid, info));
                }
                Expr::For { .. } => {
                    self.has_heap_alloc = true;
                    self.fors.push(eid);
                }
                Expr::Match { arms, .. } => {
                    for arm in arms {
                        self.local_bindings += count_pat_locals(self.ast, arm.pat);
                    }
                }
                Expr::Name(_) => {
                    if !self.callee_name_exprs.contains(&eid) {
                        self.record_name_fn_ref(eid);
                    }
                }
                Expr::Block { stmts, .. } => {
                    for &sid in stmts {
                        self.count_stmt_locals(sid);
                    }
                }
                _ => {}
            }
            push_expr_children(self.ast, eid, stack);
        }
    }

    fn count_stmt_locals(&mut self, sid: StmtId) {
        match self.ast.stmt(sid) {
            Some(Stmt::Bind { targets, .. }) => {
                self.local_bindings += count_bind_targets(targets);
            }
            Some(Stmt::IndexedDef { .. }) => self.local_bindings += 1,
            Some(Stmt::Decl(raw_did)) => {
                let inner = unwrap_decl_id(self.ast, *raw_did);
                if let Some(Decl::Bind { targets, .. }) = self.ast.decl(inner) {
                    self.local_bindings += count_bind_targets(targets);
                }
            }
            _ => {}
        }
    }

    fn is_user_callable(&self, def_id: DefId) -> bool {
        self.resolved
            .def(def_id)
            .is_some_and(|info| matches!(info.kind, DefKind::Func | DefKind::Method { .. }))
    }

    fn push_callee(&mut self, def_id: DefId) {
        self.push_fn_ref(def_id);
        if self.seen_callees.insert(def_id) {
            self.callees.push(def_id);
        }
    }

    fn push_fn_ref(&mut self, def_id: DefId) {
        if self.seen_fn_refs.insert(def_id) {
            self.fn_refs.push(def_id);
        }
    }

    fn record_name_fn_ref(&mut self, eid: ExprId) {
        self.record_selected_or_single_fn_ref(
            self.typed.selected_call(eid),
            self.resolved.expr_resolution(eid),
        );
    }

    fn record_call_arg_pun_fn_refs(&mut self, eid: ExprId, args: &[CallArg]) {
        for (idx, arg) in args.iter().enumerate() {
            if arg.value.is_none() {
                self.record_selected_or_single_fn_ref(
                    self.typed.selected_call_arg_pun(eid, idx),
                    self.resolved.call_arg_pun_resolution(eid, idx),
                );
            }
        }
    }

    fn record_record_pun_fn_refs(&mut self, eid: ExprId, fields: &[zed_syntax::ast::RecordField]) {
        for (idx, field) in fields.iter().enumerate() {
            if field.value.is_none() {
                self.record_selected_or_single_fn_ref(
                    self.typed.selected_record_field_pun(eid, idx),
                    self.resolved.record_field_pun_resolution(eid, idx),
                );
            }
        }
    }

    fn record_selected_or_single_fn_ref(
        &mut self,
        selected: Option<DefId>,
        res: Option<&Resolution>,
    ) {
        if let Some(d) = selected {
            if self.is_user_callable(d) {
                self.push_fn_ref(d);
            }
        } else if let Some(Resolution::Single(d)) = res
            && self.is_user_callable(*d)
        {
            self.push_fn_ref(*d);
        }
    }

    fn mark_indirect_call(&mut self) {
        self.has_indirect_call = true;
        self.has_heap_alloc = true;
    }

    fn record_call(&mut self, call_eid: ExprId, callee: ExprId, args: &[CallArg]) {
        if let Some(d) = self.typed.selected_call(call_eid) {
            if self.is_user_callable(d) {
                self.push_callee(d);
            } else if let Some(Expr::Name(sym)) = self.ast.expr(callee) {
                self.classify_builtin_callee(*sym, args);
            }
            return;
        }
        if matches!(self.ast.expr(callee), Some(Expr::Atom(_))) {
            if !args.is_empty() {
                self.has_heap_alloc = true;
            }
            return;
        }
        let Some(Expr::Name(sym)) = self.ast.expr(callee) else {
            self.mark_indirect_call();
            return;
        };
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(callee) {
            match self.resolved.def(*d).map(|info| info.kind) {
                Some(DefKind::Func | DefKind::Method { .. }) => self.push_callee(*d),
                Some(DefKind::Struct | DefKind::Type) => self.has_heap_alloc = true,
                Some(DefKind::Prelude { .. }) => {
                    self.classify_builtin_callee(*sym, args);
                }
                _ => self.mark_indirect_call(),
            }
            return;
        }
        if !self.classify_builtin_callee(*sym, args) {
            self.mark_indirect_call();
        }
    }

    fn classify_builtin_callee(&mut self, sym: SymId, args: &[CallArg]) -> bool {
        let cname = self.interner.resolve(sym).unwrap_or("");
        if matches!(
            cname,
            "List" | "Array" | "Set" | "Map" | "Vec" | "Bytes" | "Seq"
        ) {
            self.has_heap_alloc = true;
            true
        } else if is_builtin_allocating_combinator(cname) {
            self.has_heap_alloc = true;
            self.check_callback_args(args);
            true
        } else {
            self.check_callback_args(args);
            false
        }
    }

    fn record_method_call(&mut self, call_eid: ExprId, method: SymId, args: &[CallArg]) {
        let selected = self.typed.selected_call(call_eid);
        let is_user_method = selected.is_some_and(|d| self.is_user_callable(d));
        if let Some(d) = selected
            && is_user_method
        {
            self.push_callee(d);
        }
        if !is_user_method {
            if let Some(mname) = self.interner.resolve(method)
                && is_builtin_allocating_method(mname)
            {
                self.has_heap_alloc = true;
            }
            self.check_callback_args(args);
        }
    }

    fn check_callback_args(&mut self, args: &[CallArg]) {
        for arg_eid in args.iter().filter_map(|a| a.value) {
            if matches!(self.ast.expr(arg_eid), Some(Expr::Lambda { .. })) {
                continue;
            }
            if let Some(d) = self.typed.selected_call(arg_eid) {
                self.record_callback_def(arg_eid, d);
            } else if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(arg_eid) {
                self.record_callback_def(arg_eid, *d);
            } else if self.expr_may_be_fn(arg_eid) {
                self.mark_indirect_call();
            }
        }
    }

    fn record_callback_def(&mut self, arg_eid: ExprId, def_id: DefId) {
        if self.is_user_callable(def_id) {
            self.push_callee(def_id);
            if self.seen_callbacks.insert(def_id) {
                self.callback_defs.push(def_id);
            }
        } else if !self
            .resolved
            .def(def_id)
            .is_some_and(|info| matches!(info.kind, DefKind::Prelude { .. }))
            && self.expr_may_be_fn(arg_eid)
        {
            self.mark_indirect_call();
        }
    }

    fn expr_may_be_fn(&self, eid: ExprId) -> bool {
        self.typed
            .expr_type(eid)
            .is_some_and(|ty| self.typed.arena.carriers(ty).contains(Carrier::Fn))
    }
}

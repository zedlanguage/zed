//! Strictly iterative AST structural, allocation, indirect-call, loop, and
//! callee metadata scanner feeding [`crate::rec_effects`] certificate
//! synthesis (`R4-02a/term-verify`).

use zed_check::TypedUnit;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, DisplayExpr, Expr, ExprId, Stmt, StmtId,
};
use zed_types::Carrier;

use crate::ast_walk::{push_expr_children, unwrap_decl_id};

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
    /// Computed static stack-frame footprint in bytes (`(params + locals + 1) * 16`).
    pub(crate) own_frame_bytes: u64,
    /// True iff the body performs any heap allocation.
    pub(crate) has_heap_alloc: bool,
    /// True iff the body performs an indirect call or passes an unproved callback.
    pub(crate) has_indirect_call: bool,
    /// Deduplicated resolved user callee `DefId`s invoked inside this body.
    pub(crate) callees: Vec<DefId>,
    /// Deduplicated user callable `DefId`s passed as callbacks inside this body.
    pub(crate) callback_defs: Vec<DefId>,
    /// `Expr::Loop` handles inside this body with `(eid, halving_divisor_opt)`.
    pub(crate) loops: Vec<(ExprId, Option<i64>)>,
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
    seen_callbacks: FastHashSet<DefId>,
    callback_defs: Vec<DefId>,
    loops: Vec<(ExprId, Option<i64>)>,
    fors: Vec<ExprId>,
    expr_ids_seen: FastHashSet<ExprId>,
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
                seen_callbacks: FastHashSet::default(),
                callback_defs: Vec::new(),
                loops: Vec::new(),
                fors: Vec::new(),
                expr_ids_seen: FastHashSet::default(),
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
                    own_frame_bytes,
                    has_heap_alloc: scan.has_heap_alloc,
                    has_indirect_call: scan.has_indirect_call,
                    callees: scan.callees,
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
                | Expr::Record(_)
                | Expr::With { .. }
                | Expr::StringInterp { .. }
                | Expr::Binary {
                    op: BinOp::Concat, ..
                } => self.has_heap_alloc = true,
                Expr::Call { callee, args } => self.record_call(eid, *callee, args),
                Expr::MethodCall { method, args, .. } => {
                    self.record_method_call(eid, *method, args);
                }
                Expr::InfixCall { .. } => {
                    if let Some(d) = self.typed.selected_call(eid)
                        && self.is_user_callable(d)
                    {
                        self.push_callee(d);
                    }
                }
                Expr::Loop { body, .. } => {
                    let div = detect_loop_halving_divisor(self.ast, self.interner, *body);
                    self.loops.push((eid, div));
                }
                Expr::For { .. } => {
                    self.has_heap_alloc = true;
                    self.fors.push(eid);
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
            Some(Stmt::Bind { targets, .. })
                if matches!(targets.as_slice(), [BindTarget::Name(_)]) =>
            {
                self.local_bindings += 1;
            }
            Some(Stmt::IndexedDef { .. }) => self.local_bindings += 1,
            Some(Stmt::Decl(raw_did)) => {
                let inner = unwrap_decl_id(self.ast, *raw_did);
                if matches!(
                    self.ast.decl(inner),
                    Some(Decl::Bind { targets, .. })
                        if matches!(targets.as_slice(), [BindTarget::Name(_)])
                ) {
                    self.local_bindings += 1;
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
        if self.seen_callees.insert(def_id) {
            self.callees.push(def_id);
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
                && matches!(mname, "map" | "filter" | "scan" | "join")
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
            match self.resolved.expr_resolution(arg_eid) {
                Some(Resolution::Single(d)) => self.record_callback_def(arg_eid, *d),
                Some(Resolution::Overload(set_id)) => {
                    if let Some(set) = self.resolved.overload_set(*set_id) {
                        for &d in &set.candidates {
                            self.record_callback_def(arg_eid, d);
                        }
                    }
                }
                _ if self.expr_may_be_fn(arg_eid) => self.mark_indirect_call(),
                _ => {}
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

fn is_builtin_allocating_combinator(name: &str) -> bool {
    matches!(
        name,
        "join3"
            | "joinN"
            | "zipN"
            | "intervalJoin"
            | "rangeUnion"
            | "rangeIntersect"
            | "rangeDiff"
            | "diff"
            | "classes"
            | "reindex"
            | "discard"
            | "discardTopDown"
            | "map"
            | "filter"
            | "scan"
            | "join"
    )
}

fn detect_loop_halving_divisor(ast: &AstArena, interner: &Interner, body: ExprId) -> Option<i64> {
    let mut stack = vec![body];
    while let Some(eid) = stack.pop() {
        if let Some(expr) = ast.expr(eid) {
            if let Expr::Binary {
                op: BinOp::Div | BinOp::IntDiv,
                rhs,
                ..
            } = expr
                && let Some(Expr::Int(sym)) = ast.expr(*rhs)
                && let Some(d) = interner
                    .resolve(*sym)
                    .and_then(|s| s.replace('_', "").parse::<i64>().ok())
                && d >= 2
            {
                return Some(d);
            }
            push_expr_children(ast, eid, &mut stack);
        }
    }
    None
}

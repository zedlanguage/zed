//! Unified path-sensitive compiler fact summaries (`FactSummary` / `EffectFact`)
//! unifying implicit external effects, security taints, capability grants, and
//! attached facets across live branches and call-graph SCCs (`design/04-04 §7`,
//! `design/05-02 §2.5`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::Resolution;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, Expr, ExprId, Stmt, StmtId, Type as AstType,
    TypeId as AstTypeId,
};

use super::ExternalEffects;
use super::annotate::direct_expr_effect_detail;
use super::direct::is_primed_loop_push;
use super::graph::GraphBuild;
use super::port_policy::DirectEffectDetail;

/// Unified path-sensitive compiler fact summary propagated strictly along live
/// control-flow branches and live call-graph SCCs (`design/04-04 §7`,
/// `design/05-02 §2.5`).
///
/// All symbol vectors are canonically sorted and deduplicated by [`SymId`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FactSummary {
    /// Compiler-inferred `readsExternal` / `writesExternal` external effects.
    pub effects: ExternalEffects,
    /// `true` iff live code reaches an order-dependent external read
    /// (`readsOrderDependentExternal`, `design/03-06 §6.1`).
    pub reads_order_dependent_external: bool,
    /// `true` iff live code performs an external write that does not commute
    /// solely via deterministic `#keypath` stream ordering.
    pub writes_non_keypath_external: bool,
    /// Sorted, deduplicated taint label symbols reachable along live paths.
    pub taints: Vec<SymId>,
    /// Sorted, deduplicated capability-grant symbols reachable along live paths.
    pub capability_grants: Vec<SymId>,
    /// Sorted, deduplicated attached facet names reachable along live paths.
    pub facets: Vec<SymId>,
}

/// Alias for [`FactSummary`] used by path-sensitive fact-exclusion APIs.
pub type EffectFact = FactSummary;

impl FactSummary {
    /// Creates an empty (pure, untainted, grant-free, facet-free) fact summary.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// Returns `true` iff this summary carries zero effects, taints, grants, or facets.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.effects.is_pure()
            && !self.reads_order_dependent_external
            && !self.writes_non_keypath_external
            && self.taints.is_empty()
            && self.capability_grants.is_empty()
            && self.facets.is_empty()
    }

    /// Joins `other` into `self` in-place while preserving canonical sorted order
    /// and avoiding allocation whenever `other` adds no new symbols.
    pub fn join_in_place(&mut self, other: &Self) {
        self.effects |= other.effects;
        self.reads_order_dependent_external |= other.reads_order_dependent_external;
        self.writes_non_keypath_external |= other.writes_non_keypath_external;
        merge_sorted_syms(&mut self.taints, &other.taints);
        merge_sorted_syms(&mut self.capability_grants, &other.capability_grants);
        merge_sorted_syms(&mut self.facets, &other.facets);
    }

    /// Returns `true` in `O(log n)` (zero allocations) iff `tag` is present in `taints`.
    #[must_use]
    pub fn has_taint(&self, tag: SymId) -> bool {
        self.taints.binary_search(&tag).is_ok()
    }

    /// Returns `true` in `O(log n)` (zero allocations) iff `grant` is present in `capability_grants`.
    #[must_use]
    pub fn has_capability_grant(&self, grant: SymId) -> bool {
        self.capability_grants.binary_search(&grant).is_ok()
    }

    /// Returns `true` in `O(log n)` (zero allocations) iff `facet` is present in `facets`.
    #[must_use]
    pub fn has_facet(&self, facet: SymId) -> bool {
        self.facets.binary_search(&facet).is_ok()
    }

    /// Inserts a taint label symbol in canonical sorted order.
    pub(crate) fn insert_taint(&mut self, sym: SymId) {
        insert_sorted_sym(&mut self.taints, sym);
    }

    /// Inserts a capability-grant symbol in canonical sorted order.
    pub(crate) fn insert_capability_grant(&mut self, sym: SymId) {
        insert_sorted_sym(&mut self.capability_grants, sym);
    }

    /// Inserts a facet symbol in canonical sorted order.
    pub(crate) fn insert_facet(&mut self, sym: SymId) {
        insert_sorted_sym(&mut self.facets, sym);
    }
}

fn insert_sorted_sym(dst: &mut Vec<SymId>, sym: SymId) {
    if let Err(pos) = dst.binary_search(&sym) {
        dst.insert(pos, sym);
    }
}

fn merge_sorted_syms(dst: &mut Vec<SymId>, src: &[SymId]) {
    if src.is_empty() {
        return;
    }
    if dst.is_empty() {
        dst.extend_from_slice(src);
        return;
    }
    if src.iter().all(|s| dst.binary_search(s).is_ok()) {
        return;
    }
    let mut merged = Vec::with_capacity(dst.len() + src.len());
    let (mut i, mut j) = (0, 0);
    while i < dst.len() && j < src.len() {
        match dst[i].cmp(&src[j]) {
            std::cmp::Ordering::Less => {
                merged.push(dst[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                merged.push(src[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                merged.push(dst[i]);
                i += 1;
                j += 1;
            }
        }
    }
    merged.extend_from_slice(&dst[i..]);
    merged.extend_from_slice(&src[j..]);
    *dst = merged;
}

/// Extracts direct declaration-level [`FactSummary`] and sanitizer flag from
/// `@foreign`, `@grants`, `@capability`, `@taint`, `@secret`, `@sanitizer`,
/// and known facet annotations.
pub(super) fn extract_annot_facts(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    foreign_detail: DirectEffectDetail,
) -> (FactSummary, bool) {
    let mut summary = FactSummary {
        effects: foreign_detail.effects,
        reads_order_dependent_external: foreign_detail.reads_order_dep,
        writes_non_keypath_external: foreign_detail.writes_non_keypath,
        ..FactSummary::default()
    };
    let mut is_sanitizer = false;
    for annot in annots {
        match interner.resolve(annot.name) {
            Some("foreign") if !foreign_detail.effects.is_pure() => {
                summary.insert_capability_grant(annot.name);
            }
            Some("sanitizer") => is_sanitizer = true,
            Some("grants" | "capability" | "cap") => {
                extract_arg_syms_or_fallback(ast, &annot.args, annot.name, |s| {
                    summary.insert_capability_grant(s);
                });
            }
            Some("taint") => {
                summary.insert_facet(annot.name);
                extract_arg_syms_or_fallback(ast, &annot.args, annot.name, |s| {
                    summary.insert_taint(s);
                });
            }
            Some("secret") => {
                summary.insert_facet(annot.name);
                summary.insert_taint(annot.name);
            }
            Some(name) if is_known_facet_annot(name) => summary.insert_facet(annot.name),
            _ => {}
        }
    }
    (summary, is_sanitizer)
}

/// Iteratively extracts all taint, capability-grant, and facet facts attached
/// to an AST type expression (`T with facet(...)`) in `O(|Type|)`.
pub(super) fn extract_type_facts(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
) -> FactSummary {
    let mut out = FactSummary::default();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ast.type_facets(tid) {
            for f in facets {
                record_facet_clause_facts(ast, f.facet, &f.args, interner, &mut out);
            }
        }
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        push_ast_type_children(ty, &mut stack);
    }
    out
}

pub(super) fn push_ast_type_children(ty: &AstType, stack: &mut Vec<AstTypeId>) {
    match ty {
        AstType::Tuple(xs) | AstType::And(xs) | AstType::Or(xs) => {
            stack.extend(xs.iter().copied());
        }
        AstType::Diff { base, without } => {
            stack.push(*base);
            stack.push(*without);
        }
        AstType::Array(elem) | AstType::Not(elem) | AstType::Range { base: elem, .. } => {
            stack.push(*elem);
        }
        AstType::Record(fields) => {
            for f in fields {
                stack.push(f.ty);
            }
        }
        AstType::Apply { args, .. } | AstType::AtomApply { args, .. } => {
            for a in args {
                stack.push(a.ty);
            }
        }
        _ => {}
    }
}

/// Extracts taint, capability-grant, and facet facts attached directly via
/// outer `Expr::WithFacet` chains on a binding RHS (e.g. `k = 1 with taint(#secret)`).
pub(super) fn extract_expr_with_facet_facts(
    ast: &AstArena,
    mut cur: ExprId,
    interner: &Interner,
) -> FactSummary {
    let mut out = FactSummary::default();
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        record_facet_clause_facts(ast, *facet, args, interner, &mut out);
        cur = *base;
    }
    out
}

/// Computes the direct (non-recursive) [`FactSummary`] contributed by a single
/// live expression `eid`.
pub(super) fn direct_expr_facts(gb: &GraphBuild<'_>, eid: ExprId) -> FactSummary {
    let detail = direct_expr_effect_detail(gb, eid);
    let eff = detail.effects;
    let mut out = FactSummary {
        effects: eff,
        reads_order_dependent_external: detail.reads_order_dep,
        writes_non_keypath_external: detail.writes_non_keypath,
        ..FactSummary::default()
    };
    let Some(expr) = gb.ast.expr(eid) else {
        return out;
    };
    match expr {
        Expr::WithFacet { facet, args, .. } => {
            record_facet_clause_facts(gb.ast, *facet, args, gb.interner, &mut out);
        }
        Expr::Name(sym) => {
            if let Some(Resolution::Single(def_id)) = gb.resolved.expr_resolution(eid)
                && let Some(vf) = gb.def_var_facts.get(def_id)
            {
                out.join_in_place(vf);
            }
            if !eff.is_pure() {
                out.insert_capability_grant(*sym);
            }
        }
        Expr::Call { callee, .. } => {
            if !eff.is_pure()
                && let Some(Expr::Name(sym)) = gb.ast.expr(*callee)
            {
                out.insert_capability_grant(*sym);
            }
        }
        Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. } => {
            if !eff.is_pure() {
                out.insert_capability_grant(*method);
            }
        }
        Expr::Field { field, .. } | Expr::SafeField { field, .. } => {
            if !eff.is_pure() {
                out.insert_capability_grant(*field);
            }
        }
        Expr::ReadFacet { facet, .. } => {
            if !eff.is_pure() {
                out.insert_capability_grant(*facet);
            }
        }
        Expr::Index { receiver, .. } => {
            if !eff.is_pure()
                && let Some(Expr::Name(sym)) = gb.ast.expr(*receiver)
            {
                out.insert_capability_grant(*sym);
            }
        }
        _ => {}
    }
    out
}

/// Returns the capability-grant symbol for a non-primed external port push
/// statement (`m.stdout <- msg` -> `stdout`), if any.
pub(super) fn stmt_direct_push_grant(
    ast: &AstArena,
    sid: StmtId,
    interner: &Interner,
) -> Option<SymId> {
    match ast.stmt(sid) {
        Some(
            Stmt::Push { target, .. }
            | Stmt::Emit {
                target: Some(target),
                ..
            },
        ) if !is_primed_loop_push(target, interner) => {
            target.port.or_else(|| target.path.last().copied())
        }
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            match ast.decl(did) {
                Some(Decl::Push { target, .. }) if !is_primed_loop_push(target, interner) => {
                    target.port.or_else(|| target.path.last().copied())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn record_facet_clause_facts(
    ast: &AstArena,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
    out: &mut FactSummary,
) {
    out.insert_facet(facet);
    match interner.resolve(facet) {
        Some("taint") => {
            extract_arg_syms_or_fallback(ast, args, facet, |s| out.insert_taint(s));
        }
        Some("secret") => out.insert_taint(facet),
        Some("grants" | "capability" | "cap") => {
            extract_arg_syms_or_fallback(ast, args, facet, |s| out.insert_capability_grant(s));
        }
        Some("store" | "inStream" | "outStream" | "pull") => {
            out.insert_capability_grant(facet);
        }
        _ => {}
    }
}

fn extract_arg_syms_or_fallback(
    ast: &AstArena,
    args: &[CallArg],
    fallback: SymId,
    mut on_sym: impl FnMut(SymId),
) {
    let mut found = false;
    for arg in args {
        if let Some(val) = arg.value
            && let Some(Expr::Atom(s) | Expr::Name(s) | Expr::String(s)) = ast.expr(val)
        {
            on_sym(*s);
            found = true;
        }
    }
    if !found {
        on_sym(fallback);
    }
}

fn is_known_facet_annot(name: &str) -> bool {
    matches!(
        name,
        "units"
            | "assumedUnits"
            | "cost"
            | "order"
            | "layout"
            | "noalloc"
            | "preallocated"
            | "stack"
            | "fused"
            | "memoized"
            | "precision"
            | "inexact"
            | "mustConsume"
            | "bits"
            | "endian"
            | "reducer"
            | "names"
    )
}

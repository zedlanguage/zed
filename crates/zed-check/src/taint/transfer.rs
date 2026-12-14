//! Iterative taint-facet AST extraction, port-source classification, and
//! zero-allocation [`TaintVal`] transfer algebra (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Expr, ExprId, Pat, PatId, Type as AstType, TypeId as AstTypeId,
};

use crate::effects::{EffectTable, is_builtin_or_unresolved_callee};

use super::lattice::{TaintLabelId, TaintLattice, TaintSet};
use super::param_mask::{OuterCaptures, ParamMask};
/// Abstract taint state propagated bottom-up over live expressions with exact
/// growable parameter masks and unbounded multi-owner outer captures (`R6-R9-U4`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct TaintVal {
    /// Element / value taint.
    pub(super) val: TaintSet,
    /// Collection domain / predicate / key taint (`where`, `rekey`, `groupBy`, `for`).
    pub(super) domain: TaintSet,
    /// Secret labels preserved across `@sanitizer` inside `@cryptosafe` (`§7.1`).
    pub(super) secret: TaintSet,
    /// Exact bitset of enclosing callable parameters flowing into this value.
    pub(super) param_mask: ParamMask,
    /// Exact captured parameter masks of enclosing outer callables.
    pub(super) outer: OuterCaptures,
}

impl TaintVal {
    pub(super) const CLEAN: Self = Self {
        val: TaintSet::CLEAN,
        domain: TaintSet::CLEAN,
        secret: TaintSet::CLEAN,
        param_mask: ParamMask::EMPTY,
        outer: OuterCaptures::EMPTY,
    };

    #[must_use]
    pub(super) const fn from_set(set: TaintSet, secret: TaintSet) -> Self {
        Self {
            val: set,
            domain: TaintSet::CLEAN,
            secret,
            param_mask: ParamMask::EMPTY,
            outer: OuterCaptures::EMPTY,
        }
    }

    #[must_use]
    pub(super) fn join(&self, other: &Self) -> Self {
        Self {
            val: self.val.join(other.val),
            domain: self.domain.join(other.domain),
            secret: self.secret.join(other.secret),
            param_mask: self.param_mask.union(&other.param_mask),
            outer: self.outer.join(&other.outer),
        }
    }

    pub(super) fn join_in_place(&mut self, other: &Self) {
        self.val = self.val.join(other.val);
        self.domain = self.domain.join(other.domain);
        self.secret = self.secret.join(other.secret);
        self.param_mask.union_assign(&other.param_mask);
        if !other.outer.is_empty() {
            self.outer = self.outer.join(&other.outer);
        }
    }

    #[must_use]
    pub(super) const fn strip_param_masks(&self) -> Self {
        Self {
            val: self.val,
            domain: self.domain,
            secret: self.secret,
            param_mask: ParamMask::EMPTY,
            outer: OuterCaptures::EMPTY,
        }
    }

    #[must_use]
    pub(super) const fn effective(&self) -> TaintSet {
        self.val.join(self.domain)
    }

    #[must_use]
    pub(super) fn with_param_bit(mut self, idx: usize) -> Self {
        self.param_mask.union_assign(&ParamMask::single(idx));
        self
    }
}
/// Extracted annotation flags on a declaration (`@taint`, `@secret`, `@sanitizer`, `@cryptosafe`).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct DeclTaintAnnots {
    pub(super) declared_taint: Option<TaintSet>,
    pub(super) is_sanitizer: bool,
    pub(super) is_cryptosafe: bool,
    pub(super) is_foreign_source: bool,
}
/// Extracts `@taint(...)`, `@secret`, `@sanitizer`, `@cryptosafe`, and non-pure
/// `@foreign` annotations from a declaration.
pub(super) fn extract_decl_taint_annots(
    ast: &AstArena,
    annots: &[Annot],
    interner: &Interner,
    lattice: &mut TaintLattice,
) -> DeclTaintAnnots {
    let mut out = DeclTaintAnnots::default();
    let mut has_pure = false;
    let mut has_foreign = false;
    for annot in annots {
        match interner.resolve(annot.name) {
            Some("sanitizer") => out.is_sanitizer = true,
            Some("cryptosafe") => out.is_cryptosafe = true,
            Some("pure") => has_pure = true,
            Some("foreign") => has_foreign = true,
            Some("secret") => {
                let s = lattice.label_set_or_top("secret");
                out.declared_taint = Some(out.declared_taint.map_or(s, |p| p.join(s)));
            }
            Some("taint") => {
                if let Some(s) = parse_taint_call_args(ast, &annot.args, interner, lattice) {
                    out.declared_taint = Some(out.declared_taint.map_or(s, |p| p.join(s)));
                }
            }
            _ => {}
        }
    }
    out.is_foreign_source = has_foreign && !has_pure;
    out
}
/// Iteratively extracts an explicit `with taint(...)` or `with secret()` facet
/// from an AST type expression (`None` if unannotated, `Some(CLEAN)` if `taint(#clean)`).
pub(super) fn extract_ast_type_taint(
    ast: &AstArena,
    root: AstTypeId,
    interner: &Interner,
    lattice: &mut TaintLattice,
) -> Option<TaintSet> {
    let mut found: Option<TaintSet> = None;
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(facets) = ast.type_facets(tid) {
            for f in facets {
                match interner.resolve(f.facet) {
                    Some("taint") => {
                        if let Some(s) = parse_taint_call_args(ast, &f.args, interner, lattice) {
                            found = Some(found.map_or(s, |p| p.join(s)));
                        }
                    }
                    Some("secret") => {
                        let s = lattice.label_set_or_top("secret");
                        found = Some(found.map_or(s, |p| p.join(s)));
                    }
                    _ => {}
                }
            }
        }
        let Some(ty) = ast.ty(tid) else {
            continue;
        };
        push_type_children_no_arrow(ty, &mut stack);
    }
    found
}

fn push_type_children_no_arrow(ty: &AstType, stack: &mut Vec<AstTypeId>) {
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

/// Parses taint label arguments inside `taint(#clean)`, `taint(#user)`, `taint("pii")`.
/// Returns `None` if no recognized atom/name/string label argument is present.
pub(super) fn parse_taint_call_args(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    lattice: &mut TaintLattice,
) -> Option<TaintSet> {
    let mut joined: Option<TaintSet> = None;
    for arg in args {
        let Some(val) = arg.value else {
            continue;
        };
        let raw = match ast.expr(val) {
            Some(Expr::Atom(s) | Expr::Name(s)) => interner.resolve(*s),
            Some(Expr::String(s)) => interner.resolve(*s).map(|t| t.trim_matches('"')),
            _ => None,
        };
        if let Some(name) = raw {
            let elem = lattice.label_set_or_top(name);
            joined = Some(joined.map_or(elem, |p| p.join(elem)));
        }
    }
    joined
}

/// Returns the `#secret` component of `set` (or [`TaintSet::TOP`] on overflow).
#[must_use]
pub(super) fn extract_secret_subset(set: TaintSet, lattice: &TaintLattice) -> TaintSet {
    if let Some(id) = lattice.lookup_name("secret") {
        let sec = lattice.singleton(id);
        if lattice.le(sec, set) {
            return sec;
        }
    } else if set == TaintSet::TOP {
        return TaintSet::TOP;
    }
    TaintSet::CLEAN
}

/// Classifies direct external port reads as `#untrusted` taint sources
/// (`design/04-04 §6.1(1)`: every value read from an external port carries `#untrusted`).
#[must_use]
pub(crate) fn direct_external_source_taint(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    port_defs: &FastHashSet<DefId>,
    eid: ExprId,
    interner: &Interner,
) -> TaintSet {
    let Some(expr) = ast.expr(eid) else {
        return TaintSet::CLEAN;
    };
    let untrusted = TaintSet::UNTRUSTED;
    const EXT_FIELDS: &str =
        "stdin args env files stdout stderr net http tcp udp socket process ipc";
    const EXT_FACETS: &str = "files args env stdin dir bytes net http process socket";
    const EXT_CALLS: &str = "readFile readBytes readFileBytes readLine readDir getEnv envVar \
        connect listen storeRead storeGet recv recvFrom accept read readAll readStdin \
        httpGet httpRequest fetch spawn exec runCommand";
    const EXT_METHODS: &str =
        "recv recvFrom read readAll readLine readBytes accept get request fetch stdout stderr";
    let in_list = |list: &str, sym: SymId| {
        interner
            .resolve(sym)
            .is_some_and(|n| list.split_ascii_whitespace().any(|k| k == n))
    };
    match expr {
        Expr::Field { field, .. } | Expr::SafeField { field, .. } => {
            if in_list(EXT_FIELDS, *field) && effects.expr_reads_external(eid) {
                return untrusted;
            }
        }
        Expr::ReadFacet { facet, .. } => {
            if in_list(EXT_FACETS, *facet) && effects.expr_reads_external(eid) {
                return untrusted;
            }
        }
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = ast.expr(*callee)
                && is_builtin_or_unresolved_callee(resolved, *callee)
                && in_list(EXT_CALLS, *sym)
            {
                return untrusted;
            }
        }
        Expr::MethodCall {
            receiver, method, ..
        }
        | Expr::MutMethodCall {
            receiver, method, ..
        } => {
            let recv_is_port = matches!(
                resolved.expr_resolution(*receiver),
                Some(Resolution::Single(d)) if port_defs.contains(d)
            );
            if (effects.expr_reads_external(eid) || recv_is_port) && in_list(EXT_METHODS, *method) {
                return untrusted;
            }
        }
        Expr::Name(_) => {
            if let Some(Resolution::Single(def_id)) = resolved.expr_resolution(eid)
                && port_defs.contains(def_id)
            {
                return untrusted;
            }
        }
        _ => {}
    }
    TaintSet::CLEAN
}

/// Iteratively collects all variable binder symbols and spans from a pattern.
pub(super) fn collect_pat_binders(ast: &AstArena, root: PatId, out: &mut Vec<(SymId, Span)>) {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let span = ast.pat_span(pid).unwrap_or_else(Span::synthetic);
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(sym) => out.push((*sym, span)),
            Pat::Is {
                binder: Some(sym), ..
            } => out.push((*sym, span)),
            Pat::Tuple(items) | Pat::Or(items) => stack.extend(items.iter().copied()),
            Pat::List { items, rest } => {
                stack.extend(items.iter().copied());
                if let Some(r) = rest {
                    // Mirrors resolver binder spans: zero-width at pattern end after items.
                    let rs = if items.is_empty() {
                        span
                    } else {
                        Span::new(span.file, span.end, span.end)
                    };
                    out.push((*r, rs));
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                stack.extend(positional.iter().copied());
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push((f.name, f.span));
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                for f in fields {
                    if let Some(p) = f.pat {
                        stack.push(p);
                    } else {
                        out.push((f.name, f.span));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Returns `true` for collection operations whose lambda computes a predicate or
/// key that contributes to collection **domain taint** (`design/04-04 §6.1(2)`).
#[must_use]
pub(super) fn is_domain_taint_method(name: &str) -> bool {
    matches!(
        name,
        "where"
            | "filter"
            | "rekey"
            | "reindex"
            | "group"
            | "groupBy"
            | "keyBy"
            | "classes"
            | "discard"
            | "discardTopDown"
    )
}

/// Returns `true` for collection metadata `::` reads inheriting domain taint (`§6.1(2)`).
#[must_use]
pub(super) fn is_domain_read_facet(name: &str) -> bool {
    matches!(name, "len" | "card" | "domain")
}

/// Returns `true` for collection metadata method reads inheriting domain taint (`§6.1(2)`).
#[must_use]
pub(super) fn is_domain_read_method(name: &str) -> bool {
    matches!(name, "len" | "count" | "contains" | "isEmpty")
}

/// Returns `true` for higher-order element-transforming collection methods (`map`, `flatMap`, etc.).
#[must_use]
pub(super) fn is_elem_transform_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "flatMap"
            | "fold"
            | "foldl"
            | "foldr"
            | "reduce"
            | "scan"
            | "any"
            | "all"
            | "find"
            | "sort"
            | "sortBy"
    )
}

/// Returns `true` if `val_taint` carries a known non-clean label.
#[must_use]
pub(super) fn is_taint_label_builtin_port(
    ast: &AstArena,
    root: ExprId,
    interner: &Interner,
) -> bool {
    let mut cur = root;
    loop {
        match ast.expr(cur) {
            Some(Expr::WithFacet { base, facet, .. }) => {
                if matches!(
                    interner.resolve(*facet),
                    Some("inStream" | "pull" | "store")
                ) {
                    return true;
                }
                cur = *base;
            }
            Some(Expr::Without { base, .. }) => cur = *base,
            _ => return false,
        }
    }
}

/// Applies `with taint(...)` / `with secret()` to a live expression taint value.
pub(super) fn apply_with_facet_taint(
    ast: &AstArena,
    mut tv: TaintVal,
    facet: SymId,
    args: &[CallArg],
    interner: &Interner,
    lattice: &mut TaintLattice,
) -> TaintVal {
    match interner.resolve(facet) {
        Some("taint") => {
            if let Some(ts) = parse_taint_call_args(ast, args, interner, lattice) {
                tv.val = tv.val.join(ts);
                tv.secret = tv.secret.join(extract_secret_subset(ts, lattice));
            }
        }
        Some("secret") => {
            let s = lattice.label_set_or_top("secret");
            tv.val = tv.val.join(s);
            tv.secret = tv.secret.join(s);
        }
        _ => {}
    }
    tv
}

/// Applies a metadata `::` read facet (`::len`, `::card`, `::domain`) inheriting domain taint.
#[must_use]
pub(super) fn apply_read_facet_taint(rv: TaintVal, facet: SymId, interner: &Interner) -> TaintVal {
    if interner.resolve(facet).is_some_and(is_domain_read_facet) {
        TaintVal {
            val: rv.domain,
            domain: rv.domain,
            secret: rv.secret,
            param_mask: rv.param_mask,
            outer: rv.outer,
        }
    } else {
        rv
    }
}

/// Ensures `TaintLabelId::UNTRUSTED` is reachable via public lattice checks.
pub(super) const fn untrusted_id() -> TaintLabelId {
    TaintLabelId::UNTRUSTED
}

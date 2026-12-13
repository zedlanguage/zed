//! Resolved black-box test isolation verifier (`zedc test --black-box <FILE>`).
//!
//! Restricts inline `test { ... }` tables, `test_*`, and `prop_*` functions to
//! ONLY public/exported declarations of the target module, rejecting accidental
//! references to `local` private bindings or `local` struct fields with a clear
//! `E_BLACK_BOX_PRIVATE_ACCESS` diagnostic.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit, Visibility};
use zed_span::SourceFile;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, StructField};

use crate::agent_ast_walk::{WalkItem, push_expr_children, push_stmt_children};
use crate::agent_json::JsonWriter;
use crate::pipeline::CompiledUnit;

/// Permanent diagnostic code for `zedc test --black-box` private access violations.
pub const E_BLACK_BOX_PRIVATE_ACCESS: &str = "E_BLACK_BOX_PRIVATE_ACCESS";

/// One resolved private-access violation detected by `zedc test --black-box`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlackBoxViolation {
    /// Permanent diagnostic rule ID (`E_BLACK_BOX_PRIVATE_ACCESS`).
    pub code: &'static str,
    /// Enclosing test name (`foo[0]`, `test_case`, `prop_inv`, ...).
    pub test_name: String,
    /// Name of the private `local` declaration or field accessed.
    pub private_symbol: String,
    /// 1-based source line of the offending access.
    pub line: usize,
    /// 1-based source column of the offending access.
    pub col: usize,
    /// Actionable human-readable diagnostic message.
    pub message: String,
}

/// Complete report produced by [`check_black_box_unit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlackBoxReport {
    /// `true` iff zero private `local` bindings were accessed by any test block.
    pub passed: bool,
    /// Deterministically sorted list of private-access violations.
    pub violations: Vec<BlackBoxViolation>,
}

struct PrivateIndex {
    private_defs: BTreeMap<DefId, String>,
    local_struct_fields: BTreeSet<(String, String)>,
    struct_field_sets: BTreeMap<String, Vec<zed_intern::SymId>>,
}

/// Audits all inline `test { ... }` rows, `test_*`, and `prop_*` declarations in
/// `unit` (within `0..source_len`) for references to top-level `local` bindings
/// or `local` struct fields.
#[must_use]
pub fn check_black_box_unit(unit: &CompiledUnit, source_len: usize) -> BlackBoxReport {
    let ast = &unit.staged.parsed.arena;
    let resolved = &unit.staged.resolved;
    let interner = &unit.interner;
    let sf = unit.sources.get(unit.file_id);
    let priv_idx = build_private_index(
        ast,
        &unit.staged.parsed.top_decls,
        resolved,
        interner,
        source_len,
    );
    let mut violations = Vec::new();

    for &raw_id in &unit.staged.parsed.top_decls {
        if ast
            .decl_span(raw_id)
            .is_none_or(|s| s.start.as_usize() >= source_len)
        {
            continue;
        }
        audit_decl_black_box(
            unit,
            sf,
            &priv_idx,
            unwrap_annotated(ast, raw_id),
            &mut violations,
        );
    }

    violations.sort_by(|a, b| {
        (a.line, a.col, &a.test_name, &a.private_symbol).cmp(&(
            b.line,
            b.col,
            &b.test_name,
            &b.private_symbol,
        ))
    });
    violations.dedup_by(|a, b| {
        a.line == b.line
            && a.col == b.col
            && a.test_name == b.test_name
            && a.private_symbol == b.private_symbol
    });
    BlackBoxReport {
        passed: violations.is_empty(),
        violations,
    }
}

fn audit_decl_black_box(
    unit: &CompiledUnit,
    sf: Option<&SourceFile>,
    priv_idx: &PrivateIndex,
    inner: DeclId,
    violations: &mut Vec<BlackBoxViolation>,
) {
    let ast = &unit.staged.parsed.arena;
    let interner = &unit.interner;
    match ast.decl(inner) {
        Some(Decl::Function {
            name,
            params,
            body,
            tests,
            local,
            ..
        }) => {
            let fn_name = interner.resolve_or_empty(*name);
            if fn_name.starts_with("__zed_u") {
                return;
            }
            if *local && !tests.is_empty() {
                let (line, col) = span_line_col(sf, ast.decl_span(inner));
                violations.push(BlackBoxViolation {
                    code: E_BLACK_BOX_PRIVATE_ACCESS,
                    test_name: format!("{fn_name}[0]"),
                    private_symbol: fn_name.to_owned(),
                    line,
                    col,
                    message: format!(
                        "inline `test` table attached to private `local` function `{fn_name}` is forbidden in `--black-box` mode"
                    ),
                });
            } else {
                for (i, row) in tests.iter().enumerate() {
                    let tname = format!("{fn_name}[{i}]");
                    scan_expr_for_private(unit, sf, priv_idx, &tname, row.input, violations);
                    scan_expr_for_private(unit, sf, priv_idx, &tname, row.expected, violations);
                }
            }
            if (fn_name.starts_with("test_") && params.is_empty()) || fn_name.starts_with("prop_") {
                scan_expr_for_private(unit, sf, priv_idx, fn_name, *body, violations);
            }
        }
        Some(Decl::Method {
            receiver,
            name,
            tests,
            local,
            ..
        }) => {
            let qn = format!(
                "{}.{}",
                interner.resolve_or_empty(*receiver),
                interner.resolve_or_empty(*name)
            );
            if *local && !tests.is_empty() {
                let (line, col) = span_line_col(sf, ast.decl_span(inner));
                violations.push(BlackBoxViolation {
                    code: E_BLACK_BOX_PRIVATE_ACCESS,
                    test_name: format!("{qn}[0]"),
                    private_symbol: qn.clone(),
                    line,
                    col,
                    message: format!(
                        "inline `test` table attached to private `local` method `{qn}` is forbidden in `--black-box` mode"
                    ),
                });
            } else {
                for (i, row) in tests.iter().enumerate() {
                    let tname = format!("{qn}[{i}]");
                    scan_expr_for_private(unit, sf, priv_idx, &tname, row.input, violations);
                    scan_expr_for_private(unit, sf, priv_idx, &tname, row.expected, violations);
                }
            }
        }
        _ => {}
    }
}

fn build_private_index(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    source_len: usize,
) -> PrivateIndex {
    let mut private_defs = BTreeMap::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        let in_user = !info.span.is_synthetic() && (info.span.start.0 as usize) < source_len;
        if in_user && info.is_top && info.visibility == Visibility::Local {
            private_defs.insert(def_id, interner.resolve_or_empty(info.name).to_owned());
        }
    }
    let mut local_struct_fields = BTreeSet::new();
    let mut struct_field_sets: BTreeMap<String, Vec<zed_intern::SymId>> = BTreeMap::new();
    for &raw_id in top_decls {
        if ast
            .decl_span(raw_id)
            .is_none_or(|sp| sp.is_synthetic() || (sp.start.0 as usize) >= source_len)
        {
            continue;
        }
        let inner = unwrap_annotated(ast, raw_id);
        if let Some(Decl::Struct {
            name: sname,
            fields,
            ..
        }) = ast.decl(inner)
        {
            let st_str = interner.resolve_or_empty(*sname).to_owned();
            let mut all_fields = Vec::new();
            for f in fields {
                if let StructField::Typed { name, local, .. } = f {
                    all_fields.push(*name);
                    if *local {
                        local_struct_fields
                            .insert((st_str.clone(), interner.resolve_or_empty(*name).to_owned()));
                    }
                }
            }
            if !all_fields.is_empty() {
                struct_field_sets.insert(st_str, all_fields);
            }
        }
    }
    PrivateIndex {
        private_defs,
        local_struct_fields,
        struct_field_sets,
    }
}

fn scan_expr_for_private(
    unit: &CompiledUnit,
    sf: Option<&SourceFile>,
    priv_idx: &PrivateIndex,
    test_name: &str,
    root: ExprId,
    out: &mut Vec<BlackBoxViolation>,
) {
    let ast = &unit.staged.parsed.arena;
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let interner = &unit.interner;
    let mut stack = vec![WalkItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            WalkItem::Expr(eid) => {
                let mut hit: Option<String> = None;
                if let Some(sel) = typed.selected_call(eid) {
                    hit = priv_idx.private_defs.get(&sel).cloned();
                } else if let Some(res) = resolved.expr_resolution(eid) {
                    hit = resolution_private_hit(res, resolved, &priv_idx.private_defs);
                }
                if hit.is_none()
                    && let Some(Expr::Field { receiver, field }) = ast.expr(eid)
                    && match_private_field(priv_idx, ast, typed, interner, *receiver, *field)
                {
                    hit = Some(format!(".{}", interner.resolve_or_empty(*field)));
                }
                if let Some(sym) = hit {
                    let (line, col) = span_line_col(sf, ast.expr_span(eid));
                    out.push(BlackBoxViolation {
                        code: E_BLACK_BOX_PRIVATE_ACCESS,
                        test_name: test_name.to_owned(),
                        private_symbol: sym.clone(),
                        line,
                        col,
                        message: format!(
                            "black-box test `{test_name}` accesses private `local` binding `{sym}` at {line}:{col}; expose it publicly or test through exported APIs"
                        ),
                    });
                }
                if typed.selected_call(eid).is_some()
                    && let Some(Expr::Call { args, .. }) = ast.expr(eid)
                {
                    for a in args {
                        if let Some(v) = a.value {
                            stack.push(WalkItem::Expr(v));
                        }
                    }
                } else {
                    push_expr_children(ast, eid, &mut stack);
                }
            }
            WalkItem::Stmt(sid) => push_stmt_children(ast, sid, &mut stack),
            WalkItem::Decl(_) => {}
        }
    }
}

fn match_private_field(
    priv_idx: &PrivateIndex,
    ast: &AstArena,
    typed: &zed_check::TypedUnit,
    interner: &zed_intern::Interner,
    receiver: ExprId,
    field: zed_intern::SymId,
) -> bool {
    let fname = interner.resolve_or_empty(field);
    let nominal = typed
        .expr_type(receiver)
        .and_then(|tid| match typed.arena.get(tid) {
            Some(zed_types::TypeNode::AtomPayload { tag, .. }) => {
                Some(interner.resolve_or_empty(*tag).to_owned())
            }
            _ => None,
        })
        .or_else(|| match ast.expr(receiver) {
            Some(Expr::Call { callee, .. }) => match ast.expr(*callee) {
                Some(Expr::Name(s)) => Some(interner.resolve_or_empty(*s).to_owned()),
                _ => None,
            },
            _ => None,
        });
    if let Some(st) = nominal {
        return priv_idx
            .local_struct_fields
            .contains(&(st, fname.to_owned()));
    }
    if let Some(tid) = typed.expr_type(receiver)
        && let Some(zed_types::TypeNode::Record(rec)) = typed.arena.get(tid)
    {
        return priv_idx.local_struct_fields.iter().any(|(st, lf)| {
            lf == fname
                && priv_idx
                    .struct_field_sets
                    .get(st)
                    .is_some_and(|fs| fs.iter().all(|&f| rec.field(f).is_some()))
        });
    }
    false
}

fn resolution_private_hit(
    res: &Resolution,
    resolved: &ResolvedUnit,
    private_defs: &BTreeMap<DefId, String>,
) -> Option<String> {
    match res {
        Resolution::Single(id) => private_defs.get(id).cloned(),
        Resolution::Overload(os_id)
        | Resolution::Ufcs {
            candidates: os_id, ..
        } => {
            if let Some(os) = resolved.overload_set(*os_id) {
                for id in &os.candidates {
                    if let Some(name) = private_defs.get(id) {
                        return Some(name.clone());
                    }
                }
            }
            None
        }
        Resolution::UnitQual(_) | Resolution::Error => None,
    }
}

fn unwrap_annotated(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn span_line_col(sf: Option<&SourceFile>, span: Option<zed_span::Span>) -> (usize, usize) {
    let (Some(file), Some(sp)) = (sf, span) else {
        return (1, 1);
    };
    let lc = file.line_col(sp.start);
    (lc.line as usize, lc.col as usize)
}

/// Renders a [`BlackBoxReport`] as deterministic JSON (`zedc.test.black_box.v1`) or plain text.
#[must_use]
pub fn render_black_box_report(rep: &BlackBoxReport, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(256 + rep.violations.len() * 128);
        w.begin_obj();
        w.field_str("schema", "zedc.test.black_box.v1");
        w.field_bool("passed", rep.passed);
        w.field_usize("violation_count", rep.violations.len());
        w.begin_field_arr("violations");
        for v in &rep.violations {
            w.begin_obj();
            w.field_str("code", v.code);
            w.field_str("test", &v.test_name);
            w.field_str("private_symbol", &v.private_symbol);
            w.field_usize("line", v.line);
            w.field_usize("col", v.col);
            w.field_str("message", &v.message);
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        return w.finish();
    }
    let status = if rep.passed { "passed" } else { "failed" };
    let mut out = format!(
        "black-box test isolation {status}: {} private `local` access violation(s)",
        rep.violations.len()
    );
    for v in &rep.violations {
        let _ = write!(out, "\n  error[{}]: {}", v.code, v.message);
    }
    out
}

/// Convenience helper checking whether `sym` in `unit` is public (`!local`).
#[must_use]
pub fn is_public_top_symbol(unit: &CompiledUnit, sym: SymId) -> bool {
    unit.staged
        .resolved
        .defs
        .iter_enumerated()
        .any(|(_, info)| info.is_top && info.name == sym && info.visibility != Visibility::Local)
}

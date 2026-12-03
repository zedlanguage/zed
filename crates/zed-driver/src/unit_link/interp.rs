//! Cross-unit workspace linking for `Expr::StringInterp` (`design/02-01 §6.4`).
//!
//! Emits strictly non-overlapping edits strictly between `${hole}` spans so
//! nested hole expressions keep all of their own mangling and UFCS edits while
//! calling the exact `Utf8String(...)` conversion set resolved in the owning
//! unit.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_syntax::ast::{AstArena, Decl, StringPart, Type, TypeId};

use crate::agent_handles::unwrap_annotated;
use crate::unit_link_shims::OverloadShimRegistry;
use crate::unit_link_ufcs::{LinkCtx, resolve_mangled_or_shim};
use crate::workspace_fs::push_valid_edit;
use crate::workspace_loader::LoadedWorkspace;

/// Accumulated extra `Utf8String` identity shims required by cross-unit
/// interpolated strings (emitted once at the end of the linked source).
#[derive(Default)]
pub(crate) struct InterpShimLines {
    lines: BTreeSet<String>,
    builtin_id_name: Option<String>,
}

impl InterpShimLines {
    pub(crate) fn is_empty(&self) -> bool {
        self.lines.is_empty()
    }

    pub(crate) fn render(&self) -> String {
        let mut out = String::new();
        for line in &self.lines {
            out.push('\n');
            out.push_str(line);
        }
        out.push('\n');
        out
    }

    fn record_identity_overload(&mut self, fn_name: &str) {
        self.lines.insert(format!(
            "{fn_name}(__zed_s: Utf8String) -> Utf8String = __zed_s;"
        ));
    }

    fn intern_builtin_id(&mut self, used_names: &mut BTreeSet<String>) -> String {
        if let Some(existing) = &self.builtin_id_name {
            return existing.clone();
        }
        let mut idx = 0usize;
        let mut cand = format!("__zed_interp_id{idx}");
        while !used_names.insert(cand.clone()) {
            idx += 1;
            cand = format!("__zed_interp_id{idx}");
        }
        self.record_identity_overload(&cand);
        self.builtin_id_name = Some(cand.clone());
        cand
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "string-interp linker pass shares workspace, unit context, shim registries, and edit buffer"
)]
pub(crate) fn collect_unit_string_interp_edits(
    ws: &LoadedWorkspace,
    source: &str,
    arena: &AstArena,
    is_entry: bool,
    unit_res: &zed_resolve::UnitResolution,
    ctx: &LinkCtx<'_>,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
    interp_shims: &mut InterpShimLines,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = zed_syntax::ast::ExprId(raw);
        let Some(zed_syntax::ast::Expr::StringInterp { parts, .. }) = arena.expr(eid) else {
            continue;
        };
        if let (Some(span), Some(res)) = (arena.expr_span(eid), unit_res.expr_resolution(eid)) {
            let (has_builtin, all_builtin) = builtin_utf8_status(res, ctx);
            let target = if let Some(mangled) = resolve_mangled_or_shim(res, ctx, shims, used_names)
            {
                if has_builtin && !resolution_has_user_utf8_overload(res, ws, ctx) {
                    interp_shims.record_identity_overload(&mangled);
                }
                mangled
            } else if !is_entry && all_builtin {
                interp_shims.intern_builtin_id(used_names)
            } else {
                continue;
            };
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            emit_inter_hole_edits(source, arena, parts, (s, e), &target, ctx, edits);
        }
    }
}

fn builtin_utf8_status(res: &Resolution, ctx: &LinkCtx<'_>) -> (bool, bool) {
    match res {
        Resolution::Single(d) => {
            let b = is_builtin_utf8(*d, ctx);
            (b, b)
        }
        Resolution::Overload(set_id) => {
            let cands = ctx.resolved.overload_candidates(*set_id);
            (
                cands.iter().any(|&d| is_builtin_utf8(d, ctx)),
                !cands.is_empty() && cands.iter().all(|&d| is_builtin_utf8(d, ctx)),
            )
        }
        _ => (false, false),
    }
}

fn is_builtin_utf8(def_id: DefId, ctx: &LinkCtx<'_>) -> bool {
    ctx.resolved.defs.get(def_id).is_some_and(|info| {
        matches!(info.kind, DefKind::Prelude { is_func: true })
            && ctx.interner.resolve_or_empty(info.name) == "Utf8String"
    })
}

fn resolution_has_user_utf8_overload(
    res: &Resolution,
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
) -> bool {
    matches!(
        res,
        Resolution::Overload(set_id)
            if ctx
                .resolved
                .overload_candidates(*set_id)
                .iter()
                .any(|&d| !is_builtin_utf8(d, ctx) && def_accepts_unary_utf8(d, ws, ctx))
    )
}

fn def_accepts_unary_utf8(def_id: DefId, ws: &LoadedWorkspace, ctx: &LinkCtx<'_>) -> bool {
    ctx.resolved.defs.get(def_id).is_some_and(|info| {
        ws.units
            .get(info.unit.index())
            .zip(ctx.resolved.units.get(info.unit))
            .is_some_and(|(unit, ures)| {
                let arena = &unit.parsed.arena;
                unit.parsed.top_decls.iter().any(|&raw_id| {
                    let id = unwrap_annotated(arena, raw_id);
                    (ures.decl_def(id) == Some(def_id) || ures.decl_all_defs(id).contains(&def_id))
                        && matches!(
                            arena.decl(id),
                            Some(Decl::Function { params, .. })
                                if !params.is_empty()
                                    && params[1..].iter().all(|p| p.default.is_some())
                                    && params[0].ty.is_none_or(|tid| {
                                        type_covers_utf8_string(arena, tid, ctx.interner)
                                    })
                        )
                })
            })
    })
}

fn type_covers_utf8_string(arena: &AstArena, root: TypeId, interner: &Interner) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match arena.ty(tid) {
            Some(Type::Name(segs)) if segs.len() == 1 => {
                if matches!(
                    interner.resolve_or_empty(segs[0]),
                    "Utf8String" | "Any" | "any"
                ) {
                    return true;
                }
            }
            Some(Type::Or(alts)) => stack.extend(alts.iter().copied()),
            _ => {}
        }
    }
    false
}

fn emit_inter_hole_edits(
    source: &str,
    arena: &AstArena,
    parts: &[StringPart],
    span: (usize, usize),
    target: &str,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let (s, e) = span;
    let holes: Vec<(usize, usize)> = parts
        .iter()
        .filter_map(|p| match *p {
            StringPart::Hole(hid) => arena
                .expr_span(hid)
                .map(|sp| (sp.start.as_usize(), sp.end.as_usize())),
            StringPart::Literal(_) => None,
        })
        .collect();
    let mut pending_lit = String::new();
    let mut cur_pos = s;
    let mut hole_idx = 0usize;
    for part in parts {
        match *part {
            StringPart::Literal(sym) => {
                pending_lit.push_str(ctx.interner.resolve_or_empty(sym));
            }
            StringPart::Hole(_) => {
                let (hs, he) = holes[hole_idx];
                let lit_part = if pending_lit.is_empty() {
                    if hole_idx == 0 {
                        "\"\" ++ ".to_owned()
                    } else {
                        String::new()
                    }
                } else {
                    format!("{} ++ ", format_zed_str_lit(&pending_lit))
                };
                let open = if hole_idx == 0 { "(" } else { ") ++ " };
                pending_lit.clear();
                push_valid_edit(
                    source,
                    cur_pos,
                    hs,
                    format!("{open}{lit_part}{target}("),
                    edits,
                );
                cur_pos = he;
                hole_idx += 1;
            }
        }
    }
    let suffix = if pending_lit.is_empty() {
        "))".to_owned()
    } else {
        format!(") ++ {})", format_zed_str_lit(&pending_lit))
    };
    push_valid_edit(source, cur_pos, e, suffix, edits);
}

fn format_zed_str_lit(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        let esc = match ch {
            '\n' => Some("\\n"),
            '\r' => Some("\\r"),
            '\t' => Some("\\t"),
            '\0' => Some("\\0"),
            '\\' => Some("\\\\"),
            '"' => Some("\\\""),
            '$' => Some("\\$"),
            _ => None,
        };
        if let Some(s) = esc {
            out.push_str(s);
        } else if ch.is_control() {
            let _ = write!(out, "\\u{{{:x}}}", ch as u32);
        } else {
            out.push(ch);
        }
    }
    out.push('"');
    out
}

/// Erases top-level and nested block-level `import` declarations from `unit`
/// while preserving block classification (`&('{' Item)`) for nested imports.
pub(crate) fn collect_import_erasure_edits(
    source: &str,
    arena: &AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    edits: &mut Vec<(usize, usize, String)>,
) {
    use zed_resolve::extract_all_imports_from_ast;
    use zed_syntax::ast::Decl;

    let top_import_spans: BTreeSet<(usize, usize)> = top_decls
        .iter()
        .filter_map(|&did| {
            let mut inner = did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(inner) {
                inner = *decl;
            }
            matches!(arena.decl(inner), Some(Decl::Import { .. }))
                .then(|| arena.decl_span(inner))
                .flatten()
                .map(|sp| (sp.start.as_usize(), sp.end.as_usize()))
        })
        .collect();
    for spec in extract_all_imports_from_ast(arena, top_decls) {
        let key = (spec.span.start.as_usize(), spec.span.end.as_usize());
        let repl = if top_import_spans.contains(&key) {
            String::new()
        } else {
            "_ = ();".to_owned()
        };
        push_valid_edit(source, key.0, key.1, repl, edits);
    }
}

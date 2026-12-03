//! Cross-unit workspace linking for `Expr::StringInterp` (`design/02-01 §6.4`).
//!
//! Emits strictly non-overlapping edits strictly between `${hole}` spans so
//! nested hole expressions keep all of their own mangling and UFCS edits while
//! calling the exact `Utf8String(...)` conversion set resolved in the owning
//! unit.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_resolve::{DefId, DefKind, Resolution, UnitId};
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

    fn record_never_overload(&mut self, fn_name: &str) {
        self.lines
            .insert(format!("{fn_name}(__zed_n: Never) -> Never = __zed_n;"));
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BuiltinParam {
    Utf8String,
    Never,
}

impl BuiltinParam {
    fn matches_name(self, name: &str) -> bool {
        match self {
            Self::Utf8String => matches!(name, "Utf8String" | "String"),
            Self::Never => matches!(name, "Never" | "never"),
        }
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
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            let (has_builtin, all_builtin) = builtin_utf8_status(res, ctx);
            if let Some(mangled) = resolve_mangled_or_shim(res, ctx, shims, used_names) {
                if has_builtin
                    && !resolution_has_exact_user_param(res, ws, ctx, BuiltinParam::Utf8String)
                {
                    interp_shims.record_identity_overload(&mangled);
                }
                if !resolution_has_exact_user_param(res, ws, ctx, BuiltinParam::Never) {
                    interp_shims.record_never_overload(&mangled);
                }
                emit_inter_hole_edits(source, arena, parts, (s, e), &mangled, ctx, edits);
            } else if !is_entry && all_builtin {
                push_valid_edit(
                    source,
                    s,
                    s,
                    "{ local Utf8String(__zed_s: Utf8String) -> Utf8String = __zed_s; ".to_owned(),
                    edits,
                );
                push_valid_edit(source, e, e, " }".to_owned(), edits);
            }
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

/// Returns `true` only when a user overload has an exact unary `target`
/// parameter (following type aliases, never suppressing the builtin identity
/// overload for broader unions like `bool | Utf8String`, `any`, or defaulted
/// multi-parameter overloads where the builtin is strictly more specific).
fn resolution_has_exact_user_param(
    res: &Resolution,
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    target: BuiltinParam,
) -> bool {
    matches!(
        res,
        Resolution::Overload(set_id)
            if ctx
                .resolved
                .overload_candidates(*set_id)
                .iter()
                .any(|&d| !is_builtin_utf8(d, ctx) && def_has_exact_unary_param(d, ws, ctx, target))
    )
}

fn def_has_exact_unary_param(
    def_id: DefId,
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    target: BuiltinParam,
) -> bool {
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
                                if params.len() == 1
                                    && params[0].ty.is_some_and(|tid| {
                                        type_is_exact_builtin(info.unit, tid, ws, ctx, target)
                                    })
                        )
                })
            })
    })
}

fn type_is_exact_builtin(
    start_unit: UnitId,
    root: TypeId,
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    target: BuiltinParam,
) -> bool {
    let mut stack = vec![(start_unit, root)];
    let mut visited_aliases = BTreeSet::new();
    while let Some((uid, tid)) = stack.pop() {
        let Some((unit, ures)) = ws.units.get(uid.index()).zip(ctx.resolved.units.get(uid)) else {
            return false;
        };
        match unit.parsed.arena.ty(tid) {
            Some(Type::Name(_)) => {
                let Some(Resolution::Single(target_def)) = ures.type_resolution(tid) else {
                    return false;
                };
                let Some(tinfo) = ctx.resolved.defs.get(*target_def) else {
                    return false;
                };
                if matches!(tinfo.kind, DefKind::Prelude { is_func: false })
                    && target.matches_name(ctx.interner.resolve_or_empty(tinfo.name))
                {
                    continue;
                }
                if matches!(tinfo.kind, DefKind::Type)
                    && visited_aliases.insert(*target_def)
                    && let Some(alias_body) = find_type_alias_body(*target_def, tinfo.unit, ws, ctx)
                {
                    stack.push((tinfo.unit, alias_body));
                    continue;
                }
                return false;
            }
            Some(Type::Or(alts)) if !alts.is_empty() => {
                for &alt in alts {
                    stack.push((uid, alt));
                }
            }
            _ => return false,
        }
    }
    true
}

fn find_type_alias_body(
    def_id: DefId,
    uid: UnitId,
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
) -> Option<TypeId> {
    let unit = ws.units.get(uid.index())?;
    let ures = ctx.resolved.units.get(uid)?;
    let arena = &unit.parsed.arena;
    unit.parsed.top_decls.iter().find_map(|&raw_id| {
        let id = unwrap_annotated(arena, raw_id);
        if (ures.decl_def(id) == Some(def_id) || ures.decl_all_defs(id).contains(&def_id))
            && let Some(Decl::TypeAlias {
                type_params, ty, ..
            }) = arena.decl(id)
            && type_params.is_empty()
        {
            Some(*ty)
        } else {
            None
        }
    })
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

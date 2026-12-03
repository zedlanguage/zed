//! Cross-unit workspace linking for `Expr::StringInterp` (`design/02-01 §6.4`).
//!
//! Emits strictly non-overlapping edits strictly between `${hole}` spans so
//! nested hole expressions keep all of their own mangling and UFCS edits while
//! calling the exact `Utf8String(...)` conversion set resolved in the owning
//! unit.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use zed_hash::{FastHashMap, FastHashSet};
use zed_resolve::{DefId, DefKind, Resolution, UnitId};
use zed_syntax::ast::{AstArena, Decl, DeclId, StringPart, Type, TypeId};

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
        // Use an unshadowable empty intersection `#__zed_bot & !#__zed_bot` (which
        // lowers directly to `arena.never`) so a user `type Never = ...` in the
        // entry unit cannot hijack the synthesized bottom overload.
        self.lines.insert(format!(
            "{fn_name}(__zed_n: #__zed_bot & !#__zed_bot) -> #__zed_bot & !#__zed_bot = __zed_n;"
        ));
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum BuiltinParam {
    Utf8String,
    Never,
}

#[derive(Default)]
struct InterpTypeIndex {
    unit_decls: FastHashMap<UnitId, FastHashMap<DefId, DeclId>>,
    alias_cache: FastHashMap<(DefId, BuiltinParam), bool>,
    fn_cache: FastHashMap<(DefId, BuiltinParam), bool>,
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
    let mut ty_idx = InterpTypeIndex::default();
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = zed_syntax::ast::ExprId(raw);
        let Some(zed_syntax::ast::Expr::StringInterp { parts, .. }) = arena.expr(eid) else {
            continue;
        };
        if let (Some(span), Some(res)) = (arena.expr_span(eid), unit_res.expr_resolution(eid)) {
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            let (has_builtin, all_builtin) = builtin_utf8_status(res, ctx);
            if let Some(mangled) = resolve_mangled_or_shim(res, ctx, shims, used_names) {
                // Multi-unit linking preserves a unit's exact user-defined unary
                // `Utf8String(Utf8String)` overload over the synthesized identity shim.
                if has_builtin
                    && !ty_idx.resolution_has_exact_user_param(
                        res,
                        ws,
                        ctx,
                        BuiltinParam::Utf8String,
                    )
                {
                    interp_shims.record_identity_overload(&mangled);
                }
                if !ty_idx.resolution_has_exact_user_param(res, ws, ctx, BuiltinParam::Never) {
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

impl InterpTypeIndex {
    /// Returns `true` only when a user overload has an exact unary `target`
    /// parameter (following type aliases, never suppressing the builtin identity
    /// overload for broader unions like `bool | Utf8String`, `any`, or defaulted
    /// multi-parameter overloads where the builtin is strictly more specific).
    fn resolution_has_exact_user_param(
        &mut self,
        res: &Resolution,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
        target: BuiltinParam,
    ) -> bool {
        let Resolution::Overload(set_id) = res else {
            return false;
        };
        ctx.resolved.overload_candidates(*set_id).iter().any(|&d| {
            !is_builtin_utf8(d, ctx) && self.def_has_exact_unary_param(d, ws, ctx, target)
        })
    }

    fn decl_for(
        &mut self,
        uid: UnitId,
        def_id: DefId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> Option<DeclId> {
        let map = self.unit_decls.entry(uid).or_insert_with(|| {
            let mut m = FastHashMap::default();
            if let Some((unit, ures)) = ws.units.get(uid.index()).zip(ctx.resolved.units.get(uid)) {
                let arena = &unit.parsed.arena;
                m.reserve(unit.parsed.top_decls.len());
                for &raw_id in &unit.parsed.top_decls {
                    let id = unwrap_annotated(arena, raw_id);
                    if let Some(d) = ures.decl_def(id) {
                        m.insert(d, id);
                    }
                    for &d in ures.decl_all_defs(id) {
                        m.insert(d, id);
                    }
                }
            }
            m
        });
        map.get(&def_id).copied()
    }

    fn def_has_exact_unary_param(
        &mut self,
        def_id: DefId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
        target: BuiltinParam,
    ) -> bool {
        if let Some(&cached) = self.fn_cache.get(&(def_id, target)) {
            return cached;
        }
        let ok = ctx.resolved.defs.get(def_id).is_some_and(|info| {
            let Some(decl_id) = self.decl_for(info.unit, def_id, ws, ctx) else {
                return false;
            };
            let param_ty = ws.units.get(info.unit.index()).and_then(|unit| {
                match unit.parsed.arena.decl(decl_id) {
                    Some(Decl::Function { params, .. }) if params.len() == 1 => params[0].ty,
                    _ => None,
                }
            });
            param_ty.is_some_and(|tid| self.type_is_exact_builtin(info.unit, tid, ws, ctx, target))
        });
        self.fn_cache.insert((def_id, target), ok);
        ok
    }

    fn type_is_exact_builtin(
        &mut self,
        start_unit: UnitId,
        root: TypeId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
        target: BuiltinParam,
    ) -> bool {
        enum CheckStep {
            EnterType(UnitId, TypeId),
            FinishAlias(DefId),
            FinishOr(usize),
        }
        let mut work = vec![CheckStep::EnterType(start_unit, root)];
        let mut vals: Vec<bool> = Vec::new();
        let mut active: FastHashSet<DefId> = FastHashSet::default();
        while let Some(step) = work.pop() {
            match step {
                CheckStep::FinishAlias(def_id) => {
                    let ok = vals.pop().unwrap_or(false);
                    active.remove(&def_id);
                    self.alias_cache.insert((def_id, target), ok);
                    vals.push(ok);
                }
                CheckStep::FinishOr(count) => {
                    let start = vals.len().saturating_sub(count);
                    let ok = vals.drain(start..).all(|v| v);
                    vals.push(ok);
                }
                CheckStep::EnterType(uid, tid) => {
                    let Some((unit, ures)) =
                        ws.units.get(uid.index()).zip(ctx.resolved.units.get(uid))
                    else {
                        vals.push(false);
                        continue;
                    };
                    match unit.parsed.arena.ty(tid) {
                        Some(Type::Name(_)) => {
                            let resolved_alias = self
                                .resolve_named_type(ures, tid, ws, ctx, target, &active, &mut vals);
                            if let Some((alias_def, alias_unit, alias_body)) = resolved_alias {
                                active.insert(alias_def);
                                work.push(CheckStep::FinishAlias(alias_def));
                                work.push(CheckStep::EnterType(alias_unit, alias_body));
                            }
                        }
                        Some(Type::Or(alts)) if !alts.is_empty() => {
                            work.push(CheckStep::FinishOr(alts.len()));
                            for &alt in alts.iter().rev() {
                                work.push(CheckStep::EnterType(uid, alt));
                            }
                        }
                        _ => vals.push(false),
                    }
                }
            }
        }
        vals.pop().unwrap_or(false)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative type-alias step helper shares resolver, workspace, cache, active set, and result stack"
    )]
    fn resolve_named_type(
        &mut self,
        ures: &zed_resolve::UnitResolution,
        tid: TypeId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
        target: BuiltinParam,
        active: &FastHashSet<DefId>,
        vals: &mut Vec<bool>,
    ) -> Option<(DefId, UnitId, TypeId)> {
        let Some(Resolution::Single(target_def)) = ures.type_resolution(tid) else {
            vals.push(false);
            return None;
        };
        let Some(tinfo) = ctx.resolved.defs.get(*target_def) else {
            vals.push(false);
            return None;
        };
        if matches!(tinfo.kind, DefKind::Prelude { is_func: false })
            && target.matches_name(ctx.interner.resolve_or_empty(tinfo.name))
        {
            vals.push(true);
            return None;
        }
        if matches!(tinfo.kind, DefKind::Type) {
            if let Some(&cached) = self.alias_cache.get(&(*target_def, target)) {
                vals.push(cached);
                return None;
            }
            if !active.contains(target_def)
                && let Some(alias_body) =
                    self.find_type_alias_body(*target_def, tinfo.unit, ws, ctx)
            {
                return Some((*target_def, tinfo.unit, alias_body));
            }
        }
        vals.push(false);
        None
    }

    fn find_type_alias_body(
        &mut self,
        def_id: DefId,
        uid: UnitId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> Option<TypeId> {
        let decl_id = self.decl_for(uid, def_id, ws, ctx)?;
        let unit = ws.units.get(uid.index())?;
        match unit.parsed.arena.decl(decl_id) {
            Some(Decl::TypeAlias {
                type_params, ty, ..
            }) if type_params.is_empty() => Some(*ty),
            _ => None,
        }
    }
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
        } else if ch.is_control() || !ch.is_ascii() {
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

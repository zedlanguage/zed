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
use crate::unit_link_ufcs::{
    ChainResolveCache, FieldUfcsCandidate, LinkCtx, resolve_mangled_or_shim_cached,
};
use crate::workspace_fs::push_valid_edit;
use crate::workspace_loader::LoadedWorkspace;

/// Workspace-wide mutable linker state instantiated once per link pass.
#[derive(Default)]
pub(crate) struct LinkAccum {
    pub(crate) shims: OverloadShimRegistry,
    pub(crate) used_names: BTreeSet<String>,
    pub(crate) interp_shims: InterpShimLines,
    pub(crate) interp_ty_idx: InterpTypeIndex,
    pub(crate) chain_cache: ChainResolveCache,
    pub(crate) field_cands: Vec<FieldUfcsCandidate>,
}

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
        // Unshadowable empty intersection `#__zed_bot & !#__zed_bot` prevents
        // a user `type Never = ...` in the entry unit from hijacking this shim.
        self.lines.insert(format!(
            "{fn_name}(__zed_n: #__zed_bot & !#__zed_bot) -> #__zed_bot & !#__zed_bot = __zed_n;"
        ));
    }
}

/// Workspace-wide memoized index for string-interpolation `Never`-overload
/// and builtin-`Utf8String` chain classification (`O(1)` amortized per hole).
#[derive(Default)]
pub(crate) struct InterpTypeIndex {
    unit_decls: FastHashMap<UnitId, FastHashMap<DefId, DeclId>>,
    alias_cache: FastHashMap<DefId, bool>,
    fn_cache: FastHashMap<DefId, bool>,
    never_chain_cache: FastHashMap<(u32, usize), bool>,
    builtin_chain_cache: FastHashMap<(u32, usize), (bool, bool)>,
}

fn is_never_builtin_name(name: &str) -> bool {
    matches!(name, "Never" | "never")
}

#[expect(
    clippy::too_many_arguments,
    reason = "string-interp linker pass shares workspace, unit context, link accumulator, and edit buffer"
)]
pub(crate) fn collect_unit_string_interp_edits(
    ws: &LoadedWorkspace,
    source: &str,
    arena: &AstArena,
    is_entry: bool,
    unit_res: &zed_resolve::UnitResolution,
    ctx: &LinkCtx<'_>,
    erased: &[(usize, usize)],
    accum: &mut LinkAccum,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = zed_syntax::ast::ExprId(raw);
        let Some(zed_syntax::ast::Expr::StringInterp { parts, .. }) = arena.expr(eid) else {
            continue;
        };
        if let (Some(span), Some(res)) = (arena.expr_span(eid), unit_res.expr_resolution(eid)) {
            let (s, e) = (span.start.as_usize(), span.end.as_usize());
            if crate::workspace_ext::span_in_erased(erased, s, e) {
                continue;
            }
            let (has_builtin, all_builtin) = accum.interp_ty_idx.builtin_utf8_status(res, ctx);
            if let Some(mangled) = resolve_mangled_or_shim_cached(
                res,
                ctx,
                &mut accum.shims,
                &mut accum.used_names,
                &mut accum.chain_cache,
            ) {
                // Preserve exact single-file vs multi-unit parity for `Utf8String(Utf8String)`.
                if has_builtin {
                    accum.interp_shims.record_identity_overload(&mangled);
                }
                if !accum
                    .interp_ty_idx
                    .resolution_has_exact_user_never(res, ws, ctx)
                {
                    accum.interp_shims.record_never_overload(&mangled);
                }
                emit_inter_hole_edits(source, arena, parts, (s, e), &mangled, ctx, edits);
            } else if !is_entry && all_builtin {
                let open = if ws.syntax_mode == zed_syntax::SyntaxMode::DotAssign {
                    "({ Utf8String(__zed_s: Utf8String) -> Utf8String = __zed_s; "
                } else {
                    "({ local Utf8String(__zed_s: Utf8String) -> Utf8String = __zed_s; "
                };
                push_valid_edit(source, s, s, open.to_owned(), edits);
                push_valid_edit(source, e, e, " })".to_owned(), edits);
            }
        }
    }
}

fn is_builtin_utf8(def_id: DefId, ctx: &LinkCtx<'_>) -> bool {
    ctx.resolved.defs.get(def_id).is_some_and(|info| {
        matches!(info.kind, DefKind::Prelude { is_func: true })
            && ctx.interner.resolve_or_empty(info.name) == "Utf8String"
    })
}

impl InterpTypeIndex {
    fn chain_builtin_status(
        &mut self,
        cid: u32,
        slice: &[DefId],
        ctx: &LinkCtx<'_>,
    ) -> (bool, bool) {
        *self
            .builtin_chain_cache
            .entry((cid, slice.len()))
            .or_insert_with(|| {
                let (mut any, mut all) = (false, true);
                for &d in slice {
                    if is_builtin_utf8(d, ctx) {
                        any = true;
                    } else {
                        all = false;
                    }
                    if any && !all {
                        break;
                    }
                }
                (any, all)
            })
    }

    fn builtin_utf8_status(&mut self, res: &Resolution, ctx: &LinkCtx<'_>) -> (bool, bool) {
        match res {
            Resolution::Single(d) => {
                let b = is_builtin_utf8(*d, ctx);
                (b, b)
            }
            Resolution::Overload(set_id) => ctx.resolved.overloads.entry_chains(*set_id).map_or(
                (false, false),
                |((c1, s1), opt_c2)| {
                    let (mut any, mut all, mut non_empty) = (false, true, false);
                    for (cid, slice) in [Some((c1, s1)), opt_c2].into_iter().flatten() {
                        let (a, al) = self.chain_builtin_status(cid, slice, ctx);
                        any |= a;
                        all &= al;
                        non_empty |= !slice.is_empty();
                    }
                    (any, non_empty && all)
                },
            ),
            _ => (false, false),
        }
    }

    fn chain_has_exact_never(
        &mut self,
        cid: u32,
        slice: &[DefId],
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> bool {
        if let Some(&cached) = self.never_chain_cache.get(&(cid, slice.len())) {
            return cached;
        }
        let ok = slice
            .iter()
            .any(|&d| !is_builtin_utf8(d, ctx) && self.def_has_exact_unary_never(d, ws, ctx));
        self.never_chain_cache.insert((cid, slice.len()), ok);
        ok
    }

    /// Returns `true` only when a user overload has an exact unary `Never`
    /// parameter (following type aliases), memoized per candidate chain.
    fn resolution_has_exact_user_never(
        &mut self,
        res: &Resolution,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> bool {
        let chains = match res {
            Resolution::Overload(set_id) => ctx.resolved.overloads.entry_chains(*set_id),
            _ => None,
        };
        chains.is_some_and(|((c1, s1), opt_c2)| {
            [Some((c1, s1)), opt_c2]
                .into_iter()
                .flatten()
                .any(|(cid, slice)| self.chain_has_exact_never(cid, slice, ws, ctx))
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

    fn def_has_exact_unary_never(
        &mut self,
        def_id: DefId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> bool {
        if let Some(&cached) = self.fn_cache.get(&def_id) {
            return cached;
        }
        let ok = ctx.resolved.defs.get(def_id).is_some_and(|info| {
            self.decl_for(info.unit, def_id, ws, ctx)
                .and_then(|decl_id| {
                    match ws.units.get(info.unit.index())?.parsed.arena.decl(decl_id) {
                        Some(Decl::Function { params, .. }) if params.len() == 1 => params[0].ty,
                        _ => None,
                    }
                })
                .is_some_and(|tid| self.type_is_exact_never(info.unit, tid, ws, ctx))
        });
        self.fn_cache.insert(def_id, ok);
        ok
    }

    fn type_is_exact_never(
        &mut self,
        start_unit: UnitId,
        root: TypeId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> bool {
        enum CheckStep {
            EnterType(UnitId, TypeId),
            FinishAlias(DefId),
            FinishOr(usize),
        }
        let (mut work, mut vals, mut active) = (
            vec![CheckStep::EnterType(start_unit, root)],
            Vec::new(),
            FastHashSet::default(),
        );
        while let Some(step) = work.pop() {
            match step {
                CheckStep::FinishAlias(def_id) => {
                    let ok = vals.pop().unwrap_or(false);
                    active.remove(&def_id);
                    self.alias_cache.insert(def_id, ok);
                    vals.push(ok);
                }
                CheckStep::FinishOr(count) => {
                    let start = vals.len().saturating_sub(count);
                    let ok = vals.drain(start..).all(|v| v);
                    vals.push(ok);
                }
                CheckStep::EnterType(uid, tid) => {
                    let ty = ws
                        .units
                        .get(uid.index())
                        .zip(ctx.resolved.units.get(uid))
                        .and_then(|(unit, ures)| unit.parsed.arena.ty(tid).map(|t| (ures, t)));
                    match ty {
                        Some((ures, Type::Name(_))) => {
                            match self.resolve_named_type(ures, tid, ws, ctx, &active) {
                                Ok(val) => vals.push(val),
                                Err((ad, au, ab)) => {
                                    active.insert(ad);
                                    work.push(CheckStep::FinishAlias(ad));
                                    work.push(CheckStep::EnterType(au, ab));
                                }
                            }
                        }
                        Some((_, Type::Or(alts))) if !alts.is_empty() => {
                            work.push(CheckStep::FinishOr(alts.len()));
                            work.extend(alts.iter().rev().map(|&a| CheckStep::EnterType(uid, a)));
                        }
                        _ => vals.push(false),
                    }
                }
            }
        }
        vals.pop().unwrap_or(false)
    }

    fn resolve_named_type(
        &mut self,
        ures: &zed_resolve::UnitResolution,
        tid: TypeId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
        active: &FastHashSet<DefId>,
    ) -> Result<bool, (DefId, UnitId, TypeId)> {
        if let Some(Resolution::Single(target_def)) = ures.type_resolution(tid)
            && let Some(tinfo) = ctx.resolved.defs.get(*target_def)
        {
            if matches!(tinfo.kind, DefKind::Prelude { is_func: false })
                && is_never_builtin_name(ctx.interner.resolve_or_empty(tinfo.name))
            {
                return Ok(true);
            }
            if matches!(tinfo.kind, DefKind::Type) {
                if let Some(&cached) = self.alias_cache.get(target_def) {
                    return Ok(cached);
                }
                if !active.contains(target_def)
                    && let Some(body) = self.find_type_alias_body(*target_def, tinfo.unit, ws, ctx)
                {
                    return Err((*target_def, tinfo.unit, body));
                }
            }
        }
        Ok(false)
    }

    fn find_type_alias_body(
        &mut self,
        def_id: DefId,
        uid: UnitId,
        ws: &LoadedWorkspace,
        ctx: &LinkCtx<'_>,
    ) -> Option<TypeId> {
        let decl_id = self.decl_for(uid, def_id, ws, ctx)?;
        match ws.units.get(uid.index())?.parsed.arena.decl(decl_id) {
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
    let (mut pending_lit, mut cur_pos, mut hole_idx) = (String::new(), s, 0usize);
    for part in parts {
        match *part {
            StringPart::Literal(sym) => pending_lit.push_str(ctx.interner.resolve_or_empty(sym)),
            StringPart::Hole(_) => {
                let (hs, he) = holes[hole_idx];
                let lit_part = if !pending_lit.is_empty() {
                    format!("{} ++ ", format_zed_str_lit(&pending_lit))
                } else if hole_idx == 0 {
                    "\"\" ++ ".to_owned()
                } else {
                    String::new()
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
                (cur_pos, hole_idx) = (he, hole_idx + 1);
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
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '$' => out.push_str("\\$"),
            c if c.is_control() || !c.is_ascii() => _ = write!(out, "\\u{{{:x}}}", c as u32),
            c => out.push(c),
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

    let top_import_spans: FastHashSet<(usize, usize)> = top_decls
        .iter()
        .filter_map(|&did| {
            let inner = unwrap_annotated(arena, did);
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

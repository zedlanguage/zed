//! Cross-unit merged-overload forwarding shim synthesis and declaration-level
//! linker edit helpers (`Decl::Bind` multi-target, `Decl::Method` receiver &
//! local mangling, `StructField::Import`) for [`crate::unit_link`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefId, DefKind, ImportTarget, PublicLookup, ResolvedWorkspace, UnitId, UnitResolution,
    extract_all_imports_from_ast, load_embedded_prelude,
};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Param, StructField};

use crate::agent_handles::unwrap_annotated;
use crate::unit_link_map::AppliedRun;
use crate::unit_link_ufcs::{LinkCtx, resolve_mangled_target};
use crate::workspace_fs::{find_ident_offset, push_valid_edit};
use crate::workspace_loader::{LoadedUnit, LoadedWorkspace};

/// Registry of cross-unit merged overload sets requiring thin forwarding shims.
#[derive(Default)]
pub(crate) struct OverloadShimRegistry {
    by_key: BTreeMap<Vec<DefId>, String>,
    groups: Vec<(String, Vec<DefId>)>,
}

impl OverloadShimRegistry {
    /// Registers or reuses a collision-free overload group name for mixed candidates.
    pub(crate) fn intern(
        &mut self,
        orig_name: &str,
        candidates: &[DefId],
        used_names: &mut BTreeSet<String>,
    ) -> String {
        let mut key: Vec<DefId> = candidates.to_vec();
        key.sort_by_key(|d| d.0);
        key.dedup();
        if let Some(existing) = self.by_key.get(&key) {
            return existing.clone();
        }
        let mut idx = self.groups.len();
        let shim = loop {
            let cand = format!("__zed_ov{idx}_{orig_name}");
            if used_names.insert(cand.clone()) {
                break cand;
            }
            idx += 1;
        };
        self.by_key.insert(key.clone(), shim.clone());
        self.groups.push((shim.clone(), key));
        shim
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Emits forwarding overload declarations for all registered mixed overload sets.
    pub(crate) fn emit_shims(
        &self,
        ws: &LoadedWorkspace,
        resolved: &ResolvedWorkspace,
        mangled: &BTreeMap<DefId, String>,
        unit_rewrites: &BTreeMap<UnitId, (String, Vec<AppliedRun>)>,
    ) -> String {
        if self.groups.is_empty() {
            return String::new();
        }
        let mut out = String::new();
        for (shim_name, cands) in &self.groups {
            for &def_id in cands {
                for line in emit_one_shim(shim_name, def_id, ws, resolved, mangled, unit_rewrites) {
                    let _ = writeln!(out, "{line}");
                }
            }
        }
        out
    }
}

pub(crate) fn emit_one_shim(
    shim_name: &str,
    def_id: DefId,
    ws: &LoadedWorkspace,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    unit_rewrites: &BTreeMap<UnitId, (String, Vec<AppliedRun>)>,
) -> Vec<String> {
    let Some(info) = resolved.defs.get(def_id) else {
        return Vec::new();
    };
    let raw_name = ws.interner.resolve_or_empty(info.name);
    let target = mangled.get(&def_id).map_or(raw_name, String::as_str);
    if matches!(info.kind, DefKind::Prelude { is_func: true }) {
        return emit_prelude_shims(shim_name, raw_name, target);
    }
    let Some(unit) = ws.units.get(info.unit.index()) else {
        return Vec::new();
    };
    let Some(unit_res) = resolved.units.get(info.unit) else {
        return Vec::new();
    };
    let Some(decl_id) = find_decl_for_def(unit, unit_res, def_id) else {
        return Vec::new();
    };
    let Some((rewritten, runs)) = unit_rewrites.get(&info.unit) else {
        return Vec::new();
    };
    let arena = &unit.parsed.arena;
    let line = match arena.decl(decl_id) {
        Some(Decl::Function { params, ret_ty, .. }) => {
            let p_str = format_rewritten_params(params, rewritten, runs, &ws.interner);
            let r_str = format_rewritten_ret_ty(arena, *ret_ty, rewritten, runs);
            let args = forward_param_names(params, &ws.interner);
            Some(format!("{shim_name}({p_str}){r_str} = {target}({args});"))
        }
        Some(Decl::Method {
            receiver,
            params,
            ret_ty,
            ..
        }) => {
            let recv_raw = ws.interner.resolve_or_empty(*receiver);
            let recv_ty = slice_method_receiver(arena, decl_id, recv_raw, rewritten, runs)
                .unwrap_or_else(|| recv_raw.to_owned());
            let rest_p = format_rewritten_params(params, rewritten, runs, &ws.interner);
            let full_p = if rest_p.is_empty() {
                format!("__zed_recv: {recv_ty}")
            } else {
                format!("__zed_recv: {recv_ty}, {rest_p}")
            };
            let r_str = format_rewritten_ret_ty(arena, *ret_ty, rewritten, runs);
            let args = forward_param_names(params, &ws.interner);
            Some(format!(
                "{shim_name}({full_p}){r_str} = __zed_recv.{target}({args});"
            ))
        }
        _ => None,
    };
    line.into_iter().collect()
}

fn format_rewritten_ret_ty(
    arena: &AstArena,
    ret_ty: Option<zed_syntax::ast::TypeId>,
    rewritten: &str,
    runs: &[AppliedRun],
) -> String {
    ret_ty
        .and_then(|tid| arena.type_span(tid))
        .and_then(|sp| slice_mapped(rewritten, runs, sp))
        .map_or_else(String::new, |s| format!(" -> {s}"))
}

fn find_decl_for_def(
    unit: &LoadedUnit,
    unit_res: &UnitResolution,
    def_id: DefId,
) -> Option<DeclId> {
    for &raw_id in &unit.parsed.top_decls {
        let id = unwrap_annotated(&unit.parsed.arena, raw_id);
        if unit_res.decl_def(id) == Some(def_id) || unit_res.decl_all_defs(id).contains(&def_id) {
            return Some(id);
        }
    }
    None
}

pub(crate) fn format_rewritten_params(
    params: &[Param],
    rewritten: &str,
    runs: &[AppliedRun],
    interner: &Interner,
) -> String {
    params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            slice_mapped(rewritten, runs, p.span).unwrap_or_else(|| {
                let nm = interner.resolve_or_empty(p.name);
                if nm.is_empty() {
                    format!("__p{i}")
                } else {
                    nm.to_owned()
                }
            })
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn forward_param_names(params: &[Param], interner: &Interner) -> String {
    params
        .iter()
        .map(|p| interner.resolve_or_empty(p.name))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(crate) fn slice_mapped(rewritten: &str, runs: &[AppliedRun], span: Span) -> Option<String> {
    if span.is_synthetic() {
        return None;
    }
    let s = map_orig_to_out(runs, span.start.as_usize(), false)?;
    let e = map_orig_to_out(runs, span.end.as_usize(), true)?;
    (s <= e)
        .then(|| rewritten.get(s..e).map(|txt| txt.trim().to_owned()))
        .flatten()
}

pub(crate) fn map_orig_to_out(runs: &[AppliedRun], pos: usize, is_end: bool) -> Option<usize> {
    for &(orig_s, orig_e, out_s, out_e, is_edit) in runs {
        if !is_end && pos >= orig_s && pos < orig_e {
            return Some(if is_edit {
                out_s
            } else {
                out_s + (pos - orig_s)
            });
        }
        if is_end && pos > orig_s && pos <= orig_e {
            return Some(if is_edit {
                out_e
            } else {
                out_s + (pos - orig_s)
            });
        }
    }
    None
}

pub(crate) fn slice_method_receiver(
    arena: &AstArena,
    decl_id: DeclId,
    orig_recv: &str,
    rewritten: &str,
    runs: &[AppliedRun],
) -> Option<String> {
    let sp = arena.decl_span(decl_id)?;
    let header = slice_mapped(rewritten, runs, sp)?;
    let dot = header.find('.')?;
    let prefix = header[..dot].trim();
    let recv = prefix.strip_prefix("local ").unwrap_or(prefix).trim();
    Some(if recv.is_empty() { orig_recv } else { recv }.to_owned())
}

pub(crate) fn emit_prelude_shims(shim_name: &str, raw_name: &str, target: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    let mut out = Vec::new();
    for unit in &loaded.units {
        for &raw_id in &unit.parsed.top_decls {
            let id = unwrap_annotated(&unit.parsed.arena, raw_id);
            if let Some(Decl::Function {
                local: false,
                name,
                params,
                ret_ty,
                ..
            }) = unit.parsed.arena.decl(id)
                && interner.resolve_or_empty(*name) == raw_name
            {
                let p_str = format_source_params(params, &unit.source, &interner);
                let r_str = ret_ty
                    .and_then(|tid| unit.parsed.arena.type_span(tid))
                    .and_then(|rsp| unit.source.get(rsp.start.as_usize()..rsp.end.as_usize()))
                    .map_or_else(String::new, |s| format!(" -> {}", s.trim()));
                let args = forward_param_names(params, &interner);
                out.push(format!("{shim_name}({p_str}){r_str} = {target}({args});"));
            }
        }
    }
    out
}

pub(crate) fn format_source_params(params: &[Param], source: &str, interner: &Interner) -> String {
    params
        .iter()
        .map(|p| {
            (!p.span.is_synthetic())
                .then(|| source.get(p.span.start.as_usize()..p.span.end.as_usize()))
                .flatten()
                .map_or_else(|| interner.resolve_or_empty(p.name), str::trim)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Rewrites every named target of a top-level `Decl::Bind` (`a, b = ...` / `_, b = ...`)
/// in a non-entry unit to its mangled name, stripping any leading `local ` keyword.
pub(crate) fn collect_bind_rename_edits(
    decls: (DeclId, DeclId),
    targets: &[BindTarget],
    unit: &LoadedUnit,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let (inner, raw_id) = decls;
    let (source, arena) = (&unit.source, &unit.parsed.arena);
    let Some(span) = arena.decl_span(inner) else {
        return;
    };
    let (s, e) = (span.start.as_usize(), span.end.as_usize());
    let Some(slice) = source.get(s..e) else {
        return;
    };
    let lhs = &slice[..slice.find('=').unwrap_or(slice.len())];
    let all_defs = unit_res.decl_all_defs(inner);
    let fallback_def = unit_res
        .decl_def(inner)
        .or_else(|| unit_res.decl_def(raw_id));
    let (mut def_cursor, mut text_cursor) = (0usize, 0usize);
    if let Some(after_local) = lhs.strip_prefix("local")
        && after_local.starts_with(char::is_whitespace)
    {
        let ws = after_local.len() - after_local.trim_start().len();
        push_valid_edit(source, s, s + 5 + ws, String::new(), edits);
        text_cursor = 5 + ws;
    }
    for target in targets {
        let BindTarget::Name(sym) = *target else {
            if let Some(rel) = find_ident_offset(&lhs[text_cursor..], "_") {
                text_cursor += rel + 1;
            }
            continue;
        };
        let def_id = all_defs
            .get(def_cursor)
            .copied()
            .inspect(|_| def_cursor += 1)
            .or(fallback_def);
        let orig = ctx.interner.resolve_or_empty(sym);
        let Some(rel) = find_ident_offset(&lhs[text_cursor..], orig) else {
            continue;
        };
        let start = s + text_cursor + rel;
        text_cursor += rel + orig.len();
        if let Some(new_name) = def_id.and_then(|d| ctx.mangled.get(&d)) {
            push_valid_edit(source, start, start + orig.len(), new_name.clone(), edits);
        }
    }
}

/// Rewrites `Decl::Method` receiver type names (in ALL units) and `local` method
/// names (in non-entry units) to their mangled targets.
pub(crate) fn collect_method_header_edit(
    unit: &LoadedUnit,
    decls: (DeclId, DeclId),
    flags: (bool, bool),
    sig: (SymId, SymId),
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let (inner, _) = decls;
    let (is_entry, local) = flags;
    let (receiver, name) = sig;
    let recv_def = resolve_method_receiver_def(unit, unit_res, receiver, ctx);
    let recv_mangled = recv_def.and_then(|d| ctx.mangled.get(&d));
    let meth_mangled = if is_entry {
        None
    } else {
        unit_res.decl_def(inner).and_then(|d| ctx.mangled.get(&d))
    };
    if recv_mangled.is_none() && meth_mangled.is_none() {
        return;
    }
    let Some(span) = unit.parsed.arena.decl_span(inner) else {
        return;
    };
    let (s, e) = (span.start.as_usize(), span.end.as_usize());
    let orig_recv = ctx.interner.resolve_or_empty(receiver);
    let orig_meth = ctx.interner.resolve_or_empty(name);
    let Some(end) = unit
        .source
        .get(s..e)
        .and_then(|slice| find_method_header_end(slice, orig_recv, orig_meth))
        .map(|rel| s + rel)
    else {
        return;
    };
    let new_recv = recv_mangled.map_or(orig_recv, String::as_str);
    let new_meth = meth_mangled.map_or(orig_meth, String::as_str);
    let prefix = if local && is_entry { "local " } else { "" };
    push_valid_edit(
        &unit.source,
        s,
        end,
        format!("{prefix}{new_recv}.{new_meth}"),
        edits,
    );
}

pub(crate) fn find_method_header_end(
    slice: &str,
    orig_recv: &str,
    orig_meth: &str,
) -> Option<usize> {
    let r_rel = find_ident_offset(slice, orig_recv)?;
    let after_r = r_rel + orig_recv.len();
    let dot_rel = slice[after_r..].find('.')?;
    let after_dot = after_r + dot_rel + 1;
    let m_rel = find_ident_offset(&slice[after_dot..], orig_meth)?;
    Some(after_dot + m_rel + orig_meth.len())
}

fn resolve_method_receiver_def(
    unit: &LoadedUnit,
    unit_res: &UnitResolution,
    receiver: SymId,
    ctx: &LinkCtx<'_>,
) -> Option<DefId> {
    if let Some(scope) = ctx.resolved.scopes.get(unit_res.root_scope) {
        for &def_id in &scope.defs {
            if let Some(info) = ctx.resolved.defs.get(def_id)
                && info.name == receiver
                && matches!(info.kind, DefKind::Struct | DefKind::Type)
            {
                return Some(def_id);
            }
        }
    }
    for spec in extract_all_imports_from_ast(&unit.parsed.arena, &unit.parsed.top_decls) {
        if let ImportTarget::Selective(items) = spec.target {
            for item in items {
                if item.local_name == receiver
                    && let Some(target_uid) = ctx.graph.lookup_path(&spec.path)
                    && let Some(target_res) = ctx.resolved.units.get(target_uid)
                    && let PublicLookup::Found(def_id) =
                        target_res.exports.lookup_public_type(item.original)
                {
                    return Some(def_id);
                }
            }
        }
    }
    for &def_id in ctx.mangled.keys() {
        if let Some(info) = ctx.resolved.defs.get(def_id)
            && info.name == receiver
            && matches!(info.kind, DefKind::Prelude { is_func: false })
        {
            return Some(def_id);
        }
    }
    None
}

/// Rewrites `StructField::Import` paths (`struct Sub { import Base }`) in ANY unit
/// whenever the embedded base struct resolves to a mangled definition.
pub(crate) fn collect_struct_import_edits(
    inner: DeclId,
    fields: &[StructField],
    source: &str,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for (idx, field) in fields.iter().enumerate() {
        let StructField::Import { args, span, .. } = field else {
            continue;
        };
        let Some(target) = unit_res
            .struct_import_resolution(inner, idx)
            .and_then(|res| resolve_mangled_target(res, ctx.resolved, ctx.mangled))
        else {
            continue;
        };
        if let Some((path_start, path_end)) =
            find_struct_import_span(source, *span, !args.is_empty())
        {
            push_valid_edit(source, path_start, path_end, target, edits);
        }
    }
}

pub(crate) fn find_struct_import_span(
    source: &str,
    span: Span,
    has_args: bool,
) -> Option<(usize, usize)> {
    let (s, e) = (span.start.as_usize(), span.end.as_usize());
    let slice = source.get(s..e)?;
    let after_kw = slice.strip_prefix("import")?;
    let ws = after_kw.len() - after_kw.trim_start().len();
    let path_start = s + 6 + ws;
    let path_end = if has_args && let Some(paren_rel) = slice[6 + ws..].find('(') {
        path_start + paren_rel
    } else {
        e
    };
    Some((path_start, path_end))
}

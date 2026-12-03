//! Cross-unit overload shim synthesis and declaration-level linker edits.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use zed_hash::FastHashMap;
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

type UnitDeclIndex = FastHashMap<UnitId, FastHashMap<DefId, DeclId>>;
type RewriteMap = BTreeMap<UnitId, (String, Vec<AppliedRun>)>;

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
        let shim = (self.groups.len()..)
            .map(|idx| format!("__zed_ov{idx}_{orig_name}"))
            .find(|c| used_names.insert(c.clone()))
            .unwrap_or_default();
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
        unit_rewrites: &RewriteMap,
    ) -> String {
        let (mut out, mut idx, ctx) = (
            String::new(),
            UnitDeclIndex::default(),
            (ws, resolved, mangled, unit_rewrites),
        );
        for (name, cands) in &self.groups {
            for &d in cands {
                for line in emit_one_shim_indexed(name, d, ctx, &mut idx).unwrap_or_default() {
                    let _ = writeln!(out, "{line}");
                }
            }
        }
        out
    }
}

#[cfg(test)]
pub(crate) fn emit_one_shim(
    shim_name: &str,
    def_id: DefId,
    ws: &LoadedWorkspace,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    unit_rewrites: &RewriteMap,
) -> Vec<String> {
    emit_one_shim_indexed(
        shim_name,
        def_id,
        (ws, resolved, mangled, unit_rewrites),
        &mut UnitDeclIndex::default(),
    )
    .unwrap_or_default()
}

fn emit_one_shim_indexed(
    shim_name: &str,
    def_id: DefId,
    (ws, resolved, mangled, unit_rewrites): (
        &LoadedWorkspace,
        &ResolvedWorkspace,
        &BTreeMap<DefId, String>,
        &RewriteMap,
    ),
    decl_idx: &mut UnitDeclIndex,
) -> Option<Vec<String>> {
    let info = resolved.defs.get(def_id)?;
    let raw_name = ws.interner.resolve_or_empty(info.name);
    let target = mangled.get(&def_id).map_or(raw_name, String::as_str);
    if matches!(info.kind, DefKind::Prelude { is_func: true }) {
        return Some(emit_prelude_shims(shim_name, raw_name, target));
    }
    let (unit, unit_res) = ws
        .units
        .get(info.unit.index())
        .zip(resolved.units.get(info.unit))?;
    let decl_id = decl_idx
        .entry(info.unit)
        .or_insert_with(|| {
            let mut m = FastHashMap::default();
            for &raw_id in &unit.parsed.top_decls {
                let id = unwrap_annotated(&unit.parsed.arena, raw_id);
                let defs = unit_res
                    .decl_def(id)
                    .into_iter()
                    .chain(unit_res.decl_all_defs(id).iter().copied());
                m.extend(defs.map(|d| (d, id)));
            }
            m
        })
        .get(&def_id)
        .copied()?;
    let (rewritten, runs) = unit_rewrites.get(&info.unit)?;
    let arena = &unit.parsed.arena;
    let (params, ret_ty, recv_opt) = match arena.decl(decl_id)? {
        Decl::Function { params, ret_ty, .. } => (params, *ret_ty, None),
        Decl::Method {
            receiver,
            params,
            ret_ty,
            ..
        } => (params, *ret_ty, Some(*receiver)),
        _ => return None,
    };
    let rest_p = format_rewritten_params(params, rewritten, runs, &ws.interner);
    let r_str = ret_ty
        .and_then(|t| arena.type_span(t))
        .and_then(|sp| slice_mapped(rewritten, runs, sp))
        .map_or_else(String::new, |s| format!(" -> {s}"));
    let args = forward_param_names(params, &ws.interner);
    let line = if let Some(receiver) = recv_opt {
        let rr = ws.interner.resolve_or_empty(receiver);
        let rt = slice_method_receiver(arena, decl_id, rr, rewritten, runs)
            .unwrap_or_else(|| rr.to_owned());
        let sep = if rest_p.is_empty() { "" } else { ", " };
        format!("{shim_name}(__zed_recv: {rt}{sep}{rest_p}){r_str} = __zed_recv.{target}({args});")
    } else {
        format!("{shim_name}({rest_p}){r_str} = {target}({args});")
    };
    Some(vec![line])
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
    let s = (!span.is_synthetic())
        .then(|| map_orig_to_out(runs, span.start.as_usize(), false))
        .flatten()?;
    let e = map_orig_to_out(runs, span.end.as_usize(), true)?;
    rewritten.get(s..e).map(|txt| txt.trim().to_owned())
}

pub(crate) fn map_orig_to_out(runs: &[AppliedRun], pos: usize, is_end: bool) -> Option<usize> {
    let idx = runs.partition_point(|r| if is_end { r.1 < pos } else { r.1 <= pos });
    let &(os, oe, out_s, out_e, is_edit) = runs.get(idx)?;
    if !is_end && pos >= os && pos < oe {
        Some(if is_edit { out_s } else { out_s + (pos - os) })
    } else if is_end && pos > os && pos <= oe {
        Some(if is_edit { out_e } else { out_s + (pos - os) })
    } else {
        None
    }
}

pub(crate) fn slice_method_receiver(
    arena: &AstArena,
    decl_id: DeclId,
    orig_recv: &str,
    rewritten: &str,
    runs: &[AppliedRun],
) -> Option<String> {
    let header = slice_mapped(rewritten, runs, arena.decl_span(decl_id)?)?;
    let prefix = header[..header.find('.')?].trim();
    let recv = prefix.strip_prefix("local ").unwrap_or(prefix).trim();
    Some(if recv.is_empty() { orig_recv } else { recv }.to_owned())
}

pub(crate) fn emit_prelude_shims(shim_name: &str, raw_name: &str, target: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    let mut out = Vec::new();
    for unit in &loaded.units {
        let arena = &unit.parsed.arena;
        for &raw_id in &unit.parsed.top_decls {
            let id = unwrap_annotated(arena, raw_id);
            if let Some(Decl::Function {
                local: false,
                name,
                params,
                ret_ty,
                ..
            }) = arena.decl(id)
                && interner.resolve_or_empty(*name) == raw_name
            {
                let p_str = format_source_params(params, &unit.source, &interner);
                let r_str = ret_ty
                    .and_then(|t| arena.type_span(t))
                    .and_then(|sp| unit.source.get(sp.start.as_usize()..sp.end.as_usize()))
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

pub(crate) fn collect_bind_rename_edits(
    (inner, raw_id): (DeclId, DeclId),
    targets: &[BindTarget],
    unit: &LoadedUnit,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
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
    if let Some(after) = lhs
        .strip_prefix("local")
        .filter(|a| a.starts_with(char::is_whitespace))
    {
        text_cursor = 5 + (after.len() - after.trim_start().len());
        push_valid_edit(source, s, s + text_cursor, String::new(), edits);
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

/// Per-unit `O(1)` receiver-type lookup cache for `Decl::Method` header linking.
#[derive(Default)]
pub(crate) struct MethodRecvCache {
    by_unit: FastHashMap<UnitId, FastHashMap<SymId, DefId>>,
    prelude_types: Option<FastHashMap<SymId, DefId>>,
}

impl MethodRecvCache {
    fn resolve(
        &mut self,
        unit: &LoadedUnit,
        unit_res: &UnitResolution,
        receiver: SymId,
        ctx: &LinkCtx<'_>,
    ) -> Option<DefId> {
        let map = self.by_unit.entry(unit.id).or_insert_with(|| {
            let mut m = FastHashMap::default();
            for spec in extract_all_imports_from_ast(&unit.parsed.arena, &unit.parsed.top_decls) {
                if let ImportTarget::Selective(items) = spec.target
                    && let Some(uid) = ctx.graph.lookup_path(&spec.path)
                    && let Some(tres) = ctx.resolved.units.get(uid)
                {
                    for it in items {
                        if let PublicLookup::Found(d) = tres.exports.lookup_public_type(it.original)
                        {
                            m.insert(it.local_name, d);
                        }
                    }
                }
            }
            if let Some(scope) = ctx.resolved.scopes.get(unit_res.root_scope) {
                for &d in &scope.defs {
                    if let Some(i) = ctx.resolved.defs.get(d)
                        && matches!(i.kind, DefKind::Struct | DefKind::Type)
                    {
                        m.insert(i.name, d);
                    }
                }
            }
            m
        });
        if let Some(&d) = map.get(&receiver) {
            return Some(d);
        }
        self.prelude_types
            .get_or_insert_with(|| {
                ctx.mangled
                    .keys()
                    .filter_map(|&d| {
                        let info = ctx.resolved.defs.get(d)?;
                        matches!(info.kind, DefKind::Prelude { is_func: false })
                            .then_some((info.name, d))
                    })
                    .collect()
            })
            .get(&receiver)
            .copied()
    }
}

#[cfg(test)]
pub(crate) fn collect_method_header_edit(
    unit: &LoadedUnit,
    decls: (DeclId, DeclId),
    flags: (bool, bool),
    sig: (SymId, SymId),
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    collect_method_header_edit_cached(
        unit,
        decls,
        flags,
        sig,
        (unit_res, ctx),
        &mut MethodRecvCache::default(),
        edits,
    );
}

pub(crate) fn collect_method_header_edit_cached(
    unit: &LoadedUnit,
    (inner, _): (DeclId, DeclId),
    (is_entry, local): (bool, bool),
    (receiver, name): (SymId, SymId),
    (unit_res, ctx): (&UnitResolution, &LinkCtx<'_>),
    recv_cache: &mut MethodRecvCache,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let (recv_m, meth_m) = (
        recv_cache
            .resolve(unit, unit_res, receiver, ctx)
            .and_then(|d| ctx.mangled.get(&d)),
        (!is_entry)
            .then(|| unit_res.decl_def(inner).and_then(|d| ctx.mangled.get(&d)))
            .flatten(),
    );
    let Some(span) = (recv_m.is_some() || meth_m.is_some())
        .then(|| unit.parsed.arena.decl_span(inner))
        .flatten()
    else {
        return;
    };
    let (s, e) = (span.start.as_usize(), span.end.as_usize());
    let (or, om) = (
        ctx.interner.resolve_or_empty(receiver),
        ctx.interner.resolve_or_empty(name),
    );
    if let Some(end) = unit
        .source
        .get(s..e)
        .and_then(|sl| find_method_header_end(sl, or, om))
        .map(|r| s + r)
    {
        let (nr, nm) = (
            recv_m.map_or(or, String::as_str),
            meth_m.map_or(om, String::as_str),
        );
        let prefix = if local && is_entry { "local " } else { "" };
        push_valid_edit(&unit.source, s, end, format!("{prefix}{nr}.{nm}"), edits);
    }
}

pub(crate) fn find_method_header_end(
    slice: &str,
    orig_recv: &str,
    orig_meth: &str,
) -> Option<usize> {
    let after_r = find_ident_offset(slice, orig_recv)? + orig_recv.len();
    let after_dot = after_r + slice[after_r..].find('.')? + 1;
    Some(after_dot + find_ident_offset(&slice[after_dot..], orig_meth)? + orig_meth.len())
}

pub(crate) fn collect_struct_import_edits(
    inner: DeclId,
    fields: &[StructField],
    source: &str,
    unit_res: &UnitResolution,
    ctx: &LinkCtx<'_>,
    edits: &mut Vec<(usize, usize, String)>,
) {
    for (idx, field) in fields.iter().enumerate() {
        if let StructField::Import { args, span, .. } = field
            && let Some(target) = unit_res
                .struct_import_resolution(inner, idx)
                .and_then(|res| resolve_mangled_target(res, ctx.resolved, ctx.mangled))
            && let Some((ps, pe)) = find_struct_import_span(source, *span, !args.is_empty())
        {
            push_valid_edit(source, ps, pe, target, edits);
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
    let path_start = s + 6 + (after_kw.len() - after_kw.trim_start().len());
    let path_end = has_args
        .then(|| slice[path_start - s..].find('(').map(|r| path_start + r))
        .flatten()
        .unwrap_or(e);
    Some((path_start, path_end))
}

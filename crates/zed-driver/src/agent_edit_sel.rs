//! Workspace selected-call remapping and overload-shim unwrapping shared by
//! package-local semantic editing ([`crate::agent_edit_ws`]) and sibling
//! propagation ([`crate::agent_edit_sib`]).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_resolve::{
    DefId, DefKind, Resolution, ResolvedUnit, ResolvedWorkspace, UnitId, UnitResolution,
};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, PatId, TypeId};

use crate::DriverError;
use crate::agent_edit_verify::{
    expr_ident_span_exact, last_path_ident_span, map_orig_span, pat_last_matches, type_last_matches,
};
use crate::agent_handles::unwrap_annotated;
use crate::pipeline::CompiledUnit;
use crate::unit_link_map::{AppliedRun, LinkedSpanMap};
use crate::workspace_loader::{LoadedUnit, PackageConfig, load_workspace_with_overlays_opts};

/// Exact originating source identity `(file, start, end)` of a user-unit definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OrigDefSpan {
    pub(crate) file: FileId,
    pub(crate) start: usize,
    pub(crate) end: usize,
}

/// Returns `true` when `a` and `b` lie in the same unit file and either span
/// equals or encloses the other (handling `@annotated` declaration wrappers).
pub(crate) fn spans_match_orig(a: OrigDefSpan, b: OrigDefSpan) -> bool {
    a.file == b.file
        && ((a.start <= b.start && b.end <= a.end) || (b.start <= a.start && a.end <= b.end))
}

/// Builds a map from each `Expr::Call`'s `callee` [`ExprId`] to the enclosing
/// call expression's original `(start, end)` byte span in `O(E)`.
pub(crate) fn build_callee_call_spans(arena: &AstArena) -> BTreeMap<ExprId, (usize, usize)> {
    let mut out = BTreeMap::new();
    for idx in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(idx);
        if let Some(Expr::Call { callee, .. }) = arena.expr(eid)
            && let Some(sp) = arena.expr_span(eid)
            && !sp.is_synthetic()
        {
            out.insert(*callee, (sp.start.as_usize(), sp.end.as_usize()));
        }
    }
    out
}

/// Maps every call expression in `call_file_id` selected by the workspace
/// typechecker to its underlying originating user definition span (unwrapping
/// `__zed_ov*` forwarding shims, and storing `None` for prelude/builtin callees).
pub(crate) fn build_orig_selected_map(
    compiled: Option<&CompiledUnit>,
    span_map: Option<&LinkedSpanMap>,
    call_file_id: FileId,
) -> BTreeMap<(usize, usize), Option<OrigDefSpan>> {
    let mut out = BTreeMap::new();
    let (Some(unit), Some(map)) = (compiled, span_map) else {
        return out;
    };
    let shim_forward = build_shim_forward_map(unit);
    let arena = &unit.staged.parsed.arena;
    for (eid_raw, &raw_def_id) in unit.staged.typed.selected_calls.iter() {
        let Some(call_sp) = arena.expr_span(ExprId(eid_raw)) else {
            continue;
        };
        let Some(mapped_call) = map.remap_linked_span(call_sp) else {
            continue;
        };
        if mapped_call.file != call_file_id {
            continue;
        }
        let mut def_id = raw_def_id;
        for _ in 0..4 {
            let Some(&next) = shim_forward.get(&def_id) else {
                break;
            };
            if next == def_id {
                break;
            }
            def_id = next;
        }
        let orig_def = unit
            .staged
            .resolved
            .def(def_id)
            .and_then(|info| map.remap_linked_span(info.span))
            .map(|sp| OrigDefSpan {
                file: sp.file,
                start: sp.start.as_usize(),
                end: sp.end.as_usize(),
            });
        out.insert(
            (mapped_call.start.as_usize(), mapped_call.end.as_usize()),
            orig_def,
        );
    }
    out
}

/// Projects workspace-typechecked `selected_calls` for `entry_fid` onto
/// `local_resolved` `DefId`s (`Some(local_def)` for calls targeting a definition
/// in `entry_fid`, or `None` for calls proven to target an external/prelude def).
pub(crate) fn build_ws_local_selected_map(
    compiled: Option<&CompiledUnit>,
    span_map: Option<&LinkedSpanMap>,
    entry_fid: FileId,
    local_resolved: &ResolvedUnit,
) -> BTreeMap<(usize, usize), Option<DefId>> {
    let orig_map = build_orig_selected_map(compiled, span_map, entry_fid);
    if orig_map.is_empty() {
        return BTreeMap::new();
    }
    let mut top_spans: Vec<(usize, usize, DefId)> = Vec::new();
    for (def_id, info) in local_resolved.defs.iter_enumerated() {
        if info.span.is_synthetic() || !info.is_top {
            continue;
        }
        top_spans.push((info.span.start.as_usize(), info.span.end.as_usize(), def_id));
    }
    top_spans.sort_unstable();

    let mut out = BTreeMap::new();
    for (call_span, orig_def_opt) in orig_map {
        let mapped = orig_def_opt.and_then(|orig| {
            (orig.file == entry_fid)
                .then(|| find_matching_top_def(&top_spans, orig.start, orig.end))
                .flatten()
        });
        out.insert(call_span, mapped);
    }
    out
}

fn find_matching_top_def(
    top_spans: &[(usize, usize, DefId)],
    orig_s: usize,
    orig_e: usize,
) -> Option<DefId> {
    let idx = top_spans.partition_point(|&(s, _, _)| s <= orig_s);
    let lo = idx.saturating_sub(2);
    let hi = (idx + 2).min(top_spans.len());
    for &(ds, de, def_id) in &top_spans[lo..hi] {
        if (ds <= orig_s && orig_e <= de) || (orig_s <= ds && de <= orig_e) {
            return Some(def_id);
        }
    }
    None
}

fn build_shim_forward_map(unit: &CompiledUnit) -> BTreeMap<DefId, DefId> {
    let mut out = BTreeMap::new();
    let arena = &unit.staged.parsed.arena;
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    for &raw_id in &unit.staged.parsed.top_decls {
        let id = unwrap_annotated(arena, raw_id);
        let Some(def_id) = resolved.decl_def(id) else {
            continue;
        };
        let Some(info) = resolved.def(def_id) else {
            continue;
        };
        if !unit
            .interner
            .resolve_or_empty(info.name)
            .starts_with("__zed_ov")
        {
            continue;
        }
        if let Some(Decl::Function { body, .. }) = arena.decl(id)
            && let Some(t) = typed.selected_call(*body)
        {
            out.insert(def_id, t);
        }
    }
    out
}

pub(crate) struct SibCaptureCheck<'a> {
    pub(crate) sib: &'a Path,
    pub(crate) target_dotted: &'a str,
    pub(crate) old: &'a str,
    pub(crate) new: &'a str,
    pub(crate) rewritten: &'a str,
    pub(crate) edits: &'a [(usize, usize, String)],
    pub(crate) runs: &'a [AppliedRun],
}

struct SibVerifyCtx<'a> {
    chk: &'a SibCaptureCheck<'a>,
    sib_u: &'a LoadedUnit,
    sib_ures: &'a UnitResolution,
    resolved: &'a ResolvedWorkspace,
    interner: &'a Interner,
    new_targets: &'a BTreeSet<DefId>,
    sites: &'a BTreeSet<(usize, usize)>,
}

/// Verifies both forward capture (renamed sites stay bound to `target_dotted`)
/// and reverse capture (pre-existing `chk.new` expr/type/pat references in the
/// sibling are not hijacked by the newly renamed symbol).
pub(crate) fn verify_sibling_rename_capture(
    chk: &SibCaptureCheck<'_>,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<(), DriverError> {
    let mut check_ov = overlays.clone();
    check_ov.insert(chk.sib.to_path_buf(), chk.rewritten.to_owned());
    let ws =
        load_workspace_with_overlays_opts(chk.sib, &PackageConfig::default(), &check_ov, false)?;
    let sib_u = &ws.units[ws.entry_unit.index()];
    let (Some(resolved), Some(target_u), Some(sib_ures)) = (
        ws.resolved.as_ref(),
        ws.units.iter().find(|u| u.dotted == chk.target_dotted),
        ws.resolved.as_ref().and_then(|r| r.units.get(sib_u.id)),
    ) else {
        return Ok(());
    };
    let new_targets = find_exported_unit_defs(resolved, &ws.interner, target_u.id, chk.new);
    let mut sites = BTreeSet::new();
    for (s, e, _) in chk.edits {
        let (ns, ne) = map_orig_span(chk.runs, *s, *e);
        let site = if s == e {
            (ne.saturating_sub(chk.new.len()), ne)
        } else {
            (ns, ne)
        };
        sites.insert(site);
    }
    let vctx = SibVerifyCtx {
        chk,
        sib_u,
        sib_ures,
        resolved,
        interner: &ws.interner,
        new_targets: &new_targets,
        sites: &sites,
    };
    check_sibling_expr_capture(&vctx)?;
    check_sibling_type_pat_capture(&vctx)
}

fn check_sibling_expr_capture(vctx: &SibVerifyCtx<'_>) -> Result<(), DriverError> {
    let arena = &vctx.sib_u.parsed.arena;
    for idx in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(idx);
        let Some(res) = vctx.sib_ures.expr_resolution(eid) else {
            continue;
        };
        let Some(site) =
            expr_ident_span_exact(vctx.chk.rewritten, arena, eid, vctx.interner, vctx.chk.new)
        else {
            continue;
        };
        if vctx.sites.contains(&site) {
            if !ws_res_matches(res, vctx.resolved, vctx.new_targets) {
                return Err(DriverError::Runtime(format!(
                    "rename `{}` -> `{}` would be captured in `{}`",
                    vctx.chk.old,
                    vctx.chk.new,
                    vctx.chk.sib.display()
                )));
            }
        } else {
            let is_field_ufcs = matches!(
                arena.expr(eid),
                Some(Expr::Field { .. } | Expr::SafeField { .. })
            );
            if is_field_ufcs && !matches!(res, Resolution::Single(_)) {
                continue;
            }
            if ws_res_matches(res, vctx.resolved, vctx.new_targets) {
                return Err(DriverError::Runtime(format!(
                    "rename `{}` -> `{}` would capture an existing reference to `{}` in `{}`",
                    vctx.chk.old,
                    vctx.chk.new,
                    vctx.chk.new,
                    vctx.chk.sib.display()
                )));
            }
        }
    }
    Ok(())
}

fn check_sibling_type_pat_capture(vctx: &SibVerifyCtx<'_>) -> Result<(), DriverError> {
    let arena = &vctx.sib_u.parsed.arena;
    for idx in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        let tid = TypeId(idx);
        if let Some(res) = vctx.sib_ures.type_resolution(tid)
            && let Some(sp) = arena.type_span(tid)
            && type_last_matches(arena, tid, vctx.interner, vctx.chk.new)
            && let Some(site) = last_path_ident_span(
                vctx.chk.rewritten,
                sp.start.as_usize(),
                sp.end.as_usize(),
                vctx.chk.new,
            )
            && !vctx.sites.contains(&site)
            && ws_res_matches(res, vctx.resolved, vctx.new_targets)
        {
            return Err(DriverError::Runtime(format!(
                "rename `{}` -> `{}` would capture an existing type `{}` in `{}`",
                vctx.chk.old,
                vctx.chk.new,
                vctx.chk.new,
                vctx.chk.sib.display()
            )));
        }
    }
    for idx in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        let pid = PatId(idx);
        if let Some(res) = vctx.sib_ures.pat_resolution(pid)
            && let Some(sp) = arena.pat_span(pid)
            && pat_last_matches(arena, pid, vctx.interner, vctx.chk.new)
            && let Some(site) = last_path_ident_span(
                vctx.chk.rewritten,
                sp.start.as_usize(),
                sp.end.as_usize(),
                vctx.chk.new,
            )
            && !vctx.sites.contains(&site)
            && ws_res_matches(res, vctx.resolved, vctx.new_targets)
        {
            return Err(DriverError::Runtime(format!(
                "rename `{}` -> `{}` would capture an existing pattern `{}` in `{}`",
                vctx.chk.old,
                vctx.chk.new,
                vctx.chk.new,
                vctx.chk.sib.display()
            )));
        }
    }
    Ok(())
}

pub(crate) fn filter_targets_by_span(
    targets: &mut BTreeSet<DefId>,
    resolved: &ResolvedWorkspace,
    target_fid: FileId,
    ds: usize,
    de: usize,
) {
    let wanted = OrigDefSpan {
        file: target_fid,
        start: ds,
        end: de,
    };
    targets.retain(|&id| {
        resolved.defs.get(id).is_some_and(|info| {
            !info.span.is_synthetic()
                && spans_match_orig(
                    OrigDefSpan {
                        file: target_fid,
                        start: info.span.start.as_usize(),
                        end: info.span.end.as_usize(),
                    },
                    wanted,
                )
        })
    });
}

pub(crate) fn collect_target_spans(
    resolved: &ResolvedWorkspace,
    target_fid: FileId,
    targets: &BTreeSet<DefId>,
) -> Vec<OrigDefSpan> {
    targets
        .iter()
        .filter_map(|&id| {
            let info = resolved.defs.get(id)?;
            (!info.span.is_synthetic()).then_some(OrigDefSpan {
                file: target_fid,
                start: info.span.start.as_usize(),
                end: info.span.end.as_usize(),
            })
        })
        .collect()
}

pub(crate) fn find_exported_unit_defs(
    resolved: &ResolvedWorkspace,
    interner: &Interner,
    uid: UnitId,
    selector: &str,
) -> BTreeSet<DefId> {
    let mut out = BTreeSet::new();
    let method_parts = selector.split_once('.');
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.unit != uid || !info.is_top {
            continue;
        }
        let name = interner.resolve_or_empty(info.name);
        let matched = match (method_parts, info.kind) {
            (Some((rq, mq)), DefKind::Method { receiver }) => {
                interner.resolve_or_empty(receiver) == rq && name == mq
            }
            (Some(_), _) => false,
            (None, _) => name == selector,
        };
        if matched {
            out.insert(def_id);
        }
    }
    out
}

pub(crate) fn ws_res_matches(
    res: &Resolution,
    resolved: &ResolvedWorkspace,
    targets: &BTreeSet<DefId>,
) -> bool {
    match res {
        Resolution::Single(id) => targets.contains(id),
        Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. } => resolved
            .overloads
            .get(*os)
            .is_some_and(|s| s.candidates.iter().any(|c| targets.contains(c))),
        Resolution::UnitQual(_) | Resolution::Error => false,
    }
}

pub(crate) fn sibling_import_paths(sib: &Path) -> Result<Vec<Vec<String>>, DriverError> {
    let src = std::fs::read_to_string(sib).map_err(crate::io_err)?;
    let mut interner = Interner::new();
    let p = zed_syntax::parse_module(FileId(0), &src, &mut interner);
    let specs = zed_resolve::extract_all_imports_from_ast(&p.arena, &p.top_decls);
    Ok(specs
        .iter()
        .map(|s| {
            s.path
                .iter()
                .map(|&id| interner.resolve_or_empty(id).to_owned())
                .collect()
        })
        .collect())
}

pub(crate) fn is_nested_package_path(mut cur: Option<&Path>, canon_root: &Path) -> bool {
    while let Some(d) = cur.filter(|&d| d != canon_root) {
        if d.join("zed.manifest").is_file() {
            return true;
        }
        cur = d.parent();
    }
    false
}

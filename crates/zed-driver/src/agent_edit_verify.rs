//! Capture-safety and collision verification for semantic `--rename` edits.
//!
//! Runs in `O(n log n)` time: applies planned edits with tracked byte runs,
//! re-parses and re-resolves the rewritten unit, indexes resolved sites once,
//! and verifies:
//! 1. No top-level collision or duplicate definition involving `new`.
//! 2. Every renamed reference resolves to the renamed target definition(s).
//! 3. No pre-existing reference to `new` is newly captured by the renamed
//!    definition(s).

use std::collections::BTreeSet;

use zed_check::standard_prelude_with_collections;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolveError, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Expr, Pat, Type};
use zed_syntax::parse_module;

use crate::DriverError;
use crate::agent_query::resolution_matches_defs;
use crate::unit_link_map::{AppliedRun, apply_edits_tracked};
use crate::unit_link_ufcs::find_member_ident_span;
use crate::workspace_fs::find_ident_offset;

/// Metadata for one planned rename edit tracked through rewrite verification.
#[derive(Clone, Debug)]
pub(crate) struct RenameSite {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) is_def: bool,
    pub(crate) is_pun: bool,
}

/// Inputs for [`verify_rename_capture_safe`].
pub(crate) struct RenameVerifyInput<'a> {
    pub(crate) source: &'a str,
    pub(crate) orig_resolved: &'a ResolvedUnit,
    pub(crate) orig_interner: &'a Interner,
    pub(crate) targets: &'a BTreeSet<DefId>,
    pub(crate) old: &'a str,
    pub(crate) new: &'a str,
    pub(crate) edits: &'a [(usize, usize, String)],
    pub(crate) sites: &'a [RenameSite],
}

/// Checks scope-graph capture safety (`O(depth)` without re-parsing) and
/// post-rewrite reference preservation for a planned `old -> new` rename.
pub(crate) fn verify_rename_capture_safe(input: &RenameVerifyInput<'_>) -> Result<(), DriverError> {
    crate::agent_edit_member::check_scope_graph_capture_avoiding(
        input.orig_resolved,
        input.orig_interner,
        input.targets,
        input.sites,
        input.old,
        input.new,
    )?;

    let (rewritten, _, runs) = apply_edits_tracked(input.source, input.edits.to_vec(), &[]);
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &rewritten, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    check_post_rename_dup_errors(&resolved, &interner, input.old, input.new)?;

    let mapped_defs: Vec<(usize, usize)> = input
        .sites
        .iter()
        .filter(|s| s.is_def)
        .map(|s| {
            let (ns, ne) = map_orig_span(&runs, s.start, s.end);
            if s.is_pun {
                (ne.saturating_sub(input.new.len()), ne)
            } else {
                (ns, ne)
            }
        })
        .collect();
    let new_targets = locate_renamed_defs(&resolved, &interner, input.new, &mapped_defs);
    if new_targets.is_empty() {
        return Err(DriverError::Runtime(format!(
            "rename `{}` -> `{}` failed to preserve definition `{}`",
            input.old, input.new, input.new
        )));
    }

    let site_index =
        index_named_resolutions(&rewritten, &parsed.arena, &resolved, &interner, input.new);
    let mut renamed_ref_spans = BTreeSet::new();
    for site in input.sites.iter().filter(|s| !s.is_def) {
        let (ns, ne) = map_orig_span(&runs, site.start, site.end);
        let key = if site.is_pun {
            (ne.saturating_sub(input.new.len()), ne)
        } else {
            (ns, ne)
        };
        renamed_ref_spans.insert(key);
        if let Some((res, _)) = site_index.get(&key) {
            check_res_targets(res, &resolved, &new_targets, input.old, input.new)?;
        }
    }

    let def_spans: BTreeSet<(usize, usize)> = mapped_defs.iter().copied().collect();
    for (&site_span, &(ref res, is_field_ufcs)) in &site_index {
        if renamed_ref_spans.contains(&site_span) || def_spans.contains(&site_span) {
            continue;
        }
        if is_field_ufcs && !matches!(res, Resolution::Single(_)) {
            continue;
        }
        if resolution_matches_defs(res, &resolved, &new_targets) {
            return Err(DriverError::Runtime(format!(
                "rename `{}` -> `{}` would capture an existing reference to `{}`",
                input.old, input.new, input.new
            )));
        }
    }
    Ok(())
}

fn check_post_rename_dup_errors(
    resolved: &ResolvedUnit,
    interner: &Interner,
    old: &str,
    new: &str,
) -> Result<(), DriverError> {
    for err in &resolved.errors {
        if let ResolveError::DuplicateDef { name, .. } = err
            && interner.resolve_or_empty(*name) == new
        {
            return Err(DriverError::Runtime(format!(
                "rename `{old}` -> `{new}` collides with existing definition `{new}`"
            )));
        }
    }
    Ok(())
}

fn locate_renamed_defs(
    resolved: &ResolvedUnit,
    interner: &Interner,
    new: &str,
    mapped_defs: &[(usize, usize)],
) -> BTreeSet<DefId> {
    let mut sorted_defs = mapped_defs.to_vec();
    sorted_defs.sort_unstable();
    let mut out = BTreeSet::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.span.is_synthetic() || interner.resolve_or_empty(info.name) != new {
            continue;
        }
        let ds = info.span.start.as_usize();
        let de = info.span.end.as_usize();
        let idx = sorted_defs.partition_point(|&(ms, _)| ms < ds);
        if let Some(&(ms, me)) = sorted_defs.get(idx)
            && ds <= ms
            && me <= de
        {
            out.insert(def_id);
        }
    }
    out
}

fn index_named_resolutions(
    source: &str,
    arena: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    ident: &str,
) -> FastHashMap<(usize, usize), (Resolution, bool)> {
    let mut out = FastHashMap::default();
    for (eid, res) in resolved.expr_resolutions() {
        let is_field = matches!(
            arena.expr(eid),
            Some(Expr::Field { .. } | Expr::SafeField { .. })
        );
        if let Some(span) = expr_ident_span_exact(source, arena, eid, interner, ident) {
            out.insert(span, (*res, is_field));
        }
    }
    for (tid, res) in resolved.type_resolutions() {
        if let Some(sp) = arena.type_span(tid)
            && type_last_matches(arena, tid, interner, ident)
            && let Some(key) =
                last_path_ident_span(source, sp.start.as_usize(), sp.end.as_usize(), ident)
        {
            out.insert(key, (*res, false));
        }
    }
    for (pid, res) in resolved.pat_resolutions() {
        if let Some(sp) = arena.pat_span(pid)
            && pat_last_matches(arena, pid, interner, ident)
            && let Some(key) =
                last_path_ident_span(source, sp.start.as_usize(), sp.end.as_usize(), ident)
        {
            out.insert(key, (*res, false));
        }
    }
    out
}

pub(crate) fn check_res_targets(
    res: &Resolution,
    resolved: &ResolvedUnit,
    new_targets: &BTreeSet<DefId>,
    old: &str,
    new: &str,
) -> Result<(), DriverError> {
    let ok = match res {
        Resolution::Single(id) => new_targets.contains(id),
        Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. } => resolved
            .overload_set(*os)
            .is_some_and(|s| s.candidates.iter().any(|c| new_targets.contains(c))),
        Resolution::UnitQual(_) | Resolution::Error => true,
    };
    if !ok {
        return Err(DriverError::Runtime(format!(
            "rename `{old}` -> `{new}` would be captured by an existing `{new}` binding"
        )));
    }
    Ok(())
}

/// Computes the exact byte span of `ident` inside `eid` without matching earlier
/// occurrences inside receiver expressions (e.g. `({ x: 21 }.x).x()`).
pub(crate) fn expr_ident_span_exact(
    source: &str,
    arena: &AstArena,
    eid: zed_syntax::ast::ExprId,
    interner: &Interner,
    ident: &str,
) -> Option<(usize, usize)> {
    let sp = arena.expr_span(eid)?;
    if sp.is_synthetic() || sp.end.as_usize() > source.len() {
        return None;
    }
    match arena.expr(eid)? {
        Expr::Name(sym) => (interner.resolve_or_empty(*sym) == ident)
            .then_some((sp.start.as_usize(), sp.end.as_usize())),
        Expr::Field { receiver, field }
        | Expr::SafeField { receiver, field }
        | Expr::MethodCall {
            receiver,
            method: field,
            ..
        }
        | Expr::MutMethodCall {
            receiver,
            method: field,
            ..
        } => {
            if interner.resolve_or_empty(*field) != ident {
                return None;
            }
            find_member_ident_span(
                source,
                arena,
                *receiver,
                sp.end.as_usize(),
                *field,
                interner,
            )
        }
        Expr::InfixCall { lhs, op, rhs } => {
            if interner.resolve_or_empty(*op) != ident {
                return None;
            }
            let l_end = arena.expr_span(*lhs)?.end.as_usize();
            let r_start = arena.expr_span(*rhs)?.start.as_usize();
            let mid = source.get(l_end..r_start)?;
            let rel = find_ident_offset(mid, ident)?;
            Some((l_end + rel, l_end + rel + ident.len()))
        }
        _ => None,
    }
}

/// Finds the last standalone occurrence of `ident` inside the path header
/// (before any `(` type/constructor argument list) of `source[start..end]`.
pub(crate) fn last_path_ident_span(
    source: &str,
    start: usize,
    end: usize,
    ident: &str,
) -> Option<(usize, usize)> {
    let slice = source.get(start..end)?;
    let head = match slice.find('(') {
        Some(p) => &slice[..p],
        None => slice,
    };
    let mut offset = 0usize;
    let mut last = None;
    while offset < head.len() {
        let Some(rel) = find_ident_offset(&head[offset..], ident) else {
            break;
        };
        let pos = offset + rel;
        last = Some((start + pos, start + pos + ident.len()));
        offset = pos + ident.len();
    }
    last
}

pub(crate) fn type_last_matches(
    arena: &AstArena,
    tid: zed_syntax::ast::TypeId,
    interner: &Interner,
    ident: &str,
) -> bool {
    match arena.ty(tid) {
        Some(Type::Name(path) | Type::Apply { path, .. }) => path
            .last()
            .is_some_and(|&s| interner.resolve_or_empty(s) == ident),
        _ => false,
    }
}

pub(crate) fn pat_last_matches(
    arena: &AstArena,
    pid: zed_syntax::ast::PatId,
    interner: &Interner,
    ident: &str,
) -> bool {
    match arena.pat(pid) {
        Some(Pat::Name(s)) => interner.resolve_or_empty(*s) == ident,
        Some(Pat::Ctor { path, .. }) => path
            .last()
            .is_some_and(|&s| interner.resolve_or_empty(s) == ident),
        _ => false,
    }
}

/// Maps an original byte range `(orig_s, orig_e)` into its exact byte range
/// inside the rewritten text in `O(log R)` time via binary search on `runs`.
pub(crate) fn map_orig_span(runs: &[AppliedRun], orig_s: usize, orig_e: usize) -> (usize, usize) {
    if runs.is_empty() {
        return (orig_s, orig_e);
    }
    if orig_s == orig_e {
        let idx = runs.partition_point(|r| r.1 < orig_s);
        for &(r_os, r_oe, r_ns, r_ne, _) in runs.get(idx..).into_iter().flatten().take(3) {
            if r_os == orig_s && r_oe == orig_e {
                return (r_ns, r_ne);
            }
            if r_os > orig_s {
                break;
            }
        }
        return (orig_s, orig_e);
    }
    let s_idx = runs.partition_point(|r| r.1 <= orig_s);
    let new_s = runs.get(s_idx).map_or(orig_s, |&(r_os, _, r_ns, _, rep)| {
        if rep {
            r_ns
        } else {
            r_ns + orig_s.saturating_sub(r_os)
        }
    });
    let e_idx = runs.partition_point(|r| r.1 < orig_e);
    let new_e = runs
        .get(e_idx)
        .map_or(new_s, |&(r_os, _, r_ns, r_ne, rep)| {
            if rep {
                r_ne
            } else {
                r_ns + orig_e.saturating_sub(r_os)
            }
        });
    (new_s, new_e)
}

pub(crate) type PunBinderSpans = (
    BTreeSet<(u32, u32)>,
    std::collections::BTreeMap<(u32, u32, zed_intern::SymId), zed_span::Span>,
);

pub(crate) fn collect_punned_binder_spans(arena: &zed_syntax::ast::AstArena) -> PunBinderSpans {
    use zed_syntax::ast::{BindDestructShape, BindTarget, Pat, PatId, StmtId};
    let mut pat_out = BTreeSet::new();
    for raw in 0..arena.pat_count() {
        let pid = PatId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Pat::Ctor { fields, .. } | Pat::Record(fields) | Pat::Atom { fields, .. }) =
            arena.pat(pid)
        {
            for f in fields {
                if f.pat.is_none() && !f.span.is_synthetic() {
                    pat_out.insert((f.span.start.0, f.span.end.0));
                }
            }
        }
    }
    let mut rec_out = std::collections::BTreeMap::new();
    for raw in 0..arena.stmt_count() {
        let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let (Some(sp), Some(meta)) = (arena.stmt_span(sid), arena.stmt_dot_meta(sid))
            && let BindDestructShape::Record { fields, .. } = &meta.destruct
        {
            for rf in fields {
                if !rf.renamed
                    && let BindTarget::Name(sym) = rf.target
                {
                    rec_out.insert((sp.start.0, sp.end.0, sym), rf.span);
                }
            }
        }
    }
    (pat_out, rec_out)
}

pub(crate) fn push_pat_pun_def_edit(
    source: &str,
    span: zed_span::Span,
    old_ident: &str,
    new: &str,
    edits: &mut Vec<(usize, usize, String)>,
    sites: &mut Vec<RenameSite>,
    seen: &mut BTreeSet<(usize, usize)>,
) -> bool {
    let (s, e) = (span.start.as_usize(), span.end.as_usize());
    let Some(slice) = source.get(s..e) else {
        return false;
    };
    let after = source.get(e..).unwrap_or("");
    let ws = after.len() - after.trim_start_matches([' ', '\t']).len();
    let colon_pos = slice
        .find(':')
        .map(|rel| s + rel + 1)
        .or_else(|| after[ws..].starts_with(':').then_some(e + ws + 1));
    if let Some(pos) = colon_pos {
        if seen.insert((pos, pos)) {
            crate::workspace_fs::push_valid_edit(source, pos, pos, format!(" {new}"), edits);
            sites.push(RenameSite {
                start: pos,
                end: pos,
                is_def: true,
                is_pun: true,
            });
        }
        return true;
    }
    let trimmed = slice.trim();
    if trimmed.starts_with('.') {
        if seen.insert((s, e)) {
            crate::workspace_fs::push_valid_edit(
                source,
                s,
                e,
                format!("{old_ident}: .{new}"),
                edits,
            );
            sites.push(RenameSite {
                start: s,
                end: e,
                is_def: true,
                is_pun: true,
            });
        }
        return true;
    }
    if seen.insert((e, e)) {
        crate::workspace_fs::push_valid_edit(source, e, e, format!(": {new}"), edits);
        sites.push(RenameSite {
            start: e,
            end: e,
            is_def: true,
            is_pun: true,
        });
    }
    true
}

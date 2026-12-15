//! External `libzed` package resolution, import-path canonicalization, symlink
//! containment checks, and manifest capability subset enforcement backing
//! [`crate::workspace_loader`].

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_resolve::{
    DefId, GrantPolicy, GrantViolation, ImportSpec, PackageManifest, Resolution, ResolvedWorkspace,
    UnitGrantInput, UnitGraph, UnitId, UnitResolution, check_package_grants,
    extract_all_imports_from_ast, is_valid_zed_name,
};
use zed_span::Span;
use zed_syntax::ast::{Decl, Expr, ExprId, PatId, StructField, TypeId};

use crate::workspace_fs::resolve_unit_file;
use crate::workspace_loader::{LoadedUnit, LoadedWorkspace};

/// Logical package prefix identifying the external standard library package.
pub const LIBZED_PKG_NAME: &str = "libzed";

/// Canonicalizes an import segment path so `libzed.<domain>.<mod>` and internal
/// `src.<domain>.<mod>` imports inside `libzed` converge on
/// `libzed.src.<domain>.<mod>`.
#[must_use]
pub(crate) fn canonicalize_import_segs(
    cur_unit_path: &[String],
    dep_segs: &[String],
) -> Vec<String> {
    if dep_segs.first().map(String::as_str) == Some(LIBZED_PKG_NAME) {
        if dep_segs.len() >= 2 && dep_segs[1] != "src" {
            let mut out = vec![LIBZED_PKG_NAME.to_owned(), "src".to_owned()];
            out.extend_from_slice(&dep_segs[1..]);
            return out;
        }
        return dep_segs.to_vec();
    }
    if cur_unit_path.first().map(String::as_str) == Some(LIBZED_PKG_NAME)
        && dep_segs.first().map(String::as_str) == Some("src")
    {
        let mut out = vec![LIBZED_PKG_NAME.to_owned()];
        out.extend_from_slice(dep_segs);
        return out;
    }
    dep_segs.to_vec()
}

/// Rewrites an extracted [`ImportSpec`] path to its canonical workspace unit path.
#[must_use]
pub(crate) fn rewrite_import_spec(
    cur_unit_path: &[String],
    mut spec: ImportSpec,
    interner: &mut Interner,
) -> ImportSpec {
    let raw_segs: Vec<String> = spec
        .path
        .iter()
        .map(|&s| interner.resolve_or_empty(s).to_owned())
        .collect();
    let canon = canonicalize_import_segs(cur_unit_path, &raw_segs);
    if canon != raw_segs {
        spec.path = canon.iter().map(|s| interner.intern(s)).collect();
    }
    spec
}

/// Locates the external `libzed` package root containing `zed.manifest`.
#[must_use]
pub fn discover_libzed_root(package_root: &Path) -> Option<PathBuf> {
    discover_libzed_root_with_env(package_root, std::env::var_os("ZED_LIBZED_DIR").as_deref())
}

pub(crate) fn discover_libzed_root_with_env(
    package_root: &Path,
    env_override: Option<&OsStr>,
) -> Option<PathBuf> {
    if let Some(raw) = env_override
        && !raw.is_empty()
    {
        let cand = PathBuf::from(raw);
        return cand
            .join("zed.manifest")
            .is_file()
            .then(|| fs::canonicalize(&cand).ok())
            .flatten();
    }
    let tmp = fs::canonicalize(std::env::temp_dir()).unwrap_or_else(|_| std::env::temp_dir());
    let mut cur = fs::canonicalize(package_root).unwrap_or_else(|_| package_root.to_path_buf());
    while cur.parent().is_some() && !matches!(cur.to_str(), Some("/tmp" | "/var/tmp")) && cur != tmp
    {
        let sib = cur.join(LIBZED_PKG_NAME);
        if sib.join("zed.manifest").is_file() {
            return fs::canonicalize(&sib).ok();
        }
        cur.pop();
    }
    None
}

/// Resolves a dependency unit path strictly confined within its owning package root.
#[must_use]
pub(crate) fn resolve_dep_unit_file_for_pkg(
    package_root: &Path,
    dep_segs: &[String],
    ignore_env_libzed: bool,
) -> Option<PathBuf> {
    let env = (!ignore_env_libzed).then(|| std::env::var_os("ZED_LIBZED_DIR"));
    resolve_dep_unit_file_with_env(package_root, dep_segs, env.flatten().as_deref())
}

pub(crate) fn resolve_dep_unit_file_with_env(
    package_root: &Path,
    dep_segs: &[String],
    env_override: Option<&OsStr>,
) -> Option<PathBuf> {
    if dep_segs.is_empty() || !dep_segs.iter().all(|s| is_valid_zed_name(s)) {
        return None;
    }
    let (base_root, rel_segs) = if dep_segs[0] == LIBZED_PKG_NAME {
        if dep_segs.len() < 4 || dep_segs[1] != "src" {
            return None;
        }
        (
            discover_libzed_root_with_env(package_root, env_override)?,
            &dep_segs[1..],
        )
    } else {
        (fs::canonicalize(package_root).ok()?, dep_segs)
    };
    let canon = fs::canonicalize(resolve_unit_file(&base_root, rel_segs)).ok()?;
    (canon.is_file() && canon.starts_with(&base_root)).then_some(canon)
}

/// Formats the expected filesystem path for missing-unit diagnostics.
#[must_use]
pub(crate) fn expected_dep_display(package_root: &Path, dep_segs: &[String]) -> String {
    if dep_segs.first().map(String::as_str) == Some(LIBZED_PKG_NAME) && dep_segs.len() >= 2 {
        let root =
            discover_libzed_root(package_root).unwrap_or_else(|| PathBuf::from(LIBZED_PKG_NAME));
        let path = resolve_unit_file(&root, &dep_segs[1..])
            .display()
            .to_string();
        if dep_segs.len() == 3 && dep_segs[1] == "src" {
            return format!(
                "{path}; flat `libzed.{}` paths are unsupported, use domain-qualified `libzed.<domain>.<mod>`",
                dep_segs[2]
            );
        }
        return path;
    }
    resolve_unit_file(package_root, dep_segs)
        .display()
        .to_string()
}

/// Prefixes grant target paths inside an external package manifest with `dep_key`
/// so manifest rules like `src.sys.fs: fs` align with `libzed.src.sys.fs`.
#[must_use]
pub(crate) fn prefix_external_manifest(
    dep_key: &str,
    mut manifest: PackageManifest,
) -> PackageManifest {
    for entry in &mut manifest.grants {
        if entry.target.first().map(String::as_str) != Some(dep_key) {
            entry.target.insert(0, dep_key.to_owned());
        }
    }
    manifest
}

/// Borrowed inputs for workspace capability grant verification.
pub(crate) struct WorkspaceGrantCtx<'a> {
    pub(crate) entry_unit: UnitId,
    pub(crate) root_pkg: &'a Path,
    pub(crate) manifest: Option<&'a PackageManifest>,
    pub(crate) grant_policy: GrantPolicy,
    pub(crate) cycle_graph: &'a UnitGraph,
    pub(crate) ws_res: &'a ResolvedWorkspace,
    pub(crate) units: &'a [LoadedUnit],
    pub(crate) dep_manifests: &'a BTreeMap<PathBuf, PackageManifest>,
    pub(crate) interner: &'a Interner,
}

/// Runs both call-DAG capability grant checks and external `libzed` manifest
/// capability subsetting across all loaded workspace units.
#[must_use]
pub(crate) fn check_workspace_all_grants(ctx: &WorkspaceGrantCtx<'_>) -> Vec<GrantViolation> {
    let mut pkg_ids: BTreeMap<&Path, u32> = BTreeMap::from([(ctx.root_pkg, 0)]);
    for u in ctx.units {
        let next = u32::try_from(pkg_ids.len()).unwrap_or(u32::MAX);
        pkg_ids.entry(u.package_root.as_path()).or_insert(next);
    }
    let grant_inputs: Vec<UnitGrantInput<'_>> = ctx
        .units
        .iter()
        .map(|u| UnitGrantInput {
            unit: u.id,
            path: &u.path,
            arena: &u.parsed.arena,
            top_decls: &u.parsed.top_decls,
            package_id: pkg_ids.get(u.package_root.as_path()).copied().unwrap_or(0),
            own_manifest: ctx.dep_manifests.get(&u.package_root),
            is_dependency: u.is_dependency,
            is_prelude: u.is_prelude,
        })
        .collect();
    let mut violations = check_package_grants(
        ctx.entry_unit,
        ctx.manifest,
        ctx.grant_policy,
        ctx.cycle_graph,
        ctx.ws_res,
        &grant_inputs,
        ctx.interner,
    );
    violations.extend(check_external_manifest_grants(
        ctx.entry_unit,
        ctx.manifest,
        ctx.units,
        ctx.dep_manifests,
        ctx.interner,
    ));
    violations
}

/// Enforces least-privilege manifest capability subsetting for external `libzed`
/// units: any capability declared for a loaded external unit in its own manifest
/// must also be explicitly granted by the root package manifest.
#[must_use]
pub(crate) fn check_external_manifest_grants(
    entry_unit: UnitId,
    root_manifest: Option<&PackageManifest>,
    units: &[LoadedUnit],
    dep_manifests: &BTreeMap<PathBuf, PackageManifest>,
    interner: &Interner,
) -> Vec<GrantViolation> {
    let empty = PackageManifest::default();
    let active_root = root_manifest.unwrap_or(&empty);
    let entry_dotted = units
        .get(entry_unit.index())
        .map_or_else(String::new, |u| u.dotted.clone());
    let mut violations = Vec::new();
    for u in units {
        if !is_external_libzed_unit(u) || u.is_prelude {
            continue;
        }
        let Some(dep_m) = dep_manifests.get(&u.package_root) else {
            continue;
        };
        let declared = dep_m.granted_for_unit(&u.path);
        if declared.is_empty() {
            continue;
        }
        let root_granted: BTreeSet<_> = active_root
            .granted_for_unit(&u.path)
            .into_iter()
            .map(|c| c.canonical())
            .collect();
        let mut import_span = None;
        for cap in declared
            .into_iter()
            .filter(|c| !root_granted.contains(&c.canonical()))
        {
            let span = *import_span
                .get_or_insert_with(|| find_import_span_for_target(units, &u.path, interner));
            violations.push(GrantViolation {
                unit: u.id,
                unit_path: u.dotted.clone(),
                suggested_grant_line: active_root.format_grant_addition(&u.dotted, &cap),
                capability: cap,
                decl_name: u.dotted.clone(),
                call_chain: vec![entry_dotted.clone(), u.dotted.clone()],
                span,
                denying_package: None,
            });
        }
    }
    violations
}

fn find_import_span_for_target(
    units: &[LoadedUnit],
    target_path: &[String],
    interner: &Interner,
) -> Span {
    for u in units {
        for spec in extract_all_imports_from_ast(&u.parsed.arena, &u.parsed.top_decls) {
            let raw: Vec<_> = spec
                .path
                .iter()
                .map(|&s| interner.resolve_or_empty(s).to_owned())
                .collect();
            if canonicalize_import_segs(&u.path, &raw) == target_path {
                return spec.span;
            }
        }
    }
    Span::synthetic()
}

pub(crate) fn is_external_libzed_unit(unit: &LoadedUnit) -> bool {
    unit.is_dependency && unit.path.first().map(String::as_str) == Some(LIBZED_PKG_NAME)
}

fn push_res_defs(res: &Resolution, resolved: &ResolvedWorkspace, out: &mut Vec<DefId>) {
    match *res {
        Resolution::Single(d) => out.push(d),
        Resolution::Overload(set)
        | Resolution::Ufcs {
            candidates: set, ..
        } => {
            out.extend(resolved.overload_candidates(set).iter());
        }
        Resolution::UnitQual(_) | Resolution::Error => {}
    }
}

fn prunable_decl_spans(unit: &LoadedUnit, ures: &UnitResolution) -> Vec<(usize, usize, DefId)> {
    let mut spans = Vec::new();
    for &raw_id in &unit.parsed.top_decls {
        let mut inner = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = unit.parsed.arena.decl(inner) {
            inner = *decl;
        }
        if matches!(
            unit.parsed.arena.decl(inner),
            Some(Decl::Function { .. } | Decl::Method { .. } | Decl::Bind { .. })
        ) && let Some(sp) = unit.parsed.arena.decl_span(raw_id)
        {
            let mut def = ures.decl_def(inner);
            if def.is_none() {
                def = ures.decl_def(raw_id);
            }
            if let Some(d) = def {
                spans.push((sp.start.as_usize(), sp.end.as_usize(), d));
            }
        }
    }
    spans.sort_by_key(|&(s, e, _)| (s, e));
    spans
}

fn owner_def_at(spans: &[(usize, usize, DefId)], pos: usize) -> Option<DefId> {
    let idx = spans.partition_point(|&(s, _, _)| s <= pos);
    let &(s, e, def) = spans.get(idx.checked_sub(1)?)?;
    (s <= pos && pos < e).then_some(def)
}

fn record_unit_refs(
    unit: &LoadedUnit,
    ures: &UnitResolution,
    resolved: &ResolvedWorkspace,
    decl_spans: &[(usize, usize, DefId)],
    seeds: &mut Vec<DefId>,
    edges: &mut BTreeMap<DefId, Vec<DefId>>,
) {
    let arena = &unit.parsed.arena;
    let mut record = |pos: usize, res: &Resolution| {
        let mut defs = Vec::new();
        push_res_defs(res, resolved, &mut defs);
        if let Some(owner) = owner_def_at(decl_spans, pos) {
            edges.entry(owner).or_default().extend(defs);
        } else {
            seeds.extend(defs);
        }
    };
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let eid = ExprId(raw);
        if let Some(sp) = arena.expr_span(eid) {
            let pos = sp.start.as_usize();
            if let Some(r) = ures.expr_resolution(eid) {
                record(pos, r);
            }
            match arena.expr(eid) {
                Some(Expr::Record(fields)) => {
                    for idx in 0..fields.len() {
                        if let Some(r) = ures.record_field_pun_resolution(eid, idx) {
                            record(pos, r);
                        }
                    }
                }
                Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
                    for idx in 0..args.len() {
                        if let Some(r) = ures.call_arg_pun_resolution(eid, idx) {
                            record(pos, r);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for &did in &unit.parsed.top_decls {
        if let Some(Decl::Struct { fields, .. }) = arena.decl(did)
            && let Some(sp) = arena.decl_span(did)
        {
            for (idx, f) in fields.iter().enumerate() {
                if matches!(f, StructField::Import { .. })
                    && let Some(r) = ures.struct_import_resolution(did, idx)
                {
                    record(sp.start.as_usize(), r);
                }
            }
        }
    }
    for raw in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        if let (Some(sp), Some(r)) = (
            arena.type_span(TypeId(raw)),
            ures.type_resolution(TypeId(raw)),
        ) {
            record(sp.start.as_usize(), r);
        }
    }
    for raw in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        if let (Some(sp), Some(r)) = (arena.pat_span(PatId(raw)), ures.pat_resolution(PatId(raw))) {
            record(sp.start.as_usize(), r);
        }
    }
}

/// Computes all `DefId`s transitively reachable from `ws.entry_unit` across
/// workspaces importing external `libzed` units, enabling dead-declaration
/// pruning in non-entry units so linked AOT ELFs remain well under 1 MB.
#[must_use]
pub(crate) fn compute_reachable_libzed_defs(
    ws: &LoadedWorkspace,
    resolved: &ResolvedWorkspace,
) -> Option<BTreeSet<DefId>> {
    if !ws.units.iter().any(is_external_libzed_unit) {
        return None;
    }
    let (mut seeds, mut edges) = (Vec::new(), BTreeMap::<DefId, Vec<DefId>>::new());
    for unit in &ws.units {
        if let Some(ures) = resolved.units.get(unit.id) {
            let spans = if unit.id != ws.entry_unit {
                prunable_decl_spans(unit, ures)
            } else {
                Vec::new()
            };
            record_unit_refs(unit, ures, resolved, &spans, &mut seeds, &mut edges);
        }
    }
    let mut reachable = BTreeSet::new();
    let mut q: VecDeque<_> = seeds.into_iter().filter(|&d| reachable.insert(d)).collect();
    while let Some(cur) = q.pop_front() {
        for &nxt in edges.get(&cur).into_iter().flatten() {
            if reachable.insert(nxt) {
                q.push_back(nxt);
            }
        }
    }
    Some(reachable)
}

/// Returns sorted byte spans `(start, end)` of unreachable top-level
/// function/method/binding declarations in a non-entry unit.
#[must_use]
pub(crate) fn compute_erased_decl_spans(
    unit: &LoadedUnit,
    ures: &UnitResolution,
    reachable: Option<&BTreeSet<DefId>>,
) -> Vec<(usize, usize)> {
    reachable.map_or_else(Vec::new, |keep| {
        prunable_decl_spans(unit, ures)
            .into_iter()
            .filter(|&(_, _, def)| !keep.contains(&def))
            .map(|(s, e, _)| (s, e))
            .collect()
    })
}

/// Returns `true` if `(s, e)` overlaps or sits strictly inside any sorted erased span.
#[must_use]
pub(crate) fn span_in_erased(erased: &[(usize, usize)], s: usize, e: usize) -> bool {
    let idx = erased.partition_point(|&(_, pe)| pe < s);
    erased[idx..]
        .iter()
        .take_while(|&&(ps, _)| ps <= e)
        .any(|&(ps, pe)| (s == e && ps < s && s < pe) || (s != e && s < pe && e > ps))
}

/// Drops residual edits within `erased` spans and appends erasure replacements.
pub(crate) fn apply_erased_decl_spans(
    erased: &[(usize, usize)],
    edits: &mut Vec<(usize, usize, String)>,
) {
    if !erased.is_empty() {
        edits.retain(|&(es, ee, _)| !span_in_erased(erased, es, ee));
        edits.extend(erased.iter().map(|&(s, e)| (s, e, String::new())));
    }
}

#[cfg(test)]
#[path = "workspace_ext_tests.rs"]
mod tests;

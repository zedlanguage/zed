//! Multi-file unit discovery, `zed.manifest` loading, canonical Tarjan SCC
//! cycle checks, capability grant enforcement, and pin verification.

mod resolve_grants;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::DiagBag;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{
    GrantPolicy, PackageManifest, PinMismatch, ResolvedWorkspace, UnitGraph, UnitId,
    canonical_import_cycles, compute_unit_export_address, extract_all_imports_from_ast,
};
use zed_span::{FileId, SourceMap, Span};
use zed_stage::StageLimits;
use zed_syntax::{ParseOutput, SyntaxMode};

use self::resolve_grants::{populate_import_graphs, resolve_and_check_grants};
use crate::diag_bridge::syntax_errors_to_docs;
use crate::pin_workflow::{
    PreloadedPins, precheck_dep_bytes_before_lex, preload_root_pins,
    verify_preloaded_workspace_pins,
};
use crate::workspace_diags::{import_cycle_to_doc, missing_manifest_doc, missing_unit_file_doc};
use crate::workspace_ext::{
    LIBZED_PKG_NAME, canonicalize_import_segs, expected_dep_display, resolve_dep_unit_file_for_pkg,
};
use crate::workspace_fs::{
    compute_dependency_package_key, compute_entry_unit_path, discover_all_zed_units,
    effective_workspace_mode, load_root_manifest, parse_unit_with_libzed_compat, read_unit_source,
    record_dependency_package_with_ext,
};
pub use crate::workspace_fs::{discover_package_root, resolve_unit_file, unit_path_from_file};
use crate::{DriverError, io_err};

/// Configuration controlling multi-unit loading, capability grants, and pin checks.
#[derive(Clone, Copy, Debug)]
pub struct PackageConfig {
    /// Parallel worker threads for multi-unit link/compile stages.
    pub link_workers: usize,
    /// Resource limits enforced on staged compile-time execution.
    pub stage_limits: StageLimits,
    /// When `true`, verify manifest pin digests against loaded units.
    pub verify_pins: bool,
    /// Capability grant enforcement policy across package boundaries.
    pub grant_policy: GrantPolicy,
    /// Surface syntax mode (`DotAssign` by default).
    pub syntax_mode: SyntaxMode,
    /// Middle-end optimization level.
    pub middle_end: crate::MiddleEndLevel,
    /// Ignore `ZED_LIBZED_DIR` env override when resolving `libzed` packages.
    pub ignore_env_libzed: bool,
}

impl Default for PackageConfig {
    fn default() -> Self {
        Self {
            link_workers: std::thread::available_parallelism().map_or(1, usize::from),
            stage_limits: StageLimits::default(),
            verify_pins: false,
            grant_policy: GrantPolicy::AllNonPrelude,
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: crate::MiddleEndLevel::default(),
            ignore_env_libzed: false,
        }
    }
}

/// One loaded and parsed `.zed` compilation unit inside [`LoadedWorkspace`].
#[derive(Debug)]
pub struct LoadedUnit {
    /// Unit handle assigned in [`UnitGraph`].
    pub id: UnitId,
    /// Dotted unit path segments (`["geometry", "shapes"]`).
    pub path: Vec<String>,
    /// Canonical dot-joined unit path (`"geometry.shapes"`).
    pub dotted: String,
    /// Source map file handle for this unit.
    pub file_id: FileId,
    /// Canonicalized filesystem path on disk.
    pub disk_path: PathBuf,
    /// Raw UTF-8 source text as read from disk.
    pub source: String,
    /// Parsed syntax tree and syntax diagnostics.
    pub parsed: ParseOutput,
    /// Nearest package root directory owning this unit.
    pub package_root: PathBuf,
    /// `true` when this unit resides under a nested dependency package root.
    pub is_dependency: bool,
    /// `true` when this unit is the configured prelude unit.
    pub is_prelude: bool,
    /// Framed BLAKE3 export content address (`Domain::Module`).
    pub export_address: Digest,
}

/// Complete multi-unit loaded, resolved, grant-checked, and pin-verified workspace.
#[derive(Debug)]
pub struct LoadedWorkspace {
    /// Nearest `zed.manifest` package root directory, if any.
    pub package_root: Option<PathBuf>,
    /// Parsed root `zed.manifest`, if present and valid.
    pub manifest: Option<PackageManifest>,
    /// `SourceMap` handle of the root `zed.manifest`, if loaded.
    pub manifest_file_id: Option<FileId>,
    /// Raw text of the root `zed.manifest`, if loaded.
    pub manifest_source: Option<String>,
    /// Unified multi-file source map (units, manifest, and `zed.pins`).
    pub sources: SourceMap,
    /// Shared string interner across all loaded units.
    pub interner: Interner,
    /// Entry unit handle corresponding to the requested `.zed` file.
    pub entry_unit: UnitId,
    /// All transitively loaded units indexed deterministically.
    pub units: Vec<LoadedUnit>,
    /// Nested dependency package roots keyed by package name (`"vendor.geo"`).
    pub dep_roots: BTreeMap<String, PathBuf>,
    /// Parsed manifests of nested dependency packages keyed by package root path.
    pub dep_manifests: BTreeMap<PathBuf, PackageManifest>,
    /// Multi-unit import graph.
    pub graph: UnitGraph,
    /// Resolved workspace tables when graph is acyclic.
    pub resolved: Option<ResolvedWorkspace>,
    /// Dependency-first topological compilation order.
    pub compile_order: Vec<UnitId>,
    /// Recorded pin mismatches (also mirrored into [`Self::diagnostics`]).
    pub pin_mismatches: Vec<PinMismatch>,
    /// Surface syntax mode used to parse and link units in this workspace.
    pub syntax_mode: SyntaxMode,
    /// Sorted, deduplicated diagnostics across all units, manifest, grants, and pins.
    pub diagnostics: DiagBag,
}

impl LoadedWorkspace {
    /// Returns `true` when any syntax, manifest, cycle, resolution, grant, or pin error occurred.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics.has_errors()
    }
}

struct LoaderState<'a> {
    package_root: Option<PathBuf>,
    sources: SourceMap,
    interner: Interner,
    graph: UnitGraph,
    units: Vec<LoadedUnit>,
    loaded_by_dotted: BTreeMap<String, UnitId>,
    dep_roots: BTreeMap<String, PathBuf>,
    dep_manifests: BTreeMap<PathBuf, PackageManifest>,
    dep_byte_hashes: BTreeMap<String, Digest>,
    preloaded_pins: PreloadedPins,
    prelex_tampered_deps: BTreeSet<String>,
    halt_on_tampered_dep_bytes: bool,
    diagnostics: DiagBag,
    overlays: &'a BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
    config: &'a PackageConfig,
    root_is_libzed: bool,
}

/// Loads `entry_file` and all transitively imported units, verifying manifest
/// syntax, import acyclicity (Tarjan SCC shortest cycles), multi-unit name
/// resolution, explicit capability grants, and `@hash` / `zed.pins` integrity.
pub fn load_workspace_from_file(
    entry_file: &Path,
    config: &PackageConfig,
) -> Result<LoadedWorkspace, DriverError> {
    load_workspace_with_overlays_opts(entry_file, config, &BTreeMap::new(), false)
}

pub(crate) fn load_workspace_for_repin(
    entry_file: &Path,
    config: &PackageConfig,
) -> Result<LoadedWorkspace, DriverError> {
    load_workspace_inner(entry_file, config, &BTreeMap::new(), false, false)
}

pub(crate) fn load_workspace_with_overlays_opts(
    entry_file: &Path,
    config: &PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
) -> Result<LoadedWorkspace, DriverError> {
    load_workspace_inner(entry_file, config, overlays, allow_test_harness, true)
}

fn load_workspace_inner(
    entry_file: &Path,
    config: &PackageConfig,
    overlays: &BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
    halt_on_tampered_dep_bytes: bool,
) -> Result<LoadedWorkspace, DriverError> {
    let abs_entry = fs::canonicalize(entry_file).unwrap_or_else(|_| entry_file.to_path_buf());
    let mut st = new_loader_state(
        &abs_entry,
        config,
        overlays,
        allow_test_harness,
        halt_on_tampered_dep_bytes,
    )?;
    let (manifest, manifest_file_id, manifest_source) = load_root_manifest(
        st.package_root.as_deref(),
        &mut st.sources,
        &mut st.diagnostics,
    )?;
    st.root_is_libzed =
        manifest.as_ref().and_then(|m| m.cprefix.as_deref()) == Some(LIBZED_PKG_NAME);
    let entry_path = compute_entry_unit_path(st.package_root.as_deref(), &abs_entry);
    let entry_unit =
        register_and_load_unit(&entry_path, &abs_entry, false, &mut st)?.unwrap_or(UnitId(0));
    let mut queue = VecDeque::from([(entry_path, false)]);
    let missing_prelude = enqueue_manifest_prelude(manifest.as_ref(), &mut st, &mut queue)?;
    let missing_count = missing_prelude + discover_transitive_units(&mut st, &mut queue)?;
    let cycle_graph = populate_import_graphs(&mut st, entry_unit);
    let cycles = canonical_import_cycles(&cycle_graph, &st.interner);
    st.diagnostics
        .extend_docs(cycles.iter().map(|r| import_cycle_to_doc(r, &st.interner)));
    let can_resolve = cycles.is_empty() && missing_count == 0 && st.prelex_tampered_deps.is_empty();
    let (resolved, compile_order) = if can_resolve {
        resolve_and_check_grants(
            entry_unit,
            manifest.as_ref(),
            manifest_file_id,
            manifest_source.as_deref(),
            config.grant_policy,
            &cycle_graph,
            &mut st,
        )
    } else {
        (None, Vec::new())
    };
    let pin_mismatches = verify_preloaded_workspace_pins(
        &st.preloaded_pins,
        &st.units,
        &st.dep_byte_hashes,
        &st.interner,
        config.verify_pins,
        &mut st.diagnostics,
    );
    st.diagnostics.sort_and_dedup();
    let syntax_mode = effective_workspace_mode(st.config.syntax_mode, &st.units);
    Ok(LoadedWorkspace {
        package_root: st.package_root,
        manifest,
        manifest_file_id,
        manifest_source,
        sources: st.sources,
        interner: st.interner,
        entry_unit,
        units: st.units,
        dep_roots: st.dep_roots,
        dep_manifests: st.dep_manifests,
        graph: st.graph,
        resolved,
        compile_order,
        pin_mismatches,
        syntax_mode,
        diagnostics: st.diagnostics,
    })
}

fn new_loader_state<'a>(
    abs_entry: &Path,
    config: &'a PackageConfig,
    overlays: &'a BTreeMap<PathBuf, String>,
    allow_test_harness: bool,
    halt_on_tampered_dep_bytes: bool,
) -> Result<LoaderState<'a>, DriverError> {
    let package_root = discover_package_root(abs_entry);
    let mut sources = SourceMap::new();
    let mut diagnostics = DiagBag::new();
    let preloaded_pins =
        preload_root_pins(package_root.as_deref(), &mut sources, &mut diagnostics)?;
    Ok(LoaderState {
        package_root,
        sources,
        interner: Interner::new(),
        graph: UnitGraph::new(),
        units: Vec::new(),
        loaded_by_dotted: BTreeMap::new(),
        dep_roots: BTreeMap::new(),
        dep_manifests: BTreeMap::new(),
        dep_byte_hashes: BTreeMap::new(),
        preloaded_pins,
        prelex_tampered_deps: BTreeSet::new(),
        halt_on_tampered_dep_bytes,
        diagnostics,
        overlays,
        allow_test_harness,
        config,
        root_is_libzed: false,
    })
}

fn enqueue_manifest_prelude(
    manifest: Option<&PackageManifest>,
    st: &mut LoaderState<'_>,
    queue: &mut VecDeque<(Vec<String>, bool)>,
) -> Result<usize, DriverError> {
    let Some(root) = st.package_root.clone() else {
        return Ok(0);
    };
    let Some(prelude_segs) = manifest.and_then(|m| m.prelude.as_ref()) else {
        return Ok(0);
    };
    let p_dotted = prelude_segs.join(".");
    let valid_segs = !prelude_segs.is_empty()
        && prelude_segs
            .iter()
            .all(|s| zed_resolve::is_valid_zed_name(s));
    let p_file = if valid_segs {
        fs::canonicalize(&root).ok().and_then(|canon_root| {
            let canon = fs::canonicalize(resolve_unit_file(&canon_root, prelude_segs)).ok()?;
            (canon.is_file() && canon.starts_with(&canon_root)).then_some(canon)
        })
    } else {
        None
    };
    let Some(p_file) = p_file else {
        let span = manifest
            .and_then(|m| m.key_spans.get("prelude").copied())
            .unwrap_or_else(Span::synthetic);
        let avail = discover_all_zed_units(&root);
        let p_disp = resolve_unit_file(&root, prelude_segs).display().to_string();
        st.diagnostics
            .push(missing_unit_file_doc(&p_dotted, &p_disp, span, &avail));
        return Ok(1);
    };
    if !st.loaded_by_dotted.contains_key(&p_dotted)
        && register_and_load_unit(prelude_segs, &p_file, true, st)?.is_some()
    {
        queue.push_back((prelude_segs.clone(), true));
    }
    Ok(0)
}

fn discover_transitive_units(
    st: &mut LoaderState<'_>,
    queue: &mut VecDeque<(Vec<String>, bool)>,
) -> Result<usize, DriverError> {
    let mut available_cache: Option<Vec<String>> = None;
    let mut missing_reported: BTreeSet<(String, Span)> = BTreeSet::new();
    while let Some((cur_segs, is_prelude)) = queue.pop_front() {
        let cur_dotted = cur_segs.join(".");
        let Some(&cur_uid) = st.loaded_by_dotted.get(&cur_dotted) else {
            continue;
        };
        let parsed = &st.units[cur_uid.index()].parsed;
        for spec in extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls) {
            let raw_segs: Vec<String> = spec
                .path
                .iter()
                .map(|&s| st.interner.resolve_or_empty(s).to_owned())
                .collect();
            let dep_segs = canonicalize_import_segs(&cur_segs, &raw_segs);
            let dep_dotted = dep_segs.join(".");
            let Some(root) = st.package_root.clone() else {
                st.diagnostics
                    .push(missing_manifest_doc(&dep_dotted, spec.span));
                missing_reported.insert((dep_dotted, spec.span));
                continue;
            };
            if st.loaded_by_dotted.contains_key(&dep_dotted) {
                continue;
            }
            let Some(dep_file) =
                resolve_dep_unit_file_for_pkg(&root, &dep_segs, st.config.ignore_env_libzed)
            else {
                if missing_reported.insert((dep_dotted.clone(), spec.span)) {
                    let avail =
                        available_cache.get_or_insert_with(|| discover_all_zed_units(&root));
                    let expected = expected_dep_display(&root, &dep_segs);
                    let doc = missing_unit_file_doc(&dep_dotted, &expected, spec.span, avail);
                    st.diagnostics.push(doc);
                }
                continue;
            };
            let dep_is_prelude = is_prelude && dep_segs.first().is_some_and(|s| s == "prelude");
            if register_and_load_unit(&dep_segs, &dep_file, dep_is_prelude, st)?.is_some() {
                queue.push_back((dep_segs, dep_is_prelude));
            }
        }
    }
    Ok(missing_reported.len())
}

fn register_and_load_unit(
    segs: &[String],
    disk_path: &Path,
    is_prelude: bool,
    st: &mut LoaderState<'_>,
) -> Result<Option<UnitId>, DriverError> {
    let root_pkg = st.package_root.as_deref();
    let unit_pkg_root = discover_package_root(disk_path)
        .or_else(|| root_pkg.map(Path::to_path_buf))
        .unwrap_or_else(|| {
            disk_path
                .parent()
                .map_or_else(PathBuf::new, Path::to_path_buf)
        });
    let is_dependency = root_pkg.is_some_and(|r| unit_pkg_root != r);
    if is_dependency {
        let ext_pkg = segs.first().map(String::as_str);
        if let Some(dep_key) = compute_dependency_package_key(root_pkg, &unit_pkg_root, ext_pkg) {
            st.dep_roots.insert(dep_key.clone(), unit_pkg_root.clone());
            if precheck_dep_bytes_before_lex(
                &st.preloaded_pins,
                &dep_key,
                &unit_pkg_root,
                st.config.verify_pins,
                st.halt_on_tampered_dep_bytes,
                &mut st.dep_byte_hashes,
            )? {
                st.prelex_tampered_deps.insert(dep_key);
                return Ok(None);
            }
        }
        record_dependency_package_with_ext(
            root_pkg,
            &unit_pkg_root,
            ext_pkg,
            &mut st.dep_roots,
            &mut st.dep_manifests,
            &mut st.sources,
            &mut st.diagnostics,
        )?;
    }
    let canon = fs::canonicalize(disk_path).unwrap_or_else(|_| disk_path.to_path_buf());
    let source = read_unit_source(st.overlays, &canon, disk_path)?;
    let file_id = st
        .sources
        .add_file_raw(disk_path.display().to_string(), &source)
        .map_err(io_err)?;
    let is_lz = st.root_is_libzed || segs.first().map(String::as_str) == Some(LIBZED_PKG_NAME);
    let parsed = parse_unit_with_libzed_compat(
        file_id,
        &source,
        st.config.syntax_mode,
        is_lz,
        &mut st.interner,
    );
    st.diagnostics
        .extend_docs(syntax_errors_to_docs(&parsed.errors));
    let export_address =
        compute_unit_export_address(&parsed.arena, &parsed.top_decls, &st.interner);
    let uid = st
        .graph
        .add_unit(segs.iter().map(|s| st.interner.intern(s)).collect());
    let dotted = segs.join(".");
    st.loaded_by_dotted.insert(dotted.clone(), uid);
    st.units.push(LoadedUnit {
        id: uid,
        path: segs.to_vec(),
        dotted,
        file_id,
        disk_path: disk_path.to_path_buf(),
        source,
        parsed,
        package_root: unit_pkg_root,
        is_dependency,
        is_prelude,
        export_address,
    });
    Ok(Some(uid))
}

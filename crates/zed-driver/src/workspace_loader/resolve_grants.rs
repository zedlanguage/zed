//! Import-graph population, prelude selection, multi-unit resolution, and
//! transitive capability grant checking for [`super`].

#![forbid(unsafe_code)]

use zed_resolve::{
    GrantPolicy, PackageManifest, PreludeConfig, ResolvedWorkspace, UnitGraph, UnitId,
    WorkspaceUnitInput, extract_all_imports_from_ast, extract_imports_from_ast,
    resolve_workspace_with_prelude,
};
use zed_span::FileId;

use super::LoaderState;
use crate::diag_bridge::resolve_errors_to_docs;
use crate::workspace_diags::{check_reserved_user_decls, grant_violation_to_doc};
use crate::workspace_ext::{WorkspaceGrantCtx, check_workspace_all_grants, rewrite_import_spec};

pub(super) fn populate_import_graphs(st: &mut LoaderState<'_>, entry_unit: UnitId) -> UnitGraph {
    let mut cycle_graph = UnitGraph::new();
    for u in &st.units {
        let syms: Vec<_> = u.path.iter().map(|s| st.interner.intern(s)).collect();
        let cid = cycle_graph.add_unit(syms);
        for spec in extract_imports_from_ast(&u.parsed.arena, &u.parsed.top_decls) {
            let spec = rewrite_import_spec(&u.path, spec, &mut st.interner);
            st.graph.add_import(u.id, spec);
        }
        for spec in extract_all_imports_from_ast(&u.parsed.arena, &u.parsed.top_decls) {
            let spec = rewrite_import_spec(&u.path, spec, &mut st.interner);
            cycle_graph.add_import(cid, spec);
        }
        check_reserved_user_decls(
            &u.parsed.arena,
            &u.parsed.top_decls,
            &st.interner,
            st.allow_test_harness && u.id == entry_unit,
            &mut st.diagnostics,
        );
    }
    cycle_graph
}

fn select_workspace_prelude(
    manifest: Option<&PackageManifest>,
    st: &mut LoaderState<'_>,
) -> (PreludeConfig, Vec<UnitId>) {
    let manifest_prelude_uid = manifest
        .and_then(|m| m.prelude.as_ref())
        .and_then(|segs| st.loaded_by_dotted.get(&segs.join(".")).copied());
    let mut cfg = zed_check::standard_prelude_with_collections(&mut st.interner);
    if let Some(pid) = manifest_prelude_uid {
        (cfg, vec![pid])
    } else {
        let emb = PreludeConfig::embedded_standard(&mut st.interner);
        cfg.unit_types = emb.unit_types;
        cfg.unit_structs = emb.unit_structs;
        cfg.unit_values = emb.unit_values;
        (cfg, Vec::new())
    }
}

pub(super) fn resolve_and_check_grants(
    entry_unit: UnitId,
    manifest: Option<&PackageManifest>,
    manifest_file_id: Option<FileId>,
    manifest_source: Option<&str>,
    grant_policy: GrantPolicy,
    cycle_graph: &UnitGraph,
    st: &mut LoaderState<'_>,
) -> (Option<ResolvedWorkspace>, Vec<UnitId>) {
    let (prelude, prelude_units) = select_workspace_prelude(manifest, st);
    let inputs: Vec<WorkspaceUnitInput<'_>> = st
        .units
        .iter()
        .map(|u| WorkspaceUnitInput {
            unit: u.id,
            arena: &u.parsed.arena,
            top_decls: &u.parsed.top_decls,
        })
        .collect();
    let ws_res = resolve_workspace_with_prelude(
        &mut st.graph,
        &inputs,
        &st.interner,
        &prelude,
        &prelude_units,
    );
    let compile_order = ws_res.compile_order.clone();
    st.diagnostics
        .extend_docs(resolve_errors_to_docs(&ws_res.errors, &st.interner));
    if let Some(root_pkg) = st.package_root.as_deref() {
        let violations = check_workspace_all_grants(&WorkspaceGrantCtx {
            entry_unit,
            root_pkg,
            manifest,
            grant_policy,
            cycle_graph,
            ws_res: &ws_res,
            units: &st.units,
            dep_manifests: &st.dep_manifests,
            interner: &st.interner,
        });
        st.diagnostics.extend_docs(
            violations
                .iter()
                .map(|v| grant_violation_to_doc(v, manifest, manifest_file_id, manifest_source)),
        );
    }
    (Some(ws_res), compile_order)
}

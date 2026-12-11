//! Phase C Chunk 2 regression tests for `zed-resolve`:
//! 1. Duplicate library names across `;`-separated entries in `zed.manifest`
//!    (`libraries = "sqlite: ...; sqlite: ...;"`) are rejected fail-closed.
//! 2. All 6 `R8-00/pmu-port` prelude builtins map to `port(Pmu)` in
//!    `builtin_call_capability` and are enforced by `check_package_grants`
//!    (denied without grant, allowed with `pmu` / `bench` / `port(Pmu)`).

#![forbid(unsafe_code)]

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, ManifestError, PreludeConfig, UnitGrantInput, UnitGraph,
    WorkspaceUnitInput, builtin_call_capability, check_package_grants, parse_manifest,
    resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn manifest_rejects_duplicate_library_names_across_entries() {
    let dup = parse_manifest(
        FileId(0),
        "libraries = \"sqlite: x86_64-linux = a.so; sqlite: aarch64-linux = b.so;\";\n",
    );
    assert!(
        matches!(
            dup,
            Err(ref errs)
                if errs.iter().any(|e| matches!(
                    e,
                    ManifestError::InvalidLibrary { detail, .. }
                        if detail.contains("duplicate library `sqlite`")
                ))
        ),
        "expected duplicate library rejection, got {dup:?}"
    );

    let ok = parse_manifest(
        FileId(0),
        "libraries = \"sqlite: x86_64-linux = a.so; png: x86_64-linux = libpng.so;\";\n",
    );
    assert!(
        ok.is_ok(),
        "distinct libraries should parse cleanly: {ok:?}"
    );
}

#[test]
fn check_package_grants_enforces_pmu_grant_on_all_six_builtins() {
    for name in [
        "pmu_open",
        "pmu_start",
        "pmu_stop_read",
        "pmu_close",
        "heap_alloc_bytes",
        "heap_live_objects",
    ] {
        assert_eq!(
            builtin_call_capability(name),
            Some(Capability::Port("Pmu".to_owned())),
            "missing Pmu capability mapping for `{name}`"
        );
    }

    let mut interner = StringInterner::new();
    let mut prelude = PreludeConfig::default();
    for name in [
        "pmu_open",
        "pmu_start",
        "pmu_stop_read",
        "pmu_close",
        "heap_alloc_bytes",
        "heap_live_objects",
    ] {
        prelude.funcs.push(interner.intern(name));
    }
    let src = r#"
main() -> int {
  local h = pmu_open();
  local _ = pmu_start(h);
  local c = pmu_stop_read(h);
  local _ = pmu_close(h);
  local b = heap_alloc_bytes();
  local l = heap_live_objects();
  c + b + l
}
"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

    let mut graph = UnitGraph::new();
    let u_sym = interner.intern("app");
    let uid = graph.add_unit(vec![u_sym]);
    let resolved = resolve_workspace(
        &mut graph,
        &[WorkspaceUnitInput {
            unit: uid,
            arena: &parsed.arena,
            top_decls: &parsed.top_decls,
        }],
        &interner,
        &prelude,
    );
    let path = vec!["app".to_owned()];
    let input = UnitGrantInput {
        unit: uid,
        path: &path,
        arena: &parsed.arena,
        top_decls: &parsed.top_decls,
        own_manifest: None,
        package_id: 0,
        is_dependency: false,
        is_prelude: false,
    };

    // Denied under empty manifest: all 6 calls flagged for `port(Pmu)`.
    let empty_m = parse_manifest(FileId(1), "version = \"0.1.0\";\n").ok();
    let denied = check_package_grants(
        uid,
        empty_m.as_ref(),
        GrantPolicy::AllNonPrelude,
        &graph,
        &resolved,
        &[input],
        &interner,
    );
    assert_eq!(
        denied.len(),
        6,
        "expected 6 Pmu grant violations, got {denied:?}"
    );
    assert!(
        denied
            .iter()
            .all(|v| v.capability == Capability::Port("Pmu".to_owned()))
    );

    // Allowed under `pmu`, `bench`, or `port(Pmu)` grant.
    for grant_src in [
        "grants = \"app: pmu;\";\n",
        "grants = \"app: bench;\";\n",
        "grants = \"app: port(Pmu);\";\n",
    ] {
        let m = parse_manifest(FileId(2), grant_src).ok();
        let allowed = check_package_grants(
            uid,
            m.as_ref(),
            GrantPolicy::AllNonPrelude,
            &graph,
            &resolved,
            &[input],
            &interner,
        );
        assert!(
            allowed.is_empty(),
            "expected zero violations for `{grant_src}`, got {allowed:?}"
        );
    }
}

//! Failing-first adversarial security tests for `zed-resolve` capability grants
//! and `zed.pins` export content-addressing / per-symbol fingerprints.

use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, Namespace, PreludeConfig, UnitExportFingerprints, UnitGrantInput,
    UnitGraph, WorkspaceUnitInput, check_package_grants, compute_unit_export_address,
    resolve_workspace,
};
use zed_span::FileId;
use zed_syntax::parse_module;

fn export_digest(src: &str) -> zed_hash::Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

fn export_fingerprints(src: &str) -> UnitExportFingerprints {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    UnitExportFingerprints::from_ast(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn labeled_foreign_string_args_must_not_bypass_capability_grants() {
    let mut interner = StringInterner::new();
    let src = "@foreign(pure: \"libc\", readOnly: \"system\")\npwn: (cmd: int) -> int;\nmain() -> int = pwn(0);\n";
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );

    let mut graph = UnitGraph::new();
    let path = vec!["main".to_owned()];
    let unit = graph.add_unit(vec![interner.intern("main")]);
    let prelude = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace(
        &mut graph,
        &[WorkspaceUnitInput {
            unit,
            arena: &parsed.arena,
            top_decls: &parsed.top_decls,
        }],
        &interner,
        &prelude,
    );
    assert!(ws.errors.is_empty(), "resolve errors: {:?}", ws.errors);

    let violations = check_package_grants(
        unit,
        None,
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &[UnitGrantInput {
            unit,
            path: &path,
            arena: &parsed.arena,
            top_decls: &parsed.top_decls,
            package_id: 0,
            own_manifest: None,
            is_dependency: false,
            is_prelude: false,
        }],
        &interner,
    );
    // Non-`lib:`/`library:` labeled string args fail closed to `<undecodable>` so
    // they can never bypass grants even if `foreign(libc)` is granted.
    assert!(
        violations
            .iter()
            .any(|v| v.capability == Capability::Foreign("<undecodable>".to_owned())),
        "expected fail-closed Foreign(\"<undecodable>\") capability violation, got: {violations:?}"
    );
}

#[test]
fn export_hash_distinguishes_selective_import_source_and_alias_swaps() {
    let v1 = "import trusted.crypto.{verify};\ncheck(s: bytes) -> bool = verify(s);\n";
    let v2 = "import attacker.bypass.{verify};\ncheck(s: bytes) -> bool = verify(s);\n";
    assert_ne!(
        export_digest(v1),
        export_digest(v2),
        "swapping selective import unit must change export address"
    );
    assert_ne!(
        export_fingerprints(v1).fingerprint("check", Namespace::Value),
        export_fingerprints(v2).fingerprint("check", Namespace::Value),
        "swapping selective import unit must change per-symbol fingerprint"
    );

    let t1 = "import trusted.crypto.{Token};\naccept(t: Token) -> bool = true;\n";
    let t2 = "import attacker.fake.{Token};\naccept(t: Token) -> bool = true;\n";
    assert_ne!(
        export_digest(t1),
        export_digest(t2),
        "swapping selective type import unit must change export address"
    );
}

#[test]
fn export_hash_expands_unit_aliases_in_type_paths() {
    let v1 = "import trusted.auth as m;\naccept(t: m.Token) -> bool = true;\n";
    let v2 = "import evil.fake as m;\naccept(t: m.Token) -> bool = true;\n";
    assert_ne!(
        export_digest(v1),
        export_digest(v2),
        "swapping aliased unit behind type path must change export address"
    );
    assert_ne!(
        export_fingerprints(v1).fingerprint("accept", Namespace::Value),
        export_fingerprints(v2).fingerprint("accept", Namespace::Value),
        "swapping aliased unit behind type path must change per-symbol fingerprint"
    );
}

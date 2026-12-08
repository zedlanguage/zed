//! Regression tests for canonical export hashing of parser type side tables
//! (`array_type_dims`, `arrow_domain_upper`, `type_bounds`, `type_facets`,
//! `type_matching_grammar`, `is_any_tuple_type`, `is_any_payload_atom`) and
//! name resolution inside bounded morphism upper bounds `L .. U -> R`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{
    Namespace, PreludeConfig, ResolveError, compute_unit_export_address, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::parse_module;

fn hash_unit(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors on `{src}`: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

fn assert_all_distinct(label: &str, variants: &[&str]) {
    let mut seen: BTreeSet<[u8; 32]> = BTreeSet::new();
    for (idx, src) in variants.iter().enumerate() {
        let digest = hash_unit(src);
        assert!(
            seen.insert(*digest.as_bytes()),
            "{label}: variant {idx} collided with an earlier export hash: `{src}`"
        );
    }
}

#[test]
fn export_hash_distinguishes_array_shape_dims_and_local_extents() {
    assert_all_distinct(
        "array_type_dims",
        &[
            "type Payload = [int];",
            "type Payload = [int; 1];",
            "type Payload = [int; 2];",
            "type Payload = [int; 1, 2];",
            "type Payload = [int; rows: 1];",
            "type Payload = [int; cols: 1];",
            "type Payload = [int; _];",
            "type Payload = [int; rows: _];",
        ],
    );
    assert_all_distinct(
        "array_local_extent",
        &[
            "local N = 4;\ntype Payload = [int; N];",
            "local N = 8;\ntype Payload = [int; N];",
        ],
    );
}

#[test]
fn export_hash_distinguishes_arrow_upper_bounds_facets_and_grammar() {
    assert_all_distinct(
        "arrow_domain_upper",
        &[
            "type M = 0 -> int;",
            "type M = 0 .. 5 -> int;",
            "type M = 0 .. 9 -> int;",
            "type M = 0 .. _ -> int;",
        ],
    );
    assert_all_distinct(
        "arrow_local_upper",
        &[
            "local type Hi = int[0..<5];\ntype M = 0 .. Hi -> int;",
            "local type Hi = int[0..<9];\ntype M = 0 .. Hi -> int;",
        ],
    );
    assert_all_distinct(
        "type_bounds",
        &[
            "type B = T;",
            "type B = T for T in int[0..=5];",
            "type B = T for T in int[0..=9];",
            "local type Lim = int[0..=5];\ntype B = T for T in Lim;",
            "local type Lim = int[0..=9];\ntype B = T for T in Lim;",
        ],
    );
    assert_all_distinct(
        "type_facets_and_grammar",
        &[
            "type D = f64;",
            "type D = f64 with units(\"m\");",
            "type D = f64 with units(\"s\");",
            "local u = \"m\";\ntype D = f64 with units(u);",
            "local u = \"s\";\ntype D = f64 with units(u);",
            "local tag = \"m\";\ntype D = f64 with units(tag:);",
            "local tag = \"s\";\ntype D = f64 with units(tag:);",
            "type P = Utf8String;",
            "type P = Utf8String matching grammar { alpha+ };",
            "type P = Utf8String matching grammar { digit+ };",
        ],
    );
}

#[test]
fn export_hash_distinguishes_any_tuple_and_any_payload_and_preserves_plain_stability() {
    assert_all_distinct(
        "wildcard_type_flags",
        &[
            "type T = ();",
            "type T = (..);",
            "type T = #ok;",
            "type T = #ok(..);",
        ],
    );

    // Plain units remain alpha-equivalent on local binders, while public param renames change the export hash (A7).
    let a = hash_unit(
        "type Pair = (int, [int]);\n\
         add(x: int, z: int) -> int = { local a = x + z; a };",
    );
    let b_local_rename = hash_unit(
        "type Pair = (int, [int]);\n\
         add(x: int, z: int) -> int = { local b = x + z; b };",
    );
    let c_pub_rename = hash_unit(
        "type Pair = (int, [int]);\n\
         add(y: int, w: int) -> int = { local b = y + w; b };",
    );
    assert_eq!(a, b_local_rename);
    assert_ne!(a, c_pub_rename);
}

#[test]
fn resolver_walks_bounded_arrow_upper_domain_names() {
    let mut interner = Interner::new();
    let bad_src = "f(m: 0 .. MissingUpper -> int) -> int = 0;";
    let parsed = parse_module(FileId(0), bad_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let has_missing = resolved.errors.iter().any(|e| {
        matches!(
            e,
            ResolveError::UnresolvedName {
                name,
                namespace: Namespace::Type,
                ..
            } if interner.resolve(*name) == Some("MissingUpper")
        )
    });
    assert!(
        has_missing,
        "expected unresolved type error for `MissingUpper`, got {:?}",
        resolved.errors
    );

    // Positive control: a defined type in the upper bound resolves cleanly.
    let mut ok_int = Interner::new();
    let ok_src = "type KnownUpper = int[0..=5];\nf(m: 0 .. KnownUpper -> int) -> int = 0;";
    let ok_parsed = parse_module(FileId(0), ok_src, &mut ok_int);
    assert!(ok_parsed.errors.is_empty(), "{:?}", ok_parsed.errors);
    let ok_prelude = PreludeConfig::standard(&mut ok_int);
    let ok_res = resolve_unit(&ok_parsed.arena, &ok_parsed.top_decls, &ok_int, &ok_prelude);
    assert!(
        ok_res.errors.is_empty(),
        "defined upper bound should resolve cleanly: {:?}",
        ok_res.errors
    );
}

#[test]
fn export_hash_local_scc_tracks_refs_inside_type_side_tables() {
    // Local helper types appearing BEFORE their local dependencies in side tables
    // must still record SCC edges so hashes are declaration-order invariant and
    // sensitive to dependency value changes across all 4 side-table ref kinds.
    let pairs: &[(&str, &str, &str, &str)] = &[
        (
            "array_dims_local_dep",
            "local type Buf = [int; N, _];\nlocal N = 4;\ntype Out = Buf;",
            "local N = 4;\nlocal type Buf = [int; N, _];\ntype Out = Buf;",
            "local type Buf = [int; N, _];\nlocal N = 8;\ntype Out = Buf;",
        ),
        (
            "arrow_upper_local_dep",
            "local type M = 0 .. Hi -> int;\nlocal type Hi = int[0..<5];\ntype Out = M;",
            "local type Hi = int[0..<5];\nlocal type M = 0 .. Hi -> int;\ntype Out = M;",
            "local type M = 0 .. Hi -> int;\nlocal type Hi = int[0..<9];\ntype Out = M;",
        ),
        (
            "type_bounds_local_dep",
            "local type B = T for T in Lim;\nlocal type Lim = int[0..=5];\ntype Out = B;",
            "local type Lim = int[0..=5];\nlocal type B = T for T in Lim;\ntype Out = B;",
            "local type B = T for T in Lim;\nlocal type Lim = int[0..=9];\ntype Out = B;",
        ),
        (
            "type_facets_value_local_dep",
            "local type D = f64 with units(u);\nlocal u = \"m\";\ntype Out = D;",
            "local u = \"m\";\nlocal type D = f64 with units(u);\ntype Out = D;",
            "local type D = f64 with units(u);\nlocal u = \"s\";\ntype Out = D;",
        ),
        (
            "type_facets_punned_local_dep",
            "local type D = f64 with units(tag:);\nlocal tag = \"m\";\ntype Out = D;",
            "local tag = \"m\";\nlocal type D = f64 with units(tag:);\ntype Out = D;",
            "local type D = f64 with units(tag:);\nlocal tag = \"s\";\ntype Out = D;",
        ),
    ];

    for &(label, forward, reversed, modified) in pairs {
        let h_fwd = hash_unit(forward);
        let h_rev = hash_unit(reversed);
        let h_mod = hash_unit(modified);
        assert_eq!(
            h_fwd, h_rev,
            "{label}: local side-table dependency must be declaration-order invariant"
        );
        assert_ne!(
            h_fwd, h_mod,
            "{label}: local side-table dependency must reflect callee value changes"
        );
    }
}

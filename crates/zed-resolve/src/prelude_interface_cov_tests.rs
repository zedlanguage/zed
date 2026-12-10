use super::*;
use crate::prelude_interface::{
    PRELUDE_INTERFACE_VERSION, PreludeDeclInterface, PreludeDeclKind, PreludeInterface,
    PreludeInterfaceError, PreludeUnitInterface,
};
use crate::prelude_interface_verify::{populate_decl_deps, verify_against_unit_sources};
use crate::prelude_load::load_embedded_prelude;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::StringInterner;

fn sign_payload(payload: &[u8]) -> Vec<u8> {
    let mut framed = payload.to_vec();
    let tag = compute_interface_integrity_digest(payload);
    framed.extend_from_slice(tag.as_bytes());
    framed
}

fn minimal_unit() -> PreludeUnitInterface {
    PreludeUnitInterface {
        path: vec!["prelude".to_owned(), "mini".to_owned()],
        dotted: "prelude.mini".to_owned(),
        source_hash: Digest::from_bytes([1u8; Digest::LEN]),
        export_address: Digest::from_bytes([2u8; Digest::LEN]),
        public_values: vec!["a".to_owned(), "b".to_owned()],
        public_types: vec!["T".to_owned(), "U".to_owned()],
        public_structs: vec!["S".to_owned(), "V".to_owned()],
        unary_funcs: vec!["u1".to_owned(), "u2".to_owned()],
        local_values: vec!["lv1".to_owned(), "lv2".to_owned()],
        local_types: vec!["LT1".to_owned(), "LT2".to_owned()],
    }
}

fn minimal_decl(unit_idx: u16, name: &str, deps: Vec<u32>) -> PreludeDeclInterface {
    PreludeDeclInterface {
        unit_idx,
        name: name.to_owned(),
        kind: PreludeDeclKind::Value,
        is_local: false,
        is_unary: false,
        span_start: 0,
        span_end: 5,
        deps,
    }
}

#[test]
fn decode_interface_exercises_every_signed_eof_and_table_validation_branch() {
    let u = minimal_unit();
    let d0 = minimal_decl(0, "a", vec![]);
    let d1 = minimal_decl(0, "b", vec![0]);
    let iface = PreludeInterface::assemble(
        PRELUDE_INTERFACE_VERSION,
        Digest::from_bytes([3u8; Digest::LEN]),
        vec![u.clone()],
        vec![d0.clone(), d1.clone()],
    );
    let encoded = encode_interface(&iface);
    let payload = &encoded[..encoded.len() - Digest::LEN];

    // 1. Every truncated signed payload offset hits all Cursor/read_unit/read_decl `?` EOF arms.
    for cut in 12..payload.len() {
        let truncated = sign_payload(&payload[..cut]);
        assert!(
            decode_interface(&truncated).is_err(),
            "signed truncation at {cut} must fail"
        );
    }

    // 2. Trailing bytes rejected cleanly.
    let mut with_tail = payload.to_vec();
    with_tail.push(0xaa);
    assert!(matches!(
        decode_interface(&sign_payload(&with_tail)),
        Err(PreludeInterfaceError::TrailingBytes { remaining: 1 })
    ));

    // 3. Unsorted table rejections for EVERY table field on PreludeUnitInterface.
    type UnitMutator = (&'static str, fn(&mut PreludeUnitInterface));
    let unsorted_mutators: [UnitMutator; 6] = [
        ("public_values", |u| {
            u.public_values = vec!["z".into(), "a".into()]
        }),
        ("public_types", |u| {
            u.public_types = vec!["Z".into(), "A".into()]
        }),
        ("public_structs", |u| {
            u.public_structs = vec!["Z".into(), "A".into()]
        }),
        ("unary_funcs", |u| {
            u.unary_funcs = vec!["z".into(), "a".into()]
        }),
        ("local_values", |u| {
            u.local_values = vec!["z".into(), "a".into()]
        }),
        ("local_types", |u| {
            u.local_types = vec!["Z".into(), "A".into()]
        }),
    ];
    for (tbl, mutate) in unsorted_mutators {
        let mut bad_u = u.clone();
        mutate(&mut bad_u);
        let bad = PreludeInterface::assemble(
            PRELUDE_INTERFACE_VERSION,
            Digest::from_bytes([3u8; Digest::LEN]),
            vec![bad_u],
            vec![d0.clone()],
        );
        let bytes = encode_interface(&bad);
        assert!(
            matches!(
                decode_interface(&bytes),
                Err(PreludeInterfaceError::UnsortedTable { table }) if table == tbl
            ),
            "expected UnsortedTable({tbl})"
        );
    }

    // 4. Invalid decl unit_idx, span, unsorted deps, OOB dep_idx.
    let bad_unit_idx = PreludeInterface::assemble(
        PRELUDE_INTERFACE_VERSION,
        Digest::from_bytes([3u8; Digest::LEN]),
        vec![u.clone()],
        vec![minimal_decl(9, "a", vec![])],
    );
    assert!(matches!(
        decode_interface(&encode_interface(&bad_unit_idx)),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "unit_idx",
            ..
        })
    ));

    // Also exercise verify_against_unit_sources InvalidIndex("unit_idx") & populate_decl_deps OOB unit_idx!
    let mut u_match = u.clone();
    u_match.source_hash = Hasher::hash_str(Domain::Source, "a() = 1;");
    let bad_unit_for_verify = PreludeInterface::assemble(
        PRELUDE_INTERFACE_VERSION,
        Digest::from_bytes([3u8; Digest::LEN]),
        vec![u_match],
        vec![minimal_decl(9, "a", vec![])],
    );
    let specs: [(&[&str], &str, &str); 1] = [(&["prelude", "mini"], "prelude.mini", "a() = 1;")];
    assert!(matches!(
        verify_against_unit_sources(&bad_unit_for_verify, &specs),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "unit_idx",
            ..
        })
    ));

    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 1);
    let mut decls_with_oob = vec![minimal_decl(999, "orphan", vec![])];
    populate_decl_deps(&loaded, &mut decls_with_oob);
    assert!(decls_with_oob[0].deps.is_empty());
}

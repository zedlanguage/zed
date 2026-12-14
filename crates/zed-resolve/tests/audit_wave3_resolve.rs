//! Adversarial audit regressions and coverage closure for `zed-resolve`.

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_resolve::{
    Namespace, PRELUDE_INTERFACE_MAGIC, PRELUDE_INTERFACE_VERSION, PreludeConfig, PreludeInterface,
    PreludeInterfaceError, SymbolQueryKey, UnitExportFingerprints, UnitId,
    compute_interface_integrity_digest, compute_unit_export_address, extract_unit_symbol_queries,
    load_prelude_units, resolve_unit,
};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

fn resolve_src(
    src: &str,
    mode: SyntaxMode,
) -> (Interner, zed_syntax::ParseOutput, zed_resolve::ResolvedUnit) {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(1), src, &mut interner, mode);
    let prelude = PreludeConfig::default();
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, parsed, resolved)
}

fn export_addr(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(1), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn bug1_interface_import_export_hash_frames_arity_and_arg_names() {
    let split_1_2 = "interface A(T) { x: T }\ninterface B(U, V) { y: U, z: V }\ninterface X { import A(int), import B(str, bool) }\n";
    let split_2_1 = "interface A(T, U) { x: T, w: U }\ninterface B(V) { z: V }\ninterface X { import A(int, str), import B(bool) }\n";
    let h1 = export_addr(split_1_2);
    let h2 = export_addr(split_2_1);
    assert_ne!(
        h1, h2,
        "InterfaceMember::Import arity boundary must affect export hash"
    );

    let named_t = "interface A(T) { x: T }\ninterface X { import A(T: int) }\n";
    let named_u = "interface A(U) { x: U }\ninterface X { import A(U: int) }\n";
    assert_ne!(
        export_addr(named_t),
        export_addr(named_u),
        "InterfaceMember::Import named type arg labels must affect export hash"
    );
}

#[test]
fn bug2_export_hash_queries_records_interface_import_and_stmt_emit() {
    let src = "\
import dep;
import wild;
import sel.{pick};
interface Derived { import dep.Base(int) }
struct Wrap { import dep.S(int) }
f(x: int) -> int {
    emit dep.out <- x;
    dep.out[0] <- x;
    a = x.ufcs_m();
    b = dep.g(x:);
    a + b
}
";
    let (interner, parsed, resolved) = resolve_src(src, SyntaxMode::DotAssign);
    let unit_names: FastHashMap<UnitId, String> =
        [(UnitId(0), "main".to_owned())].into_iter().collect();
    let upstream: FastHashMap<String, UnitExportFingerprints> = FastHashMap::default();
    let q = extract_unit_symbol_queries(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        &unit_names,
        &[],
        |u| upstream.get(u),
    );
    let has = |u: &str, s: &str, ns: Namespace| {
        q.entries().iter().any(|e| {
            e.key
                == SymbolQueryKey {
                    target_unit: u.to_owned(),
                    symbol_name: s.to_owned(),
                    namespace: ns,
                }
        })
    };
    assert!(
        has("dep", "Base", Namespace::Type),
        "missing InterfaceMember::Import query"
    );
    assert!(
        has("dep", "S", Namespace::Type),
        "missing StructField::Import query"
    );
    assert!(
        has("dep", "out", Namespace::Value),
        "missing Stmt::Emit / Stmt::Push query"
    );
    assert!(
        has("sel", "pick", Namespace::Value),
        "missing selective value query"
    );
    assert!(
        has("sel", "pick", Namespace::Type),
        "missing selective type query"
    );
}

#[test]
fn walk_spec_interfaces_laws_proofs_and_nested_decls() {
    let src = "\
interface Base(T) {
    zero: T,
    law id(a: T = 0) = a == zero
}
interface Sub(U) {
    import Base(U),
    one: U,
    law non_eq(x: U) = x != zero
}
struct Boxed(T) {
    v: T,
    law non_neg(b: int) = b >= 0
}
f(x: int) -> int {
    law local_law(y: int) = y == y proof { true }
    local law priv_law(z: int) = z == z proof { true }
    law dup_law(a: int) = a == a;
    law dup_law(a: int) = a == a;
    proof local_pf { true }
    local proof priv_pf { true }
    proof dup_pf { true }
    proof dup_pf { true }
    proof { true }
    x
} proof { true }
";
    let (interner, parsed, resolved) = resolve_src(src, SyntaxMode::Legacy);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !resolved.errors.is_empty(),
        "expected duplicate law/proof errors"
    );
    let _ = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
}

#[test]
fn walk_gen_dot_unused_and_expr_paths() {
    let legacy_src = "\
f(n: int) -> int {
    (a, b) = (1, 2);
    r = loop {
        initial s: int = 0;
        initial p, q = (1, 2);
        while s < n;
        helper(k: int) -> int = k + 1;
        s' = helper(s);
        p' = p + q;
        q' = q + 1;
    };
    type Dup = int;
    type Dup = str;
    struct Inner { v: int }
    Inner.m() -> int = 1;
    g = ((x: int, y: int) -> x + y);
    h = (((a, b): (int, int)) -> a + b);
    arch = target::arch;
    s = \"val={a}\";
    rng = 0..=n;
    g(a, b) + r.s
}
";
    let (_, p_leg, _) = resolve_src(legacy_src, SyntaxMode::Legacy);
    assert!(
        p_leg.errors.is_empty(),
        "legacy parse errors: {:?}",
        p_leg.errors
    );

    let dot_src = "\
@tag(flag:)
type Pos = (v: int[>= 0, 1..=10, finite, custom_pred] where v > 0);
type Named = int where it > 0;
p[0] <- 1;
f(x: int) -> int {
    dead = 42;
    .out = x;
    r = loop {
        initial acc = 0;
        initial unused_state = 1;
        while acc < x;
        acc' = acc + 1;
        unused_state' = unused_state + 1;
    };
    r.acc + out
}
";
    let (_, p_dot, r_dot) = resolve_src(dot_src, SyntaxMode::DotAssign);
    assert!(
        p_dot.errors.is_empty(),
        "dot parse errors: {:?}",
        p_dot.errors
    );
    assert!(
        !r_dot.errors.is_empty(),
        "expected unused binding diagnostics"
    );
}

fn resign_frame(mut payload: Vec<u8>) -> Vec<u8> {
    let tag = compute_interface_integrity_digest(&payload);
    payload.extend_from_slice(tag.as_bytes());
    payload
}

#[test]
fn prelude_interface_codec_and_verify_negative_controls() {
    let src_a = "type Alias = int;\nstruct Boxed { v: int }\nlocal priv = 1;\n(_, pub_v) = (0, 2);\n1 + 1;\n";
    let specs: &[(&[&str], &str, &str)] = &[(&["core", "a"], "core.a", src_a)];
    let iface = PreludeInterface::from_units(specs, 10);
    assert!(iface.verify_against_sources(specs).is_ok());

    let encoded = iface.encode_binary();
    let decoded = PreludeInterface::decode_binary(&encoded).expect("valid decode");
    assert_eq!(decoded.units().len(), 1);

    // 1. UnexpectedEof (too short)
    assert!(matches!(
        PreludeInterface::decode_binary(&[0u8; 8]),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));
    // 2. InvalidMagic
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        PreludeInterface::decode_binary(&bad_magic),
        Err(PreludeInterfaceError::InvalidMagic)
    ));
    // 3. UnsupportedVersion
    let mut bad_ver = encoded.clone();
    bad_ver[8..12].copy_from_slice(&999u32.to_le_bytes());
    assert!(matches!(
        PreludeInterface::decode_binary(&bad_ver),
        Err(PreludeInterfaceError::UnsupportedVersion { .. })
    ));
    // 4. IntegrityMismatch
    let mut bad_tag = encoded.clone();
    let last = bad_tag.len() - 1;
    bad_tag[last] ^= 0x01;
    assert!(matches!(
        PreludeInterface::decode_binary(&bad_tag),
        Err(PreludeInterfaceError::IntegrityMismatch { .. })
    ));
    // 5. TrailingBytes (resigned)
    let mut trailing = encoded[..encoded.len() - Digest::LEN].to_vec();
    trailing.push(0xAA);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(trailing)),
        Err(PreludeInterfaceError::TrailingBytes { remaining: 1 })
    ));
    // 6. Truncated payload (resigned)
    let trunc = encoded[..46].to_vec();
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(trunc)),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));
    // 7. Verify mismatches: UnitCountMismatch, UnitPathMismatch, SourceHashMismatch
    assert!(matches!(
        iface.verify_against_sources(&[]),
        Err(PreludeInterfaceError::UnitCountMismatch {
            expected: 0,
            actual: 1
        })
    ));
    assert!(matches!(
        iface.verify_against_sources(&[(&["core", "b"], "core.b", src_a)]),
        Err(PreludeInterfaceError::UnitPathMismatch { .. })
    ));
    assert!(matches!(
        iface.verify_against_sources(&[(&["core", "a"], "core.a", "type Alias = str;\n")]),
        Err(PreludeInterfaceError::SourceHashMismatch { .. })
    ));
}

#[test]
fn prelude_interface_codec_structural_tamper_checks() {
    let src_a = "foo() -> int = 1;\nbar() -> int = foo();\n";
    let specs: &[(&[&str], &str, &str)] = &[(&["core", "a"], "core.a", src_a)];
    let iface = PreludeInterface::from_units(specs, 20);
    let encoded = iface.encode_binary();
    let payload = &encoded[..encoded.len() - Digest::LEN];

    // ContentHashMismatch via tampered content_hash in header (bytes 12..44)
    let mut bad_ch = payload.to_vec();
    bad_ch[12] ^= 0x55;
    let dec_ch =
        PreludeInterface::decode_binary(&resign_frame(bad_ch)).expect("decodes structurally");
    assert!(matches!(
        dec_ch.verify_against_sources(specs),
        Err(PreludeInterfaceError::ContentHashMismatch { .. })
    ));

    // InvalidUtf8: craft minimal payload with 1 unit whose first path segment has 0xFF
    let mut bad_utf8 = payload[..44].to_vec();
    bad_utf8.extend_from_slice(&1u32.to_le_bytes()); // 1 unit
    bad_utf8.extend_from_slice(&1u32.to_le_bytes()); // path len = 1
    bad_utf8.extend_from_slice(&1u32.to_le_bytes()); // str len = 1
    bad_utf8.push(0xFF); // invalid UTF-8
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(bad_utf8)),
        Err(PreludeInterfaceError::InvalidUtf8 { .. })
    ));
}

#[test]
fn prelude_load_explicit_units_and_none_source() {
    let src_pre = "type PType = int;\nlocal type LType = str;\nstruct PStruct { a: int }\npfn(x: int) -> int = x;\n(_, pval) = (0, 1);\nlocal lval = 2;\n";
    let mut interner = Interner::new();
    let loaded = load_prelude_units(&[(&["pre"], "pre", src_pre)], &mut interner, 100);

    let user_src =
        "pfn(x: int) -> int = x + 1;\ntype PType = PStruct;\nmain() -> int = pfn(pval);\n";
    let parsed = parse_module(FileId(200), user_src, &mut interner);
    assert!(parsed.errors.is_empty());

    let empty_cfg = PreludeConfig::default();
    let r_none = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &empty_cfg);
    assert!(
        !r_none.errors.is_empty(),
        "pval should be undefined with empty prelude"
    );

    let loaded_cfg = loaded.to_prelude_config(&mut interner);
    let r_units = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &loaded_cfg);
    assert!(
        r_units.errors.is_empty(),
        "explicit prelude units errors: {:?}",
        r_units.errors
    );
}

#[test]
fn walk_spec_local_refs_and_walk_gen_unused_closure() {
    let src = "\
interface Base(T) { zero: T }
local interface LSub { import Base(int) }
local struct LBox {
    v: int,
    law non_neg(x: int) = x >= 0
}
local lem() { emit 1; }
struct Point { x: int }
Point.get() -> int = this.x;
pub_use(b: LBox) -> int {
    lem();
    b.v
}
pair_sum((a, b): (int, int)) -> int = a + b;
local ov(x: int) -> int = x;
local ov(x: str) -> str = x;
use_ov() -> int {
    unused_val = 99;
    has_i = target::has_intrinsic;
    chk = 1 is int;
    r = loop {
        initial .acc = 0;
        initial dead_init = 1;
        while acc < 3;
        @pure
        inner(k: int) -> int = k + 1;
        .acc' = inner(acc);
        dead_init' = 2;
        fresh' = 3;
    };
    ov(1) + r.acc
}
";
    let (interner, parsed, resolved) = resolve_src(src, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        !resolved.errors.is_empty(),
        "expected unused binding in use_ov"
    );
    let _ = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

fn push_str_vec(buf: &mut Vec<u8>, items: &[&str]) {
    buf.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for s in items {
        push_str(buf, s);
    }
}

fn push_unit_raw(buf: &mut Vec<u8>, path: &[&str], dotted: &str, pub_vals: &[&str]) {
    push_str_vec(buf, path);
    push_str(buf, dotted);
    buf.extend_from_slice(&[0u8; 32]); // source_hash
    buf.extend_from_slice(&[0u8; 32]); // export_address
    push_str_vec(buf, pub_vals);
    push_str_vec(buf, &[]);
    push_str_vec(buf, &[]);
    push_str_vec(buf, &[]);
    push_str_vec(buf, &[]);
    push_str_vec(buf, &[]);
}

#[expect(
    clippy::too_many_arguments,
    reason = "test helper matching binary decl wire layout"
)]
fn push_decl_raw(
    buf: &mut Vec<u8>,
    unit_idx: u16,
    name: &str,
    kind_tag: u8,
    is_local: u8,
    is_unary: u8,
    span_start: u32,
    span_end: u32,
    deps: &[u32],
) {
    buf.extend_from_slice(&unit_idx.to_le_bytes());
    push_str(buf, name);
    buf.push(kind_tag);
    buf.push(is_local);
    buf.push(is_unary);
    buf.extend_from_slice(&span_start.to_le_bytes());
    buf.extend_from_slice(&span_end.to_le_bytes());
    buf.extend_from_slice(&(deps.len() as u32).to_le_bytes());
    for d in deps {
        buf.extend_from_slice(&d.to_le_bytes());
    }
}

fn make_frame_header() -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(PRELUDE_INTERFACE_MAGIC);
    b.extend_from_slice(&PRELUDE_INTERFACE_VERSION.to_le_bytes());
    b.extend_from_slice(&[0u8; 32]); // content_hash
    b
}

#[test]
fn prelude_interface_codec_invalid_tags_and_unsorted_tables() {
    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&1u32.to_le_bytes());
    push_decl_raw(&mut p, 0, "x", 0x99, 0, 0, 0, 1, &[]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::InvalidTag { .. })
    ));

    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&1u32.to_le_bytes());
    push_decl_raw(&mut p, 0, "x", 0, 2, 0, 0, 1, &[]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::InvalidTag { .. })
    ));

    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["z", "a"]);
    p.extend_from_slice(&0u32.to_le_bytes());
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::UnsortedTable { .. })
    ));
}

#[test]
fn prelude_interface_codec_and_verify_invalid_indices_and_spans() {
    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&1u32.to_le_bytes());
    push_decl_raw(&mut p, 5, "x", 0, 0, 0, 0, 1, &[]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "unit_idx",
            ..
        })
    ));

    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&1u32.to_le_bytes());
    push_decl_raw(&mut p, 0, "x", 0, 0, 0, 10, 5, &[]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::InvalidSpan { .. })
    ));

    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&2u32.to_le_bytes());
    push_decl_raw(&mut p, 0, "x", 0, 0, 0, 0, 1, &[1, 0]);
    push_decl_raw(&mut p, 0, "y", 0, 0, 0, 0, 1, &[]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::UnsortedTable { table: "deps" })
    ));

    let mut p = make_frame_header();
    p.extend_from_slice(&1u32.to_le_bytes());
    push_unit_raw(&mut p, &["a"], "a", &["x"]);
    p.extend_from_slice(&1u32.to_le_bytes());
    push_decl_raw(&mut p, 0, "x", 0, 0, 0, 0, 1, &[99]);
    assert!(matches!(
        PreludeInterface::decode_binary(&resign_frame(p)),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "dep_idx",
            ..
        })
    ));

    let src_a = "x = 1;
";
    let iface = PreludeInterface::from_units(&[(&["a"], "a", src_a)], 1);
    let mut raw = iface.encode_binary();
    raw.truncate(raw.len() - Digest::LEN);
    let needle = 6u32.to_le_bytes();
    if let Some(pos) = raw.windows(4).rposition(|w| w == needle) {
        raw[pos..pos + 4].copy_from_slice(&999u32.to_le_bytes());
    }
    let bad_span = PreludeInterface::decode_binary(&resign_frame(raw)).expect("codec accepts");
    assert!(matches!(
        bad_span.verify_against_sources(&[(&["a"], "a", src_a)]),
        Err(PreludeInterfaceError::InvalidSpan { .. })
    ));
}

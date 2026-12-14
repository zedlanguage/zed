//! End-to-end integration tests for `R2-04/prelude-load` (precompiled binary
//! `PreludeInterface`, `O(1)` lookup parity vs fresh load, unary-UFCS field
//! filtering, and `SyntaxMode::DotAssign` prelude linking) plus `R9-01b/sketch-ide`
//! VS Code extension manifest/entrypoint verification.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PreludeDeclKind,
    PreludeInterface, PreludeInterfaceError, RunConfig, SyntaxMode,
    build_embedded_prelude_interface, compile_source_with_mode,
    compile_source_with_prelude_interface, might_reference_embedded_prelude,
    might_reference_prelude_interface, prepare_source_with_custom_interface,
    prepare_source_with_interface, prepare_source_with_mode, run_jit,
    verify_differential_with_mode,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_resolve::{
    EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_UNARY_FUNCS, EMBEDDED_PRELUDE_UNIT_EXPORTS,
    EMBEDDED_PRELUDE_UNITS, PRELUDE_INTERFACE_MAGIC, PRELUDE_INTERFACE_VERSION, PreludeConfig,
    compute_interface_integrity_digest, embedded_prelude_unit_mask, is_decl_unary_callable,
    is_embedded_prelude_export, is_embedded_prelude_unary_func, load_embedded_prelude,
    visit_code_ident_tokens,
};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn sign_frame(payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(payload.len() + Digest::LEN);
    out.extend_from_slice(payload);
    let tag = compute_interface_integrity_digest(payload);
    out.extend_from_slice(tag.as_bytes());
    out
}

fn push_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    push_u32(buf, u32::try_from(s.len()).unwrap_or(u32::MAX));
    buf.extend_from_slice(s.as_bytes());
}

fn push_str_vec(buf: &mut Vec<u8>, items: &[&str]) {
    push_u32(buf, u32::try_from(items.len()).unwrap_or(u32::MAX));
    for s in items {
        push_str(buf, s);
    }
}

type DeclOverride<'a> = (u16, &'a str, u8, u8, u8, u32, u32, &'a [u32]);

fn build_minimal_unit_payload(
    content_hash: Digest,
    source_hash: Digest,
    pub_vals: &[&str],
    decl_override: Option<DeclOverride<'_>>,
) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(PRELUDE_INTERFACE_MAGIC);
    push_u32(&mut buf, PRELUDE_INTERFACE_VERSION);
    buf.extend_from_slice(content_hash.as_bytes());
    // 1 unit
    push_u32(&mut buf, 1);
    push_str_vec(&mut buf, &["custom"]);
    push_str(&mut buf, "custom");
    buf.extend_from_slice(source_hash.as_bytes());
    buf.extend_from_slice(Digest::ZERO.as_bytes());
    push_str_vec(&mut buf, pub_vals);
    push_str_vec(&mut buf, &[]);
    push_str_vec(&mut buf, &[]);
    push_str_vec(&mut buf, &[]);
    push_str_vec(&mut buf, &[]);
    push_str_vec(&mut buf, &[]);
    if let Some((uidx, name, kind, is_loc, is_un, s0, s1, deps)) = decl_override {
        push_u32(&mut buf, 1);
        push_u16(&mut buf, uidx);
        push_str(&mut buf, name);
        buf.push(kind);
        buf.push(is_loc);
        buf.push(is_un);
        push_u32(&mut buf, s0);
        push_u32(&mut buf, s1);
        push_u32(&mut buf, u32::try_from(deps.len()).unwrap_or(u32::MAX));
        for &d in deps {
            push_u32(&mut buf, d);
        }
    } else {
        push_u32(&mut buf, 0);
    }
    buf
}

#[test]
fn prelude_interface_static_tables_and_fresh_load_exact_parity() {
    assert_eq!(EMBEDDED_PRELUDE_UNITS.len(), 8);
    assert_eq!(EMBEDDED_PRELUDE_UNIT_EXPORTS.len(), 8);
    assert!(
        EMBEDDED_PRELUDE_UNARY_FUNCS.windows(2).all(|w| w[0] < w[1]),
        "EMBEDDED_PRELUDE_UNARY_FUNCS must stay strictly sorted"
    );

    let mut interner = Interner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    let from_loaded = PreludeInterface::from_loaded(&loaded, &interner);
    let built = build_embedded_prelude_interface();
    assert_eq!(built, from_loaded);
    assert_eq!(built.format_version(), PRELUDE_INTERFACE_VERSION);
    assert_eq!(built.content_hash(), loaded.content_hash);
    assert_eq!(built.units().len(), 8);
    assert!(built.unit(0).is_some());
    assert!(built.unit(99).is_none());
    assert!(built.decl(0).is_some());
    assert!(built.decl(u32::MAX).is_none());
    assert!(built.verify_against_embedded().is_ok());

    // Static unary-callable table matches parsed AST unary signatures 100%.
    let mut actual_unary = BTreeSet::new();
    for unit in built.units() {
        for name in &unit.unary_funcs {
            actual_unary.insert(name.as_str());
        }
    }
    let expected_unary: BTreeSet<&str> = EMBEDDED_PRELUDE_UNARY_FUNCS.iter().copied().collect();
    assert_eq!(actual_unary, expected_unary);
    assert!(is_embedded_prelude_unary_func("is_even"));
    assert!(!is_embedded_prelude_unary_func("complex"));
    assert!(!is_embedded_prelude_unary_func("clamp"));
    assert!(!is_embedded_prelude_unary_func("no_such_fn"));
    assert!(is_embedded_prelude_export("complex"));
    assert!(!is_embedded_prelude_export("no_such_export"));

    // Static per-unit export tables match loaded prelude units 1-to-1.
    let mut union_exports = BTreeSet::new();
    for (idx, (&static_slice, unit)) in EMBEDDED_PRELUDE_UNIT_EXPORTS
        .iter()
        .zip(built.units().iter())
        .enumerate()
    {
        assert!(
            static_slice.windows(2).all(|w| w[0] < w[1]),
            "unit {idx} static export slice must stay strictly sorted"
        );
        let mut live_unit_exports: Vec<&str> = unit
            .public_types
            .iter()
            .chain(unit.public_values.iter())
            .map(String::as_str)
            .collect();
        live_unit_exports.sort_unstable();
        live_unit_exports.dedup();
        assert_eq!(static_slice, live_unit_exports.as_slice(), "unit {idx}");
        union_exports.extend(static_slice.iter().copied());
    }
    let expected_all: BTreeSet<&str> = EMBEDDED_PRELUDE_EXPORT_NAMES.iter().copied().collect();
    assert_eq!(union_exports, expected_all);

    // Unit-subset mask covers single and cross-unit exports accurately.
    assert_eq!(embedded_prelude_unit_mask(["clamp"]), 1 << 1);
    assert_eq!(
        embedded_prelude_unit_mask(["utf8Text"]),
        (1 << 2) | (1 << 3) | (1 << 4)
    );
    assert_eq!(embedded_prelude_unit_mask(["unknown_sym"]), 0);

    // `PreludeConfig` built from `PreludeInterface` equals fresh `LoadedPrelude` and static table.
    let mut i_cfg = Interner::new();
    let cfg_iface = built.to_prelude_config(&mut i_cfg);
    let cfg_static = PreludeConfig::embedded_standard(&mut i_cfg);
    assert_eq!(cfg_iface, cfg_static);

    // O(1) query surface parity.
    assert!(built.contains_public_value("clamp"));
    assert!(built.contains_public_value("complex"));
    assert!(!built.contains_public_value("gcd_pos"));
    assert!(built.contains_public_type("ComplexInt"));
    assert!(built.contains_public_struct("ComplexInt"));
    assert!(!built.contains_public_struct("Ordering"));
    assert!(built.contains_public_export("Ordering"));
    assert!(built.is_unary_public_func("is_even"));
    assert!(!built.is_unary_public_func("complex"));
    assert!(!built.lookup_decls("clamp").is_empty());
    assert!(built.lookup_decls("not_defined_anywhere").is_empty());
}

#[test]
fn prelude_interface_binary_roundtrip_and_fail_closed_tamper_controls() -> TestRes {
    assert_eq!(PreludeDeclKind::Value.to_tag(), 0);
    assert_eq!(PreludeDeclKind::TypeAlias.to_tag(), 1);
    assert_eq!(PreludeDeclKind::Struct.to_tag(), 2);
    assert_eq!(PreludeDeclKind::from_tag(0), Some(PreludeDeclKind::Value));
    assert_eq!(
        PreludeDeclKind::from_tag(1),
        Some(PreludeDeclKind::TypeAlias)
    );
    assert_eq!(PreludeDeclKind::from_tag(2), Some(PreludeDeclKind::Struct));
    assert_eq!(PreludeDeclKind::from_tag(9), None);

    let iface = build_embedded_prelude_interface();
    let bin1 = iface.encode_binary();
    let bin2 = iface.encode_binary();
    assert_eq!(
        bin1, bin2,
        "binary PreludeInterface encoding must be deterministic"
    );

    let decoded = PreludeInterface::decode_binary(&bin1)?;
    assert_eq!(decoded, iface);
    decoded.verify_against_embedded()?;

    // 1. Truncated frame -> UnexpectedEof.
    assert!(matches!(
        PreludeInterface::decode_binary(&[]),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));
    assert!(matches!(
        PreludeInterface::decode_binary(&bin1[..40]),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));

    // 2. Corrupted magic -> InvalidMagic.
    let mut bad_magic = bin1.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(
        PreludeInterface::decode_binary(&bad_magic),
        Err(PreludeInterfaceError::InvalidMagic)
    );

    // 3. Unsupported version -> UnsupportedVersion.
    let mut bad_ver = bin1.clone();
    bad_ver[8..12].copy_from_slice(&99u32.to_le_bytes());
    assert_eq!(
        PreludeInterface::decode_binary(&bad_ver),
        Err(PreludeInterfaceError::UnsupportedVersion {
            found: 99,
            expected: PRELUDE_INTERFACE_VERSION,
        })
    );

    // 4. Single-bit payload flip and digest flip -> IntegrityMismatch.
    let mut flip_payload = bin1.clone();
    flip_payload[24] ^= 0x01;
    assert!(matches!(
        PreludeInterface::decode_binary(&flip_payload),
        Err(PreludeInterfaceError::IntegrityMismatch { .. })
    ));
    let mut flip_tag = bin1.clone();
    let last = flip_tag.len() - 1;
    flip_tag[last] ^= 0x80;
    assert!(matches!(
        PreludeInterface::decode_binary(&flip_tag),
        Err(PreludeInterfaceError::IntegrityMismatch { .. })
    ));

    // 5. Validly signed malformed payloads cover every structural decoder error path.
    let src_text = "f(x: int) -> int = x;\n";
    let src_hash = Hasher::hash_str(Domain::Source, src_text);

    // 5a. Trailing garbage byte inside signed payload.
    let mut trailing = build_minimal_unit_payload(Digest::ZERO, src_hash, &[], None);
    trailing.push(0xaa);
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&trailing)),
        Err(PreludeInterfaceError::TrailingBytes { remaining: 1 })
    );

    // 5b. Invalid decl_kind tag, is_local tag, and is_unary tag.
    let bad_kind = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((0, "f", 7, 0, 0, 0, 1, &[])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_kind)),
        Err(PreludeInterfaceError::InvalidTag {
            kind: "decl_kind",
            tag: 7,
        })
    );
    let bad_loc = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((0, "f", 0, 2, 0, 0, 1, &[])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_loc)),
        Err(PreludeInterfaceError::InvalidTag {
            kind: "is_local",
            tag: 2,
        })
    );
    let bad_un = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((0, "f", 0, 0, 3, 0, 1, &[])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_un)),
        Err(PreludeInterfaceError::InvalidTag {
            kind: "is_unary",
            tag: 3,
        })
    );

    // 5c. Invalid UTF-8 inside unit dotted name.
    let mut bad_utf8 = Vec::new();
    bad_utf8.extend_from_slice(PRELUDE_INTERFACE_MAGIC);
    push_u32(&mut bad_utf8, PRELUDE_INTERFACE_VERSION);
    bad_utf8.extend_from_slice(Digest::ZERO.as_bytes());
    push_u32(&mut bad_utf8, 1);
    push_str_vec(&mut bad_utf8, &["u"]);
    push_u32(&mut bad_utf8, 2);
    bad_utf8.extend_from_slice(&[0xff, 0xfe]);
    assert!(matches!(
        PreludeInterface::decode_binary(&sign_frame(&bad_utf8)),
        Err(PreludeInterfaceError::InvalidUtf8 { .. })
    ));

    // 5d. Absurd count exceeding remaining payload -> UnexpectedEof.
    let mut huge_cnt = Vec::new();
    huge_cnt.extend_from_slice(PRELUDE_INTERFACE_MAGIC);
    push_u32(&mut huge_cnt, PRELUDE_INTERFACE_VERSION);
    huge_cnt.extend_from_slice(Digest::ZERO.as_bytes());
    push_u32(&mut huge_cnt, u32::MAX);
    assert!(matches!(
        PreludeInterface::decode_binary(&sign_frame(&huge_cnt)),
        Err(PreludeInterfaceError::UnexpectedEof { .. })
    ));

    // 5e. Unsorted export table and unsorted deps.
    let unsorted_vals = build_minimal_unit_payload(Digest::ZERO, src_hash, &["z", "a"], None);
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&unsorted_vals)),
        Err(PreludeInterfaceError::UnsortedTable {
            table: "public_values",
        })
    );
    let unsorted_deps = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &["f"],
        Some((0, "f", 0, 0, 1, 0, 1, &[0, 0])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&unsorted_deps)),
        Err(PreludeInterfaceError::UnsortedTable { table: "deps" })
    );

    // 5f. Out-of-range unit_idx, dep_idx, and inverted span.
    let bad_uidx = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((9, "f", 0, 0, 0, 0, 1, &[])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_uidx)),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "unit_idx",
            index: 9,
            limit: 1,
        })
    );
    let bad_dep = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((0, "f", 0, 0, 0, 0, 1, &[5])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_dep)),
        Err(PreludeInterfaceError::InvalidIndex {
            kind: "dep_idx",
            index: 5,
            limit: 1,
        })
    );
    let bad_span = build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &[],
        Some((0, "f", 0, 0, 0, 10, 4, &[])),
    );
    assert_eq!(
        PreludeInterface::decode_binary(&sign_frame(&bad_span)),
        Err(PreludeInterfaceError::InvalidSpan {
            decl_idx: 0,
            start: 10,
            end: 4,
        })
    );

    // 6. Source verification error branches (`UnitCountMismatch`, `UnitPathMismatch`,
    //    `SourceHashMismatch`, `InvalidSpan`, `ContentHashMismatch`).
    assert!(matches!(
        decoded.verify_against_sources(&[]),
        Err(PreludeInterfaceError::UnitCountMismatch {
            expected: 0,
            actual: 8
        })
    ));
    let mut wrong_path: Vec<(&[&str], &str, &str)> = EMBEDDED_PRELUDE_UNITS
        .iter()
        .map(|u| (u.path, u.dotted, u.source))
        .collect();
    wrong_path[0].1 = "prelude.tampered";
    assert!(matches!(
        decoded.verify_against_sources(&wrong_path),
        Err(PreludeInterfaceError::UnitPathMismatch { .. })
    ));
    let mut wrong_src: Vec<(&[&str], &str, &str)> = EMBEDDED_PRELUDE_UNITS
        .iter()
        .map(|u| (u.path, u.dotted, u.source))
        .collect();
    wrong_src[0].2 = "tampered = 1;\n";
    assert!(matches!(
        decoded.verify_against_sources(&wrong_src),
        Err(PreludeInterfaceError::SourceHashMismatch { .. })
    ));

    // Decoded interface with mismatched `content_hash` and OOB span vs live source.
    let bad_ch = PreludeInterface::decode_binary(&sign_frame(&build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &["ghost_sym"],
        None,
    )))?;
    assert!(bad_ch.contains_public_value("ghost_sym"));
    assert!(matches!(
        bad_ch.verify_against_sources(&[(&["custom"], "custom", src_text)]),
        Err(PreludeInterfaceError::ContentHashMismatch { .. })
    ));

    let oob_span = PreludeInterface::decode_binary(&sign_frame(&build_minimal_unit_payload(
        Digest::ZERO,
        src_hash,
        &["f"],
        Some((0, "f", 0, 0, 1, 0, 999, &[])),
    )))?;
    assert!(matches!(
        oob_span.verify_against_sources(&[(&["custom"], "custom", src_text)]),
        Err(PreludeInterfaceError::InvalidSpan {
            decl_idx: 0,
            start: 0,
            end: 999
        })
    ));
    Ok(())
}

#[test]
fn unary_ufcs_filtering_and_dot_assign_prelude_four_way_parity() -> TestRes {
    let iface = build_embedded_prelude_interface();

    // 1. Struct field `s.complex` MUST NOT spuriously inject prelude `complex`/`ComplexInt`!
    let field_complex_src = "\
struct Signal { complex: int }
main() -> int = Signal(complex: 77).complex;
";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let p_mode = prepare_source_with_mode(field_complex_src, true, mode);
        let p_iface = prepare_source_with_interface(field_complex_src, true, mode, &iface);
        assert!(
            !p_mode.prelude_used,
            "s.complex injected prelude in {mode:?}"
        );
        assert_eq!(p_mode, p_iface);
        assert!(!p_mode.source.contains("ComplexInt"));
        let rep = verify_differential_with_mode(
            &format!("field_complex_{mode:?}"),
            field_complex_src,
            &OracleConfig::default(),
            mode,
        )?;
        assert_eq!(rep.aot_canonical, "int:77");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

    // 2. Safe field projection `s?.is_even` MUST skip prelude UFCS in BOTH Legacy and DotAssign!
    let safe_field_src = "\
lookup(ok: bool) -> { is_even: bool } | #notFound = if ok { { is_even: true } } else { #notFound };
main() -> (bool, bool) = (
    lookup(true)?.is_even else #notFound -> false,
    lookup(false)?.is_even else #notFound -> false,
);
";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let p_mode = prepare_source_with_mode(safe_field_src, true, mode);
        let p_iface = prepare_source_with_interface(safe_field_src, true, mode, &iface);
        assert!(
            !p_mode.prelude_used,
            "s?.is_even injected prelude in {mode:?}"
        );
        assert_eq!(p_mode, p_iface);
        let rep = verify_differential_with_mode(
            &format!("safe_field_is_even_{mode:?}"),
            safe_field_src,
            &OracleConfig::default(),
            mode,
        )?;
        assert_eq!(rep.aot_canonical, "tuple:(bool:true,bool:false)");
    }

    // 3. Method-call UFCS `3.complex(4)` + unary field UFCS `42.is_even` + block-`local`
    //    prelude helpers (`pow_int`, `clz`, `codec_class_meet`, `bytes_to_hex`) in BOTH modes!
    let legacy_ufcs_src = r#"
main() -> (int, int, bool, int, int, int, Utf8String) = {
    local z = 3.complex(4);
    local ev = 42.is_even;
    local pw = pow_int(2, 10);
    local lz = clz(1);
    local cr = codec_class_rank(codec_class_meet(#canonicalCodec, #codec));
    local hx = bytes_to_hex(Bytes(10, 255));
    (z.c_re, z.c_im, ev, pw, lz, cr, hx)
};
"#;
    let dot_ufcs_src = r#"
main() -> (int, int, bool, int, int, int, Utf8String) = {
    z = 3.complex(4);
    ev = 42.is_even;
    pw = pow_int(2, 10);
    lz = clz(1);
    cr = codec_class_rank(codec_class_meet(#canonicalCodec, #codec));
    hx = bytes_to_hex(Bytes(10, 255));
    (z.c_re, z.c_im, ev, pw, lz, cr, hx)
};
"#;
    for (tag, src, mode) in [
        ("ufcs_legacy", legacy_ufcs_src, SyntaxMode::Legacy),
        ("ufcs_dot_assign", dot_ufcs_src, SyntaxMode::DotAssign),
    ] {
        let p_mode = prepare_source_with_mode(src, true, mode);
        let p_iface = prepare_source_with_interface(src, true, mode, &iface);
        assert!(p_mode.prelude_used);
        assert_eq!(p_mode, p_iface);
        assert_eq!(
            p_mode.trusted_prelude_start,
            Some(u32::try_from(src.len()).unwrap_or(u32::MAX))
        );
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(
            rep.aot_canonical,
            "tuple:(int:3,int:4,bool:true,int:1024,int:63,int:1,str:\"0aff\")"
        );
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        // Compile directly via `compile_source_with_prelude_interface` and verify JIT parity.
        let compiled = compile_source_with_prelude_interface(
            &format!("{tag}.zed"),
            src,
            CompileConfig::default(),
            mode,
            &iface,
        )?;
        assert!(
            !compiled.has_errors(),
            "{}",
            compiled.render_diagnostics(DiagFormat::Plain)
        );
        assert!(compiled.prelude_used);
        let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
        assert_eq!(jit_out.canonical, rep.aot_canonical);
    }

    // 4. User diagnostic line/column stays exact under `DotAssign` with prelude linked!
    let dot_err_src = "ok() -> int = { x = pow_int(2, 8); x };\nbad() -> bool = 42;\n";
    let dot_err = compile_source_with_mode(
        "dot_span.zed",
        dot_err_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(dot_err.has_errors());
    assert!(dot_err.prelude_used);
    let rendered = dot_err.render_diagnostics(DiagFormat::Plain);
    assert!(
        rendered.contains("dot_span.zed:2:"),
        "DotAssign user diagnostic line shifted:\n{rendered}"
    );
    Ok(())
}

#[test]
fn custom_interface_scanner_helpers_and_multi_target_bind_dedup() -> TestRes {
    // Cover `is_decl_unary_callable` across Function, Method, annotated, default params, Struct.
    let ast_src = "\
@checked
u_one(x: int) -> int = x;
u_def(x: int, y: int = 1) -> int = x + y;
b_two(x: int, y: int) -> int = x + y;
z_zero() -> int = 0;
struct Box { v: int }
Box.get(x: int) -> int = this.v + x;
Box.pair(x: int, y: int) -> int = x + y;
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), ast_src, &mut interner);
    assert!(parsed.errors.is_empty());
    let flags: Vec<bool> = parsed
        .top_decls
        .iter()
        .map(|&d| is_decl_unary_callable(&parsed.arena, d))
        .collect();
    assert_eq!(flags, vec![true, true, false, false, false, true, false]);

    // Cover `visit_code_ident_tokens` nested comments, triple strings, `${...}`, atoms, annots.
    let mut toks = Vec::new();
    let lex_src = concat!(
        "// skip_line\n",
        "/* outer /* skip_block */ still_skip */ @annot #atom ",
        "\"str \\\"esc\\\" ${ { interp_a } }\" ",
        "\"\"\"triple \"quote\" ${interp_b}\"\"\" ",
        "\"unterm ${u_a\nreal_tok\n",
    );
    visit_code_ident_tokens(lex_src, |tok, _, _| toks.push(tok.to_owned()));
    assert_eq!(toks, vec!["interp_a", "interp_b", "u_a", "real_tok"]);

    // Cover custom `PreludeInterface::from_units` with Bind, Method, Signature, Struct, TypeAlias, Expr.
    let custom_prel = "\
local helper(x: int) -> int = { local t = x + 1; t };
a, b = (10, 20);
_, c = (1, 30);
sig_fn: int -> int;
type MyTag = #ok | #no;
struct Wrap { v: int }
Wrap.val(x: int) -> int = this.v + x;
pub_fn(x: int) -> int = helper(x) + a + b + c;
1 + 2;
";
    let specs: &[(&[&str], &str, &str)] = &[(&["custom", "prel"], "custom.prel", custom_prel)];
    let custom_iface = PreludeInterface::from_units(specs, 10);
    custom_iface.verify_against_sources(specs)?;
    assert!(custom_iface.contains_public_value("pub_fn"));
    assert!(custom_iface.contains_public_value("a"));
    assert!(custom_iface.contains_public_value("b"));
    assert!(custom_iface.contains_public_value("c"));
    assert!(custom_iface.contains_public_type("MyTag"));
    assert!(custom_iface.contains_public_struct("Wrap"));
    assert!(!custom_iface.contains_public_value("helper"));
    assert!(might_reference_prelude_interface(
        "main() -> int = pub_fn(1);",
        &custom_iface
    ));
    assert!(!might_reference_prelude_interface(
        "main() -> int = 1 + 2;",
        &custom_iface
    ));
    assert!(!might_reference_embedded_prelude("main() -> int = 1 + 2;"));

    // Multi-target bind `a, b = (10, 20);` must be emitted ONCE even when both `a` and `b` are needed!
    let user_custom = "main() -> int = pub_fn(5);\n";
    let prep_dot = prepare_source_with_custom_interface(
        user_custom,
        true,
        SyntaxMode::DotAssign,
        &custom_iface,
        &[custom_prel],
    );
    assert!(prep_dot.prelude_used);
    assert_eq!(prep_dot.source.matches("a, b = (10, 20);").count(), 1);
    assert!(
        prep_dot.source.contains("local t ="),
        "block `local` stays intact for `parse_module_with_prelude` Legacy prelude tail"
    );

    // Forced mangled unary field + non-unary field rejection + value-only Pair shadow in DotAssign.
    let iface = build_embedded_prelude_interface();
    let forced_non_unary = prepare_source_with_interface(
        "f(s: { __zed_prel_complex: int }) -> int = s.__zed_prel_complex;\n",
        true,
        SyntaxMode::DotAssign,
        &iface,
    );
    assert!(!forced_non_unary.prelude_used);
    let forced_unary = prepare_source_with_interface(
        "main() -> bool = 42.__zed_prel_is_even;\n",
        true,
        SyntaxMode::DotAssign,
        &iface,
    );
    assert!(forced_unary.prelude_used);
    assert!(forced_unary.source.contains("__zed_prel_is_even"));

    let pair_val_shadow = "\
Pair = 42;
f(p: Pair) -> int = p.first;
main() -> int = Pair + f({ first: 1, second: 2 }) + swap_pair({ first: 1, second: 2 }).first;
";
    let u_pair = compile_source_with_prelude_interface(
        "pair_shadow_dot.zed",
        pair_val_shadow,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
        &iface,
    )?;
    assert!(
        !u_pair.has_errors(),
        "{}",
        u_pair.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(run_jit(&u_pair, &RunConfig::default(), None)?.surface, "45");
    Ok(())
}

#[test]
fn vscode_extension_manifest_entrypoints_and_node_smoke_suite() -> TestRes {
    let ext_root = repo_root().join("zed/tooling/vscode_ext");
    let required_files = [
        "package.json",
        "language-configuration.json",
        "syntaxes/zed.tmLanguage.json",
        "src/extension.js",
        "src/lspClient.js",
        "src/lspProviders.js",
        "src/dagMargin.js",
        "src/notebookController.js",
        "out/renderer.js",
        "test/smoke.test.js",
    ];
    let proto_http = ["http", "://"].concat();
    let proto_https = ["https", "://"].concat();
    let allowed_pkg_urls = [
        "https://github.com/ZedPL/zedc.git",
        "https://github.com/ZedPL/zedc/issues",
        "https://zedlang.org/",
    ];
    for rel in required_files {
        let full = ext_root.join(rel);
        assert!(
            full.is_file(),
            "missing vscode_ext file: {}",
            full.display()
        );
        let mut text = fs::read_to_string(&full)?;
        if rel == "package.json" || rel == "test/smoke.test.js" {
            for allowed in allowed_pkg_urls {
                text = text.replace(allowed, "");
            }
        } else if rel == "syntaxes/zed.tmLanguage.json" {
            text = text.replace(
                "https://raw.githubusercontent.com/martinring/tmlanguage/master/tmlanguage.json",
                "",
            );
        }
        assert!(
            !text.contains(&proto_http) && !text.contains(&proto_https),
            "external URL found in {rel}"
        );
    }

    for js_rel in [
        "src/extension.js",
        "src/lspClient.js",
        "src/lspProviders.js",
        "src/dagMargin.js",
        "src/notebookController.js",
        "out/renderer.js",
        "test/smoke.test.js",
    ] {
        let chk = Command::new("node")
            .arg("--check")
            .arg(ext_root.join(js_rel))
            .output()?;
        assert!(
            chk.status.success(),
            "node --check failed for {js_rel}: {}",
            String::from_utf8_lossy(&chk.stderr)
        );
    }

    let smoke = Command::new("node")
        .arg(ext_root.join("test/smoke.test.js"))
        .output()?;
    assert!(
        smoke.status.success(),
        "vscode_ext smoke test failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&smoke.stdout),
        String::from_utf8_lossy(&smoke.stderr)
    );
    assert!(String::from_utf8_lossy(&smoke.stdout).contains("VSCODE_EXT_SMOKE_OK"));
    Ok(())
}

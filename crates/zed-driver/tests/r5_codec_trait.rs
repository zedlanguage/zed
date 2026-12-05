//! End-to-end `R5-01b/codec-trait` integration and 4-way differential parity suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) for
//!   `zed/prelude/codec.zed` protocol helpers, `CodecLayer` struct composition,
//!   fixed failure atom payloads (`#badEncoding`, `#syntaxError`, `#parseError`),
//!   and base-byte offset rebasing.
//! - Demand-driven prelude linking (`might_reference_embedded_prelude` fast path,
//!   transitive `local` mangling, user shadowing of `codec_class_rank` & `CodecLayer`,
//!   and strict `local` helper privacy).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    embedded_prelude_exports, embedded_prelude_hash, might_reference_embedded_prelude,
    prepare_source_with_prelude, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn prelude_codec_protocol_passes_four_way_differential_parity() -> TestRes {
    let codec_src = r#"
compose_all() -> (int, int, bool, bool, bool, int, int, int, int, CodecLayer, CodecLayer) = {
    // 1. CodecClass meet lattice: Canonical > Codec > Lossy.
    local m_cc = codec_class_meet(#canonicalCodec, #codec);
    local m_cl = codec_class_meet(#canonicalCodec, #lossyCodec);
    local m_ll = codec_class_meet(#codec, #lossyCodec);

    local cls_sum = codec_class_rank(#canonicalCodec)
        + codec_class_rank(m_cc)
        + codec_class_rank(m_cl)
        + codec_class_rank(m_ll);

    // 2. Push-pull InvertibilityTier meet lattice: Bijective > Injective > FinitelyInvertible > Backlinked.
    local t1 = invertibility_meet(codec_class_tier(#canonicalCodec), codec_class_tier(#codec));
    local t2 = invertibility_meet(t1, #finitelyInvertible);
    local t3 = invertibility_meet(t2, codec_class_tier(#lossyCodec));
    local tier_sum = invertibility_rank(#bijective)
        + invertibility_rank(t1)
        + invertibility_rank(t2)
        + invertibility_rank(t3);

    local lossless_ok = codec_is_lossless(#canonicalCodec)
        && codec_is_lossless(#codec)
        && !codec_is_lossless(#lossyCodec);
    local canon_ok = codec_is_canonical(#canonicalCodec)
        && !codec_is_canonical(#codec)
        && !codec_is_canonical(#lossyCodec);
    local meet_lossy_not_lossless = !codec_is_lossless(m_cl);

    // 3. Stacked `then` CodecLayer metadata composition (lossless stack vs lossy degradation).
    local lp = CodecLayer(name: "lengthPrefixed", class: #canonicalCodec, tier: #bijective, base_offset: 4);
    local utf8 = CodecLayer(name: "utf8Text", class: #canonicalCodec, tier: #bijective, base_offset: 3);
    local csv = CodecLayer(name: "csv", class: #codec, tier: #injective, base_offset: 6);
    local replace = CodecLayer(name: "utf8Replace", class: #lossyCodec, tier: #backlinked, base_offset: 2);

    local lossless_stack = lp.codec_then_layer(utf8).codec_then_layer(csv);
    local lossy_stack = lp.codec_then_layer(replace).codec_then_layer(csv);

    // 4. Fixed failure atom shapes & base-byte offset rebasing (`at` / `pos` in `B`).
    local raw_bad = codec_bad_encoding(5, "csv", "bad int");
    local rebased = codec_rebase_bad_encoding(raw_bad, lossless_stack.base_offset);
    local bad_pos = codec_error_pos(rebased);

    local syn_err: CodecError = #syntaxError(21, ["int", "str"], [#open("row", 13)]);
    local parse_err: CodecError = #parseError(34, [","], [#open("csv", 4)], "unclosed quote");
    local syn_pos = codec_error_pos(syn_err);
    local parse_pos = codec_error_pos(parse_err);
    local composed_off = codec_compose_offset(lossless_stack.base_offset, 9);

    (
        cls_sum,
        tier_sum,
        lossless_ok,
        canon_ok,
        meet_lossy_not_lossless,
        bad_pos,
        syn_pos,
        parse_pos,
        composed_off,
        lossless_stack,
        lossy_stack
    )
};

main() -> (int, int, bool, bool, bool, int, int, int, int, CodecLayer, CodecLayer) = compose_all();
"#;
    let rep = verify_differential("r5_prelude_codec_4way", codec_src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    // cls_sum = 2 + 1 + 0 + 0 = 3; tier_sum = 3 + 2 + 1 + 0 = 6;
    // base_offset = 4 + 3 + 6 = 13 -> bad_pos = 13 + 5 = 18, composed_off = 22.
    assert!(
        rep.aot_canonical
            .contains("int:3,int:6,bool:true,bool:true,bool:true,int:18,int:21,int:34,int:22")
    );
    assert!(rep.aot_canonical.contains("lengthPrefixed.utf8Text.csv"));
    assert!(rep.aot_canonical.contains("lengthPrefixed.utf8Replace.csv"));
    Ok(())
}

#[test]
fn prelude_codec_registration_fast_path_hygiene_and_shadowing() -> TestRes {
    // 1. Export table includes codec protocol names and BLAKE3 hash is deterministic.
    let exports = embedded_prelude_exports();
    for expected in [
        "BadEncoding",
        "CanonicalCodec",
        "Codec",
        "CodecClass",
        "CodecError",
        "CodecLayer",
        "CodecOpenRule",
        "InvertibilityTier",
        "LossyCodec",
        "ParseError",
        "SyntaxError",
        "codec_class_meet",
        "codec_then_layer",
        "invertibility_meet",
    ] {
        assert!(
            exports.binary_search(&expected).is_ok(),
            "missing codec prelude export `{expected}`"
        );
    }
    assert_eq!(embedded_prelude_hash(), embedded_prelude_hash());

    // 2. Fast-path scanner skips unrelated programs with zero prelude linking.
    let plain = "compute(x: int, y: int) -> int = x * 3 + y;\nmain() -> int = compute(4, 5);\n";
    assert!(!might_reference_embedded_prelude(plain));
    let prep_plain = prepare_source_with_prelude(plain, true);
    assert!(!prep_plain.prelude_used);
    assert_eq!(prep_plain.included_decls, 0);

    // 3. Demand-driven linking pulls ONLY transitive codec declarations and mangles `local codec_rank_min`.
    let uses_meet = "main() -> CodecClass = codec_class_meet(#canonicalCodec, #codec);\n";
    assert!(might_reference_embedded_prelude(uses_meet));
    let prep_meet = prepare_source_with_prelude(uses_meet, true);
    assert!(prep_meet.prelude_used);
    assert!(prep_meet.source.contains("__zed_prel_codec_rank_min"));
    assert!(!prep_meet.source.contains("factorial("));

    // 4. Private `local codec_rank_min` never leaks into user scope.
    let leak = compile_source(
        "codec_priv.zed",
        "main() -> int = codec_rank_min(1, 2);\n",
        CompileConfig::default(),
    )?;
    assert!(leak.has_errors(), "local codec_rank_min must stay private");

    // 5. Hygienic user shadowing of `codec_class_rank` while calling prelude `codec_class_meet`
    //    AND user shadowing of `struct CodecLayer` both pass 4-way differential parity!
    let shadow_src = r#"
codec_class_rank(c: CodecClass) -> int = 99;
struct CodecLayer { tag: int }

main() -> (int, bool, bool, int) = {
    local custom = CodecLayer(tag: 7);
    local met = codec_class_meet(#canonicalCodec, #lossyCodec);
    (codec_class_rank(#lossyCodec), met == #lossyCodec, codec_is_lossless(met), custom.tag)
};
"#;
    let rep_shadow = verify_differential(
        "r5_prelude_codec_shadow_4way",
        shadow_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_shadow.kernel_canonical, rep_shadow.aot_canonical);
    assert!(rep_shadow.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_shadow.aot_canonical,
        "tuple:(int:99,bool:true,bool:false,int:7)"
    );

    // 6. Generic protocol aliases `LossyCodec`, `Codec`, `CanonicalCodec` parse & check cleanly.
    let alias_src = r#"
keep_codec(x: Codec(u8, Utf8String), y: CanonicalCodec(u8, int), z: LossyCodec(u8, Utf8String)) -> int = 42;
main() -> int = 42;
"#;
    let compiled_alias = compile_source("codec_alias.zed", alias_src, CompileConfig::default())?;
    assert!(
        !compiled_alias.has_errors(),
        "codec protocol type aliases failed: {:?}",
        compiled_alias.diagnostics.as_slice()
    );
    Ok(())
}

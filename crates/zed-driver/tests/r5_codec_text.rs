//! End-to-end `R5-01b/text-codecs` 4-way differential parity and prelude hygiene suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) exercising
//!   `zed/prelude/codec_text.zed` descriptors (`utf8Text`, `utf8TextReplace`, `utf16Text`,
//!   `utf32Text`, `utf16Units`, `lines`, `linesCrlf`, `rawLines`, `textLines`, `csv`,
//!   `textDelimited`, `escaped`) and pure surface helpers (`text_newline_bytes`,
//!   `text_is_strict_invalid`, `text_escape_needed`, `text_csv_needs_quote`).
//! - Demand-driven prelude linking, private `local` helper containment, and hygienic
//!   user shadowing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    embedded_prelude_exports, might_reference_embedded_prelude, prepare_source_with_prelude,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn prelude_codec_text_passes_four_way_differential_parity() -> TestRes {
    let text_src = r#"
main() -> (bool, int, int, int, CodecLayer, CodecLayer, CodecLayer) = {
    local strict_ok = text_is_strict_invalid(#strict) && !text_is_strict_invalid(#replace);
    local nl_sum = text_newline_bytes(#lf) + text_newline_bytes(#crlf);

    // Canonical escape & CSV quoting predicate checks across ASCII, controls, bidi, nonchars.
    local esc_ok = text_escape_needed(92)
        && text_escape_needed(10)
        && text_escape_needed(27)
        && text_escape_needed(127)
        && text_escape_needed(8238)
        && text_escape_needed(64976)
        && !text_escape_needed(65)
        && !text_escape_needed(-1);
    local csv_ok = text_csv_needs_quote(44, 44, 34)
        && text_csv_needs_quote(34, 44, 34)
        && text_csv_needs_quote(10, 44, 34)
        && text_csv_needs_quote(13, 44, 34)
        && !text_csv_needs_quote(65, 44, 34);

    // Composed text codec stacks:
    // textLines() = utf8Text().then(lines()) -> Canonical ⊓ Codec = Codec (rank 1)
    // utf16Text(#big, #strict).then(escaped()) -> Canonical ⊓ Canonical = Canonical (rank 2)
    // utf8TextReplace().then(csv(#rfc4180)) -> Codec ⊓ Codec = Codec (rank 1)
    local tl = textLines();
    local u16_esc = utf16Text(#big, #strict).codec_then_layer(escaped());
    local csv_stack = utf8TextReplace().codec_then_layer(csv(#rfc4180));

    local layer_ranks = codec_class_rank(utf8Text().class)
        + codec_class_rank(utf8TextReplace().class)
        + codec_class_rank(utf16Text(#little, #replace).class)
        + codec_class_rank(utf32Text(#big, #strict).class)
        + codec_class_rank(utf16Units().class)
        + codec_class_rank(lines().class)
        + codec_class_rank(linesCrlf().class)
        + codec_class_rank(rawLines().class)
        + codec_class_rank(csv(#strict).class)
        + codec_class_rank(textDelimited(124).class);

    local stack_ranks = codec_class_rank(tl.class)
        + codec_class_rank(u16_esc.class)
        + codec_class_rank(csv_stack.class);

    (strict_ok && esc_ok && csv_ok, nl_sum, layer_ranks, stack_ranks, tl, u16_esc, csv_stack)
};
"#;
    let rep = verify_differential(
        "r5_prelude_codec_text_4way",
        text_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    // nl_sum = 1 + 2 = 3;
    // layer_ranks = utf8(2) + utf8Rep(1) + utf16Rep(1) + utf32Strict(2) + utf16Units(2)
    //             + lines(1) + linesCrlf(1) + rawLines(1) + csvStrict(2) + textDelimited(2) = 15;
    // stack_ranks = tl(1) + u16_esc(2) + csv_stack(1) = 4.
    assert!(
        rep.aot_canonical.contains("bool:true,int:3,int:15,int:4"),
        "unexpected canonical output: {}",
        rep.aot_canonical
    );
    assert!(rep.aot_canonical.contains("utf8Text.lines"));
    assert!(rep.aot_canonical.contains("utf16Text_be.escaped"));
    assert!(rep.aot_canonical.contains("utf8TextReplace.csv_rfc4180"));
    Ok(())
}

#[test]
fn prelude_codec_text_linking_privacy_and_hygienic_shadowing() -> TestRes {
    let exports = embedded_prelude_exports();
    for expected in [
        "CsvQuote",
        "InvalidMode",
        "NewlineMode",
        "csv",
        "escaped",
        "lines",
        "linesCrlf",
        "rawLines",
        "textDelimited",
        "textLines",
        "text_csv_needs_quote",
        "text_escape_needed",
        "text_is_strict_invalid",
        "text_newline_bytes",
        "utf16Text",
        "utf16Units",
        "utf32Text",
        "utf8Text",
        "utf8TextReplace",
    ] {
        assert!(
            exports.binary_search(&expected).is_ok(),
            "missing codec_text prelude export `{expected}`"
        );
    }

    // Demand-driven linking pulls transitive `prelude.codec` + `prelude.codec_bin` (`Endian`)
    // and mangles private `local text_endian_tag`.
    let src = "main() -> CodecLayer = utf16Text(#little, #strict);\n";
    assert!(might_reference_embedded_prelude(src));
    let prep = prepare_source_with_prelude(src, true);
    assert!(prep.prelude_used);
    assert!(prep.source.contains("__zed_prel_text_endian_tag"));
    assert!(prep.source.contains("struct CodecLayer"));
    assert!(prep.source.contains("type Endian"));
    assert!(!prep.source.contains("factorial("));

    // Private `local` helpers in `codec_text.zed` never leak to user code.
    let leak = compile_source(
        "text_priv.zed",
        "main() -> Utf8String = text_endian_tag(#big);\n",
        CompileConfig::default(),
    )?;
    assert!(leak.has_errors(), "local text_endian_tag must stay private");

    // Hygienic user shadowing of `text_newline_bytes` while calling `text_is_strict_invalid`
    // and `text_escape_needed` passes full 4-way differential parity!
    let shadow_src = r#"
text_newline_bytes(m: NewlineMode) -> int = match m { #lf -> 10, #crlf -> 20 };

main() -> (int, bool, bool) = (
    text_newline_bytes(#crlf),
    text_is_strict_invalid(#strict),
    text_escape_needed(10)
);
"#;
    let rep_shadow = verify_differential(
        "r5_prelude_codec_text_shadow_4way",
        shadow_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_shadow.kernel_canonical, rep_shadow.aot_canonical);
    assert!(rep_shadow.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep_shadow.aot_canonical,
        "tuple:(int:20,bool:true,bool:true)"
    );
    Ok(())
}

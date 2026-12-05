//! End-to-end `R5-01b/bin-codecs` 4-way differential parity and prelude hygiene suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) exercising
//!   `zed/prelude/codec_bin.zed` descriptors (`bin_u8`..`bin_i64`, `bin_f32`/`bin_f64`,
//!   `bin_uleb128`/`bin_sleb128`, `bin_fixed_size`, `bin_length_prefixed`, `bin_delimited`,
//!   `bin_hex`, `bin_base64`) composed via `codec_then_layer`, plus zigzag & varint size helpers.
//! - Demand-driven prelude linking, private `local` helper containment, and hygienic
//!   user shadowing (`bin_zigzag_encode` / `Endian`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    embedded_prelude_exports, might_reference_embedded_prelude, prepare_source_with_prelude,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn prelude_codec_bin_passes_four_way_differential_parity() -> TestRes {
    let bin_src = r#"
main() -> (bool, int, int, int, int, int, CodecLayer, CodecLayer, CodecLayer) = {
    local be_ok = bin_is_big_endian(#big) && !bin_is_big_endian(#little);
    local w_sum = bin_length_prefix_width(#w1)
        + bin_length_prefix_width(#w2)
        + bin_length_prefix_width(#w4)
        + bin_length_prefix_width(#w8);

    // Bijective zigzag round-trip across positive, zero, and negative integers.
    local z_ok = bin_zigzag_decode(bin_zigzag_encode(0))
        + bin_zigzag_decode(bin_zigzag_encode(-1))
        + bin_zigzag_decode(bin_zigzag_encode(1))
        + bin_zigzag_decode(bin_zigzag_encode(-42))
        + bin_zigzag_decode(bin_zigzag_encode(1000));

    // Canonical minimal uleb128 byte lengths: 0->1, 127->1, 128->2, 16384->3.
    local v_sizes = bin_uleb128_size(0)
        + bin_uleb128_size(127)
        + bin_uleb128_size(128)
        + bin_uleb128_size(16384);

    // Compose framed binary stacks with `codec_then_layer` from `prelude.codec`:
    // Canonical ⊓ Canonical = Canonical, Canonical ⊓ Codec (f64) = Codec!
    local hdr = bin_length_prefixed(#w4, #big);
    local int_stack = hdr.codec_then_layer(bin_u64(#big)).codec_then_layer(bin_uleb128());
    local flt_stack = bin_fixed_size(8).codec_then_layer(bin_f64(#little));
    local enc_stack = bin_delimited(0)
        .codec_then_layer(bin_hex())
        .codec_then_layer(bin_base64());

    local scalar_ranks = codec_class_rank(bin_u8().class)
        + codec_class_rank(bin_i8().class)
        + codec_class_rank(bin_u16(#big).class)
        + codec_class_rank(bin_i16(#little).class)
        + codec_class_rank(bin_u32(#big).class)
        + codec_class_rank(bin_i32(#little).class)
        + codec_class_rank(bin_i64(#big).class)
        + codec_class_rank(bin_f32(#big).class)
        + codec_class_rank(bin_sleb128().class);

    // Stack meet ranks: int_stack = Canonical(2), flt_stack = Codec(1), enc_stack = Canonical(2).
    local stack_ranks = codec_class_rank(int_stack.class)
        + codec_class_rank(flt_stack.class)
        + codec_class_rank(enc_stack.class);

    (be_ok, w_sum, z_ok, v_sizes, scalar_ranks, stack_ranks, int_stack, flt_stack, enc_stack)
};
"#;
    let rep = verify_differential(
        "r5_prelude_codec_bin_4way",
        bin_src,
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
    // be_ok=true, w_sum=1+2+4+8=15, z_ok=0-1+1-42+1000=958, v_sizes=1+1+2+3=7,
    // scalar_ranks=2*8 + 1 (f32) = 17, stack_ranks=2+1+2=5.
    assert!(
        rep.aot_canonical
            .contains("bool:true,int:15,int:958,int:7,int:17,int:5"),
        "unexpected canonical output: {}",
        rep.aot_canonical
    );
    assert!(
        rep.aot_canonical
            .contains("lengthPrefixed_be.u64be.uleb128")
    );
    assert!(rep.aot_canonical.contains("fixedSize.f64le"));
    assert!(rep.aot_canonical.contains("delimited.hex.base64"));
    Ok(())
}

#[test]
fn prelude_codec_bin_linking_privacy_and_hygienic_shadowing() -> TestRes {
    let exports = embedded_prelude_exports();
    for expected in [
        "BinWidth",
        "Endian",
        "bin_base64",
        "bin_delimited",
        "bin_f32",
        "bin_f64",
        "bin_fixed_size",
        "bin_hex",
        "bin_length_prefixed",
        "bin_sleb128",
        "bin_u64",
        "bin_uleb128",
        "bin_zigzag_decode",
        "bin_zigzag_encode",
    ] {
        assert!(
            exports.binary_search(&expected).is_ok(),
            "missing codec_bin prelude export `{expected}`"
        );
    }

    // Demand-driven linking pulls transitive `prelude.codec` + mangles private `local bin_width_bytes`.
    let src = "main() -> CodecLayer = bin_length_prefixed(#w4, #little);\n";
    assert!(might_reference_embedded_prelude(src));
    let prep = prepare_source_with_prelude(src, true);
    assert!(prep.prelude_used);
    assert!(prep.source.contains("__zed_prel_bin_width_bytes"));
    assert!(prep.source.contains("struct CodecLayer"));
    assert!(!prep.source.contains("factorial("));

    // Private `local` helpers in `codec_bin.zed` never leak to user code.
    let leak = compile_source(
        "bin_priv.zed",
        "main() -> int = bin_width_bytes(#w4);\n",
        CompileConfig::default(),
    )?;
    assert!(leak.has_errors(), "local bin_width_bytes must stay private");

    // Hygienic user shadowing of `bin_zigzag_encode` while calling prelude `bin_zigzag_decode`
    // and `bin_uleb128_size` passes full 4-way differential parity!
    let shadow_src = r#"
bin_zigzag_encode(v: int) -> int = v + 100;

main() -> (int, int, int) = (
    bin_zigzag_encode(5),
    bin_zigzag_decode(3),
    bin_uleb128_size(300)
);
"#;
    let rep_shadow = verify_differential(
        "r5_prelude_codec_bin_shadow_4way",
        shadow_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_shadow.kernel_canonical, rep_shadow.aot_canonical);
    assert!(rep_shadow.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_shadow.aot_canonical, "tuple:(int:105,int:-2,int:2)");
    Ok(())
}

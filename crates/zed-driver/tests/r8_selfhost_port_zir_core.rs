//! Rust-to-Zed differential parity for the `zed/selfhost/zir/` core: text and binary codecs, float
//! token parsing, alpha hashing, full validation, tree shaking, error rendering, a `.zed` mutation
//! negative control, and a 4-way stripped AOT ELF (< 1 MB) check.

#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_zir/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, chain_module, decode, fixture_binaries, fixture_texts, hex};
use helpers::{TestRes, assert_4way_and_elf};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF32, CanonF64, Int};
use zed_zir::{
    FuncId, OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    TreeShakeRoots, WaveScopeDepth, alpha_hash_module, compute_stream_plan_digest, decode_binary,
    decode_text, encode_binary, encode_text, tree_shake_module, validate_module,
    validate_stream_plan,
};

/// Assembles one glue program from its imports and probe definitions.
fn glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Core differential probes for the `zir` port.\n{imports}\n{defs}\
         /// Entry point required by the workspace loader.\nmain() -> int {{\n  1\n}}\n"
    )
}

/// Imports of the glues that decode text and render codec errors.
const TEXT_IMPORTS: &str = "import intern.interner.{interner_new};
import zir.codec_text.{decode_text, encode_text};
import zir.error_show.{codec_error_show, zir_error_show};
";

/// Text round trip probe.
const TEXT: &str = r#"
/// Decodes and re-encodes text, or renders the first error.
probe_text(text: Utf8String) -> Utf8String = match decode_text(text, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match encode_text(fx[1], fx[0]) {
    #err(e) -> "enc:" ++ codec_error_show(e),
    s -> s,
  },
};

"#;

/// Float token probe.
const FLOATS: &str = r#"
/// Canonical bits of `tok` as an f64 and as an f32 (`inv` when rejected).
probe_floats(tok: Utf8String) -> Utf8String = {
  a = match parse_f64_token(tok) { #invalid -> "inv", c -> int_dec_str(c.bits) };
  b = match parse_f32_token(tok) { #invalid -> "inv", c -> int_dec_str(c.bits) };
  a ++ "," ++ b
};

"#;

/// Imports of glues that decode binary modules and render codec/ZIR errors.
const BIN_IMPORTS: &str = "import intern.interner.{interner_new};
import zir.codec_bin.{decode_binary};
import zir.error_show.{codec_error_show, zir_error_show};
";

/// Validation probe (decodes canonical binary input to stay fast in debug builds).
const VAL_PROBE: &str = r#"
/// Validation verdict of decoded binary ZIR bytes.
probe_validate(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match validate_module(fx[1]) { #ok -> "ok", #err(e) -> zir_error_show(e) },
};

"#;

/// Alpha-hash probe (decodes canonical binary input to stay fast in debug builds).
const HASH_PROBE: &str = r#"
/// Alpha-hash hex of decoded binary ZIR bytes.
probe_alpha_hash(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match alpha_hash_module(fx[1], fx[0]) { #err(e) -> "err:" ++ zir_error_show(e), d -> d.to_hex },
};

"#;

/// Binary codec probes.
const BIN: &str = r#"
/// Lowercase hex of a byte array.
bytes_hex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Decodes binary bytes and re-encodes them as text, or renders the error.
probe_bin_dec(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match encode_text(fx[1], fx[0]) { #err(e) -> "enc:" ++ codec_error_show(e), s -> s },
};

/// Decodes binary bytes, re-encodes to binary hex, then verifies text round-trip.
probe_bin(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match encode_binary(fx[1], fx[0]) {
    #err(e) -> "enc:" ++ codec_error_show(e),
    out_bs -> bytes_hex(out_bs) ++ "|" ++ probe_bin_dec(out_bs),
  },
};

"#;

/// Tree-shake probe.
const SHAKE: &str = r#"
/// Lowercase hex of a byte array.
bytes_hex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Renders tree-shake stats, the dense remap (`-` when pruned), and the shaken binary hex.
shake_str(res: TreeShakeRes, bin_of: ZirModule -> Utf8String) -> Utf8String = match res {
  #err(e) -> "err:" ++ zir_error_show(e),
  #ok(r) -> {
    st = r[1];
    counts = [st.funcs_before, st.funcs_after, st.funcs_removed, st.regions_removed, st.nodes_removed];
    head = loop i {
      initial .out = "";
      while i < counts.len;
      out' = out ++ int_dec_str(counts[i] else #outOfBounds -> 0) ++ ",";
    }.out;
    remap = loop i {
      initial .out = "";
      while i < st.func_remap.len;
      o = st.func_remap[i] else #outOfBounds -> #none;
      out' = out ++ match o { #none -> "-", #some(v) -> int_dec_str(v) } ++ ",";
    }.out;
    head ++ "|" ++ remap ++ "|" ++ bin_of(r[0])
  },
};

/// Tree-shakes decoded binary module from entry/exported roots, or from function `0` only.
probe_shake(bs: [int], explicit: bool) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> {
    it = fx[0];
    bin_of = (m: ZirModule) -> match encode_binary(m, it) { #err(e) -> codec_error_show(e), ob -> bytes_hex(ob) };
    if explicit then shake_str(tree_shake_module(fx[1], #explicit([0])), bin_of)
    else shake_str(tree_shake_module(fx[1], #entryAndExported), bin_of)
  },
};

"#;

/// Rust reference for `probe_text`.
fn rust_text(text: &str) -> String {
    let mut int = Interner::new();
    match decode_text(text, &mut int) {
        Err(e) => format!("err:{e}"),
        Ok(m) => encode_text(&m, &int).unwrap_or_else(|e| format!("enc:{e}")),
    }
}

/// Rust reference for `probe_validate`.
fn rust_validate(text: &str) -> String {
    let mut int = Interner::new();
    match decode_text(text, &mut int) {
        Err(e) => format!("err:{e}"),
        Ok(m) => validate_module(&m).map_or_else(|e| e.to_string(), |()| "ok".to_owned()),
    }
}

/// Rust reference for `probe_alpha_hash`.
fn rust_alpha_hash(text: &str) -> String {
    let mut int = Interner::new();
    match decode_text(text, &mut int) {
        Err(e) => format!("err:{e}"),
        Ok(m) => alpha_hash_module(&m, &int).map_or_else(|e| format!("err:{e}"), |d| d.to_hex()),
    }
}

/// Rust reference for `probe_bin_dec`.
fn rust_bin_dec(bytes: &[u8]) -> String {
    let mut int = Interner::new();
    match decode_binary(bytes, &mut int) {
        Err(e) => format!("err:{e}"),
        Ok(m) => encode_text(&m, &int).unwrap_or_else(|e| format!("enc:{e}")),
    }
}

/// Rust reference for `probe_bin`.
fn rust_bin(text: &str) -> Result<String, Box<dyn std::error::Error>> {
    let (m, int) = decode(text)?;
    let bytes = encode_binary(&m, &int)?;
    Ok(format!("{}|{}", hex(&bytes), rust_bin_dec(&bytes)))
}

/// Rust reference for `probe_shake`.
fn rust_shake(text: &str, explicit: bool) -> Result<String, Box<dyn std::error::Error>> {
    let (m, int) = decode(text)?;
    let roots = if explicit {
        TreeShakeRoots::Explicit(vec![FuncId(0)])
    } else {
        TreeShakeRoots::EntryAndExported
    };
    Ok(match tree_shake_module(&m, &roots) {
        Err(e) => format!("err:{e}"),
        Ok((shaken, st)) => {
            let counts = [st.funcs_before, st.funcs_after, st.funcs_removed];
            let counts = counts
                .into_iter()
                .chain([st.regions_removed, st.nodes_removed]);
            let head: String = counts.map(|c| format!("{c},")).collect();
            let remap = st
                .func_remap
                .iter()
                .map(|f| f.map_or_else(|| "-".to_owned(), |f| f.0.to_string()));
            let remap: String = remap.map(|s| format!("{s},")).collect();
            let body = encode_binary(&shaken, &int).map_or_else(|e| e.to_string(), |bs| hex(&bs));
            format!("{head}|{remap}|{body}")
        }
    })
}

/// Rust reference for `probe_floats`, following `codec_text_lex` `parse_f64` / `parse_f32`.
fn rust_floats(tok: &str) -> String {
    let f64_bits = match tok {
        "nanf64" | "nan" => Some(CanonF64::new(f64::NAN)),
        "inff64" | "inf" | "+inff64" | "+inf" => Some(CanonF64::new(f64::INFINITY)),
        "-inff64" | "-inf" => Some(CanonF64::new(f64::NEG_INFINITY)),
        _ => tok.parse::<f64>().ok().map(CanonF64::new),
    };
    let f32_bits = match tok {
        "nanf32" | "nan" => Some(CanonF32::new(f32::NAN)),
        "inff32" | "inf" | "+inff32" | "+inf" => Some(CanonF32::new(f32::INFINITY)),
        "-inff32" | "-inf" => Some(CanonF32::new(f32::NEG_INFINITY)),
        _ => tok
            .strip_suffix("f32")
            .unwrap_or(tok)
            .parse::<f32>()
            .ok()
            .map(CanonF32::new),
    };
    let a = f64_bits.map_or_else(|| "inv".to_owned(), |c| c.to_bits().to_string());
    let b = f32_bits.map_or_else(|| "inv".to_owned(), |c| c.to_bits().to_string());
    format!("{a},{b}")
}

/// Malformed or invalid texts derived from a valid fixture `text`; Rust must reject each one.
fn broken_texts(text: &str) -> Vec<String> {
    let half = text
        .char_indices()
        .nth(text.chars().count() / 2)
        .map_or(0, |(i, _)| i);
    let mut out = vec![
        text[..half].to_owned(),
        "zir 1\nbroken".to_owned(),
        text.replacen("(version ", "(version 9", 1),
        text.replacen("(entry ", "(entry f999) (x ", 1),
        text.replacen("(zir-module", "(zir-modul", 1),
    ];
    out.retain(|t| decode_text(t, &mut Interner::new()).is_err());
    assert!(out.len() >= 4, "too few rejected texts: {}", out.len());
    out
}

fn check_text_round_trip(tag: &str, start: usize, end: usize) -> TestRes {
    let o = Oracle::compile(tag, &glue(TEXT_IMPORTS, TEXT))?;
    let all = fixture_texts()?;
    for (name, text) in &all[start..end] {
        assert_eq!(rust_text(text), *text, "[{name}] Rust text round trip");
        assert_eq!(
            o.call_str("probe_text", &[text])?,
            *text,
            "[{name}] Zed text round trip"
        );
    }
    Ok(())
}

#[test]
fn differential_text_codec_round_trip_control_flow() -> TestRes {
    check_text_round_trip("text_rt_cf", 0, 4)
}

#[test]
fn differential_text_codec_round_trip_arrays() -> TestRes {
    check_text_round_trip("text_rt_arr", 4, 5)
}

#[test]
fn differential_text_codec_round_trip_atoms_and_chains() -> TestRes {
    let len = fixture_texts()?.len();
    check_text_round_trip("text_rt_ac", 5, len)
}

#[test]
fn differential_text_codec_decode_errors() -> TestRes {
    let o = Oracle::compile("text_err", &glue(TEXT_IMPORTS, TEXT))?;
    let texts = fixture_texts()?;
    let (_, base) = texts.first().ok_or("empty corpus")?;
    for (i, bad) in broken_texts(base).iter().enumerate() {
        let want = rust_text(bad);
        assert!(
            want.starts_with("err:"),
            "[broken {i}] Rust accepted: {want}"
        );
        assert_eq!(o.call_str("probe_text", &[bad])?, want, "[broken {i}]");
    }
    Ok(())
}

#[test]
fn differential_float_tokens_including_0_01() -> TestRes {
    let o = Oracle::compile(
        "floats",
        &glue(
            "import num.error.{int_dec_str};\n\
             import zir.codec_text_float_parse.{parse_f32_token, parse_f64_token};\n",
            FLOATS,
        ),
    )?;
    assert_eq!(rust_floats("0.01"), "4576918229304087675,1008981770");
    let toks = [
        "0.01",
        "0.1",
        "1",
        "-0",
        "-0.0",
        "1e-300",
        "5e-324",
        "1.7976931348623157e308",
        "1e309",
        "123456789.123456789",
        "3.4028235e38",
        "1.000000059604644775390626",
        "1.5f32",
        "nan",
        "inf",
        "-inf",
        "inff64",
        "nanf32",
        "+inf",
        "abc",
        "1e",
        "",
        "2.2250738585072014e-308",
        "9007199254740993",
        "0.30000000000000004",
    ];
    for tok in toks {
        assert_eq!(
            o.call_str("probe_floats", &[tok])?,
            rust_floats(tok),
            "[{tok:?}]"
        );
    }
    Ok(())
}

#[test]
fn differential_validate() -> TestRes {
    let o = Oracle::compile(
        "validate",
        &glue(
            &format!("{BIN_IMPORTS}import zir.validate.{{validate_module}};\n"),
            VAL_PROBE,
        ),
    )?;
    for ((name, text), (_, wire)) in fixture_texts()?.iter().zip(fixture_binaries()?.iter()) {
        let want = rust_validate(text);
        assert_eq!(want, "ok", "[{name}] Rust validate: {want}");
        assert_eq!(
            o.call("probe_validate", &[bytes_val(wire)])?,
            Value::Str(want),
            "[{name}]"
        );
    }
    Ok(())
}

fn check_alpha_hash_range(tag: &str, start: usize, end: usize) -> TestRes {
    let o = Oracle::compile_fast(
        tag,
        &glue(
            &format!("{BIN_IMPORTS}import zir.hash.{{alpha_hash_module}};\n"),
            HASH_PROBE,
        ),
    )?;
    let texts = fixture_texts()?;
    let bins = fixture_binaries()?;
    for ((name, text), (_, wire)) in texts[start..end].iter().zip(bins[start..end].iter()) {
        let want = rust_alpha_hash(text);
        assert!(!want.starts_with("err:"), "[{name}] Rust hash: {want}");
        assert_eq!(
            o.call("probe_alpha_hash", &[bytes_val(wire)])?,
            Value::Str(want),
            "[{name}]"
        );
    }
    Ok(())
}

#[test]
fn differential_alpha_hash_control_flow() -> TestRes {
    check_alpha_hash_range("hash_cf", 0, 4)
}

#[test]
fn differential_alpha_hash_data_and_chains() -> TestRes {
    let len = fixture_texts()?.len();
    check_alpha_hash_range("hash_dc", 4, len)?;
    // Alpha hashing ignores value names but not structure.
    let (a, ia) = chain_module(3)?;
    let (b, ib) = chain_module(4)?;
    assert_ne!(alpha_hash_module(&a, &ia)?, alpha_hash_module(&b, &ib)?);
    Ok(())
}

#[test]
fn differential_binary_codec_and_corrupt_bytes() -> TestRes {
    let o = Oracle::compile(
        "bin",
        &glue(
            &format!(
                "{BIN_IMPORTS}import hash.error.{{hash_byte_to_hex}};\n\
                 import zir.codec_bin.{{encode_binary}};\n\
                 import zir.codec_text.{{encode_text}};\n"
            ),
            BIN,
        ),
    )?;
    let texts = fixture_texts()?;
    let bins = fixture_binaries()?;
    for ((name, text), (_, wire)) in texts.iter().zip(bins.iter()) {
        let want = rust_bin(text)?;
        assert!(
            want.ends_with(text.as_str()),
            "[{name}] Rust binary round trip"
        );
        assert_eq!(
            o.call("probe_bin", &[bytes_val(wire)])?,
            Value::Str(want),
            "[{name}]"
        );
    }
    let (_, base) = texts.first().ok_or("empty corpus")?;
    let (m, int) = decode(base)?;
    let bytes = encode_binary(&m, &int)?;
    let mut cases = vec![
        bytes[..bytes.len() / 2].to_vec(),
        Vec::new(),
        bytes[..4].to_vec(),
    ];
    let mut magic = bytes.clone();
    magic[0] ^= 0xff;
    cases.push(magic);
    let mut trailing = bytes.clone();
    trailing.push(7);
    cases.push(trailing);
    for (i, case) in cases.iter().enumerate() {
        let want = rust_bin_dec(case);
        assert!(
            want.starts_with("err:"),
            "[corrupt {i}] Rust accepted the bytes"
        );
        let arg = Value::Tuple(
            case.iter()
                .map(|&b| Value::Int(Int::from(i64::from(b))))
                .collect(),
        );
        assert_eq!(
            o.call("probe_bin_dec", &[arg])?,
            Value::Str(want),
            "[corrupt {i}]"
        );
    }
    Ok(())
}

#[test]
fn differential_tree_shake() -> TestRes {
    let o = Oracle::compile(
        "shake",
        &glue(
            &format!(
                "{BIN_IMPORTS}import hash.error.{{hash_byte_to_hex}};\n\
                 import num.error.{{int_dec_str}};\n\
                 import zir.codec_bin.{{encode_binary}};\n\
                 import zir.ir.{{ZirModule}};\n\
                 import zir.tree_shake.{{tree_shake_module}};\n\
                 import zir.tree_shake.types.{{TreeShakeRes}};\n"
            ),
            SHAKE,
        ),
    )?;
    for ((name, text), (_, wire)) in fixture_texts()?.iter().zip(fixture_binaries()?.iter()) {
        for explicit in [false, true] {
            let want = rust_shake(text, explicit)?;
            let args = [bytes_val(wire), Value::Bool(explicit)];
            let got = o.call("probe_shake", &args)?;
            assert_eq!(got, Value::Str(want), "[{name} explicit={explicit}]");
        }
    }
    Ok(())
}

/// Glue building `chain_module(2)` via `zir.builder` and returning its alpha-hash hex.
const MUT_HASH_GLUE: &str = r#"//! Builder + alpha-hash mutation negative-control glue.
import intern.interner.{interner_intern, interner_new};
import num.float.{canon_f64_from_bits};
import span.types.{span_synthetic};
import zir.builder.{
  builder_begin_function,
  builder_finish,
  builder_new,
  builder_set_region_results,
  param_spec_new,
};
import zir.builder_emit.{builder_emit_const, builder_emit_prim};
import zir.codec_text_float_parse.{parse_f64_token};
import zir.facts.{edge_fact_typed};
import zir.hash.{alpha_hash_module};

/// Builds `chain(x) = (x + x) + x` with unused `0.01` constant and returns its alpha-hash hex.
probe_chain2_hash() -> Utf8String = {
  (it, nm) = interner_intern(interner_new(), "chain");
  sp = span_synthetic();
  fi = edge_fact_typed(#int);
  ff = edge_fact_typed(#f64);
  f01 = match parse_f64_token("0.01") { #invalid -> canon_f64_from_bits(0), c -> c };
  match builder_begin_function(builder_new(), nm, [param_spec_new(fi)], true, sp) {
    #err(_) -> "bf",
    (b0, _, body, ps) -> {
      x = ps[0] else #outOfBounds -> 0;
      match builder_emit_const(b0, body, #f64(f01), ff, sp) {
        #err(_) -> "ec",
        (b1, _, _) -> match builder_emit_prim(b1, body, #add, [x, x], fi, sp) {
          #err(_) -> "p1",
          (b2, _, a1) -> match builder_emit_prim(b2, body, #add, [a1, x], fi, sp) {
            #err(_) -> "p2",
            (b3, _, a2) -> match builder_set_region_results(b3, body, [a2]) {
              #err(_) -> "sr",
              b4 -> match alpha_hash_module(builder_finish(b4), it) {
                #err(_) -> "hm",
                d -> d.to_hex,
              },
            },
          },
        },
      }
    },
  }
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

#[test]
fn mutation_negative_control_changes_alpha_hash() -> TestRes {
    let (m, int) = chain_module(2)?;
    let want = alpha_hash_module(&m, &int)?.to_hex();
    let base = Oracle::compile("mut_base", MUT_HASH_GLUE)?;
    assert_eq!(base.call_str("probe_chain2_hash", &[])?, want);
    // Flip the variant tag for `#prim(op)` in `hash_facts.zed`: Zed must stop matching Rust.
    let mutated = Oracle::compile_mutated(
        "mut_hash",
        MUT_HASH_GLUE,
        "hash_facts.zed",
        "#prim(op) -> h.write_variant(1, hh -> hash_prim_op(hh, op, it)),",
        "#prim(op) -> h.write_variant(2, hh -> hash_prim_op(hh, op, it)),",
    )?;
    let got = mutated.call_str("probe_chain2_hash", &[])?;
    assert_ne!(got, want, "mutated hash_facts.zed still matches Rust");
    Ok(())
}

#[test]
fn four_way_core_float_and_stream_stripped_aot_elf_under_1mb() -> TestRes {
    let f64_bits = CanonF64::new(0.01).to_bits();
    let f32_bits = CanonF32::new(0.01).to_bits();
    let plan = StreamPlan {
        stages: vec![StreamStage {
            id: StreamStageId(0),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        }],
        outputs: vec![StreamStageId(0)],
    };
    validate_stream_plan(&plan)?;
    let digest = compute_stream_plan_digest(&plan).to_hex();
    let want = format!("{:?}", format!("{f64_bits}:{f32_bits}:{digest}"));
    let entry = r#"//! Lean 4-way AOT parity entry covering float tokens and stream plan validation/digest.
import num.error.{int_dec_str};
import zir.codec_text_float_parse.{parse_f32_token, parse_f64_token};
import zir.stream_ir.{StreamPlan, StreamStage};
import zir.stream_ir_hash.{compute_stream_plan_digest};
import zir.stream_ir_validate.{validate_stream_plan};

/// Parses `0.01` as f64/f32, validates a stream plan, and computes its BLAKE3 digest.
main() -> Utf8String = {
  b64 = match parse_f64_token("0.01") { #invalid -> 0, c -> c.bits };
  b32 = match parse_f32_token("0.01") { #invalid -> 0, c -> c.bits };
  plan = StreamPlan(
    stages: [
      StreamStage(
        id: 0,
        region_id: 0,
        scope: 0,
        order: #lex,
        effect: #pure,
        kind: #source(0, true),
      ),
    ],
    outputs: [0],
  );
  dig = match validate_stream_plan(plan) {
    #err(_) -> "err",
    #ok -> compute_stream_plan_digest(plan).to_hex,
  };
  int_dec_str(b64) ++ ":" ++ int_dec_str(b32) ++ ":" ++ dig
};
"#;
    assert_4way_and_elf("r8_selfhost_port_zir_4way_core", entry, &want)
}

#[test]
fn regression_negative_handles_fail_closed_in_validate_and_tree_shake() -> TestRes {
    let entry = r#"//! Regression: negative `entry`, `tier_variants`, and `dynamic_delta` handles fail closed.
import hash.digest.{digest_zero};
import intern.interner.{sym_id};
import span.types.{span_synthetic};
import zir.builder.{
  builder_begin_function,
  builder_finish,
  builder_new,
  builder_set_entry,
  builder_set_region_results,
  param_spec_new,
};
import zir.facts.{edge_fact_typed};
import zir.intrinsics_tiers.{TierVariantEntry};
import zir.patch.{DynamicPatchSpec, PatchPlan, patch_domain_prune_all};
import zir.tree_shake.{tree_shake_module};
import zir.tree_shake.types.{tree_shake_roots_entry_and_exported};
import zir.validate.{validate_module};

main() -> (bool, bool, bool, bool, bool, bool) {
  b0 = builder_new();
  empty_ps: [int] = [0];
  (b1, _f0, r0, ps) = match builder_begin_function(
    b0,
    sym_id(0),
    [param_spec_new(edge_fact_typed(#int))],
    true,
    span_synthetic(),
  ) {
    #err(_) -> (b0, 0, 0, empty_ps),
    ok -> ok,
  };
  b2 = match builder_set_region_results(b1, r0, ps) { #err(_) -> b1, ok -> ok };
  m = builder_finish(builder_set_entry(b2, 0));

  v_neg_entry = match validate_module(m with { entry = #some(-1) }) {
    #err(#funcOutOfBounds(-1, 1)) -> true,
    _ -> false,
  };
  ts_neg_entry = match tree_shake_module(m with { entry = #some(-1) }, tree_shake_roots_entry_and_exported()) {
    #err(#funcOutOfBounds(-1, 1)) -> true,
    _ -> false,
  };
  tv_bad_base = TierVariantEntry(base_func: -1, tier_idx: 0, variant_func: 0);
  ts_neg_base = match tree_shake_module(m with { tier_variants = [tv_bad_base] }, tree_shake_roots_entry_and_exported()) {
    #err(#funcOutOfBounds(-1, 1)) -> true,
    _ -> false,
  };
  tv_bad_var = TierVariantEntry(base_func: 0, tier_idx: 0, variant_func: -2);
  ts_neg_var = match tree_shake_module(m with { tier_variants = [tv_bad_var] }, tree_shake_roots_entry_and_exported()) {
    #err(#funcOutOfBounds(-2, 1)) -> true,
    _ -> false,
  };
  dyn_bad_edge = DynamicPatchSpec(
    delta_src: 0,
    update_lambda: #none,
    base_version_edge: #some(-3),
    post_version_edge: #none,
    max_dynamic_edits: #none,
    may_contain_insert: false,
    may_contain_delete: false,
    may_contain_update: false,
    keys_statically_in_domain: true,
  );
  plan_bad_edge = PatchPlan(
    op_kind: #patch,
    target_kind: #map,
    key_ty: #int,
    val_ty: #int,
    static_target_len: #none,
    domain_prune: patch_domain_prune_all(),
    edits: [],
    dynamic_delta: #some(dyn_bad_edge),
    debug_name: #none,
    span: span_synthetic(),
    digest: digest_zero(),
  );
  ts_neg_edge = match tree_shake_module(m with { patch_plans = [plan_bad_edge] }, tree_shake_roots_entry_and_exported()) {
    #err(#valueOutOfBounds(-3, 1)) -> true,
    _ -> false,
  };
  dyn_bad_lam = dyn_bad_edge with { base_version_edge = #none, update_lambda = #some(-4) };
  plan_bad_lam = plan_bad_edge with { dynamic_delta = #some(dyn_bad_lam) };
  ts_neg_lam = match tree_shake_module(m with { patch_plans = [plan_bad_lam] }, tree_shake_roots_entry_and_exported()) {
    #err(#funcOutOfBounds(-4, 1)) -> true,
    _ -> false,
  };
  (v_neg_entry, ts_neg_entry, ts_neg_base, ts_neg_var, ts_neg_edge, ts_neg_lam)
}
"#;
    let got = helpers::run_staged_jit("zir_neg_handles_reg", entry)?;
    assert_eq!(got, "(true, true, true, true, true, true)");
    Ok(())
}

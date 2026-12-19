//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust `zed-rt` oracle cross-checks, and Core-0
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/codec_text_bin/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::codec_bin::{
    BinCursor, Endian, LengthWidth, decode_base64, decode_hex, decode_length_prefixed_slice,
    decode_sleb128, decode_uleb128, encode_base64, encode_hex, encode_length_prefixed,
    encode_sleb128, encode_uleb128, zigzag_decode, zigzag_encode,
};
use zed_rt::codec_text::{
    CsvConfig, CsvHeaderSchema, InvalidMode, NewlineMode, TsvConfig, decode_csv_with_headers,
    decode_escaped, decode_lines_slice, decode_tsv, decode_utf8, decode_utf16, decode_utf32,
    encode_csv_with_header, encode_escaped, encode_lines, encode_tsv, encode_utf16, encode_utf32,
};
use zed_rt::codec_value::{CodecValue, apply_codec, valid_param};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TEXT_MODS: &str = "text_core.zed swar.zed bin_core.zed escape.zed lines.zed \
    lines_stream.zed unicode_utf8_stream.zed unicode_utf16_32_stream.zed unicode.zed \
    csv.zed csv_encode.zed tsv.zed tsv_encode.zed";
const BIN_MODS: &str = "text_core.zed swar.zed bin_core.zed varint.zed scalar.zed \
    frame.zed frame_stream.zed text_enc.zed";
const VALUE_MODS: &str = "varint.zed scalar.zed frame.zed frame_stream.zed text_enc.zed \
    codec_value_types.zed codec_value_text.zed codec_value_offset.zed \
    codec_value_archive.zed codec_value.zed";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_codec_text_bin_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let (mut out, mut in_imp) = (String::with_capacity(src.len()), false);
    for line in src.lines() {
        let t = line.trim();
        if in_imp || t.starts_with("import ") {
            in_imp = !t.ends_with(';');
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn load_bundle(groups: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt/codec_text_bin");
    let mut combined = String::new();
    for grp in groups {
        for rel in grp.split_whitespace() {
            let raw = fs::read_to_string(root.join(rel))?;
            combined.push_str(&strip_imports(&raw));
            combined.push('\n');
        }
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    Ok(())
}

fn assert_jit_pre_post_int(name: &str, src: &str, want: i64) -> TestRes {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let (elab, res) = (
        unit.elaborated().ok_or("elab")?,
        unit.residual().ok_or("res")?,
    );
    for (m, rc) in [
        (&elab.module, &elab.rc_plan),
        (&res.residual_module, &res.residual_rc_plan),
    ] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(m, rc, cfg)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert_eq!(out.as_ref(&ctx.heap)?.as_int(), Some(want));
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes {bytes:?}: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

#[test]
fn selfhost_rt_codec_text_4way_and_rust_oracle_parity() -> TestRes {
    let mut esc_out = String::new();
    encode_escaped("hi\n\\there\t\r", &mut esc_out);
    assert_eq!(esc_out, "hi\\n\\\\there\\t\\r");
    let mut esc_dec = String::new();
    decode_escaped(&esc_out, 0, None, &mut esc_dec)?;
    assert_eq!(esc_dec, "hi\n\\there\t\r");

    let mut lines_out = String::new();
    encode_lines(&["a", "b"], NewlineMode::Crlf, &mut lines_out)?;
    assert_eq!(lines_out, "a\r\nb\r\n");
    assert_eq!(decode_lines_slice("a\nb\r\nc\rd", 0).count(), 4);

    let sample = "Hello, \u{00E9}\u{1F600}!";
    let (mut u16_w, mut u32_w) = (Vec::new(), Vec::new());
    encode_utf16(sample, Endian::Little, &mut u16_w);
    encode_utf32(sample, Endian::Big, &mut u32_w);
    let (mut u16_d, mut u32_d, mut u8_r) = (String::new(), String::new(), String::new());
    decode_utf16(
        &u16_w,
        Endian::Little,
        InvalidMode::Strict,
        0,
        None,
        &mut u16_d,
    )?;
    decode_utf32(
        &u32_w,
        Endian::Big,
        InvalidMode::Strict,
        0,
        None,
        &mut u32_d,
    )?;
    decode_utf8(&[0xFF, b'A'], InvalidMode::Replace, 0, None, &mut u8_r)?;
    assert_eq!(
        (u16_d.as_str(), u32_d.as_str(), u8_r.as_str()),
        (sample, sample, "\u{FFFD}A")
    );

    let csv_cfg = CsvConfig::rfc4180();
    let schema = CsvHeaderSchema {
        expected_names: &["id", "note"],
    };
    let mut csv_wire = String::new();
    encode_csv_with_header(
        &schema,
        &[&["1", "hello, \"world\""], &["2", "line1\nline2"]],
        &csv_cfg,
        &mut csv_wire,
    )?;
    let mut csv_rows = Vec::new();
    assert_eq!(
        decode_csv_with_headers(&csv_wire, &schema, &csv_cfg, 0, None, &mut csv_rows)?,
        2
    );

    let tsv_cfg = TsvConfig::iana_escaped();
    let mut tsv_wire = String::new();
    encode_tsv(&[&["a\tb", "c\\d\ne"]], &tsv_cfg, &mut tsv_wire)?;
    let mut tsv_rows = Vec::new();
    assert_eq!(decode_tsv(&tsv_wire, &tsv_cfg, 0, None, &mut tsv_rows)?, 1);

    for (tag, expr, want) in [
        (
            "codec_text_core_4way",
            "test_swar_scanners() + test_escape_codec() + test_lines_and_stream()",
            "int:22",
        ),
        ("codec_text_uni_4way", "test_unicode_codecs()", "int:8"),
        ("codec_text_csv_4way", "test_csv_and_tsv_codecs()", "int:6"),
    ] {
        let src = load_bundle(
            &[TEXT_MODS, "tests_text.zed"],
            &format!("main() -> int = {expr};\n"),
        )?;
        audit_4way_and_stripped_elf(tag, &src, want)?;
    }
    Ok(())
}

#[test]
fn selfhost_rt_codec_bin_4way_and_rust_oracle_parity() -> TestRes {
    assert_eq!(zigzag_decode(zigzag_encode(-123_456)), -123_456);
    let (mut vbuf, mut sbuf) = (Vec::new(), Vec::new());
    encode_uleb128(300, &mut vbuf);
    encode_sleb128(-987_654, &mut sbuf);
    assert_eq!(decode_uleb128(&mut BinCursor::new(&vbuf))?, 300);
    assert_eq!(decode_sleb128(&mut BinCursor::new(&sbuf))?, -987_654);

    let mut lp_wire = Vec::new();
    encode_length_prefixed(
        &[9, 8, 7, 6],
        LengthWidth::W2,
        Endian::Big,
        64,
        &mut lp_wire,
    )?;
    let mut lpc = BinCursor::new(&lp_wire);
    let lp_fr = decode_length_prefixed_slice(&mut lpc, LengthWidth::W2, Endian::Big, 64)?;
    assert_eq!((lp_fr.base_offset, lp_fr.bytes), (2, &[9, 8, 7, 6][..]));

    let raw = [0u8, 15, 160, 255, 65];
    let (mut hx, mut hx_d, mut b64, mut b64_d) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    encode_hex(&raw, &mut hx);
    decode_hex(&hx, 0, None, &mut hx_d)?;
    encode_base64(&raw, &mut b64);
    decode_base64(&b64, 0, None, &mut b64_d)?;
    assert_eq!((hx_d.as_slice(), b64_d.as_slice()), (&raw[..], &raw[..]));

    let src = load_bundle(
        &[BIN_MODS, "tests_bin.zed"],
        "main() -> int = run_all_bin_tests();\n",
    )?;
    audit_4way_and_stripped_elf("codec_bin_4way", &src, "int:27")
}

#[test]
fn selfhost_rt_codec_value_4way_and_rust_oracle_parity() -> TestRes {
    assert!(valid_param(3, 1) && valid_param(-10, -1) && !valid_param(5, 0));
    assert!(valid_param(14, -4) && !valid_param(14, 3));
    assert!(valid_param(38, 16) && valid_param(38, 40) && !valid_param(38, 36));

    let enc_u32 = apply_codec(5, -1, CodecValue::Int(0x1234_5678)).map_err(|e| format!("{e:?}"))?;
    assert_eq!(
        apply_codec(-5, -1, enc_u32).map_err(|e| format!("{e:?}"))?,
        CodecValue::Int(0x1234_5678)
    );

    let reb = apply_codec(
        38,
        30,
        CodecValue::Tuple(vec![
            CodecValue::Int(0),
            CodecValue::Text("a\\nb".into()),
            CodecValue::Text("a\nb".into()),
            CodecValue::Int(2),
        ]),
    )
    .map_err(|e| format!("{e:?}"))?;
    assert_eq!(reb, CodecValue::Int(3));

    let src_param = load_bundle(
        &[TEXT_MODS, VALUE_MODS, "tests_value.zed"],
        "main() -> int = test_valid_param();\n",
    )?;
    audit_4way_and_stripped_elf("codec_value_param_4way", &src_param, "int:8")?;
    let src_full = load_bundle(
        &[TEXT_MODS, VALUE_MODS, "tests_value.zed"],
        "main() -> int = run_all_value_tests();\n",
    )?;
    assert_jit_pre_post_int("codec_value_full_jit", &src_full, 20)
}

fn verify_negative_controls() -> TestRes {
    let quad = check_scaling(
        "codec_text_bin_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));
    let alloc_v = check_scaling_allocating(
        "codec_text_bin_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            keep(&vec![1u64; n].len());
        },
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_sub = check_scaling(
        "codec_text_bin_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn pmu_selfhost_rt_codec_text_bin_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_codec_linear(n: int) -> int {
  wire = loop i {
    initial .acc: [int] = [];
    while i < n;
    acc' = encode_uleb128(i * 3 + 7, acc);
  }.acc;
  hx = encode_hex(wire, []);
  b64 = encode_base64(wire, []);
  dec_hx = match decode_hex(hx, 0, -1, []) { (_e is BinCodecError) -> [], bs -> bs };
  dec_b64 = match decode_base64(b64, 0, -1, []) { (_e is BinCodecError) -> [], bs -> bs };
  csv_in = loop i {
    initial .parts: [Utf8String] = [];
    while i < n;
    parts' = parts.push("alpha,beta,gamma\r\n");
  }.parts.concat("");
  rows = match decode_csv(csv_in, csv_config_rfc4180(), 0, -1) { (_e is TextCodecError) -> [], rs -> rs };
  dec_hx.len + dec_b64.len + rows.len
}
main() -> int = bench_codec_linear(16);
"#;
    let bench_src = load_bundle(&[TEXT_MODS, VALUE_MODS], bench_driver)?;
    let unit = compile_source_with_mode(
        "codec_text_bin_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_codec_linear")
        .ok_or("missing bench_codec_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "codec_text_bin_jit_64_to_512",
        64,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "codec_text_bin_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..256i64 {
                let z = zigzag_encode((n as i64).wrapping_add(i));
                if valid_param(14, 4) {
                    acc = acc.wrapping_add(z);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    verify_negative_controls()
}

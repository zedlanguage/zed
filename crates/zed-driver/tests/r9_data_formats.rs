//! End-to-end verification of `R9-02c/data-formats` (`zed/prelude/codec_text.zed`
//! TSV descriptors and all 9 pure-Zed serialization libraries in `zed/lib/formats*`):
//! 1. Strict uniform-block type-checking, idempotent formatting, full 4-way
//!    differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//!    zero leaked compiler symbols (`defined` & `undefined`), zero host rpaths, and
//!    zero `RtHeap` leaks across all 9 format modules + prelude TSV descriptors.
//! 2. Spec-exact byte vectors, round-trip invariance, Postel's Law, and fail-closed checks
//!    for CSV/TSV, BSON 1.1, MessagePack, RFC 8949 CBOR, Protobuf v2/v3, NDJSON, safe YAML 1.2
//!    (anti-billion-laughs), TOML 1.0, INI, JSON5->RFC 8259, REAL Python 3 Pickle v0-5
//!    (ZERO code execution; inert `#pickleOpaqueRef`), NumPy `.npy` v1-3, and columnar wire.

#![forbid(unsafe_code)]

#[path = "r9_data_formats/harness.rs"]
mod harness;

use std::error::Error;

use harness::{
    CompiledLib, TestRes, alloc_bytes, alloc_ints, bw, field_i64, hex_decode, iw, load_zed_lib,
    release_all, take_bytes, take_ints, take_surface, verify_module_four_way_and_hygiene,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[test]
fn r9_data_formats_all_nine_modules_and_prelude_tsv_four_way_parity() -> TestRes {
    for (tag, path) in [
        ("r9_fmt_facade", "formats.zed"),
        ("r9_fmt_csv_tsv", "formats/csv_tsv.zed"),
        ("r9_fmt_bson", "formats/bson.zed"),
        ("r9_fmt_mp_cbor", "formats/msgpack_cbor.zed"),
        ("r9_fmt_pbw", "formats/protobuf_wire.zed"),
        ("r9_fmt_text_cfg", "formats/text_configs.zed"),
        ("r9_fmt_toml", "formats/toml.zed"),
        ("r9_fmt_json5", "formats/json5.zed"),
        ("r9_fmt_pickle", "formats/pickle_safe.zed"),
        ("r9_fmt_columnar", "formats/columnar_wire.zed"),
    ] {
        verify_module_four_way_and_hygiene(tag, path, "int:42")?;
    }

    // Verify `zed/prelude/codec_text.zed` out-of-the-box TSV descriptors across all 4 tiers!
    let prelude_tsv_prog = "\
main() -> int = {
    local l1 = tsv(#ianaStrict);
    local l2 = tsv(#ianaEscaped);
    local l3 = tsv(#quotedRfc4180);
    local ok_forb = text_tsv_forbidden_strict(9) && text_tsv_forbidden_strict(10) && text_tsv_forbidden_strict(13) && !text_tsv_forbidden_strict(34);
    local ok_esc = text_tsv_needs_escape(92) && text_tsv_needs_escape(9) && !text_tsv_needs_escape(65);
    local ok_cls = codec_is_canonical(l1.class) && codec_is_canonical(l2.class) && !codec_is_canonical(l3.class);
    if ok_forb && ok_esc && ok_cls { 42 } else { 0 }
};
";
    let rep = verify_differential(
        "r9_prelude_tsv_4way",
        prelude_tsv_prog,
        &OracleConfig::default(),
    )?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        ["int:42", "int:42", "int:42", "int:42"]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES && rep.max_check_executions <= 1);
    Ok(())
}

#[test]
fn r9_data_formats_csv_tsv_bson_msgpack_cbor_and_protobuf_vectors() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // --- 1. Pure-Zed CSV & 3-mode TSV ---
    let csvt = CompiledLib::compile(&load_zed_lib("formats/csv_tsv.zed")?)?;
    for (sample, want_sep) in [
        (b"a\tb\tc\n1\t2\t3\n".as_slice(), 9),
        (b"a,b,c\n1,2,3\n".as_slice(), 44),
        (b"\"a,b\";c;d\n".as_slice(), 59),
        (b"x|y|z\n".as_slice(), 124),
    ] {
        let buf = alloc_bytes(&mut ctx, sample)?;
        let got = csvt.call_int(&mut ctx, "csvt_detect_delimiter", &[&buf])?;
        ctx.heap.release(buf)?;
        assert_eq!(got, want_sep);
    }
    // Bad TSV escape fails closed with `#tsvInvalidEscape`; unclosed quote fails with `#malformedCsv`.
    csvt.expect_bytes_err(
        &mut ctx,
        "csvt_decode_table",
        b"a\\xb\n",
        &[&iw(1)?, &iw(9)?],
        "#tsvInvalidEscape",
    )?;
    csvt.expect_bytes_err(
        &mut ctx,
        "csvt_decode_table",
        b"\"unterminated\n",
        &[&iw(2)?, &iw(44)?],
        "#malformedCsv",
    )?;
    csvt.expect_bytes_err(
        &mut ctx,
        "csvt_bind_header",
        b"c1\tc2\nv1\n",
        &[&iw(0)?, &iw(9)?, &iw(2)?],
        "#headerMismatch",
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 2. BSON 1.1 Official MongoDB Spec Vector + Fail-Closed Checks ---
    let bson = CompiledLib::compile(&load_zed_lib("formats/bson.zed")?)?;
    let empty = alloc_bytes(&mut ctx, &[])?;
    let k_hello = alloc_bytes(&mut ctx, b"hello")?;
    let v_world = alloc_bytes(&mut ctx, b"world")?;
    let body = bson.call(
        &mut ctx,
        "bson_append_string",
        &[&empty, &k_hello, &v_world],
    )?;
    let doc_w = bson.call(&mut ctx, "bson_finish_doc", &[&body])?;
    let doc_bytes = take_bytes(&mut ctx, doc_w)?;
    release_all(&mut ctx, [empty, k_hello, v_world, body])?;
    // Official MongoDB BSON 1.1 specification example: `{"hello": "world"}`
    let spec_hello_world: &[u8] = &[
        0x16, 0x00, 0x00, 0x00, 0x02, b'h', b'e', b'l', b'l', b'o', 0x00, 0x06, 0x00, 0x00, 0x00,
        b'w', b'o', b'r', b'l', b'd', 0x00, 0x00,
    ];
    assert_eq!(doc_bytes, spec_hello_world);
    let doc_in = alloc_bytes(&mut ctx, spec_hello_world)?;
    let st_s = bson.call_surface(
        &mut ctx,
        "bson_validate_doc",
        &[&doc_in, &iw(8)?, &iw(128)?],
    )?;
    assert_eq!(field_i64(&st_s, "elem_count")?, 1);
    assert_eq!(field_i64(&st_s, "doc_count")?, 1);
    ctx.heap.release(doc_in)?;
    // Fail-closed: bad bool, truncated, trailing bytes, depth exceeded, unknown type.
    for (bytes, depth, max_b, want) in [
        (&[9u8, 0, 0, 0, 8, b'b', 0, 2, 0][..], 8, 64, "#bsonBadBool"),
        (&[22u8, 0, 0, 0, 2, b'h', 0][..], 8, 64, "#bsonTruncated"),
        (&[5u8, 0, 0, 0, 0, 0xAA][..], 8, 64, "#bsonTrailingBytes"),
        (
            &[12u8, 0, 0, 0, 3, b'a', 0, 5, 0, 0, 0, 0, 0][..],
            1,
            64,
            "#bsonTrailingBytes",
        ),
        (
            &[13u8, 0, 0, 0, 3, b'a', 0, 5, 0, 0, 0, 0, 0][..],
            1,
            64,
            "#bsonDepthExceeded",
        ),
        (
            &[8u8, 0, 0, 0, 0x7E, b'x', 0, 0][..],
            8,
            64,
            "#bsonInvalidType",
        ),
        (&[5u8, 0, 0, 0, 0][..], 8, 4, "#bsonBadLength"),
    ] {
        bson.expect_bytes_err(
            &mut ctx,
            "bson_validate_doc",
            bytes,
            &[&iw(depth)?, &iw(max_b)?],
            want,
        )?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 3. MessagePack & RFC 8949 Canonical CBOR ---
    let mpcb = CompiledLib::compile(&load_zed_lib("formats/msgpack_cbor.zed")?)?;
    let mp0 = alloc_bytes(&mut ctx, &[])?;
    let mp1 = mpcb.call(&mut ctx, "mpcb_mp_enc_map_hdr", &[&mp0, &iw(2)?])?;
    let k1 = alloc_bytes(&mut ctx, b"compact")?;
    let mp2 = mpcb.call(&mut ctx, "mpcb_mp_enc_str", &[&mp1, &k1])?;
    let mp3 = mpcb.call(&mut ctx, "mpcb_mp_enc_bool", &[&mp2, &bw(true)?])?;
    let k2 = alloc_bytes(&mut ctx, b"schema")?;
    let mp4 = mpcb.call(&mut ctx, "mpcb_mp_enc_str", &[&mp3, &k2])?;
    let mp5 = mpcb.call(&mut ctx, "mpcb_mp_enc_int", &[&mp4, &iw(0)?])?;
    let mp_bytes = take_bytes(&mut ctx, mp5)?;
    release_all(&mut ctx, [mp0, mp1, k1, mp2, mp3, k2, mp4])?;
    let mp_spec: &[u8] = &[
        0x82, 0xA7, b'c', b'o', b'm', b'p', b'a', b'c', b't', 0xC3, 0xA6, b's', b'c', b'h', b'e',
        b'm', b'a', 0x00,
    ];
    assert_eq!(mp_bytes, mp_spec);
    for (bad_mp, want) in [
        (&[0xC1u8][..], "#mpInvalidByte"),
        (&[0x92u8, 0x01][..], "#mpTruncated"),
        (&[0x01u8, 0x02][..], "#mpTrailingBytes"),
        (&[0x91u8, 0x91, 0x91, 0x00][..], "#mpLimitExceeded"),
    ] {
        mpcb.expect_bytes_err(
            &mut ctx,
            "mpcb_mp_validate",
            bad_mp,
            &[&iw(2)?, &iw(8)?],
            want,
        )?;
    }
    // RFC 8949 Canonical CBOR vectors (`-100` -> `38 63`, tag 1 + `-100` -> `C1 38 63`).
    let c0 = alloc_bytes(&mut ctx, &[])?;
    let c1 = mpcb.call(&mut ctx, "mpcb_cbor_enc_tag", &[&c0, &iw(1)?])?;
    let c2 = mpcb.call(&mut ctx, "mpcb_cbor_enc_int", &[&c1, &iw(-100)?])?;
    let cb_bytes = take_bytes(&mut ctx, c2)?;
    release_all(&mut ctx, [c0, c1])?;
    assert_eq!(cb_bytes, &[0xC1, 0x38, 0x63]);
    for (bad_cb, want) in [
        (&[0x18u8, 0x05][..], "#cborNonCanonical"),
        (&[0x19u8, 0x00, 0xFF][..], "#cborNonCanonical"),
        (&[0x9Fu8, 0xFF][..], "#cborNonCanonical"),
        (&[0xF8u8, 0x18][..], "#cborNonCanonical"),
        (&[0x82u8, 0x01][..], "#cborTruncated"),
        (&[0x01u8, 0x02][..], "#cborTrailingBytes"),
        (&[0x81u8, 0x81, 0x81, 0x00][..], "#cborLimitExceeded"),
    ] {
        mpcb.expect_bytes_err(
            &mut ctx,
            "mpcb_cbor_validate",
            bad_cb,
            &[&bw(true)?, &iw(2)?, &iw(8)?],
            want,
        )?;
    }
    // Postel liberal CBOR (`canonical=false`): accepts valid indefinite array/bytes/text & non-minimal ints,
    // while strictly enforcing RFC 8949 §3.2.3 chunk type & nesting soundness!
    let (bf, i8, i16) = (bw(false)?, iw(8)?, iw(16)?);
    for (lib_cb, want_items) in [
        (&[0x9Fu8, 0x01, 0x02, 0xFF][..], 3),
        (&[0x5Fu8, 0x42, 1, 2, 0x41, 3, 0xFF][..], 3),
        (&[0x7Fu8, 0x62, b'h', b'i', 0xFF][..], 2),
        (&[0x18u8, 0x05][..], 1),
    ] {
        let st =
            mpcb.call_bytes_surface(&mut ctx, "mpcb_cbor_validate", lib_cb, &[&bf, &i8, &i16])?;
        assert_eq!(field_i64(&st, "items")?, want_items);
    }
    for bad_indef in [
        &[0x5Fu8, 0x01, 0xFF][..],       // integer inside indefinite bytes
        &[0x7Fu8, 0x41, 0x61, 0xFF][..], // byte chunk inside indefinite text
        &[0x5Fu8, 0x5F, 0xFF, 0xFF][..], // nested indefinite bytes
        &[0x7Fu8, 0x7F, 0xFF, 0xFF][..], // nested indefinite text
    ] {
        mpcb.expect_bytes_err(
            &mut ctx,
            "mpcb_cbor_validate",
            bad_indef,
            &[&bf, &i8, &i16],
            "#cborNonCanonical",
        )?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 4. Protobuf v2/v3 Spec Vectors + Unknown Fields + Canonical Field-Number Order ---
    let pbw = CompiledLib::compile(&load_zed_lib("formats/protobuf_wire.zed")?)?;
    // Official Protobuf spec: Test1 { a=150 } -> [0x08, 0x96, 0x01]
    let p0 = alloc_bytes(&mut ctx, &[])?;
    let p1 = pbw.call(
        &mut ctx,
        "pbw_encode_varint_field",
        &[&p0, &iw(1)?, &iw(150)?],
    )?;
    assert_eq!(take_bytes(&mut ctx, p1)?, &[0x08, 0x96, 0x01]);
    // Official Protobuf spec: Test4 { d=[3, 270, 86942] } -> [0x22, 0x06, 0x03, 0x8E, 0x02, 0x9E, 0xA7, 0x05]
    let pk_in = alloc_ints(&mut ctx, &[3, 270, 86942])?;
    let p4 = pbw.call(
        &mut ctx,
        "pbw_encode_packed_varints",
        &[&p0, &iw(4)?, &pk_in],
    )?;
    assert_eq!(
        take_bytes(&mut ctx, p4)?,
        &[0x22, 0x06, 0x03, 0x8E, 0x02, 0x9E, 0xA7, 0x05]
    );
    release_all(&mut ctx, [p0, pk_in])?;
    // Out-of-order message with unknown field 77 + canonical sort re-encoding.
    let raw_unordered = alloc_bytes(
        &mut ctx,
        &[
            0xE8, 0x04, 0x01, // field 77 varint=1 (unknown)
            0x12, 0x07, b't', b'e', b's', b't', b'i', b'n', b'g', // field 2 string="testing"
            0x08, 0x96, 0x01, // field 1 varint=150
        ],
    )?;
    let fl = pbw.call(&mut ctx, "pbw_decode_message", &[&raw_unordered, &iw(8)?])?;
    let canon = pbw.call(&mut ctx, "pbw_encode_canonical", &[&fl])?;
    assert_eq!(
        take_bytes(&mut ctx, canon)?,
        &[
            0x08, 0x96, 0x01, // field 1
            0x12, 0x07, b't', b'e', b's', b't', b'i', b'n', b'g', // field 2
            0xE8, 0x04, 0x01, // field 77 preserved losslessly!
        ]
    );
    release_all(&mut ctx, [raw_unordered, fl])?;
    // Fail-closed Protobuf checks: reserved tag 19000, bad wire type 6, unclosed group, 11-byte overflow, truncated.
    for (bad_pb, want) in [
        (&[0x00u8][..], "#pbwInvalidTag"),
        (&[0xC0u8, 0xA3, 0x09, 0x01][..], "#pbwInvalidTag"), // fnum=19000 reserved
        (&[0x0Eu8][..], "#pbwInvalidWireType"),              // fnum=1, wt=6 invalid
        (&[0x0Bu8][..], "#pbwTruncated"),                    // fnum=1, wt=3 unclosed group
        (&[0x08u8, 0x80][..], "#pbwTruncated"),
        (
            &[
                0x08u8, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02,
            ][..],
            "#pbwVarintOverflow",
        ),
    ] {
        let inp = alloc_bytes(&mut ctx, bad_pb)?;
        pbw.expect_surface(&mut ctx, "pbw_decode_message", &[&inp, &iw(8)?], want)?;
        ctx.heap.release(inp)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_data_formats_text_configs_real_python3_pickle_and_columnar_wire() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // --- 1. NDJSON, Safe YAML 1.2 (Anti-Billion-Laughs), TOML 1.0, INI (BOM + LF/CRLF/CR) ---
    let tcfg = CompiledLib::compile(&load_zed_lib("formats/text_configs.zed")?)?;
    let toml = CompiledLib::compile(&load_zed_lib("formats/toml.zed")?)?;
    let (d2, d4, d8, d16, d32, d64) = (iw(2)?, iw(4)?, iw(8)?, iw(16)?, iw(32)?, iw(64)?);
    let nd_s = tcfg.call_bytes_surface(
        &mut ctx,
        "tcfg_parse_ndjson",
        "\u{FEFF}{\"k\":1}\r\n\n{\"k\":2}\r[true,false,null]\n".as_bytes(),
        &[&d8],
    )?;
    assert_eq!(field_i64(&nd_s, "records")?, 3);
    // Strict RFC 8259 NDJSON rejections (keywords, mismatched brackets, grammar, numbers).
    for bad_nd in [
        &b"tXYZ\n"[..],
        b"f1234\n",
        b"n@@@\n",
        b"{]\n",
        b"[}\n",
        b"{:,:,:}\n",
        b"{\"a\":}\n",
        b"[1, 2,]\n",
        b"1 2 3\n",
        b"---...eee+++\n",
    ] {
        tcfg.expect_bytes_err(
            &mut ctx,
            "tcfg_parse_ndjson",
            bad_nd,
            &[&d8],
            "#ndjsonSyntaxError",
        )?;
    }
    let yaml_bomb =
        b"a: &a [\"lol\",\"lol\"]\nb: &b [*a, *a, *a]\nc: &c [*b, *b, *b]\nd: [*c, *c, *c]\n";
    let yaml_redef = b"x: &a 1\ny: &a [*a,*a,*a,*a]\nz: &a [*a,*a,*a,*a]\n";
    let yaml_multi = b"a: &a\n  - 1\n  - 2\nb: &b\n  - *a\n  - *a\nc: &c\n  - *b\n  - *b\n";
    for (f, raw, args, want) in [
        (
            "tcfg_parse_ndjson",
            &b"[[[[1]]]]\n"[..],
            [&d2].as_slice(),
            "#ndjsonDepthExceeded",
        ),
        (
            "tcfg_parse_yaml_safe",
            yaml_bomb,
            [&d4, &d16].as_slice(),
            "#yamlAliasBomb",
        ),
        (
            "tcfg_parse_yaml_safe",
            yaml_redef,
            [&d64, &d16].as_slice(),
            "#yamlAliasBomb",
        ),
        (
            "tcfg_parse_yaml_safe",
            yaml_multi,
            [&d64, &d16].as_slice(),
            "#yamlAliasBomb",
        ),
        (
            "tcfg_parse_yaml_safe",
            b"\tbad: 1\n",
            [&d8, &d32].as_slice(),
            "#yamlSyntaxError",
        ),
        (
            "tcfg_parse_yaml_safe",
            b"x: *missing\n",
            [&d8, &d32].as_slice(),
            "#yamlUnknownAlias",
        ),
        ("tcfg_parse_ini", b"[unclosed\n", &[], "#iniSyntaxError"),
    ] {
        tcfg.expect_bytes_err(&mut ctx, f, raw, args, want)?;
    }
    for (raw, want) in [
        (
            &b"[db]\nport = 5432\nport = 5433\n"[..],
            "#tomlDuplicateKey",
        ),
        (b"[db]\na = 1\n[db]\nb = 2\n", "#tomlDuplicateKey"),
    ] {
        toml.expect_bytes_err(&mut ctx, "tcfg_parse_toml", raw, &[], want)?;
    }
    // Lone `\r` & BOM robustness across TOML, INI, and YAML + repeated `[[array_of_tables]]`.
    let ts = toml.call_bytes_surface(
        &mut ctx,
        "tcfg_parse_toml",
        "\u{FEFF}[[items]]\r\nname = \"a\"\r[[items]]\rname = \"b\"".as_bytes(),
        &[],
    )?;
    assert_eq!(
        (field_i64(&ts, "sections")?, field_i64(&ts, "entries")?),
        (2, 2)
    );
    let t_cr = toml.call_bytes_surface(&mut ctx, "tcfg_parse_toml", b"[db]\rport = 5432", &[])?;
    assert_eq!(
        (field_i64(&t_cr, "sections")?, field_i64(&t_cr, "entries")?),
        (1, 1)
    );
    let i_cr = tcfg.call_bytes_surface(&mut ctx, "tcfg_parse_ini", b"[s]\rk = v", &[])?;
    assert_eq!(
        (field_i64(&i_cr, "sections")?, field_i64(&i_cr, "entries")?),
        (1, 1)
    );
    let y_cr = tcfg.call_bytes_surface(
        &mut ctx,
        "tcfg_parse_yaml_safe",
        b"a: 1\rb: 2",
        &[&d8, &d32],
    )?;
    assert_eq!(field_i64(&y_cr, "entries")?, 2);
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 2. REAL Python 3 `pickle.dumps(..., protocol=0..5)` Vectors (ZERO CODE EXECUTION!) ---
    let pkl = CompiledLib::compile(&load_zed_lib("formats/pickle_safe.zed")?)?;
    let pkl_args = [iw(64)?, iw(64)?, iw(256)?, iw(16)?];
    let decode_pkl = |ctx: &mut RtContext, raw: &[u8]| -> Result<String, Box<dyn Error>> {
        let inp = alloc_bytes(ctx, raw)?;
        let res = pkl.call_surface(
            ctx,
            "pkl_decode_safe",
            &[&inp, &pkl_args[0], &pkl_args[1], &pkl_args[2], &pkl_args[3]],
        );
        ctx.heap.release(inp)?;
        res
    };
    let py_safe_protos = [0i64, 0, 2, 3, 4, 5];
    let py_safe_hex = [
        "286470300a56610a70310a286c70320a49310a61492d34320a614930310a614930300a614e617356620a70330a2846332e350a635f636f646563730a656e636f64650a70340a285601020a70350a566c6174696e310a70360a7470370a5270380a566b65790a70390a67390a747031300a732e",
        "7d71002858010000006171015d7102284b014ad6ffffff4930310a4930300a4e6558010000006271032847400c000000000000635f636f646563730a656e636f64650a71042858020000000102710558060000006c6174696e31710674710752710858030000006b65797109680974710a752e",
        "80027d71002858010000006171015d7102284b014ad6ffffff88894e6558010000006271032847400c000000000000635f636f646563730a656e636f64650a710458020000000102710558060000006c6174696e31710686710752710858030000006b65797109680974710a752e",
        "80037d71002858010000006171015d7102284b014ad6ffffff88894e6558010000006271032847400c00000000000043020102710458030000006b657971056805747106752e",
        "80049534000000000000007d94288c0161945d94284b014ad6ffffff88894e658c0162942847400c00000000000043020102948c036b65799468057494752e",
        "80059534000000000000007d94288c0161945d94284b014ad6ffffff88894e658c0162942847400c00000000000043020102948c036b65799468057494752e",
    ];
    for (want_proto, hex) in py_safe_protos.into_iter().zip(py_safe_hex) {
        let s = decode_pkl(&mut ctx, &hex_decode(hex)?)?;
        assert_eq!(
            (
                field_i64(&s, "protocol")?,
                field_i64(&s, "root_kind")?,
                field_i64(&s, "opaque_refs")?
            ),
            (want_proto, 8, 0)
        );
    }
    let py_wl_hex = [
        "8004951b000000000000007d94288c0173948f94284b0a4b14908c02667394284b079194752e",
        "8005950e0000000000000096030000000000000058595a942e",
        "8004952e000000000000008c086275696c74696e73948c07636f6d706c657894939447400800000000000047c010000000000000869452942e",
        "80049530000000000000008c0b636f6c6c656374696f6e73948c0b4f72646572656444696374949394295294288c0178944b018c0179944b02752e",
        "80049520000000000000008c086461746574696d65948c0464617465949394430407ea0c0694859452942e",
    ];
    for (idx, hex) in py_wl_hex.iter().enumerate() {
        let s = decode_pkl(&mut ctx, &hex_decode(hex)?)?;
        assert_eq!(
            (
                field_i64(&s, "whitelisted_ctors")?,
                field_i64(&s, "opaque_refs")?
            ),
            (if idx < 2 { 0 } else { 1 }, 0)
        );
    }
    // NON-NEGOTIABLE SECURITY INVARIANT: Real Python 3 `os.system("echo pwn")` & `eval("1+1")`
    // across Protocols 0, 2, 4 capture module/name/arg slices STRICTLY as inert `#pickleOpaqueRef`!
    let inert_hex = [
        "63706f7369780a73797374656d0a70300a28566563686f2070776e0a70310a7470320a5270330a2e",
        "800263706f7369780a73797374656d0a710058080000006563686f2070776e71018571025271032e",
        "80049523000000000000008c05706f736978948c0673797374656d9493948c086563686f2070776e94859452942e",
        "8004951f000000000000008c086275696c74696e73948c046576616c9493948c03312b3194859452942e",
    ];
    for (idx, hex) in inert_hex.iter().enumerate() {
        let (want_mod, want_name, want_arg) = if idx < 3 {
            ("posix", "system", "echo pwn")
        } else {
            ("builtins", "eval", "1+1")
        };
        let raw = hex_decode(hex)?;
        let s = decode_pkl(&mut ctx, &raw)?;
        assert_eq!(
            (
                field_i64(&s, "root_kind")?,
                field_i64(&s, "opaque_refs")?,
                field_i64(&s, "whitelisted_ctors")?
            ),
            (10, 1, 0)
        );
        for (ok, lk, want) in [
            ("first_opaque_mod_off", "first_opaque_mod_len", want_mod),
            ("first_opaque_name_off", "first_opaque_name_len", want_name),
            ("first_opaque_arg_off", "first_opaque_arg_len", want_arg),
        ] {
            let off = usize::try_from(field_i64(&s, ok)?)?;
            let len = usize::try_from(field_i64(&s, lk)?)?;
            assert_eq!(std::str::from_utf8(&raw[off..off + len])?, want);
        }
    }
    // Bare non-whitelisted GLOBAL & STACK_GLOBAL (even unreduced inside a list) MUST count as `opaque_refs == 1`!
    let bare_g = b"cposix\nsystem\n.";
    let bare_list: &[u8] = &[
        0x80, 4, 0x5D, 0x8C, 5, b'p', b'o', b's', b'i', b'x', 0x8C, 6, b's', b'y', b's', b't',
        b'e', b'm', 0x93, 0x61, 0x2E,
    ];
    for (raw, want_kind) in [(bare_g.as_slice(), 12), (bare_list, 7)] {
        let s = decode_pkl(&mut ctx, raw)?;
        assert_eq!(
            (field_i64(&s, "root_kind")?, field_i64(&s, "opaque_refs")?),
            (want_kind, 1)
        );
        let mo = usize::try_from(field_i64(&s, "first_opaque_mod_off")?)?;
        let ml = usize::try_from(field_i64(&s, "first_opaque_mod_len")?)?;
        assert_eq!(std::str::from_utf8(&raw[mo..mo + ml])?, "posix");
    }
    // Fail-closed anti-OOM, malformed, & non-string `STACK_GLOBAL` spoofing payloads.
    let bad_sg_int: &[u8] = &[0x80, 4, 0x4B, 1, 0x4B, 2, 0x93, 0x2E];
    let bad_sg_bytes: &[u8] = &[
        0x80, 4, 0x43, 8, b'b', b'u', b'i', b'l', b't', b'i', b'n', b's', 0x43, 7, b'c', b'o',
        b'm', b'p', b'l', b'e', b'x', 0x93, 0x2E,
    ];
    for (bad_pkl, lims, want) in [
        (&[][..], [8, 8, 8, 8], "#pickleTruncated"),
        (&[0x2Eu8][..], [8, 8, 8, 8], "#pickleStackUnderflow"),
        (&[0xFFu8][..], [8, 8, 8, 8], "#pickleInvalidOpcode"),
        (bad_sg_int, [8, 8, 16, 8], "#pickleInvalidOpcode"),
        (bad_sg_bytes, [8, 8, 16, 8], "#pickleInvalidOpcode"),
        (&[0x4Bu8, 1][..], [8, 8, 8, 8], "#pickleMissingStop"),
        (&[0x68u8, 9, 0x2E][..], [8, 8, 8, 8], "#pickleBadMemo"),
        (
            &[0x4Bu8, 1, 0x4B, 2, 0x4B, 3, 0x2E][..],
            [2, 8, 16, 8],
            "#pickleLimitExceeded",
        ),
        (
            &[0x28u8, 0x28, 0x28, 0x2E][..],
            [8, 8, 16, 2],
            "#pickleLimitExceeded",
        ),
        (
            &[0x4Bu8, 1, 0x4B, 2, 0x4B, 3, 0x2E][..],
            [8, 8, 2, 8],
            "#pickleLimitExceeded",
        ),
    ] {
        pkl.expect_bytes_err(
            &mut ctx,
            "pkl_decode_safe",
            bad_pkl,
            &[&iw(lims[0])?, &iw(lims[1])?, &iw(lims[2])?, &iw(lims[3])?],
            want,
        )?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 3. Full JSON5 Resilient Decode -> Strictly Canonical RFC 8259 JSON ---
    let j5 = CompiledLib::compile(&load_zed_lib("formats/json5.zed")?)?;
    // Exercises EVERY JSON5 relaxation: UTF-8 BOM, `//` + `/* */`, NBSP/U+2028/U+2029/\v/\f,
    // unquoted keys `{ foo, $bar_2 }`, single-quoted strings with `\'` + `"` + multiline `\n`/`\r\n`
    // continuation + `\x41`/`\v`/`\0`, hex `0x1F`/`+0x10`/`-0x10`, `.5`/`-.5`/`5.`/`+42`, trailing commas!
    let j5_doc = "\u{FEFF}// header\n\u{00A0}\x0b\x0c/* blk */\u{2028}{\u{2029}foo: 0x1F, $bar_2: [+0x10, -0x10, .5, -.5, 5., +42, ], s: 'a\\'b\"c\\\nd\\\r\ne\\x41\\v\\0', }";
    let j5_in = alloc_bytes(&mut ctx, j5_doc.as_bytes())?;
    j5.expect_surface(
        &mut ctx,
        "json5_validate_rfc8259_strict",
        &[&j5_in, &iw(16)?],
        "#jsonStrictError",
    )?;
    let canon_w = j5.call(
        &mut ctx,
        "json5_transcode_to_rfc8259",
        &[&j5_in, &iw(16)?, &bw(false)?],
    )?;
    let canon_bytes = take_bytes(&mut ctx, canon_w)?;
    assert_eq!(
        std::str::from_utf8(&canon_bytes)?,
        "{\"foo\":31,\"$bar_2\":[16,-16,0.5,-0.5,5.0,42],\"s\":\"a'b\\\"cdeA\\u000b\\u0000\"}"
    );
    let canon_in = alloc_bytes(&mut ctx, &canon_bytes)?;
    assert_eq!(
        j5.call_int(
            &mut ctx,
            "json5_validate_rfc8259_strict",
            &[&canon_in, &iw(16)?]
        )?,
        10
    );
    release_all(&mut ctx, [j5_in, canon_in])?;
    // Non-finite `Infinity`/`+Infinity`/`-Infinity`/`NaN`: fail closed strict vs canonical `null`!
    let nf_in = alloc_bytes(&mut ctx, b"[Infinity, +Infinity, -Infinity, NaN,]")?;
    j5.expect_surface(
        &mut ctx,
        "json5_transcode_to_rfc8259",
        &[&nf_in, &iw(8)?, &bw(false)?],
        "#json5NonFinite",
    )?;
    let nf_w = j5.call(
        &mut ctx,
        "json5_transcode_to_rfc8259",
        &[&nf_in, &iw(8)?, &bw(true)?],
    )?;
    let nf_out = take_bytes(&mut ctx, nf_w)?;
    assert_eq!(nf_out, b"[null,null,null,null]");
    ctx.heap.release(nf_in)?;
    // JSON5 P0 regressions: Unicode ws after unquoted key, `\é` valid UTF-8, forbidden `\1`..`\9`.
    let j5_u = alloc_bytes(
        &mut ctx,
        "{ foo\u{00A0}: '\\\u{00E9}', bar\u{2028}: 2 }".as_bytes(),
    )?;
    let j5_uw = j5.call(
        &mut ctx,
        "json5_transcode_to_rfc8259",
        &[&j5_u, &iw(8)?, &bw(false)?],
    )?;
    let j5_ub = take_bytes(&mut ctx, j5_uw)?;
    assert_eq!(
        std::str::from_utf8(&j5_ub)?,
        "{\"foo\":\"\u{00E9}\",\"bar\":2}"
    );
    let j5_uc = alloc_bytes(&mut ctx, &j5_ub)?;
    assert_eq!(
        j5.call_int(
            &mut ctx,
            "json5_validate_rfc8259_strict",
            &[&j5_uc, &iw(8)?]
        )?,
        3
    );
    release_all(&mut ctx, [j5_u, j5_uc])?;
    for (bad_j5, want) in [
        (&b"/* unterminated"[..], "#json5UnterminatedComment"),
        (b"'\\1'", "#json5SyntaxError"),
        (b"'\\9'", "#json5SyntaxError"),
    ] {
        j5.expect_bytes_err(
            &mut ctx,
            "json5_transcode_to_rfc8259",
            bad_j5,
            &[&iw(8)?, &bw(true)?],
            want,
        )?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // --- 4. NumPy `.npy` v1.0/v2.0/v3.0 + Arrow/Parquet Columnar Wire + Unified Facade ---
    let colw = CompiledLib::compile(&load_zed_lib("formats/columnar_wire.zed")?)?;
    let vals = alloc_ints(&mut ctx, &[10, 10, 20, 20, 20, -5])?;
    let valids = alloc_ints(&mut ctx, &[1, 1, 1, 0, 1, 1])?;
    for v2 in [false, true] {
        let npy_w = colw.call(
            &mut ctx,
            "colw_encode_npy",
            &[&iw(1)?, &iw(2)?, &iw(3)?, &bw(true)?, &vals, &bw(v2)?],
        )?;
        let mut npy_bytes = take_bytes(&mut ctx, npy_w)?;
        assert_eq!(&npy_bytes[..6], b"\x93NUMPY");
        assert_eq!(npy_bytes[6], if v2 { 2 } else { 1 });
        let npy_in = alloc_bytes(&mut ctx, &npy_bytes)?;
        let ns = colw.call_surface(&mut ctx, "colw_decode_npy", &[&npy_in, &iw(64)?])?;
        assert_eq!(field_i64(&ns, "payload_off")? % 64, 0);
        assert_eq!(field_i64(&ns, "total_elems")?, 6);
        assert_eq!(field_i64(&ns, "payload_len")?, 24);
        colw.expect_surface(
            &mut ctx,
            "colw_decode_npy",
            &[&npy_in, &iw(4)?],
            "#npyShapeOverflow",
        )?;
        ctx.heap.release(npy_in)?;
        if v2 {
            // Postel robustness: liberally accept `.npy` v3.0 headers too!
            npy_bytes[6] = 3;
            let npy3 = alloc_bytes(&mut ctx, &npy_bytes)?;
            let ns3 = colw.call_surface(&mut ctx, "colw_decode_npy", &[&npy3, &iw(64)?])?;
            assert_eq!(field_i64(&ns3, "version_major")?, 3);
            ctx.heap.release(npy3)?;
        }
    }
    colw.expect_bytes_err(
        &mut ctx,
        "colw_decode_npy",
        b"NOT_NUMPY_FILE",
        &[&iw(64)?],
        "#npyInvalidMagic",
    )?;

    // Arrow1 & PAR1 across Plain (0), Dictionary (1), and RLE (2) encodings!
    for (par, enc) in [(false, 0), (false, 1), (true, 1), (true, 2)] {
        let batch_w = colw.call(
            &mut ctx,
            "colw_encode_batch",
            &[&bw(par)?, &iw(enc)?, &vals, &valids],
        )?;
        let batch_bytes = take_bytes(&mut ctx, batch_w)?;
        let b_in = alloc_bytes(&mut ctx, &batch_bytes)?;
        let dec = colw.call(&mut ctx, "colw_decode_batch", &[&b_in, &iw(64)?])?;
        let ds = take_surface(&mut ctx, dec, &colw.interner)?;
        assert_eq!(field_i64(&ds, "row_count")?, 6);
        assert_eq!(field_i64(&ds, "non_null_count")?, 5);
        assert_eq!(field_i64(&ds, "encoding")?, enc);
        assert!(
            ds.contains("[10, 10, 20, 20, 20, -5]"),
            "unexpected values: {ds}"
        );
        ctx.heap.release(b_in)?;
    }
    release_all(&mut ctx, [vals, valids])?;
    // Dictionary > 65535 distinct values MUST fail closed with `#colwBadEncoding` (no u16 truncation!).
    let big_vals = alloc_ints(&mut ctx, &(0..65_536i64).collect::<Vec<_>>())?;
    let big_valids = alloc_ints(&mut ctx, &vec![1i64; 65_536])?;
    colw.expect_surface(
        &mut ctx,
        "colw_encode_batch",
        &[&bw(false)?, &iw(1)?, &big_vals, &big_valids],
        "#colwBadEncoding",
    )?;
    release_all(&mut ctx, [big_vals, big_valids])?;

    // Unified facade O(1) sniffer across all magic formats.
    let fmt = CompiledLib::compile(&load_zed_lib("formats.zed")?)?;
    for (sample, want_id) in [
        (b"\x93NUMPY\x01\x00".as_slice(), 13),
        (b"ARROW1\x00\x00".as_slice(), 14),
        (b"PAR1\x00\x00".as_slice(), 15),
        (&[0x80u8, 4, 0x95, 0][..], 12),
        (&[5u8, 0, 0, 0, 0][..], 5),
        (b"{\"a\":1}".as_slice(), 3),
        (&[0xD9u8, 0xD9, 0xF7, 0xA0][..], 7),
        (&[0x82u8, 0xA1, b'a', 1][..], 6),
        (b"---\na: 1\n".as_slice(), 9),
        (&[0x08u8, 0x96, 0x01][..], 8),
    ] {
        let inp = alloc_bytes(&mut ctx, sample)?;
        let got = fmt.call_int(&mut ctx, "fmt_sniff_magic_o1", &[&inp])?;
        ctx.heap.release(inp)?;
        assert_eq!(got, want_id);
    }
    let built_w = fmt.call(&mut ctx, "fmt_build_magic_buf", &[&iw(8)?])?;
    assert_eq!(take_ints(&mut ctx, built_w)?.len(), 16);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_data_formats_adversarial_surrogates_toml_yaml_pickle_utf8_and_columnar() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (d0, d8, d16, d64, bf, bt) = (iw(0)?, iw(8)?, iw(16)?, iw(64)?, bw(false)?, bw(true)?);
    let (l32, l128, l1m, i2) = (iw(32)?, iw(128)?, iw(1_000_000)?, iw(2)?);

    // 1. JSON5: reject lone UTF-16 surrogates in BOTH transcoder & strict validator; accept pair.
    let j5 = CompiledLib::compile(&load_zed_lib("formats/json5.zed")?)?;
    for bad in [b"\"\\uD800\"".as_slice(), b"\"\\uDC00\"", b"\"\\uD83Dabc\""] {
        let (f1, f2) = (
            "json5_transcode_to_rfc8259",
            "json5_validate_rfc8259_strict",
        );
        j5.expect_bytes_err(&mut ctx, f1, bad, &[&d8, &bf], "#json5SyntaxError")?;
        j5.expect_bytes_err(&mut ctx, f2, bad, &[&d8], "#jsonStrictError")?;
    }
    let f_j5 = "json5_transcode_to_rfc8259";
    j5.expect_bytes_err(
        &mut ctx,
        f_j5,
        b"'\\uD800'",
        &[&d8, &bf],
        "#json5SyntaxError",
    )?;
    let pair_in = alloc_bytes(&mut ctx, b"\"\\uD83D\\uDE00\"")?;
    let pair_w = j5.call(&mut ctx, f_j5, &[&pair_in, &d8, &bf])?;
    let pair_out = take_bytes(&mut ctx, pair_w)?;
    let pair_c = alloc_bytes(&mut ctx, &pair_out)?;
    assert_eq!(pair_out, b"\"\\ud83d\\ude00\"");
    assert_eq!(
        j5.call_int(&mut ctx, "json5_validate_rfc8259_strict", &[&pair_c, &d8])?,
        1
    );
    let bad_oob = alloc_ints(&mut ctx, &[290, 97, 34])?;
    j5.expect_surface(&mut ctx, f_j5, &[&bad_oob, &d8, &bf], "#json5SyntaxError")?;
    release_all(&mut ctx, [pair_in, pair_c, bad_oob])?;

    // 2. TOML 1.0: calendar dates, inline table trailing comma & dup keys, scalar-vs-table redef!
    let toml = CompiledLib::compile(&load_zed_lib("formats/toml.zed")?)?;
    let toml_syn: &[&[u8]] = &[
        b"d = 2024-02-30\n",
        b"d = 2023-02-29\n",
        b"d = 9999-99-99\n",
        b"t = 25:00:00\n",
        b"d = 2024-01-01T12:34:56ZZZZ\n",
        b"x = { a = 1, }\n",
    ];
    let toml_dup: &[&[u8]] = &[
        b"x = { a = 1, a = 2 }\n",
        b"a = 1\n[a]\nb = 2\n",
        b"a = 1\na.b = 2\n",
        b"a.b = 1\na = 2\n",
    ];
    for (cases, want) in [
        (toml_syn, "#tomlSyntaxError"),
        (toml_dup, "#tomlDuplicateKey"),
    ] {
        for &raw in cases {
            toml.expect_bytes_err(&mut ctx, "tcfg_parse_toml", raw, &[], want)?;
        }
    }
    let ok_dt = toml.call_bytes_surface(
        &mut ctx,
        "tcfg_parse_toml",
        b"d = 2024-02-29T23:59:59+02:00\nt = 12:30:45.125\nx = { a = 1, b = 2 }\n",
        &[],
    )?;
    assert_eq!(field_i64(&ok_dt, "entries")?, 3);

    // 3. Text configs: NDJSON surrogates, YAML escaped quote/hash/flow/cycle, INI blank/bracket!
    let tcfg = CompiledLib::compile(&load_zed_lib("formats/text_configs.zed")?)?;
    let (a_nd, a_ym) = ([&d8], [&d8, &d64]);
    for raw in [b"\"\\uD800\"\n".as_slice(), b"\"\\uDC00\"\n"] {
        tcfg.expect_bytes_err(
            &mut ctx,
            "tcfg_parse_ndjson",
            raw,
            &a_nd,
            "#ndjsonSyntaxError",
        )?;
    }
    for raw in [b"a: [1, 2\n".as_slice(), b"a: [1}\n", b"a: ]\n"] {
        tcfg.expect_bytes_err(
            &mut ctx,
            "tcfg_parse_yaml_safe",
            raw,
            &a_ym,
            "#yamlSyntaxError",
        )?;
    }
    tcfg.expect_bytes_err(
        &mut ctx,
        "tcfg_parse_yaml_safe",
        b"a: &a\n  b: *a\n",
        &a_ym,
        "#yamlAliasBomb",
    )?;
    for raw in [
        b"[   ]\nk = v\n".as_slice(),
        b"[a[b]\nk = v\n",
        b"[a]b]\nk = v\n",
    ] {
        tcfg.expect_bytes_err(&mut ctx, "tcfg_parse_ini", raw, &[], "#iniSyntaxError")?;
    }
    let y_q = tcfg.call_bytes_surface(
        &mut ctx,
        "tcfg_parse_yaml_safe",
        b"m1: \"hello \\\" # not comment\"\nm2: 'it''s # fine'\n",
        &a_ym,
    )?;
    assert_eq!(field_i64(&y_q, "entries")?, 2);

    // 4. Safe Pickle: mark-stack corruption, whitelist re-reduce, bad UTF-8, sparse LONG_BINPUT!
    let pkl = CompiledLib::compile(&load_zed_lib("formats/pickle_safe.zed")?)?;
    let p_args = [&l32, &l32, &l128, &d16];
    for &(raw, want) in &[
        (b"N(0t.".as_slice(), "#pickleStackUnderflow"),
        (b"N(01.", "#pickleStackUnderflow"),
        (b"(N.", "#pickleStackUnderflow"),
        (b"\x80\x04\x8C\x02\xFF\xFE.", "#pickleInvalidOpcode"),
    ] {
        pkl.expect_bytes_err(&mut ctx, "pkl_decode_safe", raw, &p_args, want)?;
    }
    let re_red = b"\x80\x04\x8C\x08builtins\x8C\x07complex\x93K\x01K\x02\x86R)R.";
    let rr_s = pkl.call_bytes_surface(&mut ctx, "pkl_decode_safe", re_red, &p_args)?;
    assert_eq!(
        (
            field_i64(&rr_s, "root_kind")?,
            field_i64(&rr_s, "opaque_refs")?
        ),
        (10, 1)
    );
    let sp_put = b"\x80\x04Nr\x3F\x42\x0F\x00j\x3F\x42\x0F\x00.";
    let sp_s = pkl.call_bytes_surface(
        &mut ctx,
        "pkl_decode_safe",
        sp_put,
        &[&l32, &l1m, &l128, &d16],
    )?;
    assert_eq!(field_i64(&sp_s, "root_kind")?, 0);

    // 5. BSON & CBOR UTF-8 + Columnar shape/scalar + CSV invalid delimiter!
    let bson = CompiledLib::compile(&load_zed_lib("formats/bson.zed")?)?;
    for doc in [
        b"\x0F\x00\x00\x00\x02s\x00\x04\x00\x00\x00\xED\xA0\x80\x00\x00".as_slice(),
        b"\x08\x00\x00\x00\x0A\xFF\x00\x00",
    ] {
        assert!(
            bson.call_bytes_surface(&mut ctx, "bson_validate_doc", doc, &[&d8, &d64])?
                .starts_with('#')
        );
    }
    bson.expect_bytes_err(
        &mut ctx,
        "bson_validate_doc",
        b"\x05\x00\x00\x00\x00",
        &[&d0, &d64],
        "#bsonDepthExceeded",
    )?;

    let mpcb = CompiledLib::compile(&load_zed_lib("formats/msgpack_cbor.zed")?)?;
    for bad_cb in [b"\x62\xFF\xFE".as_slice(), b"\x63\xED\xA0\x80"] {
        mpcb.expect_bytes_err(
            &mut ctx,
            "mpcb_cbor_validate",
            bad_cb,
            &[&bt, &d8, &d16],
            "#cborNonCanonical",
        )?;
        mpcb.expect_bytes_err(
            &mut ctx,
            "mpcb_cbor_validate",
            bad_cb,
            &[&bf, &d8, &d16],
            "#cborNonCanonical",
        )?;
    }
    let ok_cb = mpcb.call_bytes_surface(
        &mut ctx,
        "mpcb_cbor_validate",
        b"\x63\xE2\x82\xAC",
        &[&bt, &d8, &d16],
    )?;
    assert_eq!(field_i64(&ok_cb, "items")?, 1);

    let colw = CompiledLib::compile(&load_zed_lib("formats/columnar_wire.zed")?)?;
    let mk_npy = |sh: &str, pay: &[u8]| -> Vec<u8> {
        let mut h =
            format!("{{'descr': '|u1', 'fortran_order': False, 'shape': {sh}, }}").into_bytes();
        h.resize(h.len() + (64 - (10 + h.len() + 1) % 64) % 64, b' ');
        h.push(b'\n');
        [
            b"\x93NUMPY\x01\x00".as_slice(),
            &(h.len() as u16).to_le_bytes(),
            &h,
            pay,
        ]
        .concat()
    };
    for (sh, pay, lim, want) in [
        ("(2 3)", &[0u8; 6][..], &d64, "#npyInvalidHeader"),
        ("(,)", &[0u8; 6][..], &d64, "#npyInvalidHeader"),
        ("(2,,3)", &[0u8; 6][..], &d64, "#npyInvalidHeader"),
        ("()", &[42u8][..], &d0, "#npyShapeOverflow"),
    ] {
        colw.expect_bytes_err(&mut ctx, "colw_decode_npy", &mk_npy(sh, pay), &[lim], want)?;
    }

    let csvt = CompiledLib::compile(&load_zed_lib("formats/csv_tsv.zed")?)?;
    for bad_sep in [-1i64, 266, 290] {
        csvt.expect_bytes_err(
            &mut ctx,
            "csvt_decode_table",
            b"a,b\n",
            &[&i2, &iw(bad_sep)?],
            "#invalidConfig",
        )?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

//! PB23 W6 `#1077` regressions for binary & wire codecs:
//! - `P1-4`: BSON `bson_append_*` rejects interior NUL (`[97,0,16]`) and `> 255` (`[256]`) keys with `#bsonBadKey`;
//! - `P1-9`: BSON 1.1 element types `0x0B` (regex), `0x0D` (JS code), `0x7F` (MaxKey), `0xFF` (MinKey) + truncated regex;
//! - `P1-5`: CBOR RFC 8949 §4.2.1 canonical map key bytewise ordering & duplicate rejection;
//! - `P1-6`: Protobuf wire types 3/4 groups + depth cap 64 in BOTH `formats/protobuf_wire.zed` & `net/protobuf.zed`;
//! - `NEW-P1-1`: RFC 3629 §4 UTF-8 validation in `codec_wire.zed` (`json_validate_bytes` & `json_encode_string`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::format_word_surface;
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(rel: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let raw = fs::read_to_string(&p)?;
        let src = if raw.starts_with("import ") || raw.contains("\nimport ") {
            let pkg = zed_driver::PackageConfig {
                syntax_mode: SyntaxMode::DotAssign,
                ..zed_driver::PackageConfig::default()
            };
            let ws = zed_driver::load_workspace_from_file(&p, &pkg)?;
            assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
            zed_driver::link_workspace_to_source(&ws)
        } else {
            raw
        };
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
        assert!(!staged.typed.has_errors(), "{:?}", staged.typed.diags);
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn surface(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let s = format_word_surface(ctx, out.as_ref(&ctx.heap)?, &self.interner);
        ctx.heap.release(out)?;
        Ok(s)
    }
}

fn alloc_ints(ctx: &mut RtContext, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(xs.len());
    for &x in xs {
        elems.push(OwnedWord::from_scalar(Word::int(x))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let xs: Vec<i64> = bs.iter().map(|&b| i64::from(b)).collect();
    alloc_ints(ctx, &xs)
}

#[test]
fn p1_4_and_p1_9_bson_key_sanitization_and_regex_code_minmax_types() -> TestRes {
    let bson = Lib::compile("formats/bson.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (empty, v1, d8, sz4k) = (
        alloc_ints(&mut ctx, &[])?,
        OwnedWord::int(42),
        OwnedWord::int(8),
        OwnedWord::int(4096),
    );

    // P1-4: interior NUL and >255 keys MUST return `#bsonBadKey`; valid key `[97]` succeeds!
    for bad_key in [&[97i64, 0, 16][..], &[256][..], &[-1][..]] {
        let k = alloc_ints(&mut ctx, bad_key)?;
        assert_eq!(
            bson.surface(&mut ctx, "bson_append_int32", &[&empty, &k, &v1])?,
            "#bsonBadKey"
        );
        ctx.heap.release(k)?;
    }
    let ok_k = alloc_ints(&mut ctx, &[97])?;
    let ok_s = bson.surface(&mut ctx, "bson_append_int32", &[&empty, &ok_k, &v1])?;
    assert!(!ok_s.starts_with('#'), "valid key must succeed: {ok_s}");
    ctx.heap.release(ok_k)?;
    ctx.heap.release(empty)?;

    // P1-9: BSON 0x0B regex, 0x0D JS code, 0xFF MinKey, 0x7F MaxKey validate cleanly!
    for valid_doc in [
        &[0x0Cu8, 0, 0, 0, 0x0B, 0x72, 0, 0x61, 0, 0x69, 0, 0][..],
        &[0x0Eu8, 0, 0, 0, 0x0D, 0x63, 0, 0x02, 0, 0, 0, 0x78, 0, 0][..],
        &[0x08u8, 0, 0, 0, 0xFF, 0x6B, 0, 0][..],
        &[0x08u8, 0, 0, 0, 0x7F, 0x6B, 0, 0][..],
    ] {
        let w = alloc_bytes(&mut ctx, valid_doc)?;
        let s = bson.surface(&mut ctx, "bson_validate_doc", &[&w, &d8, &sz4k])?;
        ctx.heap.release(w)?;
        assert!(s.contains("elem_count: 1"), "expected valid doc, got {s}");
    }
    // Truncated regex MUST fail!
    let bad_re = alloc_bytes(&mut ctx, &[0x0B, 0, 0, 0, 0x0B, 0x72, 0, 0x61, 0, 0x69, 0])?;
    let s_bad = bson.surface(&mut ctx, "bson_validate_doc", &[&bad_re, &d8, &sz4k])?;
    ctx.heap.release(bad_re)?;
    assert!(s_bad.starts_with('#'), "truncated regex must fail: {s_bad}");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_5_cbor_canonical_map_key_order_and_dups() -> TestRes {
    let mpcb = Lib::compile("formats/msgpack_cbor.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (ct, cf, d8, m32) = (
        OwnedWord::from_scalar(Word::bool(true))?,
        OwnedWord::from_scalar(Word::bool(false))?,
        OwnedWord::int(8),
        OwnedWord::int(32),
    );

    // Out-of-order {"b": 1, "a": 2} -> #cborNonCanonical in canonical mode, accepted in non-canonical!
    let ooo = alloc_bytes(&mut ctx, &[0xA2, 0x61, 0x62, 0x01, 0x61, 0x61, 0x02])?;
    assert_eq!(
        mpcb.surface(&mut ctx, "mpcb_cbor_validate", &[&ooo, &ct, &d8, &m32])?,
        "#cborNonCanonical"
    );
    let non_c = mpcb.surface(&mut ctx, "mpcb_cbor_validate", &[&ooo, &cf, &d8, &m32])?;
    assert!(non_c.contains("items: 5"), "non-canonical accept: {non_c}");
    ctx.heap.release(ooo)?;

    // Duplicate key {"a": 1, "a": 2} -> #cborNonCanonical!
    let dup = alloc_bytes(&mut ctx, &[0xA2, 0x61, 0x61, 0x01, 0x61, 0x61, 0x02])?;
    assert_eq!(
        mpcb.surface(&mut ctx, "mpcb_cbor_validate", &[&dup, &ct, &d8, &m32])?,
        "#cborNonCanonical"
    );
    ctx.heap.release(dup)?;

    // Canonical sorted {"a": 2, "b": 1} -> accepted!
    let ok = alloc_bytes(&mut ctx, &[0xA2, 0x61, 0x61, 0x02, 0x61, 0x62, 0x01])?;
    let ok_s = mpcb.surface(&mut ctx, "mpcb_cbor_validate", &[&ok, &ct, &d8, &m32])?;
    ctx.heap.release(ok)?;
    assert!(ok_s.contains("items: 5"), "sorted canonical map: {ok_s}");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_6_protobuf_groups_wire_and_net() -> TestRes {
    let pbw = Lib::compile("formats/protobuf_wire.zed")?;
    let proto = Lib::compile("net/protobuf.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let m16 = OwnedWord::int(16);

    let g1 = alloc_bytes(&mut ctx, &[0x0B, 0x10, 0x05, 0x0C])?;
    let s1 = pbw.surface(&mut ctx, "pbw_decode_message", &[&g1, &m16])?;
    assert!(
        s1.contains("count: 1") && s1.contains("raw_offs: [0]") && s1.contains("raw_lens: [4]"),
        "group [0, 4) expected: {s1}"
    );
    assert_eq!(proto.surface(&mut ctx, "proto_scan_fields", &[&g1])?, "1");
    ctx.heap.release(g1)?;

    let bad_end = alloc_bytes(&mut ctx, &[0x0B, 0x10, 0x05, 0x14])?;
    assert_eq!(
        pbw.surface(&mut ctx, "pbw_decode_message", &[&bad_end, &m16])?,
        "#pbwInvalidTag"
    );
    assert_eq!(
        proto.surface(&mut ctx, "proto_scan_fields", &[&bad_end])?,
        "#protoInvalidTag"
    );
    ctx.heap.release(bad_end)?;

    let unclosed = alloc_bytes(&mut ctx, &[0x0B, 0x10, 0x05])?;
    assert_eq!(
        pbw.surface(&mut ctx, "pbw_decode_message", &[&unclosed, &m16])?,
        "#pbwTruncated"
    );
    assert_eq!(
        proto.surface(&mut ctx, "proto_scan_fields", &[&unclosed])?,
        "#protoTruncated"
    );
    ctx.heap.release(unclosed)?;

    let deep65 = alloc_bytes(&mut ctx, &[0x0Bu8; 65])?;
    assert_eq!(
        pbw.surface(&mut ctx, "pbw_decode_message", &[&deep65, &m16])?,
        "#pbwLimitExceeded"
    );
    assert_eq!(
        proto.surface(&mut ctx, "proto_scan_fields", &[&deep65])?,
        "#protoDepthExceeded"
    );
    ctx.heap.release(deep65)?;

    let mixed = alloc_bytes(&mut ctx, &[0x08, 0x01, 0x0B, 0x0C, 0x10, 0x02])?;
    let sm = pbw.surface(&mut ctx, "pbw_decode_message", &[&mixed, &m16])?;
    assert!(sm.contains("count: 3"), "expected 3 fields: {sm}");
    assert_eq!(
        proto.surface(&mut ctx, "proto_scan_fields", &[&mixed])?,
        "3"
    );
    ctx.heap.release(mixed)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn new_p1_1_codec_wire_utf8() -> TestRes {
    let cw = Lib::compile("codec_wire.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let d16 = OwnedWord::int(16);
    for bad in [
        &b"\xFF"[..],
        b"\xC0\x80",
        b"\xED\xA0\x80",
        b"\xF4\x90\x80\x80",
    ] {
        let mut quoted = vec![b'"'];
        quoted.extend_from_slice(bad);
        quoted.push(b'"');
        let wq = alloc_bytes(&mut ctx, &quoted)?;
        assert_eq!(
            cw.surface(&mut ctx, "json_validate_bytes", &[&wq, &d16])?,
            "#jsonSyntaxError"
        );
        ctx.heap.release(wq)?;
        let wr = alloc_bytes(&mut ctx, bad)?;
        assert_eq!(
            cw.surface(&mut ctx, "json_encode_string", &[&wr])?,
            "#jsonSyntaxError"
        );
        ctx.heap.release(wr)?;
    }
    for ok in [&b"\xE2\x82\xAC"[..], b"\xF4\x8F\xBF\xBF"] {
        let mut quoted = vec![b'"'];
        quoted.extend_from_slice(ok);
        quoted.push(b'"');
        let wq = alloc_bytes(&mut ctx, &quoted)?;
        let s = cw.surface(&mut ctx, "json_validate_bytes", &[&wq, &d16])?;
        assert!(s.contains("values: 1"), "valid utf8 must pass: {s}");
        ctx.heap.release(wq)?;
        let wr = alloc_bytes(&mut ctx, ok)?;
        let e = cw.surface(&mut ctx, "json_encode_string", &[&wr])?;
        assert!(!e.starts_with('#'), "valid utf8 encode must pass: {e}");
        ctx.heap.release(wr)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

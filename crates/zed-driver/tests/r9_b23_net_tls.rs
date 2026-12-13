//! PB23 W3 `#1077` regressions for `net/tls13.zed` (`P1-2`) and `net.zed` (`P1-3`):
//! - `P1-2`: RFC 8448 §3 "Simple 1-RTT Handshake" exact SHA-256 transcript, HKDF-Expand-Label
//!   `client_handshake_traffic_secret == b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21`,
//!   constant-time Finished verification rejecting a 1-bit flipped Finished with `#tlsBadRecordMac`,
//!   and stateful `tls_seal` / `tls_open` producing distinct ciphertexts per sequence increment;
//! - `P1-3`: HTTP/1.1 chunked `decoded_len == 5`, `body_len == raw_body_len`, and `http_chunked_body == b"hello"`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::format_word_surface;
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(src: &str) -> Result<Self, Box<dyn Error>> {
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            src,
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

    fn call(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }
}

fn load_zed_lib(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel);
    let pkg = zed_driver::PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..zed_driver::PackageConfig::default()
    };
    let workspace = zed_driver::load_workspace_from_file(&p, &pkg)?;
    assert!(!workspace.has_errors(), "{:?}", workspace.diagnostics);
    Ok(zed_driver::link_workspace_to_source(&workspace))
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

fn hex_decode(hex: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let clean: Vec<u8> = hex.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    let mut out = Vec::with_capacity(clean.len() / 2);
    for pair in clean.as_chunks::<2>().0 {
        out.push(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?);
    }
    Ok(out)
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn take_bytes(ctx: &mut RtContext, w: OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let items = match ctx.heap.inspect_obj_tag(w.as_ref(&ctx.heap)?)? {
        ObjTag::Array => ctx.heap.inspect_array_items(w.as_ref(&ctx.heap)?)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(w.as_ref(&ctx.heap)?)?
        }
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(w.as_ref(&ctx.heap)?)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        out.push(u8::try_from(it.as_int().ok_or("non-int")?)?);
    }
    ctx.heap.release(w)?;
    Ok(out)
}

fn field_i64(surface: &str, key: &str) -> Result<i64, Box<dyn Error>> {
    let needle = format!("{key}: ");
    let start = surface
        .find(&needle)
        .ok_or_else(|| format!("missing `{key}` in `{surface}`"))?
        + needle.len();
    let rest = &surface[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(rest.len());
    Ok(rest[..end].parse::<i64>()?)
}

fn verify_finished_and_seal(lib: &Lib, ctx: &mut RtContext, s_hs: &[u8], tr: &[u8]) -> TestRes {
    let want_s_fin_key =
        hex_decode("008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8")?;
    let (w_shs, w_lbl, w_empty, w32, w_tr) = (
        alloc_bytes(ctx, s_hs)?,
        alloc_bytes(ctx, b"finished")?,
        alloc_bytes(ctx, &[])?,
        OwnedWord::int(32),
        alloc_bytes(ctx, tr)?,
    );
    let r_fk = lib.call(ctx, "tls_expand_label", &[&w_shs, &w_lbl, &w_empty, &w32])?;
    let got_fk = take_bytes(ctx, r_fk)?;
    assert_eq!(
        got_fk, want_s_fin_key,
        "RFC 8448 §3 server finished_key mismatch"
    );

    let r_vd = lib.call(ctx, "tls_finished_verify_data", &[&w_shs, &w_tr])?;
    let good_vd = take_bytes(ctx, r_vd)?;
    let mut bad_vd = good_vd.clone();
    bad_vd[0] ^= 0x01;
    let (w_good, w_bad) = (alloc_bytes(ctx, &good_vd)?, alloc_bytes(ctx, &bad_vd)?);
    let r_ok = lib.call(ctx, "tls_verify_finished", &[&w_shs, &w_tr, &w_good])?;
    assert_eq!(
        format_word_surface(ctx, r_ok.as_ref(&ctx.heap)?, &lib.interner),
        "true"
    );
    ctx.heap.release(r_ok)?;
    let r_bad = lib.call(ctx, "tls_verify_finished", &[&w_shs, &w_tr, &w_bad])?;
    assert_eq!(
        format_word_surface(ctx, r_bad.as_ref(&ctx.heap)?, &lib.interner),
        "#tlsBadRecordMac"
    );
    ctx.heap.release(r_bad)?;

    let (w_iv, w_pt) = (
        alloc_bytes(ctx, &[1u8; 12])?,
        alloc_bytes(ctx, b"hello tls13")?,
    );
    let r_seal = lib.call(ctx, "test_two_seals", &[&w_shs, &w_iv, &w_pt])?;
    let seal_res = take_bytes(ctx, r_seal)?;
    assert_eq!(seal_res, vec![1, 2, 2, 1, 1, 1, 1]);
    for w in [w_shs, w_lbl, w_empty, w_tr, w_good, w_bad, w_iv, w_pt] {
        ctx.heap.release(w)?;
    }
    Ok(())
}

#[test]
fn p1_2_rfc8448_key_schedule_finished_and_stateful_seal_open() -> TestRes {
    let src = format!(
        "{}\n{}",
        strip_main(&load_zed_lib("net/tls13.zed")?),
        r#"
test_rfc8448_c_hs(ch: [int], sh: [int], ecdhe: [int]) -> [int] {
    s0 = tls_session_init();
    s1 = tls_handshake_step(s0, 1, ch, []) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s2 = tls_handshake_step(s1, 2, sh, []) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s3 = tls_handshake_step(s2, 3, [], ecdhe) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s3.c_hs_secret
}
test_rfc8448_s_hs(ch: [int], sh: [int], ecdhe: [int]) -> [int] {
    s0 = tls_session_init();
    s1 = tls_handshake_step(s0, 1, ch, []) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s2 = tls_handshake_step(s1, 2, sh, []) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s3 = tls_handshake_step(s2, 3, [], ecdhe) else (#tlsUnexpectedMessage | #tlsBadRecordMac) -> s0;
    s3.s_hs_secret
}
test_two_seals(key: [int], iv: [int], pt: [int]) -> [int] {
    cap: TlsNetCap = { can_send: true, can_recv: true, peer_bound: true };
    s0 = tls_session_init();
    r1: TlsSealed = tls_seal(s0, cap, key, iv, [23], pt) else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: s0, record: [] });
    r2: TlsSealed = tls_seal(r1.session, cap, key, iv, [23], pt) else (#capabilityDenied | #tlsSeqOverflow | #tlsRecordOverflow) -> ({ session: s0, record: [] });
    o1: TlsOpened = tls_open(s0, cap, key, iv, [23], r1.record) else (#capabilityDenied | #tlsTruncated | #tlsInvalidContentType | #tlsInvalidVersion | #tlsRecordOverflow | #tlsEmptyRecord | #tlsSeqOverflow | #tlsBadRecordMac) -> ({ session: s0, plaintext: [] });
    o2: TlsOpened = tls_open(o1.session, cap, key, iv, [23], r2.record) else (#capabilityDenied | #tlsTruncated | #tlsInvalidContentType | #tlsInvalidVersion | #tlsRecordOverflow | #tlsEmptyRecord | #tlsSeqOverflow | #tlsBadRecordMac) -> ({ session: s0, plaintext: [] });
    replay: TlsOpened = tls_open(o1.session, cap, key, iv, [23], r1.record) else #tlsBadRecordMac -> ({ session: s0, plaintext: [99] }) else (#capabilityDenied | #tlsTruncated | #tlsInvalidContentType | #tlsInvalidVersion | #tlsRecordOverflow | #tlsEmptyRecord | #tlsSeqOverflow) -> ({ session: s0, plaintext: [] });
    [r1.session.send_seq, r2.session.send_seq, o2.session.recv_seq, if tls_ct_eq_bytes(r1.record, r2.record) == 0 { 1 } else { 0 }, if tls_ct_eq_bytes(o1.plaintext, pt) == 1 { 1 } else { 0 }, if tls_ct_eq_bytes(o2.plaintext, pt) == 1 { 1 } else { 0 }, if replay.plaintext.len() == 1 && (replay.plaintext[0] else #outOfBounds -> 0) == 99 { 1 } else { 0 }]
}
main() -> int = 0;
"#
    );
    let lib = Lib::compile(&src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let ch = hex_decode(
        "010000c00303cb34ecb1e78163ba1c38c6dacb196a6dffa21a8d9912ec18a2ef\
         6283024dece7000006130113031302010000910000000b000900000673657276\
         6572ff01000100000a00140012001d0017001800190100010101020103010400\
         230000003300260024001d002099381de560e4bd43d23d8e435a7dbafeb3c06e\
         51c13cae4d5413691e529aaf2c002b0003020304000d0020001e040305030603\
         020308040805080604010501060102010402050206020202002d00020101001c\
         00024001",
    )?;
    let sh = hex_decode(
        "020000560303a6af06a4121860dc5e6e60249cd34c95930c8ac5cb1434dac155\
         772ed3e2692800130100002e00330024001d0020c9828876112095fe66762bdb\
         f7c672e156d6cc253b833df1dd69b1b04e751f0f002b00020304",
    )?;
    let ecdhe = hex_decode("8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d")?;
    let want_c_hs = hex_decode("b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21")?;
    let want_s_hs = hex_decode("b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38")?;
    let (w_ch, w_sh, w_ec) = (
        alloc_bytes(&mut ctx, &ch)?,
        alloc_bytes(&mut ctx, &sh)?,
        alloc_bytes(&mut ctx, &ecdhe)?,
    );
    let r_chs = lib.call(&mut ctx, "test_rfc8448_c_hs", &[&w_ch, &w_sh, &w_ec])?;
    let got_c_hs = take_bytes(&mut ctx, r_chs)?;
    let r_shs = lib.call(&mut ctx, "test_rfc8448_s_hs", &[&w_ch, &w_sh, &w_ec])?;
    let got_s_hs = take_bytes(&mut ctx, r_shs)?;
    for w in [w_ch, w_sh, w_ec] {
        ctx.heap.release(w)?;
    }
    assert_eq!(got_c_hs, want_c_hs, "RFC 8448 §3 c_hs_traffic mismatch");
    assert_eq!(got_s_hs, want_s_hs, "RFC 8448 §3 s_hs_traffic mismatch");
    let mut tr = ch;
    tr.extend_from_slice(&sh);
    verify_finished_and_seal(&lib, &mut ctx, &got_s_hs, &tr)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_3_http_chunked_body_and_decoded_len() -> TestRes {
    let http = Lib::compile(&load_zed_lib("net.zed")?)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let raw =
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n";
    let w_raw = alloc_bytes(&mut ctx, raw)?;
    let req = http.call(&mut ctx, "http_parse_request", &[&w_raw])?;
    let surf = format_word_surface(&ctx, req.as_ref(&ctx.heap)?, &http.interner);
    ctx.heap.release(req)?;
    let body_off = field_i64(&surf, "body_offset")?;
    let body_len = field_i64(&surf, "body_len")?;
    let decoded_len = field_i64(&surf, "decoded_len")?;
    assert_eq!(decoded_len, 5, "decoded_len must be 5: {surf}");
    assert_eq!(
        body_len,
        raw.len() as i64 - body_off,
        "body_len must span raw wire bytes: {surf}"
    );
    let w_off = OwnedWord::int(body_off);
    let r_body = http.call(&mut ctx, "http_chunked_body", &[&w_raw, &w_off])?;
    let dec_body = take_bytes(&mut ctx, r_body)?;
    assert_eq!(dec_body, b"hello");
    ctx.heap.release(w_raw)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

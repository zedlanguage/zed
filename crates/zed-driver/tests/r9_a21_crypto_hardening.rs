//! Hardening regressions for 5-limb constant-time cryptography (`x25519.zed`,
//! `aead.zed`, `crypto.zed`), `@cryptosafe` 128-bit width verification, and
//! `pillars.zed` real-library conformance deduplication (`design/04-04 §7.3`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_check::effects::E_CRYPTOSAFE_UNBOUNDED_INT;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, RtContext};
use zed_span::FileId;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn hex_of(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn call_bytes(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    ctx: &mut RtContext,
    fn_name: &str,
) -> Result<Vec<u8>, Box<dyn Error>> {
    let sym = interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, &[])?;
    let bytes = {
        let wref = out.as_ref(&ctx.heap)?;
        let items = match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                ctx.heap.inspect_pvec_items(wref)?
            }
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("unexpected tag {other:?}").into()),
        };
        let mut buf = Vec::with_capacity(items.len());
        for item in items {
            let n = item.as_word().as_int().ok_or("non-int byte")?;
            buf.push(u8::try_from(n)?);
        }
        buf
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after `{fn_name}`");
    Ok(bytes)
}

#[test]
fn crypto_libraries_pass_cryptosafe_width_and_old_256bit_fe_mul_is_rejected() -> TestRes {
    for rel in [
        "zed/lib/crypto.zed",
        "zed/lib/crypto/x25519.zed",
        "zed/lib/crypto/aead.zed",
    ] {
        let src = read_zed(rel)?;
        let mut interner = Interner::new();
        let (_parsed, _resolved, typed) = check_module_source_with_config(
            FileId(0),
            &src,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        let width_errs: Vec<_> = typed
            .diags
            .as_slice()
            .iter()
            .filter(|d| d.code == E_CRYPTOSAFE_UNBOUNDED_INT)
            .collect();
        assert!(
            width_errs.is_empty(),
            "[{rel}] unexpected {E_CRYPTOSAFE_UNBOUNDED_INT}: {width_errs:?}"
        );
        assert!(
            !typed.has_errors(),
            "[{rel}] unexpected typecheck errors: {:?}",
            typed.diags.as_slice()
        );
    }

    // Negative control: legacy 256-bit single-int `fe_mul` MUST be rejected with `E_CRYPTOSAFE_UNBOUNDED_INT`!
    let legacy_256 = r#"
@cryptosafe
fe_csub_p(x: int with taint(#secret), p: int) -> int {
    local ge = bitAnd(shr(x + 19, 255), 1);
    x - ge * p
}
@cryptosafe
fe_reduce(x: int with taint(#secret), p: int, mask: int) -> int {
    local x1 = bitAnd(x, mask) + shr(x, 255) * 19;
    local x2 = bitAnd(x1, mask) + shr(x1, 255) * 19;
    fe_csub_p(x2, p)
}
@cryptosafe
fe_mul_legacy(a: int with taint(#secret), b: int with taint(#secret), p: int, mask: int) -> int =
    fe_reduce(a * b, p, mask);
"#;
    let mut neg_interner = Interner::new();
    let (_np, _nr, neg_typed) = check_module_source_with_config(
        FileId(1),
        legacy_256,
        &mut neg_interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(
        neg_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_CRYPTOSAFE_UNBOUNDED_INT),
        "legacy 256-bit fe_mul must trigger {E_CRYPTOSAFE_UNBOUNDED_INT}"
    );
    Ok(())
}

const X25519_VECTORS_DRIVER: &str = r#"
vec1_out() -> [int] {
    k1 = [
        0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d,
        0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
        0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
        0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4,
    ];
    u1 = [
        0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb,
        0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
        0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
        0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c,
    ];
    x25519(k1, u1) else #invalidKey -> x25519_empty_bytes()
}

vec2_out() -> [int] {
    k2 = [
        0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c,
        0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
        0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4,
        0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d,
    ];
    u2 = [
        0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3,
        0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae, 0x2c,
        0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e,
        0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93,
    ];
    x25519(k2, u2) else #invalidKey -> x25519_empty_bytes()
}

iter_1_out() -> [int] {
    k0 = x25519_basepoint();
    x25519(k0, k0) else #invalidKey -> x25519_empty_bytes()
}

iter_1000_out() -> [int] {
    k0 = x25519_basepoint();
    lp = loop step {
        initial .k = k0;
        initial .u = k0;
        while step < 1000;
        nxt = x25519(k, u) else #invalidKey -> x25519_empty_bytes();
        k' = nxt;
        u' = k;
    };
    lp.k
}

main() -> int = 0;
"#;

#[test]
fn x25519_5limb_matches_all_rfc7748_vectors_including_1000_iterations() -> TestRes {
    let src = format!(
        "{}\n\n{X25519_VECTORS_DRIVER}",
        strip_main(&read_zed("zed/lib/crypto/x25519.zed")?)
    );
    let unit = compile_source_with_mode(
        "a21_x25519_vectors.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elab")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let vectors = [
        (
            "vec1_out",
            "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
        ),
        (
            "vec2_out",
            "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
        ),
        (
            "iter_1_out",
            "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079",
        ),
        (
            "iter_1000_out",
            "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51",
        ),
    ];
    for (fname, expected_hex) in vectors {
        assert_eq!(
            hex_of(&call_bytes(&jit, &unit.interner, &mut ctx, fname)?),
            expected_hex
        );
    }
    Ok(())
}

#[test]
fn poly1305_5limb_exact_rfc8439_vector_and_pillars_real_library_dedup() -> TestRes {
    // 1. Exact 16-byte RFC 8439 §2.5.2 Poly1305 tag verification.
    let poly_driver = r#"
rfc8439_poly_tag() -> [int] {
    k = [
        0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
        0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
        0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
        0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b,
    ];
    m = [
        67, 114, 121, 112, 116, 111, 103, 114, 97, 112, 104, 105, 99, 32,
        70, 111, 114, 117, 109, 32, 82, 101, 115, 101, 97, 114, 99, 104,
        32, 71, 114, 111, 117, 112,
    ];
    poly1305_mac(k, m)
}
main() -> int = 0;
"#;
    let aead_src = format!(
        "{}\n\n{poly_driver}",
        strip_main(&read_zed("zed/lib/crypto/aead.zed")?)
    );
    let unit = compile_source_with_mode(
        "a21_poly_vec.zed",
        &aead_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elab")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(
        hex_of(&call_bytes(
            &jit,
            &unit.interner,
            &mut ctx,
            "rfc8439_poly_tag"
        )?),
        "a8061dc1305136c6c22b8baf0c0127a9"
    );

    // 2. Verify `pillars.zed` removed all duplicated `cf_*` library functions and recursion!
    let pillars_raw = read_zed("zed/apps/conformance/pillars.zed")?;
    for banned_dup in [
        "cf_ct_eq_bytes(",
        "cf_decode_varint(",
        "cf_tsv_field_valid(",
        "cf_tsv_escaped_len(",
    ] {
        assert!(
            !pillars_raw.contains(banned_dup),
            "pillars.zed still defines duplicated helper `{banned_dup}`"
        );
    }
    assert!(
        pillars_raw.contains("ct_eq_bytes(")
            && pillars_raw.contains("proto_decode_varint(")
            && pillars_raw.contains("csvt_encode_table("),
        "pillars.zed must delegate to real crypto/protobuf/csv_tsv library functions"
    );
    // Verify `cf_port_slot` is iterative (does not self-recurse inside its body).
    let slot_fn_pos = pillars_raw
        .find("local cf_port_slot(")
        .ok_or("missing cf_port_slot")?;
    let slot_fn_end = pillars_raw[slot_fn_pos..]
        .find("\n}")
        .ok_or("missing closing brace of cf_port_slot")?;
    let slot_body = &pillars_raw[slot_fn_pos + 20..slot_fn_pos + slot_fn_end];
    assert!(
        !slot_body.contains("cf_port_slot("),
        "cf_port_slot must be strictly iterative (zero recursion)"
    );
    Ok(())
}

#[test]
fn adversarial_x25519_aead_tls13_net_codec_math_hardening() -> TestRes {
    use zed_driver::format_word_surface;
    use zed_rt::{OwnedWord, Word};

    let compile_jit = |name: &str,
                       src: &str|
     -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{name}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elab")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok((unit, jit))
    };
    let alloc_i64s = |ctx: &mut RtContext, xs: &[i64]| -> Result<OwnedWord, Box<dyn Error>> {
        let mut ws = Vec::with_capacity(xs.len());
        for &v in xs {
            ws.push(OwnedWord::from_scalar(Word::int(v))?);
        }
        let refs: Vec<&OwnedWord> = ws.iter().collect();
        let arr = ctx.heap.alloc_array_owned(&refs)?;
        for w in ws {
            ctx.heap.release(w)?;
        }
        Ok(arr)
    };
    let call_surf = |jit: &JitModule,
                     int: &Interner,
                     ctx: &mut RtContext,
                     f: &str,
                     args: &[&OwnedWord]|
     -> Result<String, Box<dyn Error>> {
        let sym = int.get(f).ok_or_else(|| format!("missing `{f}`"))?;
        let out = jit.call_by_name_owned(sym, ctx, args)?;
        let s = format_word_surface(ctx, out.as_ref(&ctx.heap)?, int);
        ctx.heap.release(out)?;
        Ok(s)
    };

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. X25519 RFC 7748 §6.1: low-order points (all-zero shared secret) and non-octets MUST fail closed!
    let (xu, xj) = compile_jit("adv_x25519.zed", &read_zed("zed/lib/crypto/x25519.zed")?)?;
    let sk = alloc_i64s(&mut ctx, &(1..=32).collect::<Vec<i64>>())?;
    let low_order_pts: &[[i64; 32]] = &[
        [0; 32],
        {
            let mut a = [0; 32];
            a[0] = 1;
            a
        },
        [
            0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f,
            0xc4, 0x6a, 0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16,
            0x5f, 0x49, 0xb8, 0x00,
        ],
        [
            0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0x7f,
        ],
    ];
    for pt in low_order_pts {
        let uw = alloc_i64s(&mut ctx, pt)?;
        assert_eq!(
            call_surf(&xj, &xu.interner, &mut ctx, "x25519", &[&sk, &uw])?,
            "#invalidKey"
        );
        ctx.heap.release(uw)?;
    }
    let bad_oct = alloc_i64s(&mut ctx, &{
        let mut a = [9; 32];
        a[0] = 265;
        a
    })?;
    assert_eq!(
        call_surf(&xj, &xu.interner, &mut ctx, "x25519", &[&sk, &bad_oct])?,
        "#invalidKey"
    );
    assert_eq!(
        call_surf(
            &xj,
            &xu.interner,
            &mut ctx,
            "x25519_public_key",
            &[&bad_oct]
        )?,
        "#invalidKey"
    );
    ctx.heap.release(sk)?;
    ctx.heap.release(bad_oct)?;

    // 2. AEAD & crypto.zed: counter == 2^32 on empty input, non-octet tag/key/ct forgery!
    let (cu, cj) = compile_jit("adv_crypto.zed", &read_zed("zed/lib/crypto.zed")?)?;
    let (z0, z256) = (alloc_i64s(&mut ctx, &[0])?, alloc_i64s(&mut ctx, &[256])?);
    assert_eq!(
        call_surf(&cj, &cu.interner, &mut ctx, "ct_eq_bytes", &[&z0, &z256])?,
        "0"
    );
    let (au, aj) = compile_jit("adv_aead.zed", &read_zed("zed/lib/crypto/aead.zed")?)?;
    assert_eq!(
        call_surf(
            &aj,
            &au.interner,
            &mut ctx,
            "aead_ct_eq_bytes",
            &[&z0, &z256]
        )?,
        "0"
    );
    ctx.heap.release(z0)?;
    ctx.heap.release(z256)?;
    let (k32, n12, emp) = (
        alloc_i64s(&mut ctx, &[7; 32])?,
        alloc_i64s(&mut ctx, &[3; 12])?,
        alloc_i64s(&mut ctx, &[])?,
    );
    let ctr_2p32 = OwnedWord::int(0x1_0000_0000);
    assert_eq!(
        call_surf(
            &aj,
            &au.interner,
            &mut ctx,
            "chacha20_xor",
            &[&k32, &ctr_2p32, &n12, &emp]
        )?,
        "#counterOverflow"
    );
    let bad_k32 = alloc_i64s(&mut ctx, &{
        let mut a = [7; 32];
        a[0] = 263;
        a
    })?;
    assert_eq!(
        call_surf(
            &aj,
            &au.interner,
            &mut ctx,
            "aead_chacha20_poly1305_seal",
            &[&bad_k32, &n12, &emp, &emp]
        )?,
        "#invalidKey"
    );
    let sealed_w = aj.call_by_name_owned(
        au.interner
            .get("aead_chacha20_poly1305_seal")
            .ok_or("missing seal")?,
        &mut ctx,
        &[&k32, &n12, &emp, &emp],
    )?;
    let mut tag_ints = Vec::new();
    for (sid, fv) in ctx
        .heap
        .inspect_record_fields(sealed_w.as_ref(&ctx.heap)?)?
    {
        if au.interner.resolve(zed_intern::SymId(sid)) == Some("tag") {
            let items = match ctx.heap.inspect_obj_tag(fv)? {
                ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    ctx.heap.inspect_pvec_items(fv)?
                }
                ObjTag::Array => ctx.heap.inspect_array_items(fv)?,
                ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(fv)?,
                other => return Err(format!("unexpected tag {other:?}").into()),
            };
            tag_ints = items.into_iter().filter_map(|x| x.as_int()).collect();
        }
    }
    ctx.heap.release(sealed_w)?;
    assert_eq!(tag_ints.len(), 16);
    tag_ints[0] += 256;
    let forged_tag = alloc_i64s(&mut ctx, &tag_ints)?;
    assert_eq!(
        call_surf(
            &aj,
            &au.interner,
            &mut ctx,
            "aead_chacha20_poly1305_open",
            &[&k32, &n12, &emp, &emp, &forged_tag]
        )?,
        "#authFailed"
    );
    for w in [k32, n12, emp, bad_k32, forged_tag] {
        ctx.heap.release(w)?;
    }

    // 3. TLS 1.3 RFC 8446 §4.1.3 downgrade sentinels & non-octet record framing + handshake empty DER!
    let strip_imports = |s: &str| -> String {
        let (mut out, mut in_imp) = (Vec::new(), false);
        for l in s.lines() {
            let t = l.trim_start();
            if in_imp {
                if t.contains(';') {
                    in_imp = false;
                }
                continue;
            }
            if t.starts_with("import ") {
                if !t.contains(';') {
                    in_imp = true;
                }
                continue;
            }
            if !t.starts_with("main(") {
                out.push(l);
            }
        }
        out.join("\n")
    };
    let tls_src = format!(
        "{}\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n\n{}\n",
        strip_imports(&read_zed("zed/lib/crypto.zed")?),
        strip_imports(&read_zed("zed/lib/crypto/aead.zed")?),
        strip_imports(&read_zed("zed/lib/crypto/x25519.zed")?),
        strip_imports(&read_zed("zed/lib/net/tls13.zed")?),
        strip_imports(&read_zed("zed/lib/net/tls13/hello.zed")?),
        strip_imports(&read_zed("zed/lib/net/tls13/x509.zed")?),
        "tls_server_signature_input(t: [int]) -> [int] = t;\ntls_verify_server_signature(_k: [int], _t: [int], _s: [int]) -> bool = false;\n",
        strip_imports(&read_zed("zed/lib/net/tls13/handshake.zed")?),
        r#"
adv_tls_checks() -> [int] {
    dg1 = [
        1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
        0x44,0x4F,0x57,0x4E,0x47,0x52,0x44,0x01,
    ];
    dg0 = [
        1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
        0x44,0x4F,0x57,0x4E,0x47,0x52,0x44,0x00,
    ];
    sh_good = tls_write_hello(true, for i in 0..<32 { i + 1 }, [], for i in 0..<32 { i + 2 })
        else #tlsIllegalParameter -> tls_empty_bytes();
    sh_dg1 = for i in 0..<sh_good.len() {
        if i >= 30 && i < 38 { dg1[i - 6] } else { sh_good[i] else #outOfBounds -> 0 }
    };
    r_dg1 = match tls_read_hello(sh_dg1, true) { #tlsIllegalParameter -> 1, _ -> 0 };
    w_dg0 = match tls_write_hello(true, dg0, [], for i in 0..<32 { i + 2 }) { #tlsIllegalParameter -> 1, _ -> 0 };
    cap: TlsNetCap = { can_send: true, can_recv: true, peer_bound: true };
    s3 = tls_session_init() with { phase = 3 };
    sig256 = for _i in 0..<256 { 1 };
    empty_der = match tls_server_flight(cap, s3, [], sig256) { #tlsHandshakeFailure -> 1, _ -> 0 };
    bad_rec = match tls_decode_record(cap, [279, 3, 3, 0, 1, 65]) {
        #tlsInvalidContentType -> 1, _ -> 0
    };
    [r_dg1, w_dg0, empty_der, bad_rec]
}
main() -> int = 0;
"#
    );
    let (tu, tj) = compile_jit("adv_tls13.zed", &tls_src)?;
    assert_eq!(
        call_surf(&tj, &tu.interner, &mut ctx, "adv_tls_checks", &[])?,
        "[1, 1, 1, 1]"
    );

    // 4. net.zed `http_uint_ascii` >= 10^12, codec_wire.zed UTF-8 continuation > 255, math.zed Neumaier +inf!
    let (nu, nj) = compile_jit("adv_net.zed", &read_zed("zed/lib/net.zed")?)?;
    let big_n = OwnedWord::int(1_000_000_000_000);
    let big_s = nj.call_by_name_owned(
        nu.interner.get("http_uint_ascii").ok_or("missing")?,
        &mut ctx,
        &[&big_n],
    )?;
    let big_bytes: Vec<u8> = match ctx.heap.inspect_obj_tag(big_s.as_ref(&ctx.heap)?)? {
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            ctx.heap.inspect_pvec_items(big_s.as_ref(&ctx.heap)?)?
        }
        ObjTag::Array => ctx.heap.inspect_array_items(big_s.as_ref(&ctx.heap)?)?,
        ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(big_s.as_ref(&ctx.heap)?)?,
        other => return Err(format!("unexpected {other:?}").into()),
    }
    .into_iter()
    .map(|x| u8::try_from(x.as_int().unwrap_or(0)))
    .collect::<Result<_, _>>()?;
    ctx.heap.release(big_s)?;
    assert_eq!(big_bytes, b"1000000000000");

    let (cwu, cwj) = compile_jit("adv_cw.zed", &read_zed("zed/lib/codec_wire.zed")?)?;
    let bad_cont = alloc_i64s(&mut ctx, &[34, 0xC2, 0x180, 34])?;
    let d8 = OwnedWord::int(8);
    assert_eq!(
        call_surf(
            &cwj,
            &cwu.interner,
            &mut ctx,
            "json_validate_bytes",
            &[&bad_cont, &d8]
        )?,
        "#jsonSyntaxError"
    );
    ctx.heap.release(bad_cont)?;

    let (mu, mj) = compile_jit("adv_math.zed", &read_zed("zed/lib/math.zed")?)?;
    let inf_ws = [OwnedWord::f64(f64::INFINITY), OwnedWord::f64(1.0)];
    let inf_arr = ctx.heap.alloc_array_owned(&[&inf_ws[0], &inf_ws[1]])?;
    let nsum = mj.call_by_name_owned(
        mu.interner.get("neumaier_sum_f64").ok_or("missing")?,
        &mut ctx,
        &[&inf_arr],
    )?;
    let nval = nsum.as_ref(&ctx.heap)?.as_f64().ok_or("expected f64")?;
    ctx.heap.release(nsum)?;
    ctx.heap.release(inf_arr)?;
    assert!(
        nval.is_infinite() && nval.is_sign_positive(),
        "expected +inf, got {nval}"
    );

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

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
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, RtContext};
use zed_span::FileId;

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
            ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(wref)?,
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
            CheckConfig::UNIFORM_BLOCKS,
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
    local k1 = [
        0xa5, 0x46, 0xe3, 0x6b, 0xf0, 0x52, 0x7c, 0x9d,
        0x3b, 0x16, 0x15, 0x4b, 0x82, 0x46, 0x5e, 0xdd,
        0x62, 0x14, 0x4c, 0x0a, 0xc1, 0xfc, 0x5a, 0x18,
        0x50, 0x6a, 0x22, 0x44, 0xba, 0x44, 0x9a, 0xc4,
    ];
    local u1 = [
        0xe6, 0xdb, 0x68, 0x67, 0x58, 0x30, 0x30, 0xdb,
        0x35, 0x94, 0xc1, 0xa4, 0x24, 0xb1, 0x5f, 0x7c,
        0x72, 0x66, 0x24, 0xec, 0x26, 0xb3, 0x35, 0x3b,
        0x10, 0xa9, 0x03, 0xa6, 0xd0, 0xab, 0x1c, 0x4c,
    ];
    x25519(k1, u1) else #invalidKey -> x25519_empty_bytes()
}

vec2_out() -> [int] {
    local k2 = [
        0x4b, 0x66, 0xe9, 0xd4, 0xd1, 0xb4, 0x67, 0x3c,
        0x5a, 0xd2, 0x26, 0x91, 0x95, 0x7d, 0x6a, 0xf5,
        0xc1, 0x1b, 0x64, 0x21, 0xe0, 0xea, 0x01, 0xd4,
        0x2c, 0xa4, 0x16, 0x9e, 0x79, 0x18, 0xba, 0x0d,
    ];
    local u2 = [
        0xe5, 0x21, 0x0f, 0x12, 0x78, 0x68, 0x11, 0xd3,
        0xf4, 0xb7, 0x95, 0x9d, 0x05, 0x38, 0xae, 0x2c,
        0x31, 0xdb, 0xe7, 0x10, 0x6f, 0xc0, 0x3c, 0x3e,
        0xfc, 0x4c, 0xd5, 0x49, 0xc7, 0x15, 0xa4, 0x93,
    ];
    x25519(k2, u2) else #invalidKey -> x25519_empty_bytes()
}

iter_1_out() -> [int] {
    local k0 = x25519_basepoint();
    x25519(k0, k0) else #invalidKey -> x25519_empty_bytes()
}

iter_1000_out() -> [int] {
    local k0 = x25519_basepoint();
    local lp = loop step {
        initial k = k0;
        initial u = k0;
        while step < 1000;
        local nxt = x25519(k, u) else #invalidKey -> x25519_empty_bytes();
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
    let unit = compile_source("a21_x25519_vectors.zed", &src, CompileConfig::default())?;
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
    local k = [
        0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
        0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
        0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
        0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b,
    ];
    local m = [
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
    let unit = compile_source("a21_poly_vec.zed", &aead_src, CompileConfig::default())?;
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

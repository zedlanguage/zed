//! End-to-end verification of Ring-2 standard libraries (`R9-02c/ring2-crypto`):
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols across `defined` & `undefined`, `0` host rpaths, `live_objects() == 0`),
//! exact RFC/FIPS crypto vectors (SHA-256, HMAC, HKDF, ChaCha20-Poly1305 AEAD, X25519),
//! `@cryptosafe` positive/negative checks, and HTTP/1.1, TLS 1.3, JSON, Protobuf, math checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::approx::{E_APPROX_CRYPTOSAFE, E_APPROX_SECRET_DEPENDENT, check_unit_approx};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{TaintConfig, TaintLabelId, TaintLattice, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, format_word_surface, inspect_elf64,
    verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_opt::strategy::{OptStrategyMode, validate_opt_strategy_plan, zed_cryptosafe_opt_pipeline};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, RtHeap, Word, WordRef};
use zed_span::FileId;
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved_with_mode, mix_staged_unit,
};
use zed_syntax::ast::{BinOp, Decl, Expr, ExprId, Stmt};
use zed_syntax::{SyntaxMode, format_module, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_ring2_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn load_zed_lib(rel_path: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel_path);
    if rel_path == "net/tls13.zed" {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = zed_driver::load_workspace_from_file(&path, &pkg)?;
        assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
        return Ok(zed_driver::link_workspace_to_source(&ws));
    }
    Ok(fs::read_to_string(path)?)
}

fn hex_decode(hex: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    if clean.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    for pair in clean.as_bytes().as_chunks::<2>().0 {
        out.push(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?);
    }
    Ok(out)
}

struct CompiledLib {
    jit: JitModule,
    interner: Interner,
}

impl CompiledLib {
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
        assert!(
            staged.parsed.errors.is_empty()
                && staged.resolved.errors.is_empty()
                && !staged.typed.has_errors()
        );
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let cfg = JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        Ok(Self {
            jit: JitModule::compile(&elab.module, &elab.rc_plan, cfg)?,
            interner,
        })
    }

    fn call(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("unknown fn `{fn_name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }

    fn atom(&self, ctx: &mut RtContext, f: &str, args: &[&OwnedWord], want: &str) -> TestRes {
        let out = self.call(ctx, f, args)?;
        assert_eq!(take_surface(ctx, out, &self.interner)?, want);
        Ok(())
    }

    fn hex(&self, ctx: &mut RtContext, f: &str, args: &[&OwnedWord], want: &str) -> TestRes {
        let out = self.call(ctx, f, args)?;
        assert_eq!(take_bytes(ctx, out)?, hex_decode(want)?);
        Ok(())
    }
}

fn alloc_arr(ctx: &mut RtContext, elems: Vec<OwnedWord>) -> Result<OwnedWord, Box<dyn Error>> {
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    release_all(ctx, elems)?;
    Ok(arr)
}

fn alloc_bytes(ctx: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems = bytes
        .iter()
        .map(|&b| iw(i64::from(b)))
        .collect::<Result<Vec<_>, _>>()?;
    alloc_arr(ctx, elems)
}

fn alloc_hex(ctx: &mut RtContext, hex: &str) -> Result<OwnedWord, Box<dyn Error>> {
    alloc_bytes(ctx, &hex_decode(hex)?)
}

fn alloc_f64s(ctx: &mut RtContext, vals: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    alloc_arr(ctx, vals.iter().map(|&v| OwnedWord::f64(v)).collect())
}

fn release_all(ctx: &mut RtContext, ws: impl IntoIterator<Item = OwnedWord>) -> TestRes {
    for w in ws {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn read_list_bytes(heap: &RtHeap, wref: WordRef<'_>) -> Result<Vec<u8>, Box<dyn Error>> {
    let items = match heap.inspect_obj_tag(wref)? {
        ObjTag::Array => heap.inspect_array_items(wref)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => heap.inspect_pvec_items(wref)?,
        ObjTag::PamSeq => heap.inspect_pam_seq_items(wref)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(u8::try_from(
            item.as_int().ok_or("list element not inline int")?,
        )?);
    }
    Ok(out)
}

fn take_bytes(ctx: &mut RtContext, val: OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let out = read_list_bytes(&ctx.heap, val.as_ref(&ctx.heap)?)?;
    ctx.heap.release(val)?;
    Ok(out)
}

fn take_surface(
    ctx: &mut RtContext,
    val: OwnedWord,
    interner: &Interner,
) -> Result<String, Box<dyn Error>> {
    let text = format_word_surface(ctx, val.as_ref(&ctx.heap)?, interner);
    ctx.heap.release(val)?;
    Ok(text)
}

fn iw(n: i64) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(OwnedWord::from_scalar(Word::int(n))?)
}

fn take_f64(ctx: &mut RtContext, val: OwnedWord) -> Result<f64, Box<dyn Error>> {
    let f = val.as_ref(&ctx.heap)?.as_f64().ok_or("expected f64")?;
    ctx.heap.release(val)?;
    Ok(f)
}

fn verify_module_four_way_and_hygiene(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let src = load_zed_lib(rel_path)?;
    // 1. Strict uniform-block check (0 errors, 0 warnings) + formatter idempotency.
    let mut chk_int = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &src, &mut chk_int, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "[{tag}] diags: {:?}",
        typed.diags.as_slice()
    );

    let fmt1 = format_module(&parsed.arena, &chk_int, &parsed.top_decls);
    let mut fmt_int = Interner::new();
    let p_fmt = parse_module_with_mode(FileId(0), &fmt1, &mut fmt_int, SyntaxMode::DotAssign);
    assert!(
        p_fmt.errors.is_empty(),
        "[{tag}] re-parse: {:?}",
        p_fmt.errors
    );
    assert_eq!(
        fmt1,
        format_module(&p_fmt.arena, &fmt_int, &p_fmt.top_decls),
        "[{tag}] fmt idempotency"
    );

    // 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).
    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [expected, expected, expected, expected],
        "[{tag}] 4-way mismatch"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES && rep.max_check_executions <= 1);

    // 3. Explicit stripped AOT ELF audit over BOTH defined AND undefined symbols + host rpaths.
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing residual")?;
    let atoms = AtomTable::from_interner(&mut interner);
    let obj = emit_module_object(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let mut link_cfg = LinkConfig::new(tmp.0.join(tag));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "[r9_ring2_crypto] {tag}: 4-way={expected}, stripped_aot_elf={} B (< 1 MB), 0 compiler symbols, 0 host rpaths",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = sym.to_ascii_lowercase();
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|bad| !lower.contains(bad)),
            "[{tag}] compiler symbol `{sym}` leaked"
        );
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] host rpaths leaked"
    );
    let run = Command::new(&linked.path).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == expected);
    Ok(())
}

#[test]
fn ring2_all_eight_modules_four_way_parity_and_elf_hygiene() -> TestRes {
    for (tag, path, expected) in [
        ("r9_crypto", "crypto.zed", "int:1111"),
        ("r9_aead", "crypto/aead.zed", "int:111"),
        ("r9_x25519", "crypto/x25519.zed", "int:11"),
        ("r9_http", "net.zed", "int:11"),
        ("r9_tls13", "net/tls13.zed", "int:11"),
        ("r9_json", "codec_wire.zed", "int:11"),
        ("r9_protobuf", "net/protobuf.zed", "int:11"),
        ("r9_math", "math.zed", "int:1111"),
    ] {
        verify_module_four_way_and_hygiene(tag, path, expected)?;
    }
    Ok(())
}

#[test]
fn rfc_vectors_sha256_hmac_hkdf_exact_bytes() -> TestRes {
    let lib = CompiledLib::compile(&load_zed_lib("crypto.zed")?)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    for (msg, want) in [
        (
            "",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            "abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
    ] {
        let arg = alloc_bytes(&mut ctx, msg.as_bytes())?;
        let out = lib.call(&mut ctx, "sha256_bytes", &[&arg])?;
        ctx.heap.release(arg)?;
        assert_eq!(take_bytes(&mut ctx, out)?, hex_decode(want)?);
    }

    let (tc1_k, tc6_k) = ([0x0bu8; 20], [0xaau8; 131]);
    for (key, data, want) in [
        (
            &tc1_k[..],
            &b"Hi There"[..],
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7",
        ),
        (
            b"Jefe",
            b"what do ya want for nothing?",
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843",
        ),
        (
            &tc6_k[..],
            b"Test Using Larger Than Block-Size Key - Hash Key First",
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54",
        ),
    ] {
        let (ka, da) = (alloc_bytes(&mut ctx, key)?, alloc_bytes(&mut ctx, data)?);
        lib.hex(&mut ctx, "hmac_sha256", &[&ka, &da], want)?;
        release_all(&mut ctx, [ka, da])?;
    }

    let ikm = alloc_bytes(&mut ctx, &[0x0bu8; 22])?;
    let salt = alloc_hex(&mut ctx, "000102030405060708090a0b0c")?;
    let info = alloc_hex(&mut ctx, "f0f1f2f3f4f5f6f7f8f9")?;
    let prk = lib.call(&mut ctx, "hkdf_extract", &[&salt, &ikm])?;
    let prk_ref = ctx.heap.retain_owned(&prk)?;
    assert_eq!(
        take_bytes(&mut ctx, prk)?,
        hex_decode("077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5")?
    );
    let len42 = iw(42)?;
    lib.hex(
        &mut ctx,
        "hkdf_expand",
        &[&prk_ref, &info, &len42],
        "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865",
    )?;
    let len_bad = iw(8161)?;
    lib.atom(
        &mut ctx,
        "hkdf_expand",
        &[&prk_ref, &info, &len_bad],
        "#invalidLength",
    )?;
    release_all(&mut ctx, [prk_ref, ikm, salt, info])?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn rfc_vectors_chacha20_poly1305_aead_and_x25519_exact_bytes() -> TestRes {
    let aead = CompiledLib::compile(&load_zed_lib("crypto/aead.zed")?)?;
    let x25519 = CompiledLib::compile(&load_zed_lib("crypto/x25519.zed")?)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // RFC 8439 §2.3.2 ChaCha20 block (64 bytes) & §2.5.2 Poly1305 MAC (16 bytes).
    let (k_w, c_w, n_w) = (
        alloc_bytes(&mut ctx, &(0u8..32).collect::<Vec<_>>())?,
        iw(1)?,
        alloc_hex(&mut ctx, "000000090000004a00000000")?,
    );
    aead.hex(&mut ctx, "chacha20_block", &[&k_w, &c_w, &n_w], "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")?;
    let pk = alloc_hex(
        &mut ctx,
        "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b",
    )?;
    let pm = alloc_bytes(&mut ctx, b"Cryptographic Forum Research Group")?;
    aead.hex(
        &mut ctx,
        "poly1305_mac",
        &[&pk, &pm],
        "a8061dc1305136c6c22b8baf0c0127a9",
    )?;
    release_all(&mut ctx, [k_w, n_w, pk, pm])?;

    // RFC 8439 §2.8.2 ChaCha20-Poly1305 AEAD seal, open, and 1-bit tamper rejection.
    let pt_bytes = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let aad_bytes = hex_decode("50515253c0c1c2c3c4c5c6c7")?;
    let (ak_w, an_w, aad_w, pt_w) = (
        alloc_bytes(&mut ctx, &(0x80u8..=0x9fu8).collect::<Vec<_>>())?,
        alloc_hex(&mut ctx, "070000004041424344454647")?,
        alloc_bytes(&mut ctx, &aad_bytes)?,
        alloc_bytes(&mut ctx, pt_bytes)?,
    );
    let sealed = aead.call(
        &mut ctx,
        "aead_chacha20_poly1305_seal",
        &[&ak_w, &an_w, &aad_w, &pt_w],
    )?;
    let (mut got_ct, mut got_tag) = (Vec::new(), Vec::new());
    for (sym_id, fv) in ctx.heap.inspect_record_fields(sealed.as_ref(&ctx.heap)?)? {
        let bytes = read_list_bytes(&ctx.heap, fv)?;
        if aead.interner.resolve(SymId(sym_id)) == Some("ciphertext") {
            got_ct = bytes;
        } else {
            got_tag = bytes;
        }
    }
    ctx.heap.release(sealed)?;
    assert_eq!(
        got_ct,
        hex_decode(
            "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116"
        )?
    );
    assert_eq!(got_tag, hex_decode("1ae10b594f09e26a7e902ecbd0600691")?);

    let (gct_w, gtag_w) = (
        alloc_bytes(&mut ctx, &got_ct)?,
        alloc_bytes(&mut ctx, &got_tag)?,
    );
    let open_w = aead.call(
        &mut ctx,
        "aead_chacha20_poly1305_open",
        &[&ak_w, &an_w, &aad_w, &gct_w, &gtag_w],
    )?;
    assert_eq!(take_bytes(&mut ctx, open_w)?, pt_bytes);

    let (mut bad_ct, mut bad_aad, mut bad_tag) =
        (got_ct.clone(), aad_bytes.clone(), got_tag.clone());
    bad_ct[0] ^= 0x01;
    bad_aad[0] ^= 0x01;
    bad_tag[15] ^= 0x80;
    let (bct_w, baad_w, btag_w) = (
        alloc_bytes(&mut ctx, &bad_ct)?,
        alloc_bytes(&mut ctx, &bad_aad)?,
        alloc_bytes(&mut ctx, &bad_tag)?,
    );
    aead.atom(
        &mut ctx,
        "aead_chacha20_poly1305_open",
        &[&ak_w, &an_w, &aad_w, &bct_w, &gtag_w],
        "#authFailed",
    )?;
    aead.atom(
        &mut ctx,
        "aead_chacha20_poly1305_open",
        &[&ak_w, &an_w, &baad_w, &gct_w, &gtag_w],
        "#authFailed",
    )?;
    aead.atom(
        &mut ctx,
        "aead_chacha20_poly1305_open",
        &[&ak_w, &an_w, &aad_w, &gct_w, &btag_w],
        "#authFailed",
    )?;
    release_all(
        &mut ctx,
        [
            ak_w, an_w, aad_w, pt_w, gct_w, gtag_w, bct_w, baad_w, btag_w,
        ],
    )?;

    // RFC 7748 §5.2 Vector 1 & §6.1 Alice/Bob Diffie-Hellman (exact 32 bytes each).
    let v1_s = alloc_hex(
        &mut ctx,
        "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
    )?;
    let v1_u = alloc_hex(
        &mut ctx,
        "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
    )?;
    x25519.hex(
        &mut ctx,
        "x25519",
        &[&v1_s, &v1_u],
        "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
    )?;

    let a_priv = alloc_hex(
        &mut ctx,
        "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
    )?;
    let b_priv = alloc_hex(
        &mut ctx,
        "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
    )?;
    let (a_pub, b_pub) = (
        x25519.call(&mut ctx, "x25519_public_key", &[&a_priv])?,
        x25519.call(&mut ctx, "x25519_public_key", &[&b_priv])?,
    );
    let (a_pub_r, b_pub_r) = (
        ctx.heap.retain_owned(&a_pub)?,
        ctx.heap.retain_owned(&b_pub)?,
    );
    assert_eq!(
        take_bytes(&mut ctx, a_pub)?,
        hex_decode("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")?
    );
    assert_eq!(
        take_bytes(&mut ctx, b_pub)?,
        hex_decode("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f")?
    );
    let ss = "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742";
    x25519.hex(&mut ctx, "x25519", &[&a_priv, &b_pub_r], ss)?;
    x25519.hex(&mut ctx, "x25519", &[&b_priv, &a_pub_r], ss)?;
    release_all(&mut ctx, [v1_s, v1_u, a_priv, b_priv, a_pub_r, b_pub_r])?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Audits all `@cryptosafe` functions in `src` for secret-dependent branches,
/// secret-dependent indexing, secret-dependent div/mod, and `@approx` violations.
fn audit_cryptosafe_unit(src: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let eff = analyze_unit_effects(&parsed.arena, &parsed.top_decls, &resolved, &mut interner);

    let mut lat = TaintLattice::standard();
    let secret_lbl = lat.register_label("secret")?;
    lat.add_order(TaintLabelId::UNTRUSTED, secret_lbl)?;
    let taint = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        None,
        &eff,
        &interner,
        &TaintConfig::standard().with_lattice(lat),
    );
    let approx_rep = check_unit_approx(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    let mut findings: Vec<String> = approx_rep
        .diags
        .as_slice()
        .iter()
        .map(|d| format!("approx:{}", d.code))
        .collect();

    for &raw_decl in &parsed.top_decls {
        let (mut is_cs, mut cur) = (false, raw_decl);
        while let Some(Decl::Annotated { annots, decl }) = parsed.arena.decl(cur) {
            is_cs |= annots
                .iter()
                .any(|a| interner.resolve(a.name) == Some("cryptosafe"));
            cur = *decl;
        }
        let Some(Decl::Function { body, .. }) = parsed.arena.decl(cur) else {
            continue;
        };
        if !is_cs {
            continue;
        }
        let mut work: Vec<ExprId> = vec![*body];
        while let Some(eid) = work.pop() {
            let Some(expr) = parsed.arena.expr(eid) else {
                continue;
            };
            match expr {
                Expr::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    if taint.expr_has_label(*cond, secret_lbl) {
                        findings.push("secret_branch".to_owned());
                    }
                    work.extend([*cond, *then_branch]);
                    work.extend(*else_branch);
                }
                Expr::Match { scrutinee, arms } => {
                    if taint.expr_has_label(*scrutinee, secret_lbl) {
                        findings.push("secret_match".to_owned());
                    }
                    work.push(*scrutinee);
                    for arm in arms {
                        work.extend(arm.guard);
                        work.push(arm.body);
                    }
                }
                Expr::Index { receiver, index } => {
                    if taint.expr_has_label(*index, secret_lbl) {
                        findings.push("secret_index".to_owned());
                    }
                    work.extend([*receiver, *index]);
                }
                Expr::Binary { op, lhs, rhs } => {
                    if matches!(op, BinOp::Div | BinOp::IntDiv | BinOp::Mod) {
                        if taint.expr_has_label(*lhs, secret_lbl)
                            || taint.expr_has_label(*rhs, secret_lbl)
                        {
                            findings.push("secret_div_mod".to_owned());
                        }
                        let pow2_lit = matches!(
                            parsed.arena.expr(*rhs),
                            Some(Expr::Int(sym))
                                if interner
                                    .resolve(*sym)
                                    .and_then(|s| s.parse::<u64>().ok())
                                    .is_some_and(u64::is_power_of_two)
                        );
                        if !pow2_lit {
                            findings.push("non_pow2_div_mod".to_owned());
                        }
                    }
                    work.extend([*lhs, *rhs]);
                }
                Expr::Unary { operand, .. } => work.push(*operand),
                Expr::Call { callee, args } => {
                    work.push(*callee);
                    work.extend(args.iter().filter_map(|a| a.value));
                }
                Expr::MethodCall { receiver, args, .. } => {
                    work.push(*receiver);
                    work.extend(args.iter().filter_map(|a| a.value));
                }
                Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => {
                    work.push(*receiver)
                }
                Expr::Array(xs) | Expr::Tuple(xs) => work.extend(xs.iter().copied()),
                Expr::Record(fs) => work.extend(fs.iter().filter_map(|f| f.value)),
                Expr::Else { expr, arms } => {
                    work.push(*expr);
                    work.extend(arms.iter().map(|a| a.body));
                }
                Expr::Loop { body, .. } => work.push(*body),
                Expr::For { gens, guard, body } => {
                    work.extend(gens.iter().map(|g| g.iter));
                    work.extend(*guard);
                    work.push(*body);
                }
                Expr::Block { stmts, tail } => {
                    for &sid in stmts {
                        match parsed.arena.stmt(sid) {
                            Some(
                                Stmt::Bind { value, .. }
                                | Stmt::Initial { value, .. }
                                | Stmt::Push { value, .. },
                            ) => work.push(*value),
                            Some(Stmt::While(c) | Stmt::Until(c)) => {
                                if taint.expr_has_label(*c, secret_lbl) {
                                    findings.push("secret_loop_cond".to_owned());
                                }
                                work.push(*c);
                            }
                            Some(Stmt::Return(es)) => work.extend(es.iter().copied()),
                            Some(Stmt::Expr(e)) => work.push(*e),
                            _ => {}
                        }
                    }
                    work.extend(*tail);
                }
                _ => {}
            }
        }
    }
    Ok(findings)
}

#[test]
fn cryptosafe_positive_and_negative_controls() -> TestRes {
    let cs_stages = zed_cryptosafe_opt_pipeline();
    let validated = validate_opt_strategy_plan(OptStrategyMode::Cryptosafe, cs_stages, &[])?;
    assert_eq!(validated.mode, OptStrategyMode::Cryptosafe);
    assert!(!validated.stages.is_empty());

    for path in [
        "crypto.zed",
        "crypto/aead.zed",
        "crypto/x25519.zed",
        "net/tls13.zed",
    ] {
        let findings = audit_cryptosafe_unit(&load_zed_lib(path)?)?;
        assert!(
            findings.is_empty(),
            "{path} cryptosafe findings: {findings:?}"
        );
    }

    let bad_branch = "@cryptosafe\nleaky(f: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int { if bitAnd(f, 1) == 1 { a } else { b } }\nmain() -> int = leaky(1, 10, 20);\n";
    assert!(
        audit_cryptosafe_unit(bad_branch)?
            .iter()
            .any(|s| s == "secret_branch")
    );

    let bad_index = "@cryptosafe\nleaky(k: int with taint(#secret)) -> int { tbl = [11, 22, 33, 44]; tbl[bitAnd(k, 3)] else #outOfBounds -> 0 }\nmain() -> int = leaky(2);\n";
    assert!(
        audit_cryptosafe_unit(bad_index)?
            .iter()
            .any(|s| s == "secret_index")
    );

    let bad_mod = "@cryptosafe\nbad_mod(x: int, p: int) -> int = x mod p else #divByZero -> 0;\nmain() -> int = bad_mod(9, 5);\n";
    assert!(
        audit_cryptosafe_unit(bad_mod)?
            .iter()
            .any(|s| s == "non_pow2_div_mod")
    );

    let bad_approx = "@cryptosafe\nbad_cs(x: f64) -> f64 = @approx(relErr: 0.01) (x * 2.0);\nbad_sec(s: f64 with taint(#secret)) -> f64 = @approx(relErr: 0.01) (s + 1.0);\nmain() -> f64 = bad_cs(1.0) + bad_sec(2.0);\n";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        bad_approx,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty());
    let rep = check_unit_approx(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(
        rep.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_APPROX_CRYPTOSAFE)
    );
    assert!(
        rep.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_APPROX_SECRET_DEPENDENT)
    );
    Ok(())
}

#[test]
fn http11_tls13_json_protobuf_and_math_adversarial_checks() -> TestRes {
    let aead = CompiledLib::compile(&load_zed_lib("crypto/aead.zed")?)?;
    let http = CompiledLib::compile(&load_zed_lib("net.zed")?)?;
    let tls = CompiledLib::compile(&load_zed_lib("net/tls13.zed")?)?;
    let json = CompiledLib::compile(&load_zed_lib("codec_wire.zed")?)?;
    let proto = CompiledLib::compile(&load_zed_lib("net/protobuf.zed")?)?;
    let math = CompiledLib::compile(&load_zed_lib("math.zed")?)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // P0-4 ChaCha20 32-bit counter wrap & negative counter rejection.
    let (ck, cn, cp65) = (
        alloc_bytes(&mut ctx, &[0u8; 32])?,
        alloc_bytes(&mut ctx, &[0u8; 12])?,
        alloc_bytes(&mut ctx, &[0u8; 65])?,
    );
    let (c_max, c_neg) = (iw(0xFFFF_FFFF)?, iw(-1)?);
    aead.atom(
        &mut ctx,
        "chacha20_xor",
        &[&ck, &c_max, &cn, &cp65],
        "#counterOverflow",
    )?;
    aead.atom(
        &mut ctx,
        "chacha20_xor",
        &[&ck, &c_neg, &cn, &cp65],
        "#counterOverflow",
    )?;
    release_all(&mut ctx, [ck, cn, cp65])?;

    // P0-2 HTTP/1.1 anti-smuggling, mandatory single Host, uppercase HTTP/1.1, chunked validation.
    for (raw, want) in [
        (&b"GET / HTTP/1.1\nHost: a\r\n\r\n"[..], "#httpCrlfInjection"),
        (b"GET / HTTP/1.1\r\nHost: a\r\n folded: 1\r\n\r\n", "#httpSmuggling"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx", "#httpSmuggling"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\nx", "#httpSmuggling"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: -5\r\n\r\n", "#httpInvalidHeader"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nshort", "#httpMalformed"),
        (b"GET /a /b HTTP/1.1\r\nHost: a\r\n\r\n", "#httpMalformed"),
        (b"GET / HTTP/1.1\r\nHost: a\r\n\r\nPOST /admin HTTP/1.1\r\n\r\n", "#httpSmuggling"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\n\r\n", "#httpSmuggling"),
        (b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nWiki\r\n0\r\n\r\nX", "#httpSmuggling"),
        (b"GET / HTTP/1.1\r\n\r\n", "#httpMalformed"),
        (b"GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n", "#httpSmuggling"),
        (b"GET / http/1.1\r\nHost: a\r\n\r\n", "#httpMalformed"),
    ] {
        let a = alloc_bytes(&mut ctx, raw)?;
        http.atom(&mut ctx, "http_parse_request", &[&a], want)?;
        ctx.heap.release(a)?;
    }
    let ok_chunk = alloc_bytes(
        &mut ctx,
        b"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nWiki\r\n0\r\n\r\n",
    )?;
    let ck_req = http.call(&mut ctx, "http_parse_request", &[&ok_chunk])?;
    assert!(!take_surface(&mut ctx, ck_req, &http.interner)?.starts_with('#'));
    let (bad_m, ok_t, ok_h, ok_b) = (
        alloc_bytes(&mut ctx, b"GET/1")?,
        alloc_bytes(&mut ctx, b"/")?,
        alloc_bytes(&mut ctx, b"ex.io")?,
        alloc_bytes(&mut ctx, b"")?,
    );
    http.atom(
        &mut ctx,
        "http_serialize_request",
        &[&bad_m, &ok_t, &ok_h, &ok_b],
        "#httpInvalidHeader",
    )?;
    release_all(&mut ctx, [ok_chunk, bad_m, ok_t, ok_h, ok_b])?;

    // P0-4 TLS 1.3 nonce, negative phase, empty Handshake/Alert rejection, and handshake ordering.
    let iv = alloc_bytes(&mut ctx, &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])?;
    let (seq_ok, seq_neg) = (iw(0x0102)?, iw(-1)?);
    let nonce_w = tls.call(&mut ctx, "tls_record_nonce", &[&iv, &seq_ok])?;
    let nonce = take_bytes(&mut ctx, nonce_w)?;
    assert_eq!((nonce[10], nonce[11]), (10 ^ 0x01, 11 ^ 0x02));
    tls.atom(
        &mut ctx,
        "tls_record_nonce",
        &[&iv, &seq_neg],
        "#tlsSeqOverflow",
    )?;
    ctx.heap.release(iv)?;

    let (p0, p1, p2, p3, p4, pneg) = (iw(0)?, iw(1)?, iw(2)?, iw(3)?, iw(4)?, iw(-1)?);
    let (e_b, m1, m2, ecdhe, bad_fin) = (
        alloc_bytes(&mut ctx, &[])?,
        alloc_bytes(&mut ctx, b"ch")?,
        alloc_bytes(&mut ctx, b"sh")?,
        alloc_bytes(&mut ctx, &[7u8; 32])?,
        alloc_bytes(&mut ctx, &[0u8; 32])?,
    );
    let s0 = tls.call(
        &mut ctx,
        "tls_make_session",
        &[&p0, &p0, &p0, &e_b, &e_b, &e_b, &e_b, &e_b],
    )?;
    let s_neg = tls.call(
        &mut ctx,
        "tls_make_session",
        &[&pneg, &p0, &p0, &e_b, &e_b, &e_b, &e_b, &e_b],
    )?;
    tls.atom(
        &mut ctx,
        "tls_handshake_step",
        &[&s_neg, &p0, &m1, &e_b],
        "#tlsUnexpectedMessage",
    )?;
    tls.atom(
        &mut ctx,
        "tls_handshake_step",
        &[&s0, &p2, &m1, &e_b],
        "#tlsUnexpectedMessage",
    )?;
    let s1 = tls.call(&mut ctx, "tls_handshake_step", &[&s0, &p1, &m1, &e_b])?;
    let s2 = tls.call(&mut ctx, "tls_handshake_step", &[&s1, &p2, &m2, &e_b])?;
    let s3 = tls.call(&mut ctx, "tls_handshake_step", &[&s2, &p3, &e_b, &ecdhe])?;
    tls.atom(
        &mut ctx,
        "tls_handshake_step",
        &[&s3, &p4, &m2, &bad_fin],
        "#tlsBadRecordMac",
    )?;
    release_all(
        &mut ctx,
        [e_b, m1, m2, ecdhe, bad_fin, s0, s_neg, s1, s2, s3],
    )?;

    for (raw, depth, want) in [
        (&br#""\uD83D""#[..], 16, "#jsonInvalidEscape"),
        (br#""\uDC00""#, 16, "#jsonInvalidEscape"),
        (b"01", 16, "#jsonSyntaxError"),
        (b"[1, ]", 16, "#jsonSyntaxError"),
        (br#"{"a":1,}"#, 16, "#jsonSyntaxError"),
        (b"1 2", 16, "#jsonTrailingBytes"),
        (b"[[[]]]", 2, "#jsonDepthExceeded"),
    ] {
        let (a, d) = (alloc_bytes(&mut ctx, raw)?, iw(depth)?);
        json.atom(&mut ctx, "json_validate_bytes", &[&a, &d], want)?;
        ctx.heap.release(a)?;
    }

    for (raw, want) in [
        (&[0x00u8, 0x01][..], "#protoInvalidTag"),
        (&[0x0e], "#protoInvalidWireType"),
        (&[0x0b], "#protoTruncated"),
        (&[0x08, 0x80], "#protoTruncated"),
        (&[0x0a, 0x05, 0x01, 0x02], "#protoTruncated"),
        (
            &[
                0x08, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02,
            ],
            "#protoVarintOverflow",
        ),
        (&[0xc0, 0xa3, 0x09, 0x01], "#protoInvalidTag"),
    ] {
        let a = alloc_bytes(&mut ctx, raw)?;
        proto.atom(&mut ctx, "proto_scan_fields", &[&a], want)?;
        ctx.heap.release(a)?;
    }

    // P0-3 Math regressions: Neumaier, Q16, sqrt(1e16/1e-16/NaN/+inf), exp(-25), sin(10), BigInt mod_pow.
    let xs = alloc_f64s(&mut ctx, &[1e16, 1.0, -1e16, 2.0])?;
    let nsum = math.call(&mut ctx, "neumaier_sum_f64", &[&xs])?;
    ctx.heap.release(xs)?;
    assert!((take_f64(&mut ctx, nsum)? - 3.0).abs() < 1e-12);

    let (neg, zero, one, two, m1000) = (iw(-1)?, iw(0)?, iw(1)?, iw(2)?, iw(1000)?);
    math.atom(&mut ctx, "q16_div", &[&one, &zero], "#divByZero")?;
    math.atom(&mut ctx, "q16_sqrt", &[&neg], "#domainError")?;
    math.atom(
        &mut ctx,
        "sqrt_newton_f64",
        &[&OwnedWord::f64(-2.0)],
        "#domainError",
    )?;
    math.atom(
        &mut ctx,
        "sqrt_newton_f64",
        &[&OwnedWord::f64(f64::NAN)],
        "#domainError",
    )?;
    let sq_inf = math.call(
        &mut ctx,
        "sqrt_newton_f64",
        &[&OwnedWord::f64(f64::INFINITY)],
    )?;
    let sq_inf_v = take_f64(&mut ctx, sq_inf)?;
    assert!(sq_inf_v.is_infinite() && sq_inf_v.is_sign_positive());
    let sq_big = math.call(&mut ctx, "sqrt_newton_f64", &[&OwnedWord::f64(1e16)])?;
    assert!((take_f64(&mut ctx, sq_big)? - 1e8).abs() < 1e-4);
    let sq_sm = math.call(&mut ctx, "sqrt_newton_f64", &[&OwnedWord::f64(1e-16)])?;
    assert!((take_f64(&mut ctx, sq_sm)? - 1e-8).abs() < 1e-20);
    let exp_n25 = math.call(&mut ctx, "exp_det_f64", &[&OwnedWord::f64(-25.0)])?;
    let exp_n25_v = take_f64(&mut ctx, exp_n25)?;
    assert!(exp_n25_v > 0.0 && (exp_n25_v - (-25.0_f64).exp()).abs() < 1e-22);
    let sin_10 = math.call(&mut ctx, "sin_det_f64", &[&OwnedWord::f64(10.0)])?;
    assert!((take_f64(&mut ctx, sin_10)? - 10.0_f64.sin()).abs() < 1e-11);
    math.atom(&mut ctx, "mod_pow", &[&one, &one, &zero], "#invalidModulus")?;
    let exp_256 = ctx.heap.alloc_bigint_owned(1, &[0, 0, 0, 0, 1])?;
    let mp_big = math.call(&mut ctx, "mod_pow", &[&two, &exp_256, &m1000])?;
    assert_eq!(mp_big.as_ref(&ctx.heap)?.as_int(), Some(736));
    release_all(&mut ctx, [exp_256, mp_big])?;
    let (ga, gb) = (iw(462)?, iw(1071)?);
    let gcd_w = math.call(&mut ctx, "gcd_euclid", &[&ga, &gb])?;
    assert_eq!(gcd_w.as_ref(&ctx.heap)?.as_int(), Some(21));
    ctx.heap.release(gcd_w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

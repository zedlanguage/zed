//! Regression tests for `PB19` Worker A (`P0-3` & `NEW-P0-1` in `codec_text_tsv.zed`):
//! - Full RFC-3629 UTF-8 validation in both `tsv_decode` and `tsv_encode_row` (all 3 modes)
//! - Rejection of fake-lead-byte TAB injection (`[0xE2, 0x09, 0x41]`), truncated UTF-8,
//!   overlong forms, UTF-16 surrogates, `> U+10FFFF`, and out-of-range integer elements (`[300]`)
//! - 512-input xorshift32 (`0xB19`) differential oracle against `std::str::from_utf8`
//!   verifying exact `err == 2` and `err_offset == valid_up_to()`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

struct CompiledJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledJit {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing Zed symbol `{name}`").into())
    }
}

fn load_merged(rels: &[&str], trailer: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in rels {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    out.push_str(trailer);
    out.push('\n');
    Ok(out)
}

fn fresh_ctx() -> RtContext {
    RtContext::new(DEFAULT_STACK_LIMIT)
}

fn bytes_to_pvec(ctx: &mut RtContext, data: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = data.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn ints_to_pvec(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn pvec_to_ints(ctx: &RtContext, word: &OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = ctx.heap.inspect_pvec_items(word.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_int().ok_or("expected int in Vec(int)")?);
    }
    Ok(out)
}

const B19_TSV_DRIVER: &str = r#"
b19_dec_meta(src: Vec(int), mode: int) -> Vec(int) = {
    r = tsv_decode(src, mode, 0, 16777216, 65536);
    f0_len = r.field_lens[0] else #outOfBounds -> -1;
    [r.err, r.err_offset, r.err_line, r.err_col, r.row_offsets.len, r.field_lens.len, f0_len]
};

b19_enc_meta(fb: Vec(int), offs: Vec(int), lens: Vec(int), mode: int) -> Vec(int) = {
    r = tsv_encode_row(fb, offs, lens, mode, tsv_nl_lf(), 4096, 16);
    [r.err, r.err_offset, r.err_line, r.err_col, r.bytes.len]
};

main() -> int = 0;
"#;

fn dec_meta(
    jit: &CompiledJit,
    ctx: &mut RtContext,
    raw: &[i64],
    mode: i64,
) -> Result<Vec<i64>, Box<dyn std::error::Error>> {
    let v = ints_to_pvec(ctx, raw)?;
    let m = OwnedWord::int(mode);
    let out = jit
        .jit
        .call_by_name_owned(jit.sym("b19_dec_meta")?, ctx, &[&v, &m])?;
    let meta = pvec_to_ints(ctx, &out)?;
    ctx.heap.release(out)?;
    ctx.heap.release(v)?;
    Ok(meta)
}

fn enc_meta(
    jit: &CompiledJit,
    ctx: &mut RtContext,
    fb: &[u8],
    mode: i64,
) -> Result<Vec<i64>, Box<dyn std::error::Error>> {
    let fv = bytes_to_pvec(ctx, fb)?;
    let ov = ints_to_pvec(ctx, &[0])?;
    let lv = ints_to_pvec(ctx, &[fb.len() as i64])?;
    let m = OwnedWord::int(mode);
    let out = jit
        .jit
        .call_by_name_owned(jit.sym("b19_enc_meta")?, ctx, &[&fv, &ov, &lv, &m])?;
    let meta = pvec_to_ints(ctx, &out)?;
    ctx.heap.release(out)?;
    ctx.heap.release(lv)?;
    ctx.heap.release(ov)?;
    ctx.heap.release(fv)?;
    Ok(meta)
}

fn xorshift32(state: &mut u32) -> u32 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    x
}

#[test]
fn tsv_utf8_strict_decode_and_encode_regressions() -> TestRes {
    let src = load_merged(
        &["zed/bootstrap_full/rt/codec_text_tsv.zed"],
        B19_TSV_DRIVER,
    )?;
    let jit = CompiledJit::compile("r9_b19_tsv", &src)?;
    let mut ctx = fresh_ctx();

    // Row 1: Strict decode `[0xE2, 0x09, 0x41, 0x0A]` -> err 2 at offset 0, line 1, col 1.
    let m1 = dec_meta(&jit, &mut ctx, &[0xE2, 0x09, 0x41, 0x0A], 0)?;
    assert_eq!(&m1[..4], &[2, 0, 1, 1]);

    // Row 2: Quoted decode (mode 2) `[0x22, 0xC3, 0x22, 0x0A]` -> err 2 at offset 1, col 2.
    let m2 = dec_meta(&jit, &mut ctx, &[0x22, 0xC3, 0x22, 0x0A], 2)?;
    assert_eq!((m2[0], m2[1], m2[3]), (2, 1, 2));

    // Row 3: Truncated UTF-8 `[0x61, 0xE2, 0x82]` -> err 2 at offset 1, col 2.
    let m3 = dec_meta(&jit, &mut ctx, &[0x61, 0xE2, 0x82], 0)?;
    assert_eq!((m3[0], m3[1], m3[3]), (2, 1, 2));

    // Rows 4-7: overlong, surrogate, > U+10FFFF, and out-of-range scalar `[300]`.
    assert_eq!(dec_meta(&jit, &mut ctx, &[0xC0, 0x80], 0)?[0], 2);
    assert_eq!(dec_meta(&jit, &mut ctx, &[0xED, 0xA0, 0x80], 0)?[0], 2);
    assert_eq!(
        dec_meta(&jit, &mut ctx, &[0xF4, 0x90, 0x80, 0x80], 0)?[0],
        2
    );
    assert_eq!(dec_meta(&jit, &mut ctx, &[300], 0)?[0], 2);

    // Row 8 control: valid UTF-8 βγ `[0xCE, 0xB2, 0xCE, 0xB3, 0x0A]` -> err 0, 1 field of len 4.
    let m_ok = dec_meta(&jit, &mut ctx, &[0xCE, 0xB2, 0xCE, 0xB3, 0x0A], 0)?;
    assert_eq!((m_ok[0], m_ok[5], m_ok[6]), (0, 1, 4));

    // Rows 10-11: encode `[0xE2, 0x09, 0x41]` rejected with err 2 across ALL 3 modes (0, 1, 2).
    let e0 = enc_meta(&jit, &mut ctx, &[0xE2, 0x09, 0x41], 0)?;
    assert_eq!(&e0[..4], &[2, 0, 1, 1]);
    assert_eq!(enc_meta(&jit, &mut ctx, &[0xE2, 0x09, 0x41], 1)?[0], 2);
    assert_eq!(enc_meta(&jit, &mut ctx, &[0xE2, 0x09, 0x41], 2)?[0], 2);

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn tsv_utf8_oracle_512_xorshift32_matches_std_str_from_utf8() -> TestRes {
    let src = load_merged(
        &["zed/bootstrap_full/rt/codec_text_tsv.zed"],
        B19_TSV_DRIVER,
    )?;
    let jit = CompiledJit::compile("r9_b19_tsv_oracle", &src)?;
    let mut ctx = fresh_ctx();
    let mut rng = 0xB19_u32;

    for case_idx in 0..512 {
        let len = (xorshift32(&mut rng) % 6) as usize + 1;
        let mut raw = Vec::with_capacity(len);
        for _ in 0..len {
            let r = xorshift32(&mut rng);
            let b = if r % 5 == 0 {
                // Safe non-delimiter ASCII (`'a'..='z'`).
                b'a' + ((r >> 8) % 26) as u8
            } else {
                // Biased toward `0x80..=0xF5` to stress UTF-8 boundary rules.
                0x80_u8.wrapping_add(((r >> 8) % 0x76) as u8)
            };
            raw.push(b);
        }
        let ints: Vec<i64> = raw.iter().map(|&b| i64::from(b)).collect();
        let meta = dec_meta(&jit, &mut ctx, &ints, 0)?;
        match std::str::from_utf8(&raw) {
            Ok(_) => {
                assert_eq!(
                    meta[0], 0,
                    "case {case_idx} valid UTF-8 {raw:02X?} rejected with meta={meta:?}"
                );
            }
            Err(utf_err) => {
                assert_eq!(
                    meta[0], 2,
                    "case {case_idx} invalid UTF-8 {raw:02X?} expected err 2, got meta={meta:?}"
                );
                assert_eq!(
                    meta[1],
                    utf_err.valid_up_to() as i64,
                    "case {case_idx} invalid UTF-8 {raw:02X?} err_offset mismatch: got {}, want {}",
                    meta[1],
                    utf_err.valid_up_to()
                );
            }
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

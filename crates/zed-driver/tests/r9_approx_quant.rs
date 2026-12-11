#![forbid(unsafe_code)]
//! End-to-end verification of `R9-02b/approx-quant`: pure-Zed opt-in
//! quantization, OCP MX / NVFP4 microscaling, AMD CDNA3 FP8 FNUZ codecs,
//! `@approx`-certified fast math, precision-contamination lattice, and
//! `BilinearCert`-verified Ozaki II `l`-limb GPU `fp64` emulation
//! (`zed/backend/approx_quant.zed` and
//! `zed/backend/approx_quant/{formats,microscale,fast_math,ozaki_ii}.zed`).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
    word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_types::quant::{NanEncoding, QuantElem};
use zed_verify::{BilinearCert, FactorEntry, Grade, RingScope, TensorEntry, verify_bilinear_cert};

type TestRes = Result<(), Box<dyn Error>>;

const APPROX_QUANT_MODULES: [&str; 5] = [
    "zed/backend/approx_quant/formats.zed",
    "zed/backend/approx_quant/microscale.zed",
    "zed/backend/approx_quant/fast_math.zed",
    "zed/backend/approx_quant/ozaki_ii.zed",
    "zed/backend/approx_quant.zed",
];

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHarness {
    fn build() -> Result<Self, Box<dyn Error>> {
        let src = format!(
            "{}\nmain() -> int = approx_quant_self_check();\n",
            load_combined_source()?
        );
        let unit = compile_source_with_mode(
            "approx_quant_combined.zed",
            &src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        if unit.has_errors() {
            return Err(unit
                .render_diagnostics(zed_driver::DiagFormat::Plain)
                .into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: unit.atoms,
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call(&self, name: &str, args: &[Word]) -> Result<Value, Box<dyn Error>> {
        let sym = self.unit.interner.get(name).ok_or(name)?;
        let mut ctx = RtContext::default();
        let owned: Vec<OwnedWord> = args
            .iter()
            .map(|&w| OwnedWord::from_scalar(w))
            .collect::<Result<_, _>>()?;
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for arg in owned {
            ctx.heap.release(arg).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "{name}: leaked heap objects");
        Ok(val)
    }

    fn call_owned(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<Value, Box<dyn Error>> {
        let sym = self.unit.interner.get(name).ok_or(name)?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        Ok(val)
    }

    fn i64(&self, name: &str, args: &[Word]) -> Result<i64, Box<dyn Error>> {
        val_i64(&self.call(name, args)?, name)
    }

    fn bool(&self, name: &str, args: &[Word]) -> Result<bool, Box<dyn Error>> {
        match self.call(name, args)? {
            Value::Bool(b) => Ok(b),
            other => Err(format!("{name}: expected Bool, got {other:?}").into()),
        }
    }

    fn f64(&self, name: &str, args: &[Word]) -> Result<f64, Box<dyn Error>> {
        val_f64(&self.call(name, args)?, name)
    }

    fn atom(&self, val: &Value, label: &str) -> Result<&str, Box<dyn Error>> {
        match val {
            Value::Atom { name, .. } => self
                .unit
                .interner
                .resolve(*name)
                .ok_or_else(|| format!("{label}: unknown atom symbol {name:?}").into()),
            other => Err(format!("{label}: expected Atom, got {other:?}").into()),
        }
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_module(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn load_combined_source() -> Result<String, Box<dyn Error>> {
    let mut combined = String::new();
    for rel in APPROX_QUANT_MODULES {
        combined.push_str(&read_zed_module(rel)?);
        combined.push('\n');
    }
    Ok(combined)
}

fn make_vec(ctx: &mut RtContext, words: &[Word]) -> Result<OwnedWord, Box<dyn Error>> {
    let owned: Vec<OwnedWord> = words
        .iter()
        .map(|&w| OwnedWord::from_scalar(w))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let vec_w = ctx.heap.alloc_pvec_owned(&refs)?;
    for elem in owned {
        ctx.heap.release(elem).map_err(|e| format!("{e:?}"))?;
    }
    Ok(vec_w)
}

fn val_i64(val: &Value, label: &str) -> Result<i64, Box<dyn Error>> {
    match val {
        Value::Int(n) => n
            .to_i64()
            .ok_or_else(|| format!("{label}: int out of i64 range: {n}").into()),
        other => Err(format!("{label}: expected Int, got {other:?}").into()),
    }
}

fn val_f64(val: &Value, label: &str) -> Result<f64, Box<dyn Error>> {
    match val {
        Value::F64(cf) => Ok(cf.get()),
        other => Err(format!("{label}: expected F64, got {other:?}").into()),
    }
}

fn val_i64_vec(val: &Value, label: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let Value::Tuple(items) = val else {
        return Err(format!("{label}: expected Vec(int), got {val:?}").into());
    };
    items.iter().map(|v| val_i64(v, label)).collect()
}

fn val_f64_vec(val: &Value, label: &str) -> Result<Vec<f64>, Box<dyn Error>> {
    let Value::Tuple(items) = val else {
        return Err(format!("{label}: expected Vec(f64), got {val:?}").into());
    };
    items.iter().map(|v| val_f64(v, label)).collect()
}

fn ref_fp8_decode(b: u8, eb: u8, mb: u8, bias: i32, is_fnuz: bool, has_inf: bool) -> f64 {
    let sign = (b >> 7) != 0;
    let mmask = (1_u8 << mb) - 1;
    let emax = (1_u8 << eb) - 1;
    let (e, m) = ((b >> mb) & emax, b & mmask);
    if is_fnuz && b == 0x80 {
        return f64::NAN;
    }
    if !is_fnuz && has_inf && e == emax {
        return if m != 0 {
            f64::NAN
        } else if sign {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
    }
    if !is_fnuz && !has_inf && e == emax && m == mmask {
        return f64::NAN;
    }
    if e == 0 && m == 0 {
        return if !is_fnuz && sign { -0.0 } else { 0.0 };
    }
    let (exp, sig) = if e == 0 {
        (1 - bias - i32::from(mb), f64::from(m))
    } else {
        (
            i32::from(e) - bias - i32::from(mb),
            f64::from((1_u8 << mb) + m),
        )
    };
    let mag = sig * 2.0_f64.powi(exp);
    if sign { -mag } else { mag }
}

fn ref_fp6_decode(code: u8, eb: u8, mb: u8, bias: i32) -> f64 {
    let sign = (code >> 5) != 0;
    let (e, m) = ((code >> mb) & ((1_u8 << eb) - 1), code & ((1_u8 << mb) - 1));
    let (exp, sig) = if e == 0 {
        (1 - bias - i32::from(mb), f64::from(m))
    } else {
        (
            i32::from(e) - bias - i32::from(mb),
            f64::from((1_u8 << mb) + m),
        )
    };
    let mag = sig * 2.0_f64.powi(exp);
    if sign { -mag } else { mag }
}

#[test]
fn r9_approx_quant_parse_format_typecheck_and_loc_budgets() -> TestRes {
    for rel in APPROX_QUANT_MODULES {
        let src = read_zed_module(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        let mut i1 = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
        assert!(parsed.errors.is_empty(), "{rel}: {:?}", parsed.errors);
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        assert!(!fmt1.changed, "{rel}: CanonFmt(DotAssign) drift");
        let fmt2 =
            format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(fmt1.formatted, fmt2.formatted);
        let unit = compile_source_with_mode(
            rel,
            &format!("{src}\nmain() -> int = 0;\n"),
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "{rel}:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    let combined = format!(
        "{}\nmain() -> int = approx_quant_self_check();\n",
        load_combined_source()?
    );
    let unit = compile_source_with_mode(
        "approx_quant_all.zed",
        &combined,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "combined:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(())
}

#[test]
fn r9_approx_quant_catalog_parity_with_rust_quant_elem() -> TestRes {
    let h = JitHarness::build()?;
    assert_eq!(h.i64("qfmt_count", &[])?, 20);
    for elem in QuantElem::ALL {
        let info = elem.info();
        let id = i64::from(elem as u8);
        let w = [Word::int(id)];
        assert_eq!(h.i64("qfmt_bits", &w)?, i64::from(info.bits_per_elem));
        assert_eq!(h.i64("qfmt_sign_bits", &w)?, i64::from(info.sign_bits));
        assert_eq!(h.i64("qfmt_exp_bits", &w)?, i64::from(info.exp_bits));
        assert_eq!(h.i64("qfmt_mant_bits", &w)?, i64::from(info.mant_bits));
        assert_eq!(h.i64("qfmt_exp_bias", &w)?, i64::from(info.exp_bias));
        assert_eq!(h.bool("qfmt_is_storage_only", &w)?, info.storage_only);
        assert_eq!(h.bool("qfmt_is_cdna3_fnuz", &w)?, info.is_fnuz);
        assert_eq!(h.bool("qfmt_has_inf", &w)?, info.has_inf);
        assert_eq!(h.bool("qfmt_has_signed_zero", &w)?, info.has_signed_zero);
        let nan_id = match info.nan_encoding {
            NanEncoding::None => 0,
            NanEncoding::AllOnesPayload => 1,
            NanEncoding::IeeeExpAllOnes => 2,
            NanEncoding::NegativeZero0x80 => 3,
            NanEncoding::ScaleAllOnes0xFF => 4,
        };
        assert_eq!(h.i64("qfmt_nan_encoding", &w)?, nan_id);

        let a = |opt: bool, cs: bool, arith: bool| {
            [
                Word::int(id),
                Word::bool(opt),
                Word::bool(cs),
                Word::bool(arith),
            ]
        };
        assert_eq!(
            h.atom(&h.call("qfmt_check_policy", &a(false, false, false))?, "s")?,
            "silentPrecisionDowngrade"
        );
        assert_eq!(
            h.atom(&h.call("qfmt_check_policy", &a(true, true, false))?, "c")?,
            "cryptosafeViolation"
        );
        let dir = h.call("qfmt_check_policy", &a(true, false, true))?;
        if info.storage_only {
            assert_eq!(h.atom(&dir, "so")?, "storageOnlyCarrier");
        } else {
            assert_eq!(val_i64(&dir, "ok")?, 1);
        }
    }
    let fx_args = [
        Word::int(19),
        Word::bool(true),
        Word::bool(true),
        Word::bool(true),
    ];
    assert_eq!(h.i64("qfmt_check_policy", &fx_args)?, 1);
    assert!(!h.bool("qfmt_aliasing_compatible", &[Word::int(13), Word::int(11)])?);
    assert!(!h.bool("qfmt_aliasing_compatible", &[Word::int(14), Word::int(12)])?);
    assert!(h.bool("qfmt_aliasing_compatible", &[Word::int(13), Word::int(13)])?);
    assert_eq!(
        h.atom(&h.call("qfmt_bits", &[Word::int(25)])?, "unk")?,
        "unknownFormat"
    );
    Ok(())
}

#[test]
fn r9_approx_quant_bit_exact_fp8_cdna3_fp4_fixed_and_stochastic() -> TestRes {
    let h = JitHarness::build()?;
    let specs: [(&str, &str, u8, u8, i32, bool, bool); 5] = [
        (
            "fp8_e4m3fnuz_decode_f64",
            "fp8_e4m3fnuz_encode_f64",
            4,
            3,
            8,
            true,
            false,
        ),
        (
            "fp8_e5m2fnuz_decode_f64",
            "fp8_e5m2fnuz_encode_f64",
            5,
            2,
            16,
            true,
            false,
        ),
        (
            "fp8_e4m3_decode_f64",
            "fp8_e4m3_encode_f64",
            4,
            3,
            7,
            false,
            false,
        ),
        (
            "fp8_e5m2_decode_f64",
            "fp8_e5m2_encode_f64",
            5,
            2,
            15,
            false,
            true,
        ),
        (
            "fp8_e3m4_decode_f64",
            "fp8_e3m4_encode_f64",
            3,
            4,
            3,
            false,
            false,
        ),
    ];
    for (dec, enc, eb, mb, bias, fnuz, inf) in specs {
        for b in 0_u8..=255 {
            let got = h.f64(dec, &[Word::int(i64::from(b))])?;
            let want = ref_fp8_decode(b, eb, mb, bias, fnuz, inf);
            if want.is_nan() {
                assert!(got.is_nan(), "{dec}({b:#x})");
            } else {
                assert_eq!(got.to_bits(), want.to_bits(), "{dec}({b:#x})");
                assert_eq!(h.i64(enc, &[Word::f64(got)])?, i64::from(b), "{enc}({got})");
            }
        }
        if fnuz {
            assert_eq!(h.i64(enc, &[Word::f64(-0.0)])?, 0);
            assert_eq!(h.i64(enc, &[Word::f64(f64::NAN)])?, 0x80);
            assert_eq!(h.i64(enc, &[Word::f64(f64::INFINITY)])?, 0x80);
        }
    }
    for code in 0_i64..16 {
        let v = h.f64("fp4_e2m1_decode_f64", &[Word::int(code)])?;
        assert_eq!(h.i64("fp4_e2m1_encode_f64", &[Word::f64(v)])?, code);
    }
    for (x, want) in [
        (0.25, 0),
        (0.75, 2),
        (1.25, 2),
        (1.75, 4),
        (2.5, 4),
        (3.5, 6),
        (5.0, 6),
        (5.1, 7),
    ] {
        assert_eq!(h.i64("fp4_e2m1_encode_f64", &[Word::f64(x)])?, want);
    }
    assert_eq!(
        h.i64(
            "fixed_quantize_ties_even",
            &[Word::int(3), Word::int(1), Word::int(4), Word::int(4)]
        )?,
        2
    );
    assert_eq!(
        h.i64(
            "fixed_quantize_ties_even",
            &[Word::int(5), Word::int(1), Word::int(4), Word::int(4)]
        )?,
        2
    );
    let ovf = h.call(
        "fixed_quantize_ties_even",
        &[Word::int(128), Word::int(0), Word::int(4), Word::int(4)],
    )?;
    assert_eq!(h.atom(&ovf, "ovf")?, "fixedOverflow");

    let bad_s = h.call(
        "qfmt_stochastic_round_i8",
        &[Word::f64(1.5), Word::int(-1), Word::int(0)],
    )?;
    assert_eq!(h.atom(&bad_s, "seed")?, "seedRequired");
    let mut sum = 0_i64;
    for k in 0_i64..256 {
        let args = [Word::f64(10.5), Word::int(42), Word::int(k)];
        let a = h.i64("qfmt_stochastic_round_i8", &args)?;
        assert_eq!(a, h.i64("qfmt_stochastic_round_i8", &args)?);
        assert!(a == 10 || a == 11);
        sum += a;
    }
    assert!(((sum as f64) / 256.0 - 10.5).abs() < 0.15);
    Ok(())
}

#[test]
fn r9_approx_quant_ocp_mx_and_nvfp4_microscaling() -> TestRes {
    let h = JitHarness::build()?;
    assert_eq!(h.i64("e8m0_encode_exp", &[Word::int(0)])?, 127);
    assert_eq!(h.f64("e8m0_decode_f64", &[Word::int(127)])?, 1.0);
    assert!(h.f64("e8m0_decode_f64", &[Word::int(255)])?.is_nan());
    assert_eq!(
        h.atom(&h.call("e8m0_encode_exp", &[Word::int(200)])?, "e8")?,
        "invalidScale"
    );

    for code in 0_u8..64 {
        let d2 = h.f64("mx_fp6_e2m3_decode", &[Word::int(i64::from(code))])?;
        assert_eq!(d2.to_bits(), ref_fp6_decode(code, 2, 3, 1).to_bits());
        if code != 32 {
            assert_eq!(
                h.i64("mx_fp6_e2m3_encode", &[Word::f64(d2)])?,
                i64::from(code)
            );
        }
        let d3 = h.f64("mx_fp6_e3m2_decode", &[Word::int(i64::from(code))])?;
        assert_eq!(d3.to_bits(), ref_fp6_decode(code, 3, 2, 3).to_bits());
        if code != 32 {
            assert_eq!(
                h.i64("mx_fp6_e3m2_encode", &[Word::f64(d3)])?,
                i64::from(code)
            );
        }
    }

    let vals32: Vec<f64> = (0..32).map(|i| ((i as f64) - 15.5) * 0.75).collect();
    let w32: Vec<Word> = vals32.iter().map(|&v| Word::f64(v)).collect();
    let mut ctx = RtContext::default();
    let v32_w = make_vec(&mut ctx, &w32)?;
    let sym_q = h
        .unit
        .interner
        .get("mxfp_quantize_block")
        .ok_or("missing sym")?;
    // Exact half-ULP bounds for max_abs=11.625 across MXINT8, MXFP4, MXFP6_E2M3, MXFP6_E3M2, MXFP8.
    for (elem_id, tol) in [(6_i64, 0.125_f64), (8, 2.0), (9, 0.5), (10, 1.0), (11, 0.5)] {
        let id_w = OwnedWord::from_scalar(Word::int(elem_id))?;
        let blk = h
            .jit
            .call_by_name_owned(sym_q, &mut ctx, &[&id_w, &v32_w])?;
        let dec = val_f64_vec(
            &h.call_owned(&mut ctx, "mxfp_dequantize_block", &[&blk])?,
            "mx",
        )?;
        assert_eq!(dec.len(), 32);
        for (&o, &g) in vals32.iter().zip(dec.iter()) {
            assert!((o - g).abs() <= tol, "MX elem={elem_id}: orig={o} got={g}");
        }
        // Re-quantizing an already quantized block is strictly idempotent!
        let d_words: Vec<Word> = dec.iter().map(|&v| Word::f64(v)).collect();
        let dv_w = make_vec(&mut ctx, &d_words)?;
        let blk2 = h.jit.call_by_name_owned(sym_q, &mut ctx, &[&id_w, &dv_w])?;
        let dec2 = val_f64_vec(
            &h.call_owned(&mut ctx, "mxfp_dequantize_block", &[&blk2])?,
            "mx2",
        )?;
        assert_eq!(dec2, dec, "MX elem={elem_id} dequant->quant->dequant drift");
        ctx.heap.release(blk2).map_err(|e| format!("{e:?}"))?;
        ctx.heap.release(dv_w).map_err(|e| format!("{e:?}"))?;
        ctx.heap.release(blk).map_err(|e| format!("{e:?}"))?;
        ctx.heap.release(id_w).map_err(|e| format!("{e:?}"))?;
    }
    ctx.heap.release(v32_w).map_err(|e| format!("{e:?}"))?;

    let mut bad_w = w32;
    bad_w[7] = Word::f64(f64::NAN);
    let bad_v = make_vec(&mut ctx, &bad_w)?;
    let id8 = OwnedWord::from_scalar(Word::int(8))?;
    let nan_r = h.call_owned(&mut ctx, "mxfp_quantize_block", &[&id8, &bad_v])?;
    assert_eq!(h.atom(&nan_r, "mx_nan")?, "invalidBlock");
    ctx.heap.release(bad_v).map_err(|e| format!("{e:?}"))?;
    ctx.heap.release(id8).map_err(|e| format!("{e:?}"))?;

    let vals16: Vec<f64> = (0..16).map(|i| ((i as f64) - 7.5) * 1.25).collect();
    let w16: Vec<Word> = vals16.iter().map(|&v| Word::f64(v)).collect();
    let v16_w = make_vec(&mut ctx, &w16)?;
    let sym_nq = h
        .unit
        .interner
        .get("nvfp4_quantize_block")
        .ok_or("missing sym")?;
    for ts in [0.25_f64, 1.0, 4.0] {
        let ts_w = OwnedWord::from_scalar(Word::f64(ts))?;
        let blk = h
            .jit
            .call_by_name_owned(sym_nq, &mut ctx, &[&v16_w, &ts_w])?;
        let dec = val_f64_vec(
            &h.call_owned(&mut ctx, "nvfp4_dequantize_block", &[&blk])?,
            "nv",
        )?;
        assert_eq!(dec.len(), 16);
        for (&o, &g) in vals16.iter().zip(dec.iter()) {
            assert!((o - g).abs() <= 1.25, "NVFP4 ts={ts}: orig={o} got={g}");
        }
        ctx.heap.release(blk).map_err(|e| format!("{e:?}"))?;
        ctx.heap.release(ts_w).map_err(|e| format!("{e:?}"))?;
    }
    let z_ts = OwnedWord::from_scalar(Word::f64(0.0))?;
    let bad_nv = h.call_owned(&mut ctx, "nvfp4_quantize_block", &[&v16_w, &z_ts])?;
    assert_eq!(h.atom(&bad_nv, "bad_nv")?, "invalidBlock");
    ctx.heap.release(z_ts).map_err(|e| format!("{e:?}"))?;
    ctx.heap.release(v16_w).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_approx_quant_fast_math_budgets_cryptosafe_and_accuracy() -> TestRes {
    let h = JitHarness::build()?;
    let admit = |op: i64, tier: i64, opt: bool, cs: bool, rel: f64, abs: f64| {
        [
            Word::int(op),
            Word::int(tier),
            Word::bool(opt),
            Word::bool(cs),
            Word::f64(rel),
            Word::f64(abs),
        ]
    };
    assert_eq!(
        h.atom(
            &h.call(
                "approx_admit_kernel",
                &admit(3, 2, false, false, 1e-3, 1e-3)
            )?,
            "s"
        )?,
        "silentPrecisionDowngrade"
    );
    assert_eq!(
        h.atom(
            &h.call("approx_admit_kernel", &admit(3, 2, true, true, 1e-3, 1e-3))?,
            "c"
        )?,
        "cryptosafeViolation"
    );
    assert_eq!(
        h.atom(
            &h.call("approx_admit_kernel", &admit(3, 1, true, false, 1e-6, 0.0))?,
            "b"
        )?,
        "budgetExceeded"
    );
    assert_eq!(
        h.atom(
            &h.call(
                "approx_admit_kernel",
                &admit(3, 2, true, false, f64::INFINITY, 0.0)
            )?,
            "i"
        )?,
        "invalidApprox"
    );
    assert!(matches!(
        h.call("approx_admit_kernel", &admit(3, 3, true, false, 1e-9, 1e-9))?,
        Value::Record(_)
    ));

    for x in [1e-12_f64, 0.37, 1.0, -7.25, 1e12] {
        let got = h.f64("fast_rcp_nr", &[Word::f64(x), Word::int(4)])?;
        assert!((got - 1.0 / x).abs() / (1.0 / x).abs() < 1e-12);
    }
    assert_eq!(
        h.atom(
            &h.call("fast_rcp_nr", &[Word::f64(0.0), Word::int(4)])?,
            "r0"
        )?,
        "domainError"
    );

    for x in [1e-10_f64, 0.25, 0.5, 2.0, 12345.678, 1e10] {
        let got = h.f64("fast_rsqrt_nr", &[Word::f64(x), Word::int(4)])?;
        let want = 1.0 / x.sqrt();
        assert!((got - want).abs() / want.abs() < 1e-12);
    }
    assert_eq!(
        h.atom(
            &h.call("fast_rsqrt_nr", &[Word::f64(-1.0), Word::int(4)])?,
            "rn"
        )?,
        "domainError"
    );

    for x in [-20.0_f64, -3.5, -0.25, 0.0, 0.7, 5.5, 20.0] {
        let got = h.f64("fast_exp_remez", &[Word::f64(x)])?;
        assert!((got - x.exp()).abs() / x.exp().abs() < 1e-11);
    }
    assert!(h.f64("fast_exp_remez", &[Word::f64(800.0)])?.is_infinite());
    assert_eq!(h.f64("fast_exp_remez", &[Word::f64(-800.0)])?, 0.0);

    for x in [1e-9_f64, 0.1, 0.75, 1.0, std::f64::consts::E, 1e9] {
        assert!((h.f64("fast_log_remez", &[Word::f64(x)])? - x.ln()).abs() < 1e-11);
    }
    assert_eq!(
        h.atom(&h.call("fast_log_remez", &[Word::f64(0.0)])?, "l0")?,
        "domainError"
    );

    for x in [-25.0_f64, -3.0, -0.5, 0.0, 0.5, 3.0, 25.0] {
        assert!((h.f64("fast_tanh_approx", &[Word::f64(x)])? - x.tanh()).abs() < 1e-11);
        let want_sl = x / (1.0 + (-x).exp());
        assert!((h.f64("fast_silu_approx", &[Word::f64(x)])? - want_sl).abs() < 1e-10);
        let inner = 0.7978845608028654 * (x + 0.044715 * x * x * x);
        let want_gl = 0.5 * x * (1.0 + inner.tanh());
        assert!((h.f64("fast_gelu_approx", &[Word::f64(x)])? - want_gl).abs() < 1e-10);
    }
    assert_eq!(
        h.f64("fast_silu_approx", &[Word::f64(f64::NEG_INFINITY)])?,
        0.0
    );
    assert_eq!(
        h.f64("fast_gelu_approx", &[Word::f64(f64::NEG_INFINITY)])?,
        0.0
    );
    assert!(
        h.f64("fast_gelu_approx", &[Word::f64(f64::INFINITY)])?
            .is_infinite()
    );
    Ok(())
}

#[test]
fn r9_approx_quant_ozaki_ii_bilinear_cert_and_bit_exact_dots() -> TestRes {
    let h = JitHarness::build()?;
    let u_flat = val_i64_vec(&h.call("ozaki_karatsuba_2limb_u", &[])?, "u")?;
    let v_flat = val_i64_vec(&h.call("ozaki_karatsuba_2limb_v", &[])?, "v")?;
    let w_flat = val_i64_vec(&h.call("ozaki_karatsuba_2limb_w", &[])?, "w")?;
    let to_sparse = |flat: &[i64], dim: u32, rank: u32| -> Vec<FactorEntry> {
        (0..rank)
            .flat_map(|r| (0..dim).map(move |i| (r, i, flat[(i * rank + r) as usize])))
            .filter(|&(_, _, val)| val != 0)
            .map(|(r, i, val)| FactorEntry::new(r, i, val))
            .collect()
    };
    let cert = BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 3,
        rank_count: 3,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
        ],
        u: to_sparse(&u_flat, 2, 3),
        v: to_sparse(&v_flat, 2, 3),
        w: to_sparse(&w_flat, 3, 3),
    };
    let rep = verify_bilinear_cert(&cert)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.ring_scope, RingScope::AllCommutativeRings);

    // Hardware accumulator manifest: Hopper sm_90 blocks FP8/FP6/FP4, admits INT8; Blackwell & CDNA4 admit all.
    assert_eq!(
        h.i64("ozaki_check_hw_accum", &[Word::int(2), Word::int(1)])?,
        31
    );
    for alpha in [2_i64, 3, 4] {
        assert_eq!(
            h.atom(
                &h.call("ozaki_check_hw_accum", &[Word::int(2), Word::int(alpha)])?,
                "h"
            )?,
            "targetBlocker"
        );
        assert_eq!(
            h.i64("ozaki_check_hw_accum", &[Word::int(1), Word::int(alpha)])?,
            24
        );
        assert_eq!(
            h.i64("ozaki_check_hw_accum", &[Word::int(3), Word::int(alpha)])?,
            24
        );
    }

    // Precision-contamination lattice & unified Ozaki II / Metal dispatch checks.
    assert_eq!(h.i64("precision_join", &[Word::int(0), Word::int(1)])?, 1);
    assert_eq!(h.i64("precision_join", &[Word::int(1), Word::int(3)])?, 3);
    let leak = h.call(
        "precision_check_flow",
        &[Word::int(2), Word::int(1), Word::bool(false)],
    )?;
    assert_eq!(h.atom(&leak, "leak")?, "silentPrecisionDowngrade");
    assert_eq!(
        h.i64(
            "precision_check_flow",
            &[Word::int(2), Word::int(1), Word::bool(true)]
        )?,
        1
    );
    let m_args = |m: i64, opt: bool, span: i64| {
        [
            Word::int(m),
            Word::int(4),
            Word::int(1),
            Word::bool(opt),
            Word::bool(false),
            Word::f64(0.0),
            Word::int(256),
            Word::int(span),
        ]
    };
    assert_eq!(
        h.atom(
            &h.call("approx_quant_plan_dispatch", &m_args(0, false, 0))?,
            "m0"
        )?,
        "targetBlocker"
    );
    assert!(matches!(
        h.call("approx_quant_plan_dispatch", &m_args(2, true, 16))?,
        Value::Record(_)
    ));

    let moduli = val_i64_vec(&h.call("ozaki_int8_moduli_16", &[])?, "mods")?;
    assert_eq!(moduli.len(), 16);
    let mut ctx = RtContext::default();
    let i_vec = |c: &mut RtContext, xs: &[i64]| -> Result<OwnedWord, Box<dyn Error>> {
        let ws: Vec<Word> = xs.iter().map(|&v| Word::int(v)).collect();
        make_vec(c, &ws)
    };
    let mod_w = i_vec(&mut ctx, &moduli)?;
    let invs = val_i64_vec(
        &h.call_owned(&mut ctx, "ozaki_compute_garner_invs", &[&mod_w])?,
        "invs",
    )?;
    let (inv_w, u_w, v_w, w_w) = (
        i_vec(&mut ctx, &invs)?,
        i_vec(&mut ctx, &u_flat)?,
        i_vec(&mut ctx, &v_flat)?,
        i_vec(&mut ctx, &w_flat)?,
    );
    let k65k = OwnedWord::from_scalar(Word::int(65536))?;
    let r53 = OwnedWord::from_scalar(Word::int(53))?;
    let r64 = OwnedWord::from_scalar(Word::int(64))?;
    let d2 = OwnedWord::from_scalar(Word::int(2))?;
    let rk3 = OwnedWord::from_scalar(Word::int(3))?;

    let ok_t = h.call_owned(
        &mut ctx,
        "verify_ozaki_ii_table",
        &[&mod_w, &inv_w, &k65k, &r53, &d2, &rk3, &u_w, &v_w, &w_w],
    )?;
    assert!(matches!(ok_t, Value::Record(_)));

    let mut non_cop = moduli.clone();
    non_cop[2] = non_cop[0];
    let nc_w = i_vec(&mut ctx, &non_cop)?;
    let r1 = h.call_owned(
        &mut ctx,
        "verify_ozaki_ii_table",
        &[&nc_w, &inv_w, &k65k, &r53, &d2, &rk3, &u_w, &v_w, &w_w],
    )?;
    assert_eq!(h.atom(&r1, "nc")?, "invalidOzakiTable");
    let r2 = h.call_owned(
        &mut ctx,
        "verify_ozaki_ii_table",
        &[&mod_w, &inv_w, &k65k, &r64, &d2, &rk3, &u_w, &v_w, &w_w],
    )?;
    assert_eq!(h.atom(&r2, "rng")?, "invalidOzakiTable");
    let mut bad_invs = invs.clone();
    bad_invs[5] = (bad_invs[5] + 1) % moduli[5];
    let bi_w = i_vec(&mut ctx, &bad_invs)?;
    let r3 = h.call_owned(
        &mut ctx,
        "verify_ozaki_ii_table",
        &[&mod_w, &bi_w, &k65k, &r53, &d2, &rk3, &u_w, &v_w, &w_w],
    )?;
    assert_eq!(h.atom(&r3, "bi")?, "invalidOzakiTable");
    let mut bad_w = w_flat.clone();
    bad_w[4] = 0;
    let bw_w = i_vec(&mut ctx, &bad_w)?;
    let r4 = h.call_owned(
        &mut ctx,
        "verify_ozaki_ii_table",
        &[&mod_w, &inv_w, &k65k, &r53, &d2, &rk3, &u_w, &v_w, &bw_w],
    )?;
    assert_eq!(h.atom(&r4, "bw")?, "invalidOzakiTable");

    // Bit-exact 106-bit dot products (`> i64::MAX`) via BOTH INT8 & 2-limb Karatsuba FP8 Ozaki II!
    let a_53: Vec<i64> = (0_i64..32)
        .map(|i| (if i % 2 == 0 { 1 } else { -1 }) * ((1_i64 << 51) + i * 9_876_543_211))
        .collect();
    let b_53: Vec<i64> = (0_i64..32)
        .map(|i| (if i % 3 == 0 { -1 } else { 1 }) * ((1_i64 << 50) + i * 7_654_321_097))
        .collect();
    let exact: i128 = a_53
        .iter()
        .zip(b_53.iter())
        .map(|(&x, &y)| i128::from(x) * i128::from(y))
        .sum();
    assert!(exact.abs() > i128::from(i64::MAX));
    let want = Value::Int(Int::from(exact));
    let (a_w, b_w) = (i_vec(&mut ctx, &a_53)?, i_vec(&mut ctx, &b_53)?);
    assert_eq!(
        h.call_owned(
            &mut ctx,
            "ozaki_dot_int8_exact",
            &[&a_w, &b_w, &mod_w, &inv_w]
        )?,
        want
    );
    assert_eq!(
        h.call_owned(
            &mut ctx,
            "ozaki_dot_fp8_karatsuba_exact",
            &[&a_w, &b_w, &mod_w, &inv_w]
        )?,
        want
    );
    let rej_d = h.call_owned(
        &mut ctx,
        "ozaki_dot_int8_exact",
        &[&a_w, &b_w, &mod_w, &bi_w],
    )?;
    assert_eq!(h.atom(&rej_d, "direct_bi")?, "invalidOzakiTable");

    for w in [
        a_w, b_w, nc_w, bi_w, bw_w, k65k, r53, r64, d2, rk3, mod_w, inv_w, u_w, v_w, w_w,
    ] {
        ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_approx_quant_4way_differential_parity_and_standalone_elf() -> TestRes {
    let combined = load_combined_source()?;
    let entry = r#"
main() -> int {
    sc = approx_quant_self_check();
    fnuz_nan = fp8_e4m3fnuz_encode_f64(0.0 / 0.0);
    fnuz_nz = fp8_e4m3fnuz_encode_f64(-0.0);
    fp4_tie = fp4_e2m1_encode_f64(1.25);
    fx = fixed_quantize_ties_even(5, 1, 4, 4) else #fixedOverflow -> -1 else #unknownFormat -> -2;
    mx_s = e8m0_encode_exp(3) else #invalidScale -> -1;
    fm_r = if fast_exp_remez(0.0) == 1.0 then 1 else 0;
    mods = ozaki_int8_moduli_16();
    invs = ozaki_compute_garner_invs(mods);
    d1 = ozaki_dot_int8_exact([1000003, -2000007], [3000011, 4000013], mods, invs)
        else #invalidOzakiTable -> 0
        else #ozakiInputOutOfRange -> -2;
    d2 = ozaki_dot_fp8_karatsuba_exact([1000003, -2000007], [3000011, 4000013], mods, invs)
        else #invalidOzakiTable -> -1
        else #ozakiInputOutOfRange -> -3;
    eq = if d1 == d2 then 1 else 0;
    sc + fnuz_nan + fnuz_nz + fp4_tie + fx + mx_s + fm_r + eq * 100
}
"#;
    let full = format!("{combined}\n{entry}");
    let rep = verify_differential_with_mode(
        "r9_approx_quant_e2e",
        &full,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // Smoke-assert every scaling driver returns strictly positive non-sentinel output.
    let h = JitHarness::build()?;
    assert!(h.i64("microscale_bench_linear", &[Word::int(4)])? > 0);
    assert!(h.i64("ozaki_bench_dot_linear", &[Word::int(8)])? > 0);
    assert!(h.i64("formats_bench_o1_lookup", &[Word::int(100)])? > 0);
    assert!(h.i64("fast_math_bench_o1_policy", &[Word::int(100)])? > 0);

    let out_dir = std::env::temp_dir().join(format!("zed_r9_aq_elf_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let bin_path = out_dir.join("approx_quant_e2e");
    let unit = compile_source_with_mode(
        "approx_quant_e2e.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let mut cfg = BuildConfig::new(&bin_path);
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let _build = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&bin_path)?;
    assert!(
        (elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        elf_bytes.len()
    );
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    println!(
        "[r9_approx_quant] stripped AOT ELF = {} B (< {MAX_STANDALONE_AOT_BYTES} B), defined={}, undefined={}",
        elf_bytes.len(),
        info.defined.len(),
        info.undefined.len(),
    );
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for banned in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.contains(banned), "leaked `{sym}` (`{banned}`)");
        }
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

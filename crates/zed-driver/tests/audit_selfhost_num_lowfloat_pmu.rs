//! Pure-Zed selfhost mirror audit for the remaining 8 `crates/zed-num/src/` modules:
//! `f128`, `low_float_{spec,spec_table,ocp_mx,order,ratio_encode,tf32_mx}`, and `packed_int_codecs`.
#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::*;
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::*;
use zed_kernel::Value;
use zed_num::*;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODS: &str = "f128 low_float_spec low_float_spec_table low_float_ocp_mx low_float_order low_float_ratio_encode low_float_tf32_mx packed_int_codecs";

const MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

const PROBE_ZED: &str = r#"import num.f128.{canon_f128_abs, canon_f128_add_rne, canon_f128_classify, canon_f128_div_rne, canon_f128_from_f64, canon_f128_from_i64, canon_f128_from_total_order_key, canon_f128_mul_rne, canon_f128_neg, canon_f128_next_down, canon_f128_next_up, canon_f128_sub_rne, canon_f128_to_bits, canon_f128_to_f32_bits, canon_f128_to_f64, canon_f128_total_order_key};
import num.float.{FloatClass, f64_to_bits};
import num.int.{int_eq, int_from_zed};
import num.low_float.{FloatFormat, OverflowMode, float_format_from_tag};
import num.low_float_ocp_mx.{canonicalize_low_bits, decode_low_to_f64, e8m0_from_max_abs_ocp_mx};
import num.low_float_order.{low_key_to_bits, low_next_down, low_next_up, low_total_order_key};
import num.low_float_ratio_encode.{encode_ratio_to_format, max_finite_bits_u128};
import num.low_float_spec.{float_format_max_finite_rat, float_format_parse};
import num.low_float_spec_table.{float_format_ulp_exp_at, full_format_spec};
import num.low_float_tf32_mx.{canon_tf32_abs, canon_tf32_from_f64, canon_tf32_neg, canon_tf32_next_down, canon_tf32_next_up, canon_tf32_to_bits, canon_tf32_total_order_key, dequantize_mx_block, float_format_decode_bits_to_f64, float_format_encode_f64_bits, quantize_mx_block, try_quantize_mx_block};
import num.packed_int_codecs.{dot_t1_58_2bit, pack_fp4_slice, pack_fp6_slice, pack_i1_bipolar, pack_i4_slice, pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit, pack_t1_58_base3, unpack_i1_bipolar, unpack_i4_slice, unpack_sub_byte_signed, unpack_sub_byte_unsigned, unpack_t1_58_2bit, unpack_t1_58_base3, xnor_popcount_dot_i1};
local cid(c: FloatClass) -> int = match c { #nan -> 0, #negInf -> 1, #posInf -> 2, #negZero -> 3, #posZero -> 4, #subnormal -> 5, #normal -> 6 };
local at(a: [int], i: int) -> int = a[i] else #outOfBounds -> 0;
probe_f128(a: f64, b: f64, iv: int) -> int { fa = canon_f128_from_f64(a); fb = canon_f128_from_f64(b); fi = canon_f128_from_i64(iv); s = canon_f128_add_rne(fa, fb); d = canon_f128_sub_rne(fa, fb); p = canon_f128_mul_rne(fa, fb); q = canon_f128_div_rne(fa, fb); rt = canon_f128_from_total_order_key(canon_f128_total_order_key(fa)); h0 = bitXor(canon_f128_to_bits(s), canon_f128_to_bits(d)); h1 = bitXor(canon_f128_to_bits(p), canon_f128_to_bits(q)); h2 = bitXor(canon_f128_to_bits(fi), canon_f128_to_bits(rt)); h3 = bitXor(canon_f128_to_bits(canon_f128_next_up(fa)), canon_f128_to_bits(canon_f128_next_down(fa))); h4 = bitXor(f64_to_bits(canon_f128_to_f64(p)), canon_f128_to_f32_bits(q)); h5 = bitXor(canon_f128_to_bits(canon_f128_neg(fa)), canon_f128_to_bits(canon_f128_abs(fa))); bitAnd(bitXor(bitXor(bitXor(h0, h1), bitXor(h2, h3)), bitXor(h4, h5)) + cid(canon_f128_classify(fa)), shl(1, 62) - 1) }
probe_fmt(tag: int, val: f64, sat: int) -> int { fmt: FloatFormat = match float_format_from_tag(tag) { #none -> #f64, f -> f }; ov: OverflowMode = if sat != 0 then #saturate else #nonSaturate; sp = full_format_spec(fmt); enc = float_format_encode_f64_bits(fmt, val, ov); dec = f64_to_bits(float_format_decode_bits_to_f64(fmt, enc)); ulp_e = match float_format_ulp_exp_at(fmt, val) { #none -> -99999, e -> e }; mf = max_finite_bits_u128(fmt, false); pok = match float_format_parse(sp.canonical_name) { #none -> 0, f -> if f == fmt then 1 else 0 }; meta = sp.total_bits * 31 + sp.storage_bits * 17 + sp.exp_bits * 13 + sp.mant_bits * 7 + sp.bias * 5 + sp.emin * 3 + sp.emax * 2 + sp.unit_roundoff_neg_exp2 + sp.subnormal_eta_neg_exp2 + pok + (if int_eq(float_format_max_finite_rat(fmt).den, int_from_zed(1)) then 1 else 2); bitAnd(bitXor(bitXor(enc, dec), bitXor(mf, sp.canon_nan_bits)) + meta + ulp_e, shl(1, 62) - 1) }
probe_low_ord(tag: int, raw: int, num: int, den: int) -> int { fmt: FloatFormat = match float_format_from_tag(tag) { #none -> #f8e4m3fn, f -> f }; c = canonicalize_low_bits(fmt, raw); k = low_total_order_key(fmt, c); rt = low_key_to_bits(fmt, k); up = low_next_up(fmt, c); dn = low_next_down(fmt, c); rb = encode_ratio_to_format(fmt, int_from_zed(num), int_from_zed(den), false, #nonSaturate); db = f64_to_bits(decode_low_to_f64(fmt, c)); e8 = e8m0_from_max_abs_ocp_mx(f64(num) / f64(den), full_format_spec(fmt).emax); bitAnd(bitXor(bitXor(c, k), bitXor(rt, up)) + bitXor(dn, rb) + bitXor(db, e8), shl(1, 62) - 1) }
probe_mx(tag: int, seed: f64) -> int { fmt: FloatFormat = match float_format_from_tag(tag) { #none -> #f8e4m3fn, f -> f }; t = canon_tf32_from_f64(seed); ta = bitXor(canon_tf32_to_bits(canon_tf32_next_up(t)), canon_tf32_to_bits(canon_tf32_next_down(t))) + bitXor(canon_tf32_to_bits(canon_tf32_neg(t)), canon_tf32_to_bits(canon_tf32_abs(t))) + canon_tf32_total_order_key(t); vals = loop i { initial .out: [f64] = []; while i < 32; out' = out.push(f64(i - 16) * 0.375 + seed); }.out; blk = quantize_mx_block(fmt, vals); deq = dequantize_mx_block(blk); rej = match try_quantize_mx_block(#f16, vals) { #outOfRange -> 1, _ -> 0 }; sc = loop i { initial .acc = 0; while i < blk.codes.len; c = at(blk.codes, i); d = deq[i] else #outOfBounds -> 0.0; acc' = bitXor(acc * 31 + c, bitAnd(f64_to_bits(d), shl(1, 50) - 1)); }.acc; bitAnd(bitXor(ta, sc) + blk.scale.bits * 131 + rej, shl(1, 62) - 1) }
probe_packed(bits: int) -> int { e: [int] = []; lo = -shl(1, max(bits - 1, 0)); hi = shl(1, max(bits - 1, 0)) - 1; ps: [int] = pack_sub_byte_signed(bits, [lo, lo + 1, 0, hi]) else _ -> e; us: [int] = unpack_sub_byte_signed(bits, ps, 4) else _ -> e; pu: [int] = pack_sub_byte_unsigned(bits, [0, 1, shl(1, max(bits, 1)) - 1, 0]) else _ -> e; uu: [int] = unpack_sub_byte_unsigned(bits, pu, 4) else _ -> e; p4: [int] = pack_i4_slice([-8, -1, 0, 7]) else _ -> e; u4: [int] = unpack_i4_slice(p4, 4) else _ -> e; pb: [int] = pack_i1_bipolar([-1, 1, -1, 1, 1, -1, 1, -1]) else _ -> e; ub: [int] = unpack_i1_bipolar(pb, 8) else _ -> e; xd = xnor_popcount_dot_i1(pb, pb, 8) else _ -> -999; p2: [int] = pack_t1_58_2bit([-1, 0, 1, -1, 1]) else _ -> e; u2: [int] = unpack_t1_58_2bit(p2, 5) else _ -> e; dt = dot_t1_58_2bit(p2, [10, 20, 30, 40, 50]) else _ -> -999; p3: [int] = pack_t1_58_base3([-1, 0, 1, 1, 0, -1]) else _ -> e; u3: [int] = unpack_t1_58_base3(p3, 6) else _ -> e; pf4: [int] = pack_fp4_slice([0, 3, 7, 15]) else _ -> e; pf6: [int] = pack_fp6_slice([0, 17, 42, 63]) else _ -> e; at(ps, 0) * 3 + at(us, 0) * 5 + at(pu, 0) * 7 + at(uu, 2) * 11 + at(p4, 0) * 13 + at(u4, 3) * 17 + at(ub, 1) * 19 + xd * 23 + dt * 29 + at(u2, 2) * 31 + at(p3, 0) * 37 + at(u3, 5) * 41 + at(pf4, 0) * 43 + at(pf6, 0) * 47 }
bench_zero_alloc(n: int) -> int = loop i { initial .acc = 0; while i < n; raw = bitAnd(i * 37 + 11, 255); c = canonicalize_low_bits(#f8e4m3fn, raw); k = low_total_order_key(#f8e4m3fn, c); rt = low_key_to_bits(#f8e4m3fn, k); acc' = bitXor(acc + k + rt, low_total_order_key(#f4e2m1, bitAnd(raw, 15))); }.acc;
bench_mx_alloc(n: int) -> int { e: [int] = []; vals = loop i { initial .out: [f64] = []; while i < n; out' = out.push(f64((i mod 17) - 8) * 0.5); }.out; blk = quantize_mx_block(#f4e2m1, vals); packed: [int] = pack_fp4_slice(blk.codes) else _ -> e; packed.len * 257 + at(packed, 0) + at(packed, packed.len - 1) + blk.scale.bits }
main() -> int = if probe_f128(1.5, -0.25, 42) != 0 && probe_fmt(7, 3.25, 1) != 0 && probe_low_ord(7, 60, 7, 3) != 0 && probe_mx(7, 0.5) != 0 && probe_packed(4) != 0 then 1 else 0;
"#;

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn vi(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn copy_zed(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for e in fs::read_dir(src)? {
        let p = e?.path();
        let d = dst.join(p.file_name().ok_or("name")?);
        if p.is_dir() {
            copy_zed(&p, &d)?;
        } else if p.extension().and_then(|x| x.to_str()) == Some("zed") {
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

fn compile_probe(tag: &str) -> Result<(TempDirGuard, CompiledUnit), Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_num_lf_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let tmp = TempDirGuard(fs::canonicalize(&dir)?);
    fs::write(tmp.0.join("zed.manifest"), MANIFEST)?;
    copy_zed(&root().join("zed/selfhost/num"), &tmp.0.join("num"))?;
    let entry = tmp.0.join("probe.zed");
    fs::write(&entry, PROBE_ZED)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..Default::default()
    };
    let u = compile_workspace_file(&entry, cfg)?
        .compiled
        .ok_or("unit")?;
    assert!(!u.has_errors() && u.diagnostics.warning_count() == 0);
    Ok((tmp, u))
}

fn compile_jit(u: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let r = u.residual().ok_or("zir")?;
    let c = JitConfig {
        atoms: u.atoms,
        opt_level: OptLevel::Speed,
        ..Default::default()
    };
    Ok(JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        c,
    )?)
}

fn fid(u: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let r = u.residual().ok_or("zir")?;
    let sfx = format!("_pub_{name}");
    r.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| {
            let n = u.interner.resolve_or_empty(f.name);
            n == name || (n.starts_with("__zed_u") && n.ends_with(&sfx))
        })
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing `{name}`").into())
}

fn call_i64(
    jit: &JitModule,
    u: &CompiledUnit,
    name: &str,
    args: &[Value],
) -> Result<i64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned = Vec::with_capacity(args.len());
    for a in args {
        owned.push(kernel_to_word(&mut ctx, a)?);
    }
    let refs: Vec<&_> = owned.iter().collect();
    let out = jit.call_func_owned(fid(u, name)?, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    match &val {
        Value::Int(i) => Ok(i.to_i64().ok_or("overflow")?),
        o => Err(format!("{o:?}").into()),
    }
}

fn vf(x: f64) -> Value {
    Value::F64(zed_num::CanonF64::new(x))
}

#[test]
fn hygiene_eight_num_modules_over_500_110_filter_and_canon_fmt() -> TestRes {
    let (mut o500, mut o110, mut filt, mut brand, mut drift) = (0, 0, 0, 0, 0);
    for m in MODS.split_whitespace() {
        let t = fs::read_to_string(root().join(format!("zed/selfhost/num/{m}.zed")))?;
        o500 += usize::from(t.lines().count() > 500);
        for l in t.lines() {
            o110 += usize::from(l.chars().count() > 110);
            filt += usize::from(l.contains(".filter("));
            brand += usize::from(l.to_ascii_lowercase().contains(concat!("zed", "lang")));
        }
        let f = format_source_canonical_with_mode(FileId(0), &t, SyntaxMode::DotAssign)?.formatted;
        drift += usize::from(f != t);
    }
    assert_eq!((o500, o110, filt, brand, drift), (0, 0, 0, 0, 0));
    Ok(())
}

#[test]
fn four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let (_tmp, mut u) = compile_probe("four_way")?;
    let rep = verify_unit_differential("num_lowfloat_probe", &mut u, &OracleConfig::default())?;
    assert!(matches!(
        (
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str()
        ),
        ("int:1", "int:1", "int:1", "int:1")
    ));
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    for m in MODS.split_whitespace() {
        let c = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..Default::default()
        };
        let p = root().join(format!("zed/selfhost/num/{m}.zed"));
        let cw = compile_workspace_file(&p, c)?;
        assert!(!cw.has_errors(), "{m}: {:?}", cw.diagnostics);
        assert!(
            cw.compiled
                .and_then(|cu| cu.residual().map(|_| ()))
                .is_some()
        );
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf = std::env::temp_dir().join(format!("zed_num_lf_{}_{seq}.elf", std::process::id()));
    let mut cfg = BuildConfig::new(&elf);
    cfg.strip = true;
    let built = build_aot(&u, &cfg)?;
    let b = fs::read(&built.binary.path)?;
    let a = check_standalone_elf(&b, COMPILER_SYMBOL_DENYLIST, Some(MAX_STANDALONE_AOT_BYTES))?;
    assert_eq!((a.debug_bytes, extract_elf_rpaths(&b)), (0, Ok(Vec::new())));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:1");
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn check_f128_and_mx(jit: &JitModule, u: &CompiledUnit) -> TestRes {
    let mask = (1u128 << 62) - 1;
    let cases = [
        (1.5, -0.25, 42_i64),
        (0.0, -0.0, 0),
        (f64::MIN_POSITIVE / 16.0, 1e-300, -9_007_199_254_740_991),
        (1e308, 1e308, i64::MAX),
        (f64::INFINITY, -f64::INFINITY, i64::MIN),
        (f64::NAN, std::f64::consts::PI, -1),
    ];
    for (a, b, iv) in cases {
        let (fa, fb, fi) = (
            CanonF128::from_f64(a),
            CanonF128::from_f64(b),
            CanonF128::from_i64(iv),
        );
        let (s, d, p, q) = (
            fa.add_rne(fb),
            fa.sub_rne(fb),
            fa.mul_rne(fb),
            fa.div_rne(fb),
        );
        let rt = CanonF128::from_total_order_key(fa.total_order_key());
        let mut h =
            s.to_bits() ^ d.to_bits() ^ p.to_bits() ^ q.to_bits() ^ fi.to_bits() ^ rt.to_bits();
        h ^= fa.next_up().to_bits()
            ^ fa.next_down().to_bits()
            ^ fa.neg().to_bits()
            ^ fa.abs().to_bits();
        h ^= u128::from(p.to_f64().to_bits()) ^ u128::from(q.to_f32().to_bits());
        let want = (h.wrapping_add(fa.classify() as u128) & mask) as i64;
        assert_eq!(
            call_i64(jit, u, "probe_f128", &[vf(a), vf(b), vi(iv)])?,
            want
        );
    }
    let vals: Vec<f64> = (0..32).map(|i| f64::from(i - 16) * 0.375 + 0.5).collect();
    let t = CanonTf32::from_f64(0.5);
    let ta = i128::from(t.next_up().to_bits() ^ t.next_down().to_bits())
        + i128::from(t.neg().to_bits() ^ t.abs().to_bits())
        + i128::from(t.total_order_key());
    let rej = i128::from(try_quantize_mx_block(FloatFormat::F16, &vals).is_err());
    let fmts = [
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
    ];
    for fmt in fmts {
        let blk = quantize_mx_block(fmt, &vals);
        let sc = blk
            .codes
            .iter()
            .zip(dequantize_mx_block(&blk))
            .fold(0_i128, |a, (c, d)| {
                (a.wrapping_mul(31).wrapping_add(i128::from(*c)))
                    ^ i128::from(d.to_bits() & ((1u64 << 50) - 1))
            });
        let want =
            (((ta ^ sc) + i128::from(blk.scale.to_bits()) * 131 + rej) & (mask as i128)) as i64;
        assert_eq!(
            call_i64(jit, u, "probe_mx", &[vi(i64::from(fmt.tag())), vf(0.5)])?,
            want
        );
    }
    Ok(())
}

#[test]
fn lockstep_rust_vs_selfhost_f128_all_15_formats_and_packed_codecs() -> TestRes {
    let (_tmp, u) = compile_probe("lockstep_all")?;
    let jit = compile_jit(&u)?;
    check_f128_and_mx(&jit, &u)?;
    for fmt in FloatFormat::ALL {
        let s = fmt.spec();
        let mut meta = i128::from(s.total_bits) * 31
            + i128::from(s.storage_bits) * 17
            + i128::from(s.exp_bits) * 13;
        meta += i128::from(s.mant_bits) * 7
            + i128::from(s.bias) * 5
            + i128::from(s.emin) * 3
            + i128::from(s.emax) * 2;
        meta += i128::from(s.unit_roundoff_neg_exp2) + i128::from(s.subnormal_eta_neg_exp2);
        meta += i128::from(FloatFormat::parse(s.canonical_name) == Some(fmt));
        meta += if fmt.max_finite_rat().den() == Int::one() {
            1
        } else {
            2
        };
        let mf = fmt.encode_f64_bits(f64::INFINITY, OverflowMode::Saturate);
        for &v in &[0.0, -0.0, 1.5, -6.25, 240.0, 500.0, 1e-5, f64::INFINITY] {
            for sat in [false, true] {
                let ov = if sat {
                    OverflowMode::Saturate
                } else {
                    OverflowMode::NonSaturate
                };
                let enc = fmt.encode_f64_bits(v, ov);
                let dec = u128::from(fmt.decode_bits_to_f64(enc).to_bits());
                let ulp = i128::from(fmt.ulp_exp_at(v).unwrap_or(-99_999));
                let w = ((((enc ^ dec) ^ (mf ^ s.canon_nan_bits)) as i128)
                    .wrapping_add(meta)
                    .wrapping_add(ulp)
                    & ((1i128 << 62) - 1)) as i64;
                assert_eq!(
                    call_i64(
                        &jit,
                        &u,
                        "probe_fmt",
                        &[vi(i64::from(fmt.tag())), vf(v), vi(i64::from(sat))]
                    )?,
                    w,
                    "{fmt} {v} {sat}"
                );
            }
        }
    }
    for bits in 2_u8..=7 {
        let (lo, hi) = (-(1_i16 << (bits - 1)), (1_i16 << (bits - 1)) - 1);
        let ps = pack_sub_byte_signed(bits, &[lo, lo + 1, 0, hi])?;
        let us = unpack_sub_byte_signed(bits, &ps, 4)?;
        let pu = pack_sub_byte_unsigned(bits, &[0, 1, (1_u16 << bits) - 1, 0])?;
        let uu = unpack_sub_byte_unsigned(bits, &pu, 4)?;
        let p4 = pack_i4_slice(&[-8, -1, 0, 7])?;
        let u4 = unpack_i4_slice(&p4, 4)?;
        let pb = pack_i1_bipolar(&[-1, 1, -1, 1, 1, -1, 1, -1])?;
        let ub = unpack_i1_bipolar(&pb, 8)?;
        let xd = xnor_popcount_dot_i1(&pb, &pb, 8)?;
        let p2 = pack_t1_58_2bit(&[-1, 0, 1, -1, 1])?;
        let u2 = unpack_t1_58_2bit(&p2, 5)?;
        let dt = dot_t1_58_2bit(&p2, &[10, 20, 30, 40, 50])?;
        let p3 = pack_t1_58_base3(&[-1, 0, 1, 1, 0, -1])?;
        let u3 = unpack_t1_58_base3(&p3, 6)?;
        let pf4 = pack_fp4_slice(&[0, 3, 7, 15])?;
        let pf6 = pack_fp6_slice(&[0, 17, 42, 63])?;
        let mut w = i64::from(ps[0]) * 3
            + i64::from(us[0]) * 5
            + i64::from(pu[0]) * 7
            + i64::from(uu[2]) * 11;
        w += i64::from(p4[0]) * 13
            + i64::from(u4[3]) * 17
            + i64::from(ub[1]) * 19
            + xd * 23
            + dt * 29;
        w += i64::from(u2[2]) * 31
            + i64::from(p3[0]) * 37
            + i64::from(u3[5]) * 41
            + i64::from(pf4[0]) * 43
            + i64::from(pf6[0]) * 47;
        assert_eq!(
            call_i64(&jit, &u, "probe_packed", &[vi(i64::from(bits))])?,
            w
        );
    }
    Ok(())
}

fn check_pmu(r: &ScalingReport, b: BytesExpectation) -> TestRes {
    eprintln!(
        "[num_lf_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?}",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_ratio
    );
    r.assert_bytes(b)?;
    r.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(r.work_ratio <= 10.5);
    Ok(())
}

#[test]
fn pmu_core0_scaling_1x_to_8x_lowfloat_f128_and_packed_codecs() -> TestRes {
    let (_tmp, u) = compile_probe("pmu_scaling")?;
    let jit = compile_jit(&u)?;
    for (fn_name, label, bexp) in [
        (
            "bench_zero_alloc",
            "selfhost_lowfloat_order_256_to_2048",
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_mx_alloc",
            "selfhost_mx_fp4_pack_256_to_2048",
            BytesExpectation::MustAllocate,
        ),
    ] {
        let f = fid(&u, fn_name)?;
        let r = check_scaling(
            label,
            256,
            5,
            |n| {
                (
                    RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                    OwnedWord::int(n as i64),
                )
            },
            |(c, a)| {
                let mut ctx = c.borrow_mut();
                let out = jit
                    .call_func_owned(f, &mut ctx, &[a])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                let v = out.as_int().unwrap_or(0);
                let _ = ctx.heap.release(out);
                assert_eq!(ctx.heap.live_objects(), 0);
                black_box(v)
            },
        )?;
        check_pmu(&r, bexp)?;
    }
    let rr = check_scaling(
        "rust_f128_tf32_zero_alloc_512_to_4096",
        512,
        5,
        |n| n as u64,
        |&n| {
            (0..n).fold(0_u128, |a, i| {
                let g = CanonF128::from_i64(i as i64 + 1)
                    .add_rne(CanonF128::from_f64(1.25))
                    .mul_rne(CanonF128::from_f64(0.5));
                a ^ g.to_bits() ^ u128::from(CanonTf32::from_f64(g.to_f64()).to_bits())
            })
        },
    )?;
    check_pmu(&rr, BytesExpectation::ExpectZero)
}

#[test]
fn pmu_and_elf_fail_closed_negative_controls() -> TestRes {
    let a = check_scaling(
        "num_lf_neg_expect_zero_alloc",
        128,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        a.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let q = check_scaling(
        "num_lf_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut s = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(q, Err(BenchError::WorkLimitExceeded { .. })));
    let fake = vec![0_u8; usize::try_from(MAX_STANDALONE_AOT_BYTES + 16)?];
    assert!(
        check_standalone_elf(
            &fake,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES)
        )
        .is_err()
    );
    Ok(())
}

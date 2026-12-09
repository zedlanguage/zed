//! End-to-end verification of the pure-Zed GPU & distributed numerical verifier
//! (`R9-02b/gpu-verify`):
//! - `zed/backend/gpu_verify/ozaki_cert.zed` (all 4 Ozaki II `l`-limb tables, `BilinearCert`, SKU accumulators)
//! - `zed/backend/gpu_verify/nan_provenance.zed` (`--debug-nan-origin` first-stage provenance & disabled parity)
//! - `zed/backend/gpu_verify/error_audit.zed` (CDNA3 FP8 FNUZ, OCP MXFP6, NVFP4, Fixed, `@approx` error audit)
//! - `zed/backend/gpu_verify.zed` (pre-emission policy & `1 == 2 == 4 == 8` IEEE-754 cross-device parity)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, find_disallowed_symbols, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_verify::{
    BilinearCert, FactorEntry, Grade, RingScope, TensorEntry, karatsuba_2limb_cert,
    toom_cook_3way_cert, verify_bilinear_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MODULE_PATHS: [&str; 4] = [
    "zed/backend/gpu_verify/ozaki_cert.zed",
    "zed/backend/gpu_verify/nan_provenance.zed",
    "zed/backend/gpu_verify/error_audit.zed",
    "zed/backend/gpu_verify.zed",
];

// Shared Ozaki II 4-alphabet table audit + error-bound verification batch driver
// verified here (4-way parity) and in `r9_gpu_verify_scaling.rs` (pinned PMU 1x -> 8x).
const OZAKI_ERROR_BENCH_DRIVER: &str = r#"
gpu_bench_ozaki_and_error_batch(n: int) -> int =
    if n < 4 {
        -1
    } else {
        local oz = loop {
            initial k = 0;
            initial ok = true;
            initial acc = 0;
            while k < n && ok;
            local r3 = k mod 3;
            local alpha = if r3 == 0 { 1 } else if r3 == 1 { 2 } else { 4 };
            local step = match ozaki_cert_verify_builtin(1, alpha) {
                #targetBlocker -> -1,
                #invalidTableShape -> -2,
                #nonCoprimeModuli -> -3,
                #insufficientDynamicRange -> -4,
                #invalidGarnerInverse -> -5,
                #invalidBilinearCert -> -6,
                vc -> vc.modulus_count + vc.bilinear_rank,
            };
            ok' = step > 0;
            acc' = if step > 0 { acc + step } else { acc };
            k' = k + 1;
        };
        local ea = audit_bench_error_bounds(n * 4);
        if oz.ok && ea > 0 { oz.acc + ea } else { -7 }
    };
"#;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_gpu_verify_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source(name, src)?;
    let fmt2 = format_source(name, &fmt1.formatted)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn verify_four_way_and_elf_audit(
    tag_name: &str,
    src: &str,
    expected_canonical: &str,
    expected_surface: &str,
) -> TestRes {
    let unit = compile_checked_default(&format!("{tag_name}.zed"), src)?;
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(
        rep.kernel_canonical, expected_canonical,
        "[{tag_name}] kernel"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, expected_canonical,
        "[{tag_name}] pre-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "[{tag_name}] post-PE"
    );
    assert_eq!(rep.aot_canonical, expected_canonical, "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag_name)?;
    let exe_path = tmp.path().join(tag_name);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&linked.path)?;

    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let disallowed = find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "[{tag_name}] disallowed symbols leaked: {disallowed:?}"
    );
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected_canonical);

    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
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
    let res = jit.call_entry_owned(&mut ctx)?;
    let surf = {
        let w = res.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(res)?;
    assert_eq!(surf, expected_surface);
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag_name}] heap leak");
    eprintln!(
        "[r9_gpu_verify] 4-way + ELF OK: {tag_name} ({} B < 1 MB, 0 compiler syms, live=0)",
        summary.total_bytes
    );
    Ok(())
}

fn call_jit_surface(
    unit: &CompiledUnit,
    jit: &JitModule,
    fn_name: &str,
    arg_int: i64,
) -> Result<String, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arg = OwnedWord::int(arg_int);
    let refs = [&arg];
    let out = jit.call_by_name_owned(sym, &mut ctx, &refs)?;
    let s = {
        let w = out.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] heap leak");
    Ok(s)
}

fn parse_surface_int_vec(rendered: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let inner = rendered
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("expected bracketed int list, got `{rendered}`"))?;
    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for tok in inner.split(',') {
        out.push(tok.trim().parse::<i64>()?);
    }
    Ok(out)
}

fn flat_to_sparse_factors(rows: u32, rank: u32, flat: &[i64]) -> Vec<FactorEntry> {
    let mut entries = Vec::new();
    for r in 0..rank {
        for idx in 0..rows {
            let val = flat[(idx * rank + r) as usize];
            if val != 0 {
                entries.push(FactorEntry::new(r, idx, val));
            }
        }
    }
    entries
}

fn poly_mul_target(dim_l: u32) -> Vec<TensorEntry> {
    let mut entries = Vec::new();
    for i in 0..dim_l {
        for j in 0..dim_l {
            entries.push(TensorEntry::new(i, j, i + j, 1));
        }
    }
    entries
}

#[test]
fn r9_gpu_verify_all_four_modules_parse_format_loc_and_check_cleanly() -> TestRes {
    let mut combined = String::new();
    for rel in MODULE_PATHS {
        let src = read_zed_file(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc} lines)");
        let _ = compile_checked_default(rel, &src)?;
        combined.push_str(&src);
        combined.push('\n');
    }
    let _ = compile_checked_default("gpu_verify_combined.zed", &combined)?;
    Ok(())
}

#[test]
fn r9_gpu_verify_ozaki_bilinear_certs_rust_zed_verify_cross_check() -> TestRes {
    let src = read_zed_file("zed/backend/gpu_verify/ozaki_cert.zed")?;
    let unit = compile_checked_default("ozaki_cert.zed", &src)?;
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;

    // Cross-verify ALL 4 Ozaki II alphabets (1=INT8, 2=FP8, 3=FP6, 4=FP4) against Rust `zed_verify::verify_bilinear_cert`.
    for alpha in 1_i64..=4 {
        let dim_l = call_jit_surface(&unit, &jit, "ozaki_cert_limbs_for", alpha)?.parse::<u32>()?;
        let rank = call_jit_surface(&unit, &jit, "ozaki_cert_rank_for", alpha)?.parse::<u32>()?;
        let scale = call_jit_surface(&unit, &jit, "ozaki_cert_scale_for", alpha)?.parse::<i64>()?;
        let u_flat =
            parse_surface_int_vec(&call_jit_surface(&unit, &jit, "ozaki_cert_u_for", alpha)?)?;
        let v_flat =
            parse_surface_int_vec(&call_jit_surface(&unit, &jit, "ozaki_cert_v_for", alpha)?)?;
        let w_flat =
            parse_surface_int_vec(&call_jit_surface(&unit, &jit, "ozaki_cert_w_for", alpha)?)?;

        let dim_c = 2 * dim_l - 1;
        let cert = BilinearCert {
            dim_a: dim_l,
            dim_b: dim_l,
            dim_c,
            rank_count: rank,
            scale: Int::from(scale),
            target: poly_mul_target(dim_l),
            u: flat_to_sparse_factors(dim_l, rank, &u_flat),
            v: flat_to_sparse_factors(dim_l, rank, &v_flat),
            w: flat_to_sparse_factors(dim_c, rank, &w_flat),
        };

        let report = verify_bilinear_cert(&cert)?;
        assert_eq!(report.grade, Grade::Proved, "alpha={alpha} must be Proved");
        if scale == 1 {
            assert_eq!(report.ring_scope, RingScope::AllCommutativeRings);
        } else {
            assert_eq!(
                report.ring_scope,
                RingScope::RequiresInvertibleScale(Int::from(scale))
            );
        }

        // Exact structural equality with checked-in zed-verify catalog certs for FP8 Karatsuba & FP6 Toom-3.
        if alpha == 2 {
            assert_eq!(cert, karatsuba_2limb_cert());
        } else if alpha == 3 {
            assert_eq!(cert, toom_cook_3way_cert());
        }

        // Tampered copy MUST be rejected by `zed_verify::verify_bilinear_cert` (0 false accepts).
        let mut tampered = cert;
        tampered.w[0].value = Int::from(99);
        assert!(
            verify_bilinear_cert(&tampered).is_err(),
            "tampered Ozaki II BilinearCert alpha={alpha} must fail closed"
        );
    }
    Ok(())
}

#[test]
fn r9_gpu_verify_ozaki_four_tables_and_ten_seeded_tamper_mutations() -> TestRes {
    let base = read_zed_file("zed/backend/gpu_verify/ozaki_cert.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    // 1. Admitted Ozaki II tables (INT8/FP8/FP4) pass on Blackwell (1) & CDNA4 (3); FP6 (3) blocked; INT8 passes on Hopper (2) & Metal (4).
    local valid_alphas = [1, 2, 4];
    local bw_ok = loop {{
        initial idx = 0;
        initial ok = true;
        while idx < 3 && ok;
        local a = valid_alphas[idx] else #outOfBounds -> 1;
        ok' = match ozaki_cert_verify_builtin(1, a) {{
            #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
            #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
            vc -> vc.alphabet_id == a && vc.cert_digest > 0 && (a != 2 || vc.k_max == 32768),
        }};
        idx' = idx + 1;
    }}.ok && match ozaki_cert_verify_builtin(1, 3) {{ #targetBlocker -> true, _ -> false }};
    local cdna4_ok = loop {{
        initial idx = 0;
        initial ok = true;
        while idx < 3 && ok;
        local a = valid_alphas[idx] else #outOfBounds -> 1;
        ok' = match ozaki_cert_verify_builtin(3, a) {{
            #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
            #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
            vc -> vc.accum_bits >= 24,
        }};
        idx' = idx + 1;
    }}.ok && match ozaki_cert_verify_builtin(3, 3) {{ #targetBlocker -> true, _ -> false }};
    local hopper_int8 = match ozaki_cert_verify_builtin(2, 1) {{
        #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
        #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
        vc -> vc.accum_bits == 31,
    }};
    local metal_int8 = match ozaki_cert_verify_builtin(4, 1) {{
        #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
        #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
        vc -> vc.accum_bits == 31,
    }};

    // 2. Hopper sm_90 (2), Metal (4), and Unverified (5) statically block FP8, FP6, FP4 (#targetBlocker).
    local blocked_ok = match ozaki_cert_verify_builtin(2, 2) {{ #targetBlocker -> true, _ -> false }}
        && match ozaki_cert_verify_builtin(2, 3) {{ #targetBlocker -> true, _ -> false }}
        && match ozaki_cert_verify_builtin(2, 4) {{ #targetBlocker -> true, _ -> false }}
        && match ozaki_cert_verify_builtin(4, 2) {{ #targetBlocker -> true, _ -> false }}
        && match ozaki_cert_verify_builtin(5, 4) {{ #targetBlocker -> true, _ -> false }};

    // 3. Ten seeded table tamper mutations (0 false accepts!).
    local m16 = ozaki_cert_moduli_for(2);
    local i16 = ozaki_cert_garner_invs(m16);
    local u2 = ozaki_cert_u_for(2);
    local v2 = ozaki_cert_v_for(2);
    local w2 = ozaki_cert_w_for(2);

    // M1: duplicate modulus
    local m_dup = m16.set(1, 251) else #outOfBounds -> m16;
    local t1 = match ozaki_cert_verify_table(1, 2, m_dup, i16, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #nonCoprimeModuli -> true, _ -> false,
    }};
    // M2: non-coprime composite moduli within ceiling <= 251 (gcd(35, 21) == 7 != 1)
    local m_comp0 = m16.set(0, 21) else #outOfBounds -> m16;
    local m_comp = m_comp0.set(1, 35) else #outOfBounds -> m_comp0;
    local t2 = match ozaki_cert_verify_table(1, 2, m_comp, i16, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #nonCoprimeModuli -> true, _ -> false,
    }};
    // M3: modulus sharing factor with bilinear scale=6 (168 divisible by 6)
    local m_sc = m16.set(15, 168) else #outOfBounds -> m16;
    local t3 = match ozaki_cert_verify_table(1, 1, m_sc, i16, 1024, 53, 1, 1, 6, [1], [1], [6]) {{
        #nonCoprimeModuli -> true, _ -> false,
    }};
    // M4: degenerate modulus m = 1
    local m_one = m16.set(0, 1) else #outOfBounds -> m16;
    local t4 = match ozaki_cert_verify_table(1, 2, m_one, i16, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #nonCoprimeModuli -> true, _ -> false,
    }};
    // M5: truncated moduli list (insufficient dynamic range P <= 2*K*2^106)
    local m_short = m16.slice(0, 8);
    local i_short = ozaki_cert_garner_invs(m_short);
    local t5 = match ozaki_cert_verify_table(1, 2, m_short, i_short, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #insufficientDynamicRange -> true, _ -> false,
    }};
    // M6: excess k_max overflowing product margin (fits INT32 accum 100000*127^2 < 2^31 - 1)
    local t6 = match ozaki_cert_verify_table(1, 1, m16, i16, 100000, 53, 1, 1, 1, [1], [1], [1]) {{
        #insufficientDynamicRange -> true, _ -> false,
    }};
    // M7: tampered Garner inverse weight invs[3] + 1
    local i_bad3 = i16.set(3, (i16[3] else #outOfBounds -> 0) + 1) else #outOfBounds -> i16;
    local t7 = match ozaki_cert_verify_table(1, 2, m16, i_bad3, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #invalidGarnerInverse -> true, _ -> false,
    }};
    // M8: tampered base Garner inverse invs[0] = 2
    local i_bad0 = i16.set(0, 2) else #outOfBounds -> i16;
    local t8 = match ozaki_cert_verify_table(1, 2, m16, i_bad0, 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #invalidGarnerInverse -> true, _ -> false,
    }};
    // M9: tampered U entry in Karatsuba bilinear form
    local u2_bad = u2.set(2, 2) else #outOfBounds -> u2;
    local t9 = match ozaki_cert_verify_table(1, 2, m16, i16, 32768, 53, 2, 3, 1, u2_bad, v2, w2) {{
        #invalidBilinearCert -> true, _ -> false,
    }};
    // M10: tampered W entry / wrong scale in FP4 subset rank-6 bilinear form
    local m23 = ozaki_cert_moduli_for(4);
    local i23 = ozaki_cert_garner_invs(m23);
    local u4 = ozaki_cert_u_for(4);
    local v4 = ozaki_cert_v_for(4);
    local w4_bad = ozaki_cert_w_for(4).set(7, 0) else #outOfBounds -> ozaki_cert_w_for(4);
    local t10 = match ozaki_cert_verify_table(1, 4, m23, i23, 16384, 53, 3, 6, 1, u4, v4, w4_bad) {{
        #invalidBilinearCert -> true, _ -> false,
    }};

    // M11: oversized modulus 2^125 rejected fail-closed (#invalidTableShape)
    local t11 = match ozaki_cert_verify_table(1, 2, [shl(1, 125)], [1], 32768, 53, 2, 3, 1, u2, v2, w2) {{
        #invalidTableShape -> true, _ -> false,
    }};
    // M12: FP4 with moduli <= 251 exceeding FP4 ceiling 83 rejected fail-closed (#invalidTableShape)
    local t12 = match ozaki_cert_verify_table(1, 4, m16, i16, 16384, 53, 3, 6, 1, u4, v4, ozaki_cert_w_for(4)) {{
        #invalidTableShape -> true, _ -> false,
    }};
    // M13: hardware accumulator overflow (65536 * 16^2 = 16,777,216 > 2^24 - 1) -> #targetBlocker
    local t13 = match ozaki_cert_verify_table(1, 2, m16, i16, 65536, 53, 2, 3, 1, u2, v2, w2) {{
        #targetBlocker -> true, _ -> false,
    }};

    // 4. O(1) pre-verified certificate digest lookup table + malformed mask/len guard.
    local tbl = ozaki_cert_table_build(64, 32);
    local o1_ok = ozaki_cert_lookup_o1(tbl[0], tbl[1], tbl[2], 5, 1) > 0
        && ozaki_cert_lookup_o1(tbl[0], tbl[1], tbl[2], 999, 1) == -1
        && ozaki_cert_lookup_o1(tbl[0], tbl[1], 62, 5, 1) == -2
        && ozaki_cert_lookup_o1(tbl[0].slice(0, 16), tbl[1], tbl[2], 5, 1) == -2
        && ozaki_cert_bench_o1_lookup_tbl(tbl, 32) > 0;

    if bw_ok && cdna4_ok && hopper_int8 && metal_int8 && blocked_ok
        && t1 && t2 && t3 && t4 && t5 && t6 && t7 && t8 && t9 && t10 && t11 && t12 && t13 && o1_ok
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_gpu_verify_ozaki_cert", &src, "int:1", "1")
}

#[test]
fn r9_gpu_verify_nan_provenance_exact_bits_and_disabled_parity() -> TestRes {
    let bits_pos_zero = 0.0_f64.to_bits();
    let bits_neg_zero = (-0.0_f64).to_bits();
    let bits_one = 1.0_f64.to_bits();
    let bits_neg_one = (-1.0_f64).to_bits();
    let bits_3_5 = 3.5_f64.to_bits();
    let bits_pos_inf = f64::INFINITY.to_bits();
    let bits_neg_inf = f64::NEG_INFINITY.to_bits();

    let base = read_zed_file("zed/backend/gpu_verify/nan_provenance.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    // 1. Exact IEEE-754 f64::to_bits() parity against Rust reference constants.
    local bits_ok = nan_f64_to_ieee_bits(0.0) == {bits_pos_zero}
        && nan_f64_to_ieee_bits(-0.0) == {bits_neg_zero}
        && nan_f64_to_ieee_bits(1.0) == {bits_one}
        && nan_f64_to_ieee_bits(-1.0) == {bits_neg_one}
        && nan_f64_to_ieee_bits(3.5) == {bits_3_5}
        && nan_f64_to_ieee_bits(1.0 / 0.0) == {bits_pos_inf}
        && nan_f64_to_ieee_bits(-1.0 / 0.0) == {bits_neg_inf};

    // 2. First-origin pinpointing on 0.0 / 0.0 followed by downstream propagation.
    local p_div0 = [
        NanStage(stage_id: 10, op_kind: 1, lane_id: 0, arg_a: 2.0, arg_b: 1.5, raw_code: 0),
        NanStage(stage_id: 11, op_kind: 4, lane_id: 3, arg_a: 0.0, arg_b: 0.0, raw_code: 0),
        NanStage(stage_id: 12, op_kind: 8, lane_id: 3, arg_a: 0.0, arg_b: 5.0, raw_code: 0),
    ];
    local r_div0_on = nan_run_pipeline(p_div0, true);
    local r_div0_off = nan_run_pipeline(p_div0, false);
    local o_div0 = r_div0_on[1];
    local div0_ok = o_div0.found && o_div0.stage_id == 11 && o_div0.op_kind == 4
        && o_div0.lane_id == 3 && o_div0.result_kind == 1
        && o_div0.a_bits == {bits_pos_zero} && o_div0.b_bits == {bits_pos_zero}
        && !r_div0_off[1].found
        && nan_f64_to_ieee_bits(r_div0_on[0]) == nan_f64_to_ieee_bits(r_div0_off[0]);

    // 3. First-origin pinpointing on +Inf - +Inf.
    local p_infsub = [
        NanStage(stage_id: 20, op_kind: 2, lane_id: 5, arg_a: 1.0 / 0.0, arg_b: 1.0 / 0.0, raw_code: 0),
        NanStage(stage_id: 21, op_kind: 8, lane_id: 5, arg_a: 0.0, arg_b: 1.0, raw_code: 0),
    ];
    local r_infsub = nan_run_pipeline(p_infsub, true);
    local o_infsub = r_infsub[1];
    local infsub_ok = o_infsub.found && o_infsub.stage_id == 20 && o_infsub.op_kind == 2
        && o_infsub.lane_id == 5 && o_infsub.result_kind == 1
        && o_infsub.a_bits == {bits_pos_inf} && o_infsub.b_bits == {bits_pos_inf};

    // 4. First-origin pinpointing on sqrt(-1.0).
    local p_sqrt = [
        NanStage(stage_id: 30, op_kind: 5, lane_id: 9, arg_a: -1.0, arg_b: 0.0, raw_code: 0),
    ];
    local o_sqrt = nan_run_pipeline(p_sqrt, true)[1];
    local sqrt_ok = o_sqrt.found && o_sqrt.stage_id == 30 && o_sqrt.op_kind == 5
        && o_sqrt.lane_id == 9 && o_sqrt.result_kind == 1
        && o_sqrt.a_bits == {bits_neg_one} && o_sqrt.b_bits == 0;

    // 5. First-origin pinpointing on CDNA3 fp8_e4m3fnuz 0x80 (128) & +Inf on 1.0 / 0.0.
    local p_fnuz = [
        NanStage(stage_id: 40, op_kind: 6, lane_id: 1, arg_a: 0.0, arg_b: 0.0, raw_code: 64),
        NanStage(stage_id: 41, op_kind: 6, lane_id: 7, arg_a: 0.0, arg_b: 0.0, raw_code: 128),
    ];
    local o_fnuz = nan_run_pipeline(p_fnuz, true)[1];
    local fnuz_ok = o_fnuz.found && o_fnuz.stage_id == 41 && o_fnuz.op_kind == 6
        && o_fnuz.lane_id == 7 && o_fnuz.result_kind == 1 && o_fnuz.a_bits == 128;

    local p_inf = [
        NanStage(stage_id: 50, op_kind: 4, lane_id: 2, arg_a: 1.0, arg_b: 0.0, raw_code: 0),
    ];
    local o_inf = nan_run_pipeline(p_inf, true)[1];
    local inf_ok = o_inf.found && o_inf.stage_id == 50 && o_inf.op_kind == 4
        && o_inf.result_kind == 2 && o_inf.a_bits == {bits_one} && o_inf.b_bits == 0;

    // 6. Unknown op_kind fails closed to NaN with accurate provenance.
    local p_unk = [
        NanStage(stage_id: 60, op_kind: 99, lane_id: 4, arg_a: 1.0, arg_b: 3.5, raw_code: 0),
    ];
    local r_unk = nan_run_pipeline(p_unk, true);
    local o_unk = r_unk[1];
    local unk_ok = nan_is_nan(r_unk[0]) && o_unk.found && o_unk.stage_id == 60
        && o_unk.op_kind == 99 && o_unk.lane_id == 4 && o_unk.result_kind == 1
        && o_unk.a_bits == {bits_one} && o_unk.b_bits == {bits_3_5};

    // 7. Finite pipeline bit-identical output disabled vs enabled + scaling smoke checks.
    local p_fin = [
        NanStage(stage_id: 0, op_kind: 1, lane_id: 0, arg_a: 1.5, arg_b: 2.0, raw_code: 0),
        NanStage(stage_id: 1, op_kind: 8, lane_id: 0, arg_a: 0.0, arg_b: 0.25, raw_code: 0),
    ];
    local fin_on = nan_run_pipeline(p_fin, true);
    local fin_off = nan_run_pipeline(p_fin, false);
    local fin_ok = !fin_on[1].found && !fin_off[1].found
        && nan_f64_to_ieee_bits(fin_on[0]) == nan_f64_to_ieee_bits(fin_off[0]);
    local smoke_ok = nan_bench_provenance_scan(32) > 0 && nan_bench_disabled_bypass_o1(1024) > 0;

    if bits_ok && div0_ok && infsub_ok && sqrt_ok && fnuz_ok && inf_ok && unk_ok && fin_ok && smoke_ok
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_gpu_verify_nan_provenance", &src, "int:1", "1")
}

#[test]
fn r9_gpu_verify_error_audit_all_carriers_and_fail_closed() -> TestRes {
    let base = read_zed_file("zed/backend/gpu_verify/error_audit.zed")?;
    let src = format!(
        r#"{base}

main() -> int = {{
    local refs = [1.25, -2.5, 3.75, 0.5];
    local fp8_e4 = [
        audit_quantize_fp8_e4m3fnuz(1.25),
        audit_quantize_fp8_e4m3fnuz(-2.5),
        audit_quantize_fp8_e4m3fnuz(3.75),
        audit_quantize_fp8_e4m3fnuz(0.5),
    ];
    local fp8_e5 = [
        audit_quantize_fp8_e5m2fnuz(1.25),
        audit_quantize_fp8_e5m2fnuz(-2.5),
        audit_quantize_fp8_e5m2fnuz(3.75),
        audit_quantize_fp8_e5m2fnuz(0.5),
    ];
    local mxfp6 = [
        audit_quantize_mxfp6_e2m3(1.25, 0),
        audit_quantize_mxfp6_e2m3(-2.5, 0),
        audit_quantize_mxfp6_e2m3(3.75, 0),
        audit_quantize_mxfp6_e2m3(0.5, 0),
    ];
    local nvfp4 = [
        audit_quantize_nvfp4_e2m1(1.25, 1.0),
        audit_quantize_nvfp4_e2m1(-2.5, 1.0),
        audit_quantize_nvfp4_e2m1(3.75, 1.0),
        audit_quantize_nvfp4_e2m1(0.5, 1.0),
    ];
    local fixed = [
        audit_quantize_fixed_q16(1.25),
        audit_quantize_fixed_q16(-2.5),
        audit_quantize_fixed_q16(3.75),
        audit_quantize_fixed_q16(0.5),
    ];
    local rcp_refs = [1.0 / 1.25, 1.0 / 2.5, 1.0 / 3.75, 1.0 / 0.5];
    local rcp_aps = [
        audit_fast_rcp_nr(1.25, 4),
        audit_fast_rcp_nr(2.5, 4),
        audit_fast_rcp_nr(3.75, 4),
        audit_fast_rcp_nr(0.5, 4),
    ];

    // 1. All 6 carriers pass within calibrated opt-in budgets (and Fixed passes inside @cryptosafe).
    local ok1 = match audit_error_bounds(1, true, false, 0.1, 0.25, refs, fp8_e4) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed && r.sample_count == 4,
    }};
    local ok2 = match audit_error_bounds(2, true, false, 0.2, 0.5, refs, fp8_e5) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed,
    }};
    local ok3 = match audit_error_bounds(3, true, false, 0.1, 0.25, refs, mxfp6) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed,
    }};
    local ok4 = match audit_error_bounds(4, true, false, 0.3, 1.0, refs, nvfp4) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed,
    }};
    local ok5 = match audit_error_bounds(5, true, true, 0.0001, 0.0001, refs, fixed) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed,
    }};
    local ok6 = match audit_error_bounds(6, true, false, 0.000001, 0.000001, rcp_refs, rcp_aps) {{
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #errorBoundExceeded -> false, #invalidAuditBudget -> false, #nonFiniteSample -> false,
        r -> r.passed,
    }};

    // 2. Fail-closed rejections: budget exceeded, silent downgrade, @cryptosafe violation, non-finite, bad budget.
    local rej_exceed = match audit_error_bounds(4, true, false, 0.0001, 0.0001, refs, nvfp4) {{
        #errorBoundExceeded -> true, _ -> false,
    }};
    local rej_silent = match audit_error_bounds(1, false, false, 0.1, 0.25, refs, fp8_e4) {{
        #silentPrecisionDowngrade -> true, _ -> false,
    }};
    local rej_crypto_fp8 = match audit_error_bounds(1, true, true, 0.1, 0.25, refs, fp8_e4) {{
        #cryptosafeViolation -> true, _ -> false,
    }};
    local rej_crypto_approx = match audit_error_bounds(6, true, true, 0.001, 0.001, rcp_refs, rcp_aps) {{
        #cryptosafeViolation -> true, _ -> false,
    }};
    local rej_nan = match audit_error_bounds(1, true, false, 0.1, 0.25, [1.0], [0.0 / 0.0]) {{
        #nonFiniteSample -> true, _ -> false,
    }};
    local rej_bad_b = match audit_error_bounds(1, true, false, -0.1, 0.25, refs, fp8_e4) {{
        #invalidAuditBudget -> true, _ -> false,
    }};
    // Upper-half Fixed(16, 16) dynamic range regression (|x| > 16384.0).
    local fixed_hi_ok = audit_quantize_fixed_q16(20000.0) == 20000.0
        && audit_quantize_fixed_q16(-32767.0) == -32767.0
        && audit_quantize_fixed_q16(32767.0) == 32767.0;
    local smoke_ok = audit_bench_error_bounds(32) > 0;

    if ok1 && ok2 && ok3 && ok4 && ok5 && ok6
        && rej_exceed && rej_silent && rej_crypto_fp8 && rej_crypto_approx
        && rej_nan && rej_bad_b && fixed_hi_ok && smoke_ok
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_gpu_verify_error_audit", &src, "int:1", "1")
}

#[test]
fn r9_gpu_verify_facade_and_ozaki_error_batch_four_way() -> TestRes {
    let oz = read_zed_file("zed/backend/gpu_verify/ozaki_cert.zed")?;
    let ea = read_zed_file("zed/backend/gpu_verify/error_audit.zed")?;
    let gv = read_zed_file("zed/backend/gpu_verify.zed")?;
    let src = format!(
        r#"{oz}
{ea}
{gv}
{OZAKI_ERROR_BENCH_DRIVER}

main() -> int = {{
    local cfg_bw = GpuVerifyConfig(
        target_sku: 1, alphabet_id: 4, explicit_opt_in: true, is_cryptosafe: false,
        debug_nan_origin: false, rel_budget: 0.000001, abs_budget: 0.000001, num_devices: 4,
    );
    local bw_ok = match gpu_verify_pre_emission_check(cfg_bw) {{
        #targetBlocker -> false, #silentPrecisionDowngrade -> false,
        #cryptosafeViolation -> false, #invalidDeviceCount -> false, #invalidConfig -> false,
        v -> v.admitted && v.ozaki_accum_bits == 24 && !v.nan_trace_active && v.device_count == 4,
    }};
    local hop_blk = match gpu_verify_pre_emission_check(cfg_bw with {{ target_sku = 2 }}) {{
        #targetBlocker -> true, _ -> false,
    }};
    local hop_i8 = match gpu_verify_pre_emission_check(cfg_bw with {{ target_sku = 2, alphabet_id = 1 }}) {{
        #targetBlocker -> false, #silentPrecisionDowngrade -> false,
        #cryptosafeViolation -> false, #invalidDeviceCount -> false, #invalidConfig -> false,
        v -> v.ozaki_accum_bits == 31,
    }};
    local sil_rej = match gpu_verify_pre_emission_check(cfg_bw with {{ explicit_opt_in = false }}) {{
        #silentPrecisionDowngrade -> true, _ -> false,
    }};
    local cs_rej = match gpu_verify_pre_emission_check(cfg_bw with {{ is_cryptosafe = true }}) {{
        #cryptosafeViolation -> true, _ -> false,
    }};
    local dev_rej = match gpu_verify_pre_emission_check(cfg_bw with {{ num_devices = 3 }}) {{
        #invalidDeviceCount -> true, _ -> false,
    }};
    local mat_ok = gpu_verify_sku_matrix_count() == 9;
    local f64_par = match gpu_verify_cross_device_f64_parity(
        [1.25, 2.5, 3.75, 4.125, 5.5, 6.25, 7.75, 8.5],
        [0, 3, 6, 8],
    ) {{
        #partitionDivergence -> false,
        bits -> bits > 0,
    }} && gpu_verify_wave_device_partials_f64([1.25, 2.5, 3.75, 4.125, 5.5, 6.25, 7.75, 8.5], 4).len == 4;
    // Malformed wave_offsets (empty, non-monotonic, non-zero start, out-of-bounds) fail closed.
    local wave_vals = [1.25, 2.5, 3.75, 4.125, 5.5, 6.25, 7.75, 8.5];
    local bad_offs = match gpu_verify_cross_device_f64_parity(wave_vals, []) {{ #partitionDivergence -> true, _ -> false }}
        && match gpu_verify_cross_device_f64_parity(wave_vals, [0, 4, 2, 8]) {{ #partitionDivergence -> true, _ -> false }}
        && match gpu_verify_cross_device_f64_parity(wave_vals, [1, 8]) {{ #partitionDivergence -> true, _ -> false }}
        && match gpu_verify_cross_device_f64_parity(wave_vals, [0, 999]) {{ #partitionDivergence -> true, _ -> false }};
    local batch_smoke = gpu_bench_ozaki_and_error_batch(8) > 0;

    if bw_ok && hop_blk && hop_i8 && sil_rej && cs_rej && dev_rej && mat_ok && f64_par && bad_offs && batch_smoke
    {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_gpu_verify_facade_batch", &src, "int:1", "1")
}

#[test]
fn r9_gpu_verify_integrated_mlir_approx_dist_exec_parity() -> TestRes {
    let mlir_tgts = read_zed_file("zed/backend/mlir_llvm/targets.zed")?;
    let aq_ozaki = read_zed_file("zed/backend/approx_quant/ozaki_ii.zed")?;
    let dist_sched = read_zed_file("zed/backend/dist_exec/frontier_sched.zed")?;
    let gv = read_zed_file("zed/backend/gpu_verify.zed")?;
    let src = format!(
        r#"{mlir_tgts}
{aq_ozaki}
{dist_sched}
{gv}

main() -> int = {{
    // 1. Cross-module alignment: mlir_llvm targets (CUDA=10, Metal=12) + approx_quant Ozaki II + gpu_verify SKU manifest.
    local cuda_fp8 = target_hook_support(10, 4) == 0;
    local metal_f64_emu = target_hook_support(12, 2) == 1;
    local sku_align = match ozaki_check_hw_accum(1, 2) {{ #targetBlocker -> false, b -> b == 24 }}
        && match gpu_verify_sku_accum_bits(1, 2) {{ #targetBlocker -> false, b -> b == 24 }}
        && match ozaki_check_hw_accum(2, 2) {{ #targetBlocker -> true, _ -> false }}
        && match gpu_verify_sku_accum_bits(2, 2) {{ #targetBlocker -> true, _ -> false }};

    // 2. Exact Ozaki II INT8 == 2-limb Karatsuba FP8 dot product parity.
    local mods = ozaki_int8_moduli_16();
    local invs = ozaki_compute_garner_invs(mods);
    local va = [1000003, -2000009, 3000017, 4000031];
    local vb = [5000011, 6000023, -7000027, 8000039];
    local dot_i8 = ozaki_dot_int8_exact(va, vb, mods, invs)
        else #invalidOzakiTable -> -1
        else #ozakiInputOutOfRange -> -3;
    local dot_fp8 = ozaki_dot_fp8_karatsuba_exact(va, vb, mods, invs)
        else #invalidOzakiTable -> -2
        else #ozakiInputOutOfRange -> -4;
    local expected_dot = 1000003 * 5000011 + (-2000009) * 6000023 + 3000017 * (-7000027) + 4000031 * 8000039;
    local oz_exact = dot_i8 == expected_dot && dot_fp8 == expected_dot;

    // 3. Bit-exact 1 == 2 == 4 == 8 distributed wave schedule + IEEE-754 GPU balanced-tree parity.
    local ts = [
        WaveTask(task_id: 0, epoch: 0, loop_iter: 0, rank: 0, payload_val: 11, cert_verified: true),
        WaveTask(task_id: 1, epoch: 0, loop_iter: 0, rank: 0, payload_val: 22, cert_verified: true),
        WaveTask(task_id: 2, epoch: 0, loop_iter: 1, rank: 1, payload_val: 33, cert_verified: true),
        WaveTask(task_id: 3, epoch: 0, loop_iter: 1, rank: 1, payload_val: 44, cert_verified: true),
    ];
    local w1 = match sched_build_wave_schedule(ts, [0, 1], [2, 3], 1) {{
        #unverifiedBarrier -> -1, #frontierRegression -> -1, #invalidDeviceCount -> -1, #invalidTaskGraph -> -1,
        s -> sched_execute_partition_invariant(s, ts),
    }};
    local w2 = match sched_build_wave_schedule(ts, [0, 1], [2, 3], 2) {{
        #unverifiedBarrier -> -2, #frontierRegression -> -2, #invalidDeviceCount -> -2, #invalidTaskGraph -> -2,
        s -> sched_execute_partition_invariant(s, ts),
    }};
    local w4 = match sched_build_wave_schedule(ts, [0, 1], [2, 3], 4) {{
        #unverifiedBarrier -> -3, #frontierRegression -> -3, #invalidDeviceCount -> -3, #invalidTaskGraph -> -3,
        s -> sched_execute_partition_invariant(s, ts),
    }};
    local w8 = match sched_build_wave_schedule(ts, [0, 1], [2, 3], 8) {{
        #unverifiedBarrier -> -4, #frontierRegression -> -4, #invalidDeviceCount -> -4, #invalidTaskGraph -> -4,
        s -> sched_execute_partition_invariant(s, ts),
    }};
    local dist_par = w1 > 0 && w1 == w2 && w2 == w4 && w4 == w8;
    local gpu_par = match gpu_verify_cross_device_f64_parity([1.5, 2.25, 3.5, 4.75], [0, 2, 4]) {{
        #partitionDivergence -> false,
        bits -> bits > 0,
    }} && gpu_verify_wave_device_partials_f64([1.5, 2.25, 3.5, 4.75], 4).len == 4;

    if cuda_fp8 && metal_f64_emu && sku_align && oz_exact && dist_par && gpu_par {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way_and_elf_audit("r9_gpu_verify_integrated_e2e", &src, "int:1", "1")
}

#[test]
fn live_device_mlir_and_spirv_match_elaborated_sources() -> TestRes {
    use zed_codegen::{
        gpu::{GpuTarget, compile_gpu},
        mlir::compile_mlir,
    };
    use zed_driver::{SyntaxMode, compile_source_with_mode, verify_differential_with_mode};
    let tmp = TempDirGuard::new("device")?;
    let cases = [
        ("arithmetic", "main() -> int = 99 - 7 * 13;", "8"),
        (
            "fib",
            "fib(n: int) -> int = if n < 2 { n } else { fib(n-1) + fib(n-2) }; main() -> int = fib(9);",
            "34",
        ),
        (
            "theta",
            "main() -> int = loop { initial i = 0; initial sum = 0; while i < 6; sum' = sum + i; i' = i + 1; }.sum;",
            "15",
        ),
        (
            "gamma",
            "pick(x: int) -> int = if x > 0 { if x < 7 { x * 4 } else { 8 } } else { -3 }; main() -> int = pick(3) + pick(19) + pick(-1);",
            "17",
        ),
        (
            "float",
            "mix(x: f64, y: f64) -> f64 = (x + y) * 0.5; main() -> f64 = mix(1.25, 2.5);",
            "1.875",
        ),
        (
            "saxpy",
            "map3(a: int,x: [int],y: [int]) -> [int] = [a*(x[0] else _ -> 0)+(y[0] else _ -> 0),a*(x[1] else _ -> 0)+(y[1] else _ -> 0),a*(x[2] else _ -> 0)+(y[2] else _ -> 0)]; main() -> int = map3(4,[3,2,1],[5,6,7])[1] else _ -> -1;",
            "14",
        ),
        (
            "reduction",
            "sum(xs: [int]) -> int = loop { initial i=0; initial acc=0; while i < xs.len; acc'=acc+(xs[i] else _ -> 0); i'=i+1; }.acc; main() -> int = sum([3,5,7,11]);",
            "26",
        ),
        (
            "matrix",
            "dot2(a: int,b: int,c: int,d: int) -> int = a*c+b*d; main() -> int { rows = [dot2(2,3,5,7),dot2(2,3,11,13),dot2(1,4,5,7),dot2(1,4,11,13)]; rows[3] else _ -> 0 }",
            "63",
        ),
    ];
    for (tag, src, expected) in cases {
        let mode = if tag == "matrix" {
            SyntaxMode::DotAssign
        } else {
            SyntaxMode::Legacy
        };
        let path = tmp.path().join(format!("{tag}.zed"));
        fs::write(&path, src)?;
        let src = fs::read_to_string(path)?;
        let rep = verify_differential_with_mode(tag, &src, &OracleConfig::default(), mode)?;
        let canonical = if tag == "float" {
            format!("f64:0x{:016x}", expected.parse::<f64>()?.to_bits())
        } else {
            format!("int:{expected}")
        };
        assert_eq!(rep.kernel_canonical, canonical, "{tag}");
        assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.aot_canonical, rep.kernel_canonical);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        let unit = compile_source_with_mode(tag, &src, CompileConfig::default(), mode)?;
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                ..Default::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_entry_owned(&mut ctx)?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        let exe = tmp.path().join("native");
        compile_mlir(&elab.module, &unit.interner, unit.atoms, false, &exe)?;
        let admit = || {
            let c = karatsuba_2limb_cert();
            verify_bilinear_cert(&c)
                .map(|_| zed_verify::encode_bilinear_cert(&c))
                .map_err(|e| e.to_string())
        };
        let gpu = tmp.path().join("device");
        let spv = tmp.path().join("valid.spv");
        for (kind, path) in [(GpuTarget::Cuda, &gpu), (GpuTarget::Spirv, &spv)] {
            compile_gpu(
                &elab.module,
                &unit.interner,
                unit.atoms,
                kind,
                false,
                path,
                admit,
            )?;
        }
        for bin in [&exe, &gpu] {
            let bytes = fs::read(bin)?;
            assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
            assert!(find_disallowed_symbols(&bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
            let out = Command::new(bin).output()?;
            assert!(
                out.status.success(),
                "{}: {}",
                tag,
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(String::from_utf8(out.stdout)?.trim(), expected, "{tag}");
        }
        assert!(fs::read(spv)?.starts_with(&[3, 2, 35, 7]));
        eprintln!("{tag}: {canonical} kernel/JIT/AOT/native/CUDA; SPIR-V validated");
    }
    Ok(())
}

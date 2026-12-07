//! Regression suite for opt-in approximation, Ozaki II dispatch/range checks,
//! certified fast-math accuracy bounds, and OCP MX v1.0 MXINT8 scaling:
//! - `approx_quant_plan_dispatch`: `K_max`, CRT bit budget, small-K strict IEEE
//!   fallback, FP6 block, and Mode 3 SKU/alphabet validation
//! - `ozaki_dot_int8_exact` / `ozaki_dot_fp8_karatsuba_exact`: 53-bit input
//!   magnitude and `n <= 65536` length guards (`#ozakiInputOutOfRange`)
//! - `fast_math_eval` + `approx_admit_kernel`: 1,000-point `[0.5, 2.0)` sweep
//!   proving every tier meets `cert_max_rel_err`, GELU tier >= 2 rejection, and
//!   no PWL strategy tag
//! - `mxfp_quantize_block(6, ...)` / `mxfp_dequantize_block`: OCP MX v1.0
//!   `MXINT8` (`e8m0_scale = 127`, codes = `64`, exact `1.0` decode)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source, format_word_surface};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

type TestRes = Result<(), Box<dyn Error>>;

const MODULES: [&str; 5] = [
    "zed/backend/approx_quant/formats.zed",
    "zed/backend/approx_quant/microscale.zed",
    "zed/backend/approx_quant/fast_math.zed",
    "zed/backend/approx_quant/ozaki_ii.zed",
    "zed/backend/approx_quant.zed",
];

fn load_combined() -> Result<String, Box<dyn Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = String::new();
    for rel in MODULES {
        out.push_str(&fs::read_to_string(root.join(rel))?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_and_eval(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    let out = jit.call_entry_owned(&mut ctx)?;
    let rendered = {
        let w = out.as_ref(&ctx.heap)?;
        format_word_surface(&ctx, w, &unit.interner)
    };
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] heap leak");
    Ok(rendered)
}

fn compile_unit(name: &str, src: &str) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    Ok((unit, jit))
}

const APPROX_REMEDIATION_MAIN: &str = r#"
main() -> int = {
    // 1. Planner dispatch table cases: K_max, CRT bit cap, small-K fallback, Mode 3 SKU, FP6 block.
    local c1 = match approx_quant_plan_dispatch(1, 1, 1, true, false, 0.000001, 65537, 0) {
        #invalidPlan -> true, _ -> false,
    };
    local c2 = match approx_quant_plan_dispatch(2, 1, 1, true, false, 0.0, 1024, 128) {
        #invalidPlan -> true, _ -> false,
    };
    local c3 = match approx_quant_plan_dispatch(1, 1, 1, true, false, 0.000001, 64, 0) {
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #targetBlocker -> false, #invalidPlan -> false,
        p -> p.mode == 0 && p.precision_level == 1,
    };
    local c4 = match approx_quant_plan_dispatch(3, 2, 4, true, false, 0.0, 256, 0) {
        #targetBlocker -> true, _ -> false,
    };
    local c5 = match approx_quant_plan_dispatch(1, 1, 3, true, false, 0.000001, 256, 0) {
        #targetBlocker -> true, _ -> false,
    };
    local c6 = match approx_quant_plan_dispatch(1, 1, 4, true, false, 0.000001, 16384, 0) {
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #targetBlocker -> false, #invalidPlan -> false,
        p -> p.mode == 1 && p.required_crt_bits == 122,
    };

    // 2. Ozaki II range & length guards on BOTH INT8 and Karatsuba FP8 kernels.
    local mods = ozaki_int8_moduli_16();
    local invs = ozaki_compute_garner_invs(mods);
    local big = [shl(1, 62)];
    local z_long = loop i { initial out: [int] = []; while i < 65537; out' = out.push(0); }.out;
    local o1 = match ozaki_dot_int8_exact(big, big, mods, invs) {
        #ozakiInputOutOfRange -> true, _ -> false,
    };
    local o2 = match ozaki_dot_int8_exact(z_long, z_long, mods, invs) {
        #ozakiInputOutOfRange -> true, _ -> false,
    };
    local o3 = match ozaki_dot_fp8_karatsuba_exact(big, big, mods, invs) {
        #ozakiInputOutOfRange -> true, _ -> false,
    };
    local o4 = match ozaki_dot_fp8_karatsuba_exact(z_long, z_long, mods, invs) {
        #ozakiInputOutOfRange -> true, _ -> false,
    };
    local ctrl_v = shl(1, 52) - 1;
    local o5_a = ozaki_dot_int8_exact([ctrl_v], [3], mods, invs)
        else #invalidOzakiTable -> -1 else #ozakiInputOutOfRange -> -2;
    local o5_b = ozaki_dot_fp8_karatsuba_exact([ctrl_v], [3], mods, invs)
        else #invalidOzakiTable -> -1 else #ozakiInputOutOfRange -> -2;
    local o5 = o5_a == 3 * ctrl_v && o5_b == 3 * ctrl_v;

    // 3. Fast-math GELU tier >= 2 rejected, no strategy tag 3.
    local g3 = match approx_admit_kernel(7, 3, true, false, 1.0, 1.0) {
        #budgetExceeded -> true, _ -> false,
    };
    local g2 = match approx_admit_kernel(7, 2, true, false, 1.0, 1.0) {
        #budgetExceeded -> true, _ -> false,
    };
    local g1 = match approx_admit_kernel(7, 1, true, false, 1.0, 1.0) {
        #silentPrecisionDowngrade -> false, #cryptosafeViolation -> false,
        #budgetExceeded -> false, #invalidApprox -> false,
        cert -> cert.strategy_tag == 2 && cert.steps == 0,
    };

    // 4. OCP MX v1.0 MXINT8: 32 x 1.0 -> e8m0_scale == 127, all codes 64, decodes to exact 1.0.
    local ones = loop i { initial out: [f64] = []; while i < 32; out' = out.push(1.0); }.out;
    local mx_ok = match mxfp_quantize_block(6, ones) {
        #invalidBlock -> false,
        blk -> {
            local all_64 = loop i {
                initial ok = blk.e8m0_scale == 127;
                while i < 32;
                ok' = ok && (blk.codes[i] else #outOfBounds -> -1) == 64;
            }.ok;
            local dec_ok = match mxfp_dequantize_block(blk) {
                #invalidBlock -> false,
                ds -> loop i {
                    initial ok = ds.len == 32;
                    while i < 32;
                    ok' = ok && (ds[i] else #outOfBounds -> -1.0) == 1.0;
                }.ok,
            };
            all_64 && dec_ok
        },
    };

    if c1 && c2 && c3 && c4 && c5 && c6 && o1 && o2 && o3 && o4 && o5 && g3 && g2 && g1 && mx_ok
    { 1 } else { 0 }
};
"#;

#[test]
fn approx_planner_ozaki_range_and_mxint8_remediation() -> TestRes {
    let base = load_combined()?;
    let src = format!("{base}\n{APPROX_REMEDIATION_MAIN}");
    assert_eq!(compile_and_eval("r9_a20_approx", &src)?, "1");
    Ok(())
}

const FAST_MATH_SWEEP_DRIVER: &str = r#"
probe_eval(op_id: int, tier: int, x: f64) -> f64 =
    match approx_admit_kernel(op_id, tier, true, false, 1.0, 1.0) {
        #silentPrecisionDowngrade -> -1.0,
        #cryptosafeViolation -> -2.0,
        #budgetExceeded -> -3.0,
        #invalidApprox -> -4.0,
        cert -> fast_math_eval(cert, x) else #domainError -> -5.0 else #invalidApprox -> -6.0,
    };
probe_bound(op_id: int, tier: int) -> f64 =
    fast_math_cert_rel_err(op_id, tier) else #invalidApprox -> -1.0;
probe_rcp_step1(x: f64) -> f64 = fast_rcp_nr(x, 1) else #domainError -> -1.0;
"#;

fn sweep_op_tier(
    jit: &JitModule,
    ctx: &mut RtContext,
    sym_bound: zed_intern::SymId,
    sym_eval: zed_intern::SymId,
    op_id: i64,
    tier: i64,
) -> TestRes {
    let bound_w = jit.call_by_name_owned(
        sym_bound,
        ctx,
        &[
            &OwnedWord::from_scalar(Word::int(op_id))?,
            &OwnedWord::from_scalar(Word::int(tier))?,
        ],
    )?;
    let bound = bound_w.as_ref(&ctx.heap)?.as_f64().ok_or("non-f64 bound")?;
    ctx.heap.release(bound_w)?;
    assert!(bound > 0.0);

    let mut max_rel = 0.0_f64;
    for i in 0..1000_usize {
        let x = 0.5 + 1.5 * (i as f64) / 1000.0;
        let out_w = jit.call_by_name_owned(
            sym_eval,
            ctx,
            &[
                &OwnedWord::from_scalar(Word::int(op_id))?,
                &OwnedWord::from_scalar(Word::int(tier))?,
                &OwnedWord::from_scalar(Word::f64(x))?,
            ],
        )?;
        let got = out_w.as_ref(&ctx.heap)?.as_f64().ok_or("non-f64 eval")?;
        ctx.heap.release(out_w)?;
        let exact = if op_id == 1 { 1.0 / x } else { 1.0 / x.sqrt() };
        let rel = (got - exact).abs() / exact.abs();
        if rel > max_rel {
            max_rel = rel;
        }
    }
    assert!(
        max_rel <= bound,
        "op={op_id} tier={tier}: max_rel={max_rel:e} > certified bound={bound:e}"
    );
    Ok(())
}

#[test]
fn fast_math_certified_1000_point_accuracy_sweep_all_tiers() -> TestRes {
    let fm_src = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/backend/approx_quant/fast_math.zed"),
    )?;
    let probe = format!("{fm_src}\n{FAST_MATH_SWEEP_DRIVER}");
    let (unit, jit) = compile_unit("r9_a20_fm_sweep", &probe)?;
    let sym_eval = unit
        .interner
        .get("probe_eval")
        .ok_or("missing probe_eval")?;
    let sym_bound = unit
        .interner
        .get("probe_bound")
        .ok_or("missing probe_bound")?;
    let sym_s1 = unit
        .interner
        .get("probe_rcp_step1")
        .ok_or("missing probe_rcp_step1")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    for op_id in [1_i64, 2] {
        for tier in [1_i64, 2, 3] {
            sweep_op_tier(&jit, &mut ctx, sym_bound, sym_eval, op_id, tier)?;
        }
    }

    let s1_w = jit.call_by_name_owned(
        sym_s1,
        &mut ctx,
        &[&OwnedWord::from_scalar(Word::f64(0.75))?],
    )?;
    let s1 = s1_w.as_ref(&ctx.heap)?.as_f64().ok_or("non-f64 s1")?;
    ctx.heap.release(s1_w)?;
    let s1_rel = (s1 - 1.0 / 0.75).abs() / (1.0 / 0.75);
    assert!(s1_rel > 1e-4, "expected 1-step NR to violate tier 3 bound");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

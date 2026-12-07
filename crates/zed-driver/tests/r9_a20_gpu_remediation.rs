//! Regression tests for GPU verification remediation:
//! - Real aligned-block `f64` cross-device partitioning and order-sensitive
//!   negative control in `gpu_verify.zed`.
//! - Unconditional `@cryptosafe` rejection on all GPU SKUs and FP6 blocking
//!   (`gpu_verify_sku_matrix_count() == 9`).
//! - Bilinear operand growth `max_eval` enforcement in `ozaki_cert.zed`
//!   (blocking FP6 Toom-3 and FP8 `k_max = 65536`, admitting FP8 `k_max = 32768`,
//!   FP4 `k_max = 16384`, and INT8 `k_max = 65536`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn verify_four_way(tag_name: &str, src: &str) -> TestRes {
    let unit = compile_source(&format!("{tag_name}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{tag_name}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:1", "[{tag_name}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1", "[{tag_name}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, "int:1", "[{tag_name}] post-PE");
    assert_eq!(rep.aot_canonical, "int:1", "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] AOT {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

const GPU_REMEDIATION_MAIN: &str = r#"
main() -> int = {
    // 1. Real aligned-block f64 partitioning + order-sensitive negative control.
    local vals = [1.0, 2.5, -3.0, 0.1, 7.0, 0.001, 2.0, -0.5];
    local wv = loop {
        initial i = 0;
        initial out: [f64] = [];
        while i < vals.len;
        local x = vals[i] else #outOfBounds -> 0.0;
        out' = out.push(x * 1.125 + 0.0625);
        i' = i + 1;
    }.out;
    local p4 = gpu_verify_wave_device_partials_f64(wv, 4);
    local p8 = gpu_verify_wave_device_partials_f64(wv, 8);
    local tree_p4 = gpu_verify_tree_f64(p4);
    local tree_wv = gpu_verify_tree_f64(wv);
    local lfold = gpu_verify_combine_f64(
        gpu_verify_combine_f64(
            gpu_verify_combine_f64(p4[0] else #outOfBounds -> 0.0, p4[1] else #outOfBounds -> 0.0),
            p4[2] else #outOfBounds -> 0.0,
        ),
        p4[3] else #outOfBounds -> 0.0,
    );
    local part_ok = p4.len == 4
        && p8.len == 8
        && gpu_verify_f64_bits(tree_p4) == gpu_verify_f64_bits(tree_wv)
        && gpu_verify_f64_bits(lfold) != gpu_verify_f64_bits(tree_p4)
        && match gpu_verify_cross_device_f64_parity(vals, [0, 8]) { #partitionDivergence -> false, b -> b > 0 };

    // 2. Unconditional @cryptosafe rejection on GPU (even alphabet 0) + matrix count 9.
    local cs_cfg = GpuVerifyConfig(
        target_sku: 1, alphabet_id: 0, explicit_opt_in: true, is_cryptosafe: true,
        debug_nan_origin: false, rel_budget: 0.001, abs_budget: 0.001, num_devices: 1,
    );
    local cs_rej = match gpu_verify_pre_emission_check(cs_cfg) {
        #cryptosafeViolation -> true,
        _ -> false,
    };
    local mat_ok = gpu_verify_sku_matrix_count() == 9
        && match gpu_verify_sku_accum_bits(1, 3) { #targetBlocker -> true, _ -> false }
        && match gpu_verify_sku_accum_bits(3, 3) { #targetBlocker -> true, _ -> false };

    // 3. Ozaki II bilinear max_eval checks: FP6 blocked, FP8 k_max=32768 admitted, FP8 k_max=65536 blocked, FP4 admitted.
    local fp6_blk = match ozaki_cert_verify_builtin(1, 3) { #targetBlocker -> true, _ -> false };
    local fp8_ok = match ozaki_cert_verify_builtin(1, 2) {
        #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
        #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
        vc -> vc.k_max == 32768,
    };
    local m16 = ozaki_cert_moduli_for(2);
    local i16 = ozaki_cert_garner_invs(m16);
    local u2 = ozaki_cert_u_for(2);
    local v2 = ozaki_cert_v_for(2);
    local w2 = ozaki_cert_w_for(2);
    local fp8_boundary_blk = match ozaki_cert_verify_table(1, 2, m16, i16, 65536, 53, 2, 3, 1, u2, v2, w2) {
        #targetBlocker -> true,
        _ -> false,
    };
    local fp4_ok = match ozaki_cert_verify_builtin(1, 4) {
        #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
        #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
        vc -> vc.k_max == 16384,
    };
    local int8_ok = match ozaki_cert_verify_builtin(1, 1) {
        #targetBlocker -> false, #invalidTableShape -> false, #nonCoprimeModuli -> false,
        #insufficientDynamicRange -> false, #invalidGarnerInverse -> false, #invalidBilinearCert -> false,
        vc -> vc.k_max == 65536,
    };

    if part_ok && cs_rej && mat_ok && fp6_blk && fp8_ok && fp8_boundary_blk && fp4_ok && int8_ok
    { 1 } else { 0 }
};
"#;

#[test]
fn gpu_partition_invariance_cryptosafe_and_ozaki_max_eval() -> TestRes {
    let gv = read_zed_file("zed/backend/gpu_verify.zed")?;
    let oz = read_zed_file("zed/backend/gpu_verify/ozaki_cert.zed")?;
    let src = format!("{gv}\n{oz}\n{GPU_REMEDIATION_MAIN}");
    verify_four_way("r9_a20_gpu_remediation", &src)
}

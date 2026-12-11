//! Cross-module `@cryptosafe` target-policy consistency verification:
//! confirms `dist_exec.zed`, `dist_exec/verify_pipe.zed`, `mlir_llvm.zed`, and
//! `gpu_verify.zed` all enforce the exact same §6.3 target admission set
//! `{1, 2, 3, 4, 5, 6, 8}` across targets `0..=15` and unconditionally reject
//! `@cryptosafe` on every GPU SKU `1..=5`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn read_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

#[test]
fn cryptosafe_target_policy_identical_across_all_backend_modules() -> TestRes {
    let vpipe = read_zed("zed/backend/dist_exec/verify_pipe.zed")?;
    let dexec = read_zed("zed/backend/dist_exec.zed")?;
    let mlir = read_zed("zed/backend/mlir_llvm.zed")?;
    let gpu = read_zed("zed/backend/gpu_verify.zed")?;
    let src = format!(
        r#"{vpipe}
{dexec}
{mlir}
{gpu}

main() -> int = {{
    target_ok = loop t {{
        initial .ok = true;
        while t <= 15;
        want = (t >= 1 && t <= 6) || t == 8;
        de_ok = match dist_export_policy_check(0, 0, true, false, t) {{
            #ok -> true, _ -> false,
        }};
        vp_ok = match verify_grants_and_secrecy(0, 0, true, false, t) {{
            #ok -> true, _ -> false,
        }};
        ml_ok = match mlir_validate_zir_ops(t, false, true, [1], [0], [0], [1]) {{
            #loweringRejected -> false,
            #cryptosafeViolation -> false,
            #targetBlocker -> false,
            _ -> true,
        }};
        ok' = ok && (de_ok == want) && (vp_ok == want) && (ml_ok == want);
    }}.ok;

    gpu_ok = loop sku {{
        initial .ok = true;
        while sku <= 5;
        rej = if sku >= 1 {{
            match gpu_verify_pre_emission_check(GpuVerifyConfig(
                target_sku: sku,
                alphabet_id: 0,
                explicit_opt_in: true,
                is_cryptosafe: true,
                debug_nan_origin: false,
                rel_budget: 0.001,
                abs_budget: 0.001,
                num_devices: 1,
            )) {{
                #cryptosafeViolation -> true,
                _ -> false,
            }}
        }} else {{
            true
        }};
        ok' = ok && rej;
    }}.ok;

    if target_ok && gpu_ok then 1 else 0
}};
"#
    );
    let unit = compile_source_with_mode(
        "r9_a20_cs_consistency.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential_with_mode(
        "r9_a20_cs_consistency",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1");
    assert_eq!(rep.jit_post_pe_canonical, "int:1");
    assert_eq!(rep.aot_canonical, "int:1");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

//! `R6-01b` CLI coverage: `zedc check` rejects on-disk negative controls across
//! all 14 facet families with structured diagnostics, and `zedc check` /
//! `zedc build --strip` accept and execute positive controls in both `Legacy`
//! and `--dot-assign` modes.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

type TestRes = Result<(), Box<dyn Error>>;

const BOTH: &[bool] = &[false, true];

const NEGATIVE_CLI: &[(&str, &[bool], &str)] = &[
    ("units_add_mismatch.zed", BOTH, "E_UNIT_MISMATCH"),
    ("units_param_mismatch.zed", BOTH, "E_UNIT_MISMATCH"),
    ("units_call_mismatch.zed", BOTH, "E_UNIT_RESCALE_REJECTED"),
    ("units_rescale_lossy.zed", BOTH, "E_UNIT_RESCALE_REJECTED"),
    ("units_partial_if_bad.zed", BOTH, "E_UNIT_MISMATCH"),
    ("units_assumed_ret_bad.zed", BOTH, "E_UNIT_MISMATCH"),
    (
        "taint_implicit_stdin_sql.zed",
        BOTH,
        "E_TAINT_SINK_VIOLATION",
    ),
    ("taint_unsanitized.zed", BOTH, "E_TAINT_RETURN_VIOLATION"),
    ("crypto_secret_index.zed", BOTH, "E_CRYPTOSAFE_SECRET_INDEX"),
    (
        "crypto_secret_loop.zed",
        &[false],
        "E_CRYPTOSAFE_SECRET_LOOP",
    ),
    (
        "crypto_secret_loop_dot.zed",
        &[true],
        "E_CRYPTOSAFE_SECRET_LOOP",
    ),
    ("shape_mismatch.zed", BOTH, "E_TENSOR_SHAPE_MISMATCH"),
    (
        "shape_shared_dim_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
    ),
    ("order_bogus.zed", BOTH, "E_FACET_ARG_INVALID"),
    ("order_join_conflict.zed", BOTH, "E_ORDER_JOIN_CONFLICT"),
    ("inexact_bad.zed", BOTH, "E_PRECISION_LEAK"),
    ("approx_bad_budget.zed", BOTH, "E_APPROX_NEGATIVE_TOLERANCE"),
    (
        "approx_strict_conflict.zed",
        BOTH,
        "E_APPROX_STRICT_CONFLICT",
    ),
    ("fixed_malformed.zed", BOTH, "E_QUANT_INVALID_SPEC"),
    ("fixed_overflow.zed", BOTH, "E_FIXED_OVERFLOW"),
    ("quant_storage_only.zed", BOTH, "E_QUANT_STORAGE_ONLY"),
    ("quant_fnuz_mismatch.zed", BOTH, "E_QUANT_FORMAT_MISMATCH"),
    ("intro_unknown_bad.zed", BOTH, "E_FACET_UNKNOWN"),
    ("algebras_unit_mismatch.zed", BOTH, "E_ALG_UNIT_MISMATCH"),
    ("layout_dup_axis.zed", BOTH, "E_LAYOUT_INVALID_AXIS"),
    (
        "linalg_matmul_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
    ),
    ("user_facet_parity_bad.zed", BOTH, "E_OBLIGATION_REFUTED"),
    (
        "user_facet_parity_ret_bad.zed",
        BOTH,
        "E_OBLIGATION_UNPROVED",
    ),
    ("user_facet_unknown_bad.zed", BOTH, "E_FACET_UNKNOWN"),
];

const POSITIVE_CLI: &[(&str, &str)] = &[
    ("units_div_ok.zed", "f64:0x4000000000000000"),
    ("units_rescale_bit_to_byte.zed", "int:2"),
    ("units_neg_rescale_ok.zed", "int:-2"),
    ("units_rescale_kib_int.zed", "int:1024"),
    ("units_cmp_cross_unit.zed", "bool:true"),
    ("taint_sanitized.zed", "str:\"x\""),
    ("taint_implicit_stdin_sanitized.zed", "int:3"),
    ("crypto_const_time.zed", "int:7"),
    ("crypto_dead_index_ok.zed", "int:0"),
    ("shape_ok.zed", "int:0"),
    ("order_join_ok.zed", "int:2"),
    ("inexact_ok.zed", "f64:0x3fe0000000000000"),
    ("approx_ok.zed", "f64:0x4008000000000000"),
    ("fixed_ok.zed", "int:0"),
    ("quant_ok.zed", "int:0"),
    ("intro_units_ok.zed", "str:\"km/h\""),
    ("intro_inexact_ok.zed", "bool:true"),
    ("intro_user_facet_ok.zed", "bool:true"),
    ("algebras_ok.zed", "f64:0x3ff0000000000000"),
    ("layout_ok.zed", "int:0"),
    ("linalg_matmul_ok.zed", "f64:0x4036000000000000"),
    ("user_facet_parity_ok.zed", "int:18"),
];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../zed-driver/tests/facets")
        .join(name)
}

fn mode_args(dot: bool) -> &'static [&'static str] {
    if dot { &["--dot-assign"] } else { &[] }
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!("zedc-r6-facet-{tag}-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn r6_facet_cli_check_rejects_negative_controls() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    for &(name, modes, code) in NEGATIVE_CLI {
        for &dot in modes {
            let out = Command::new(bin)
                .arg("check")
                .args(mode_args(dot))
                .arg(fixture(name))
                .output()?;
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{name} (dot={dot}) must fail check");
            assert!(
                err.contains(code),
                "{name} (dot={dot}): expected {code}:\n{err}"
            );
            assert!(
                err.contains("-->"),
                "{name}: diagnostic lacks a source span:\n{err}"
            );
        }
    }
    Ok(())
}

#[test]
fn r6_facet_cli_check_and_build_accept_positive_controls() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("pos")?;
    for &(name, expected) in POSITIVE_CLI {
        for dot in [false, true] {
            let chk = Command::new(bin)
                .arg("check")
                .args(mode_args(dot))
                .arg(fixture(name))
                .output()?;
            assert!(
                chk.status.success(),
                "{name} (dot={dot}) check failed:\n{}",
                String::from_utf8_lossy(&chk.stderr)
            );
            let exe = tmp
                .0
                .join(format!("{}_{dot}", name.trim_end_matches(".zed")));
            let build = Command::new(bin)
                .args(["build", "--strip"])
                .args(mode_args(dot))
                .arg("-o")
                .arg(&exe)
                .arg(fixture(name))
                .output()?;
            assert!(
                build.status.success(),
                "{name} (dot={dot}) build failed:\n{}",
                String::from_utf8_lossy(&build.stderr)
            );
            assert!(fs::metadata(&exe)?.len() < 1_000_000, "{name}: ELF >= 1 MB");
            let run = Command::new(&exe).output()?;
            assert!(run.status.success(), "{name}: ELF exited nonzero");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout).trim(),
                expected,
                "{name} (dot={dot})"
            );
        }
    }
    Ok(())
}

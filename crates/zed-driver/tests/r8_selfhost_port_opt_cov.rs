//! Native Cranelift JIT execution of all 5 ported pure-Zed coverage suites
//! (`r3_cov_opt_tests.zed` .. `r3_cov_opt5_tests.zed`), verifying every assertion bit and
//! `live_objects() == 0`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, wrap_glue};
use helpers::TestRes;

#[test]
fn ported_r3_cov_opt_suites_1_through_5_all_pass_under_jit() -> TestRes {
    let glue = wrap_glue(
        "import opt.r3_cov_opt2_tests.{run_r3_cov_opt2_tests};\n\
         import opt.r3_cov_opt3_tests.{run_r3_cov_opt3_tests};\n\
         import opt.r3_cov_opt4_tests.{run_r3_cov_opt4_tests};\n\
         import opt.r3_cov_opt5_tests.{run_r3_cov_opt5_tests};\n\
         import opt.r3_cov_opt_tests.{run_r3_cov_opt_tests};\n",
        r#"
/// Runs ported `r3_cov_opt_tests.zed` (6 checks, expected mask 63).
cov_suite_1() -> int = run_r3_cov_opt_tests();

/// Runs ported `r3_cov_opt2_tests.zed` (6 checks, expected mask 63).
cov_suite_2() -> int = run_r3_cov_opt2_tests();

/// Runs ported `r3_cov_opt3_tests.zed` (5 checks, expected mask 31).
cov_suite_3() -> int = run_r3_cov_opt3_tests();

/// Runs ported `r3_cov_opt4_tests.zed` (19 checks incl. forged interval guard, expected mask 524287).
cov_suite_4() -> int = run_r3_cov_opt4_tests();

/// Runs ported `r3_cov_opt5_tests.zed` (13 checks, expected mask 8191).
cov_suite_5() -> int = run_r3_cov_opt5_tests();
"#,
    );
    let oracle = Oracle::compile(
        "r3_cov_opt_all",
        &glue,
        &[
            "cov_suite_1",
            "cov_suite_2",
            "cov_suite_3",
            "cov_suite_4",
            "cov_suite_5",
        ],
    )?;
    assert_eq!(oracle.call_int("cov_suite_1", &[])?, 63, "r3_cov_opt_tests");
    assert_eq!(
        oracle.call_int("cov_suite_2", &[])?,
        63,
        "r3_cov_opt2_tests"
    );
    assert_eq!(
        oracle.call_int("cov_suite_3", &[])?,
        31,
        "r3_cov_opt3_tests"
    );
    assert_eq!(
        oracle.call_int("cov_suite_4", &[])?,
        524_287,
        "r3_cov_opt4_tests"
    );
    assert_eq!(
        oracle.call_int("cov_suite_5", &[])?,
        8_191,
        "r3_cov_opt5_tests"
    );
    Ok(())
}

#[test]
fn ported_theta_unpack_state_passes_under_jit() -> TestRes {
    let glue = r#"
//! Runtime parity entry exercising `opt.theta_unpack_state`.
import opt.theta_unpack_state.{verify_theta_unpack_state};

/// Runs the ported Wave O19 `Theta` aggregate-state unpacking self-test.
main() -> bool = verify_theta_unpack_state();
"#;
    assert_eq!(
        helpers::run_staged_jit("theta_unpack_state_cov", glue)?,
        "true"
    );
    Ok(())
}

#[test]
fn ported_rec_dp_and_affine_passes_under_jit() -> TestRes {
    let glue = r#"
//! Runtime parity entry exercising `opt.rec_dp`, `opt.rec_dp_dom`, and `opt.rec_dp_affine`.
import opt.rec_dp.{max_rec_dims, max_rec_lag};
import opt.rec_dp_affine.{gcd_int, solve_affine_wavefront};
import opt.rec_dp_dom.{matrix_leaf_return_val, max_dp_table_cells, max_path_self_calls};
import zir.ir.{zir_module_new};

/// Runs a lightweight Wave O22A recursive-DP / affine-wavefront parity probe.
main() -> bool {
  em = zir_module_new();
  dom_ok = max_dp_table_cells() == 4194304
    && max_path_self_calls(em, 0, 0) == 0
    && match matrix_leaf_return_val(em, 0, 0) { #none -> true, #some(_) -> false };
  dom_ok && match solve_affine_wavefront(2, [[1, 0], [0, 1], [1, 1]]) {
    #ok(sh) -> sh.dims == 2 && sh.min_wave_step == 1 && gcd_int(max_rec_dims(), max_rec_lag()) == 2,
    #err(_) -> false,
  }
}
"#;
    assert_eq!(helpers::run_staged_jit("rec_dp_affine_cov", glue)?, "true");
    Ok(())
}

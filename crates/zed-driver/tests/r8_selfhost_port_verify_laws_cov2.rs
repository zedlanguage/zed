//! Execution of ported `law_replay/r3_cov_laws{5,6,7}_tests.zed` suites covering Group C & D
//! algebraic rewrite laws, one test per module so every single test finishes under 60 s in `dev`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, wrap_glue};
use helpers::TestRes;

#[test]
fn ported_r3_cov_laws5_guards_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws5_tests.{\n\
           test_fuse_safe_guards_and_nonzero_intervals,\n\
           test_port_commutation_distinct_and_keypath_rejections,\n\
           test_unique_conflicts_dup_gamma_and_oob_region,\n\
         };\n",
        "/// Runs the 3 guard/alias cases of `r3_cov_laws5_tests` (`7`).\n\
         probe() -> int =\n\
           (if test_fuse_safe_guards_and_nonzero_intervals() then 1 else 0)\n\
           + (if test_port_commutation_distinct_and_keypath_rejections() then 2 else 0)\n\
           + (if test_unique_conflicts_dup_gamma_and_oob_region() then 4 else 0);\n",
    );
    let oracle = Oracle::compile("r3_cov_laws5_guards", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 7);
    Ok(())
}

#[test]
fn ported_r3_cov_laws5_incremental_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws5_tests.{\n\
           test_incremental_return_child_region_and_hash_guards,\n\
           test_subst_unique_into_child_lambda_tier3,\n\
           test_subst_unique_same_region_tier1,\n\
         };\n",
        "/// Runs the 3 incremental/substitution cases of `r3_cov_laws5_tests` (`7`).\n\
         probe() -> int =\n\
           (if test_incremental_return_child_region_and_hash_guards() then 1 else 0)\n\
           + (if test_subst_unique_into_child_lambda_tier3() then 2 else 0)\n\
           + (if test_subst_unique_same_region_tier1() then 4 else 0);\n",
    );
    let oracle = Oracle::compile("r3_cov_laws5_inc", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 7);
    Ok(())
}

#[test]
fn ported_r3_cov_laws6_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws6_tests.{run_r3_cov_laws6_tests};\n",
        "/// Runs `r3_cov_laws6_tests` (`15`).\nprobe() -> int = run_r3_cov_laws6_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws6", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 15);
    Ok(())
}

#[test]
fn ported_r3_cov_laws7_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws7_tests.{run_r3_cov_laws7_tests};\n",
        "/// Runs `r3_cov_laws7_tests` (`15`).\nprobe() -> int = run_r3_cov_laws7_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws7", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 15);
    Ok(())
}

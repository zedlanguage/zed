//! Execution of ported `law_replay/r3_cov_laws{,2,3,4}_tests.zed` suites covering algebraic
//! rewrite laws, one test per module so every single test finishes under 60 s in `dev`.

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
fn ported_r3_cov_laws_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws_tests.{run_r3_cov_laws_tests};\n",
        "/// Runs `r3_cov_laws_tests` (`7`).\nprobe() -> int = run_r3_cov_laws_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws1", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 7);
    Ok(())
}

#[test]
fn ported_r3_cov_laws2_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws2_tests.{run_r3_cov_laws2_tests};\n",
        "/// Runs `r3_cov_laws2_tests` (`31`).\nprobe() -> int = run_r3_cov_laws2_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws2", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 31);
    Ok(())
}

#[test]
fn ported_r3_cov_laws3_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws3_tests.{run_r3_cov_laws3_tests};\n",
        "/// Runs `r3_cov_laws3_tests` (`63`).\nprobe() -> int = run_r3_cov_laws3_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws3", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 63);
    Ok(())
}

#[test]
fn ported_r3_cov_laws4_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_laws4_tests.{run_r3_cov_laws4_tests};\n",
        "/// Runs `r3_cov_laws4_tests` (`31`).\nprobe() -> int = run_r3_cov_laws4_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_laws4", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 31);
    Ok(())
}

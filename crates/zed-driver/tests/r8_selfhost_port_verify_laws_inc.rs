//! Execution of ported `law_replay/r3_cov_{domain,inc,inc2,inc3,inc4}_tests.zed` suites
//! covering domain facts and incremental hash/replay invariants via native Cranelift JIT.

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
fn ported_r3_cov_domain_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_domain_tests.{run_r3_cov_domain_tests};\n",
        "/// Runs `r3_cov_domain_tests` (`3`).\nprobe() -> int = run_r3_cov_domain_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_dom", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 3);
    Ok(())
}

#[test]
fn ported_r3_cov_inc_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_inc_tests.{run_r3_cov_inc_tests};\n",
        "/// Runs `r3_cov_inc_tests` (`7`).\nprobe() -> int = run_r3_cov_inc_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_inc", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 7);
    Ok(())
}

#[test]
fn ported_r3_cov_inc2_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_inc2_tests.{run_r3_cov_inc2_tests};\n",
        "/// Runs `r3_cov_inc2_tests` (`3`).\nprobe() -> int = run_r3_cov_inc2_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_inc2", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 3);
    Ok(())
}

#[test]
fn ported_r3_cov_inc3_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_inc3_tests.{run_r3_cov_inc3_tests};\n",
        "/// Runs `r3_cov_inc3_tests` (`3`).\nprobe() -> int = run_r3_cov_inc3_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_inc3", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 3);
    Ok(())
}

#[test]
fn ported_r3_cov_inc4_tests_pass() -> TestRes {
    let glue = wrap_glue(
        "import verify.law_replay.r3_cov_inc4_tests.{run_r3_cov_inc4_tests};\n",
        "/// Runs `r3_cov_inc4_tests` (`15`).\nprobe() -> int = run_r3_cov_inc4_tests();\n",
    );
    let oracle = Oracle::compile("r3_cov_inc4", &glue, &["probe"])?;
    assert_eq!(oracle.call_int("probe", &[])?, 15);
    Ok(())
}

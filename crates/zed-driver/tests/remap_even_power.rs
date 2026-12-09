//! Source-level checks for even-power key injectivity.
#![forbid(unsafe_code)]

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, verify_differential,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const TUPLE: &str = r"
sq(m: Map((int[0..], int[0..]), int)) -> Map((int, int), int) = m.rekey(k -> (k[0], k[1] ^ 2));
main() -> int = {
    local r = sq(Map(((1, 2), 10), ((3, 4), 20)));
    r[(3, 16)] else #notFound -> 0
};";

const SIGNED: &str = r"
sq(m: Map((int[0..], int), int)) -> Map((int, int), int) = m.rekey(k -> (k[0], k[1] ^ 2));
main() -> int = {
    local r = sq(Map(((1, 2), 10), ((3, -4), 20), ((3, 4), 30)));
    r[(3, 16)] else #notFound -> 0
};";

const SCALAR: &str = r"
sq(m: Map(int[0..], int)) -> Map(int, int) = m.rekey(k -> k ^ 2);
main() -> int = {
    local r = sq(Map((2, 10), (3, 20)));
    r[9] else #notFound -> 0
};";

// One key coordinate is a singleton. The unsigned square is the injectivity
// witness and the signed square is an extra output field.
const SUBSET: &str = r"
sq(m: Map((int[0..], int, int[1..=1]), int)) -> Map((int, int, int), int) = m.rekey(k -> (k[0] ^ 2, k[1], k[1] ^ 2));
main() -> int = {
    local r = sq(Map(((1, 2, 1), 10), ((3, -4, 1), 20)));
    r[(9, -4, 16)] else #notFound -> 0
};";

const NORMALIZED: &str = r"
sq(m: Map((int, int[0..]), int)) -> Map((int, int), int) = m.rekey(k -> (k[0], (k[1] + 0) ^ 2));
main() -> int = {
    local r = sq(Map(((1, 2), 10), ((3, 4), 20)));
    r[(3, 16)] else #notFound -> 0
};";

#[test]
fn one_signed_powers_agree_across_four_tiers() -> TestResult {
    for (tag, source) in [
        ("tuple_pow", TUPLE),
        ("scalar_pow", SCALAR),
        ("tuple_pow_subset", SUBSET),
        ("tuple_pow_normalized", NORMALIZED),
    ] {
        let report = verify_differential(tag, source, &OracleConfig::default())?;
        assert_eq!(report.kernel_canonical, "int:20");
        assert_eq!(report.jit_pre_pe_canonical, "int:20");
        assert_eq!(report.jit_post_pe_canonical, "int:20");
        assert_eq!(report.aot_canonical, "int:20");
        assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

#[test]
fn signed_coordinate_requires_collision_handling() -> TestResult {
    let unit = compile_source("tuple_pow_signed.zed", SIGNED, CompileConfig::default())?;
    assert!(unit.diagnostics.as_slice().iter().any(|diag| {
        diag.code == "E_UNHANDLED_FAILURE" && diag.headline.contains("#collision")
    }));
    Ok(())
}

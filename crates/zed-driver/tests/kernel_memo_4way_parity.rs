#![forbid(unsafe_code)]
//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) for
//! `@memoized` `Array` (`PVec`) vs `Tuple` cache key separation (`BUG-1`).

use std::error::Error;

use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] {tag}: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep)
}

/// Regression for BUG-1 across all 4 execution tiers:
/// `@memoized` function distinguishing `[int]` (`[1, 2]`) from `(int, int)`
/// (`(1, 2)`) MUST return `(1, 2, 1, 2)` on `zed-kernel`, Pre-PE JIT, Post-PE JIT,
/// and stripped AOT ELF (`< 1 MB`, `live_objects() == 0`).
#[test]
fn memoized_array_vs_tuple_4way_parity() -> TestRes {
    let src = r#"
@memoized
classify(x: [int] | (int, int)) -> int =
    if (x is [int]) { 1 } else { 2 };

main() -> (int, int, int, int) = {
    a: [int] = [1, 2];
    t: (int, int) = (1, 2);
    r1 = classify(a);
    r2 = classify(t);
    r3 = classify(a);
    r4 = classify(t);
    (r1, r2, r3, r4)
};
"#;
    assert_4way(
        "memo_array_vs_tuple_4way",
        src,
        "tuple:(int:1,int:2,int:1,int:2)",
    )?;
    Ok(())
}

/// Regression for BUG-1 with dynamically built `PVec` (`push`) vs `Tuple` and
/// distinct `Array` instances with identical elements (cache hit across handles).
#[test]
fn memoized_dynamic_pvec_vs_tuple_4way_parity() -> TestRes {
    let src = r#"
@memoized
classify(x: [int] | (int, int)) -> int =
    if (x is [int]) { 10 } else { 20 };

main() -> (int, int, int) = {
    a1: [int] = [1].push(2);
    a2: [int] = [1].push(2);
    t: (int, int) = (1, 2);
    (classify(a1), classify(t), classify(a2))
};
"#;
    assert_4way(
        "memo_dynamic_pvec_vs_tuple_4way",
        src,
        "tuple:(int:10,int:20,int:10)",
    )?;
    Ok(())
}

//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`,
//! 0 RC heap leaks) for Batch 1 soundness fixes (`S2-07`, `S4-01`, `S4-02`, `S4-04`, `S4-07`).

use std::error::Error;

use zed_check::diag::E_INVALID_ELSE_PAT;
use zed_driver::{CompileConfig, OracleConfig, compile_source, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn batch1_soundness_and_euclidean_div_mod_four_way_parity() -> TestRes {
    let src = r#"
id(x: int) -> int = x;

make_pair() -> int | #pair(int, Utf8String) = #pair(10, "abcd");

classify(x: int | Utf8String | #none) -> int = match x {
    5 -> 10,
    _ -> 2,
};

fail_owned(flag: bool) -> int | #err(Utf8String) =
    if flag { #err("heap-owned-" ++ "payload") } else { 7 };

main() -> (int, int, int, int, int, int, int, int, int, int, int, int) = {
    // S2-07: constant-folded and dynamic Euclidean `div` + positive-modulus `mod` + prelude `gcd`.
    local c1 = 7 div -2;
    local c2 = -7 div -2;
    local c3 = -1 div 4;
    local d1 = id(7) div id(-2) else #divByZero -> -999;
    local d2 = id(-7) div id(-2) else #divByZero -> -999;
    local d3 = id(-1) div id(4) else #divByZero -> -999;
    local m_neg = (id(7) mod id(-2)) else #divByZero -> 99;
    local g = gcd(48, 18);

    // S4-02: multi-binder `else #pair(a, b)` projects tuple elements `a: int`, `b: Utf8String`.
    local p = make_pair() else #pair(a, b) -> a + len(b);

    // S4-04: literal match over `int | Utf8String | #none` guards against atom propagation.
    local m5 = classify(5);
    local ms = classify("hi");
    local mn = classify(#none);

    // S4-07: payloadless `else #err -> 0` on heap-carrying `#err(Utf8String)` drops with 0 RC leaks.
    local dropped = fail_owned(true) else #err -> 0;

    (c1, c2, c3, d1, d2, d3, m_neg, g, p, m5 + dropped, ms, mn)
};
"#;
    let rep = verify_differential("batch1_soundness_parity", src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical.trim(),
        "tuple:(int:-3,int:4,int:-1,int:-3,int:4,int:-1,int:99,int:6,int:14,int:10,int:2,int:2)"
    );

    // S4-01 negative check through `zed-driver`: refutable `else` payloads are rejected cleanly.
    let bad_nested = r#"
g(b: bool) -> int | #outer(#inner(int)) | #outer(#other(Utf8String)) =
    if b { #outer(#inner(1)) } else { #outer(#other("s")) };
main() -> int = g(false) else #outer(#inner(v)) -> v;
"#;
    let c1 = compile_source("s4_01_nested.zed", bad_nested, CompileConfig::default())?;
    assert!(c1.has_errors());
    assert!(
        c1.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == E_INVALID_ELSE_PAT)
    );

    let bad_lit = r#"
g() -> int | #err(int) = #err(5);
main() -> int = g() else #err(0) -> 1;
"#;
    let c2 = compile_source("s4_01_lit.zed", bad_lit, CompileConfig::default())?;
    assert!(c2.has_errors());
    assert!(
        c2.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == E_INVALID_ELSE_PAT)
    );
    Ok(())
}

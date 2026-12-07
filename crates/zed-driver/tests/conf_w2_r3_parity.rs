//! End-to-end 4-way differential parity regressions (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! for `CONF-P0-W2` Claims 1, 6, 7, sibling Law 22, and Claim 9.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::E_REMAP_UNPROVED_INJECTIVE;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, compile_source,
    verify_differential,
};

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
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);
    Ok(rep)
}

#[test]
fn claim1_injective_rejection_and_transactional_unique_4way_parity() -> TestRes {
    // 1. Claim 1 counterexample is rejected at compile time with `E_REMAP_UNPROVED_INJECTIVE`.
    let bad_inj = r#"
@injective
f(k: int) -> int = 0;

main() -> Map(int, int) = Map((1, 10), (2, 11)).rekey(f);
"#;
    let unit = compile_source("claim1_bad_inj.zed", bad_inj, CompileConfig::default())?;
    assert!(unit.has_errors(), "fake @injective must fail compilation");
    assert!(
        unit.staged
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE),
        "expected E_REMAP_UNPROVED_INJECTIVE: {:?}",
        unit.staged.typed.diags.as_slice()
    );

    // 2. Verified `@injective`/`@bijective` + runtime `#collision` on `@unique(..., #transactional)`.
    let ok_src = r#"
@injective
inc(k: int) -> int = k + 1;

@bijective
neg(k: int) -> int = -k;

@unique(id, #transactional)
struct User { id: int, name: Utf8String }

rekey_tx(users: Set(User)) -> Map(int, User) | #collision = users.rekey(u -> u.id);

main() -> (int, int, int) = {
    local m = Map((1, 10), (2, 20));
    local r1 = m.rekey(inc);
    local r2 = m.rekey(neg);
    local u1 = User(id: 7, name: "alice");
    local u2 = User(id: 7, name: "bob");
    local hit_col = match rekey_tx(Set(u1, u2)) {
        #collision -> 1,
        _ -> 0,
    };
    local a = r1[2] else #notFound -> 0;
    local b = r2[-2] else #notFound -> 0;
    (a, b, hit_col)
};
"#;
    assert_4way("claim1_inj_tx_4way", ok_src, "tuple:(int:10,int:20,int:1)")?;
    Ok(())
}

#[test]
fn claim6_claim7_and_law22_boundary_discard_4way_parity() -> TestRes {
    // Claim 6: `{1 -> 7, 7 -> 7}.where(v -> #boundary).where(v -> v == 7) == {7 -> 7}`
    let claim6_src = r#"
main() -> Map(int, int) =
    Map((1, 7), (7, 7)).where(v -> #boundary).where(v -> v == 7);
"#;
    assert_4way("claim6_law4_boundary", claim6_src, "map:{int:7=>int:7}")?;

    // Claim 7: `{1 -> 7}.reindex(k -> k + 1).where(v -> #boundary) == {2 -> 2}`
    let claim7_src = r#"
main() -> Map(int, int) =
    Map((1, 7)).reindex(k -> k + 1).where(v -> #boundary);
"#;
    assert_4way("claim7_law5_boundary", claim7_src, "map:{int:2=>int:2}")?;

    // Sibling Law 22: `join3(L, R, #drop, #keep, #drop).where((k, _v) -> #boundary) == {1 -> 1}`
    let law22_src = r#"
main() -> Map(int, int | (int, int)) =
    join3(Map((1, 10)), Map((1, 20)), #drop, #keep, #drop).where((k, _v) -> #boundary);
"#;
    assert_4way("law22_boundary", law22_src, "map:{int:1=>int:1}")?;
    Ok(())
}

#[test]
fn claim9_reindex_and_array_group_preserve_keys_4way_parity() -> TestRes {
    // Exact Claim 9 counterexample with heap-allocated Utf8String values (`live_objects() == 0`).
    let claim9_src = r#"
main() -> Map(int, Map(int, Utf8String)) =
    Map((10, "a"), (20, "b")).reindex(k -> k + 1).group(v -> 0);
"#;
    assert_4way(
        "claim9_reindex_group_str",
        claim9_src,
        "map:{int:0=>map:{int:11=>str:\"a\",int:21=>str:\"b\"}}",
    )?;

    // Array -> map -> group preserves original array indices `0, 1, 2` inside inner bucket maps.
    let arr_grp_src = r#"
main() -> Map(int, Map(int, int)) =
    [10, 21, 30].map(v -> v + 1).group(v -> v mod 2);
"#;
    assert_4way(
        "claim9_array_map_group",
        arr_grp_src,
        "map:{int:0=>map:{int:1=>int:22},int:1=>map:{int:0=>int:11,int:2=>int:31}}",
    )?;
    Ok(())
}

//! Regression tests for `A17` WP-A (`doc_cover/`):
//! - `P0-1`: full-width `vc_mix` across values colliding in the low 42 bits (`0` vs `2^42`, `-1` vs `2^42 - 1`) + E2E `#miss` lookup
//! - `P1-5`: `mutant_suppression_hash` sensitivity to `subtree_hash` and `witness_digest`
//! - `P1-6`: H6 (`root_is_binary_sub`), H7 (`lhs_negated`/`rhs_negated`), and H9 (`cond_negated`) exemptions
//! - `P1-11`: arbitrary caller-supplied predicates in `shrink_int_by` and `shrink_list_by`
//!
//! All tests verify 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel),
    )?)
}

fn assert_4way(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn verdict_hash_full_width() -> TestRes {
    let mod_src = load_zed("zed/tooling/doc_cover/verdict_cache.zed")?;
    let driver = r#"
main() -> (bool, bool, int, int) = {
    local h_zero = compute_alpha_zir_hash([1], [0], [0], [0]) else #invalidZirStream -> -1;
    local h_hi = compute_alpha_zir_hash([1], [0], [0], [4398046511104]) else #invalidZirStream -> -1;
    local h_neg = compute_alpha_zir_hash([1], [0], [0], [-1]) else #invalidZirStream -> -1;
    local h_mask = compute_alpha_zir_hash([1], [0], [0], [4398046511103]) else #invalidZirStream -> -1;

    local k0 = VerdictKey(
        kind: #test, alpha_zir_hash: h_zero, target_profile: 1,
        rt_abi_hash: 2, diag_build_mode: 0, fixtures_digest: 3, seed: 0,
    );
    local k1 = VerdictKey(
        kind: #test, alpha_zir_hash: h_hi, target_profile: 1,
        rt_abi_hash: 2, diag_build_mode: 0, fixtures_digest: 3, seed: 0,
    );
    local st = verdict_cache_store(verdict_cache_new(), k0, #cacheablePure, true, 0, false);
    local r1 = verdict_cache_lookup(st[0], k1, #cacheablePure, false);
    local r0 = verdict_cache_lookup(r1[0], k0, #cacheablePure, false);
    local code1 = match r1[1] { #hit(passed, detail_code) -> 1, _ -> 0 };
    local code0 = match r0[1] { #hit(passed, detail_code) -> 1, _ -> 0 };
    (h_zero != h_hi, h_neg != h_mask, code1, code0)
};
"#;
    let full = format!("{mod_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_verdict_full_width",
        &full,
        "tuple:(bool:true,bool:true,int:0,int:1)",
    )
}

#[test]
fn mutate_suppression_hash_and_exemptions() -> TestRes {
    let mod_src = load_zed("zed/tooling/doc_cover/cover_mutate.zed")?;
    let driver = r#"
local site_base(op: int) -> AstMutSite = AstMutSite(
    site_id: 7, op_kind: op, is_int: true, rhs_is_lit: false,
    is_declared_const: false, is_under_neg: false, is_law_clause: false,
);

local has_code(ms: [Mutant], code: int) -> bool = loop {
    initial i = 0; initial found = false;
    while i < ms.len;
    local m = ms[i] else #outOfBounds -> Mutant(
        mutant_id: 0, site_id: -1, rule_id: 0, orig_op: 0, mut_code: -1, suppression_hash: 0,
    );
    found' = found || m.mut_code == code;
    i' = i + 1;
}.found;

main() -> (bool, bool, int, int, bool, int, bool, int) = {
    local s_sub1 = site_base(5) with { subtree_hash = 111 };
    local s_sub2 = site_base(5) with { subtree_hash = 222 };
    local s_wit1 = site_base(5) with { witness_digest = 5 };
    local s_wit2 = site_base(5) with { witness_digest = 6 };
    local m_sub1 = mutate_generate([s_sub1], false);
    local m_sub2 = mutate_generate([s_sub2], false);
    local m_wit1 = mutate_generate([s_wit1], false);
    local m_wit2 = mutate_generate([s_wit2], false);
    local dflt = Mutant(mutant_id: 0, site_id: -1, rule_id: 0, orig_op: 0, mut_code: 0, suppression_hash: 0);
    local sub_diff = (m_sub1[0] else #outOfBounds -> dflt).suppression_hash
        != (m_sub2[0] else #outOfBounds -> dflt).suppression_hash;
    local wit_diff = (m_wit1[0] else #outOfBounds -> dflt).suppression_hash
        != (m_wit2[0] else #outOfBounds -> dflt).suppression_hash;

    local h6_exempt = mutate_generate([site_base(9) with { root_is_binary_sub = true }], false);
    local h7_lhs = mutate_generate([site_base(10) with { lhs_negated = true }], false);
    local h7_lhs_ok = has_code(h7_lhs, 11) && has_code(h7_lhs, 701)
        && has_code(h7_lhs, 702) && !has_code(h7_lhs, 703) && has_code(h7_lhs, 704);
    local h7_rhs = mutate_generate([site_base(10) with { rhs_negated = true }], false);
    local h7_rhs_ok = has_code(h7_rhs, 11) && has_code(h7_rhs, 701)
        && has_code(h7_rhs, 702) && has_code(h7_rhs, 703) && !has_code(h7_rhs, 704);
    local h9_exempt = mutate_generate([site_base(13) with { cond_negated = true }], false);
    (sub_diff, wit_diff, h6_exempt.len, h7_lhs.len, h7_lhs_ok, h7_rhs.len, h7_rhs_ok, h9_exempt.len)
};
"#;
    let full = format!("{mod_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_mutate_regress",
        &full,
        "tuple:(bool:true,bool:true,int:0,int:4,bool:true,int:4,bool:true,int:2)",
    )
}

#[test]
fn shrink_custom_predicates() -> TestRes {
    let mod_src = load_zed("zed/tooling/doc_cover/test_shrink.zed")?;
    let driver = r#"
local count_ge10(xs: [int]) -> int = loop {
    initial i = 0; initial c = 0;
    while i < xs.len;
    c' = c + (if (xs[i] else #outOfBounds -> 0) >= 10 { 1 } else { 0 });
    i' = i + 1;
}.c;

main() -> (int, int, int, int) = {
    local si = shrink_int_by(1000, v -> v * v >= 1500);
    local sl = shrink_list_by([3, 12, 1, 25, 7, 11], xs -> count_ge10(xs) >= 2);
    local a0 = sl.minimal[0] else #outOfBounds -> -1;
    local a1 = sl.minimal[1] else #outOfBounds -> -1;
    (si.minimal, sl.minimal.len, a0, a1)
};
"#;
    let full = format!("{mod_src}\n\n{driver}\n");
    assert_4way(
        "r9_a17_shrink_predicates",
        &full,
        "tuple:(int:39,int:2,int:10,int:10)",
    )
}

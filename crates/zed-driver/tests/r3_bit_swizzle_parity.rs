//! End-to-end 4-way differential parity tests (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! for Entry-10 GF(2) bit-swizzle (`Swizzle(3, 0, 3)`) and two-level affine+XOR
//! bijections, cross-checked against `.rekey` / `reindex` ZIR Entry-10 certificates.

use std::error::Error;

use zed_check::elaborate_module_source;
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{ZirCatalogEntry, ZirWitnessDetail, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    Ok(())
}

#[test]
fn entry10_bit_swizzle_and_two_level_4way_differential_parity() -> TestRes {
    // 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
    //    exercising `bitXor`, `bitAnd`, `bitOr`, `shl`, `shr` for:
    //    - `Swizzle(3, 0, 3)` bijection & involution round-trip across all 64 keys `[0..64)`
    //    - Two-level affine+XOR bijection (`128 * shr(k, 6) + 16 + swizzle(k & 63)`) + inverse
    //    - Map reindexing via `Swizzle(3, 0, 3)` preserving all entries with zero collisions.
    let src = r#"
swizzle303(k: int) -> int = bitXor(k, bitAnd(shr(k, 3), 7));

two_level_fwd(k: int) -> int = {
    lo = bitAnd(k, 63);
    hi = shr(k, 6);
    128 * hi + 16 + swizzle303(lo)
};

two_level_inv(y: int) -> int = {
    shifted = y - 16;
    hi = shifted div 128;
    s = shifted mod 128;
    shl(hi, 6) + swizzle303(s)
};

check_all_64(i: int, acc: int) -> int =
    if i >= 64 {
        acc
    } else {
        fwd = swizzle303(i);
        back = swizzle303(fwd);
        ok1 = if back == i { 1 } else { 0 };
        t_fwd = two_level_fwd(i + 64);
        t_back = two_level_inv(t_fwd);
        ok2 = if t_back == i + 64 { 1 } else { 0 };
        check_all_64(i + 1, acc + ok1 + ok2)
    };

swizzle_swap2(k: int) -> int = bitOr(shl(bitAnd(k, 1), 1), bitAnd(shr(k, 1), 1));

main() -> int = {
    ok_roundtrips = check_all_64(0, 0);
    m0 = Map((0, 10), (8, 20), (9, 30), (63, 40));
    m1 = Map(
        (swizzle303(0), m0[0] else #notFound -> 0),
        (swizzle303(8), m0[8] else #notFound -> 0),
        (swizzle303(9), m0[9] else #notFound -> 0),
        (swizzle303(63), m0[63] else #notFound -> 0),
    );
    v0 = m1[0] else #notFound -> 0;
    v8 = m1[9] else #notFound -> 0;
    v9 = m1[8] else #notFound -> 0;
    v63 = m1[56] else #notFound -> 0;
    s2 = swizzle_swap2(1) * 10 + swizzle_swap2(2);
    ok_roundtrips + v0 + v8 + v9 + v63 + s2
};
"#;
    // ok_roundtrips = 128, v0+v8+v9+v63 = 100, s2 = 2*10 + 1 = 21 -> total = 249.
    assert_4way("entry10_bit_swizzle_4way", src, "int:249")?;

    // 2. Cross-check `.reindex` / `.rekey` surface program carrying a verified Entry-10
    //    `BitSwizzleAffine` ZIR certificate (`is_affine() == false`, `verify_structure() == true`)
    //    whose `KernelOracle` result matches the 4-way swizzled map output (`100`) identically.
    let reindex_src = r#"
main() -> int = {
    m0 = Map((0, 10), (8, 20), (9, 30), (63, 40));
    m1 = reindex(m0, k -> bitXor(k, bitAnd(shr(k, 3), 7)));
    v0 = m1[0] else #notFound -> 0;
    v8 = m1[9] else #notFound -> 0;
    v9 = m1[8] else #notFound -> 0;
    v63 = m1[56] else #notFound -> 0;
    v0 + v8 + v9 + v63
};
"#;
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), reindex_src, &mut interner)?;
    validate_module(&elab.module)?;
    let cert = elab
        .module
        .remaps
        .iter()
        .find_map(|r| r.cert.as_ref())
        .ok_or("missing reindex Entry 10 certificate")?;
    assert_eq!(cert.entry, ZirCatalogEntry::BitSwizzleAffine);
    assert!(cert.verify_structure());
    assert!(cert.is_layout_preserving_bijection());
    assert!(!cert.is_affine());
    assert!(matches!(
        cert.detail,
        ZirWitnessDetail::BitSwizzle { width_bits: 6, .. }
    ));
    let k_val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing reindex main")?;
    assert_eq!(k_val, Value::Int(Int::from(100)));
    assert_4way("entry10_reindex_4way", reindex_src, "int:100")?;

    // 3. 4-way differential parity on large-shift (`b >= DEFAULT_POW_MAX_BITS`),
    //    zero-base, and negative-base shift edge cases matching `rt_arith.rs`.
    let shift_edge_src = r#"
main() -> int = {
    a = shr(1, 2000000);
    b = shr(0 - 1, 2000000);
    c = shl(0, 2000000);
    d = shr(0 - 1, 1);
    e = shr(0 - 5, 1);
    f = shl(0 - 3, 2);
    g = shr(1, 1048576);
    h = shr(0 - 1, 1048576);
    i = shr(1024, 10);
    a + b + c + d + e + f + g + h + i
};
"#;
    // 0 + (-1) + 0 + (-1) + (-3) + (-12) + 0 + (-1) + 1 = -17.
    assert_4way("entry10_shift_edge_4way", shift_edge_src, "int:-17")?;
    Ok(())
}

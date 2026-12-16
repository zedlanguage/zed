//! Wave Q1 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` RPATH,
//! `live_objects() == 0`) for collection quantifiers, uniform `isEmpty`/`nonEmpty`,
//! `Array`/`Bytes` membership, `Set` predicates, and `>< (&&&)` / `>< (|||)`
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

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

#[test]
fn quantifiers_empty_short_circuit_and_count_4way_parity() -> TestRes {
    let src = r#"
main() -> (bool, bool, bool, bool, bool, bool, int, int) = {
    empty_b: [bool] = [];
    bs1: [bool] = [false, true, false];
    bs2: [bool] = [true, true, true];
    xs: [int] = [1, 2, 3, 4, 5];
    a0 = empty_b.any;
    a1 = empty_b.all;
    a2 = empty_b.none;
    b0 = bs1.any && bs2.all && !bs1.none;
    p1 = xs.any(v -> v == 3) && !xs.any(v -> v == 99);
    p2 = xs.all(v -> v > 0) && xs.none(v -> v < 0);
    c1 = xs.count(v -> v > 2);
    c2 = xs.count((i, v) -> i + v >= 5);
    (a0, a1, a2, b0, p1, p2, c1, c2)
};
"#;
    assert_4way(
        "wave_q1_quant_core",
        src,
        "tuple:(bool:false,bool:true,bool:true,bool:true,bool:true,bool:true,int:3,int:3)",
    )?;
    Ok(())
}

#[test]
fn uniform_emptiness_membership_set_predicates_and_par_reduce_4way_parity() -> TestRes {
    let src = r#"
main() -> (bool, bool, bool, bool, bool, bool, bool, bool) = {
    xs: [int] = [10, 20, 30];
    empty_xs: [int] = [];
    s1: Set(int) = {1, 2};
    s2: Set(int) = {1, 2, 3};
    s3: Set(int) = {4, 5};
    bs_t: [bool] = [true, true, true];
    bs_m: [bool] = [false, true, false];
    e_ok = empty_xs.isEmpty && !empty_xs.nonEmpty && xs.nonEmpty && !xs.isEmpty;
    str_ok = "".isEmpty && "hi".nonEmpty;
    arr_in = (20 in xs) && (99 not in xs) && xs.contains(10) && !xs.contains(7);
    sub_ok = s1.isSubsetOf(s2) && !s2.isSubsetOf(s1);
    dis_ok = s1.isDisjoint(s3) && !s1.isDisjoint(s2);
    r_and = (bs_t >< (&&&)) else { #empty -> false };
    r_or = (bs_m >< (|||)) else { #empty -> false };
    rng_ok = (0..<10).any(v -> v == 7) && (0..<5).all(v -> v < 5);
    (e_ok, str_ok, arr_in, sub_ok, dis_ok, r_and, r_or, rng_ok)
};
"#;
    assert_4way(
        "wave_q1_membership_set_reduce",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )?;
    Ok(())
}

#[test]
fn narrowing_and_map_two_arg_predicate_4way_parity() -> TestRes {
    let src = r#"
first_or_zero(xs: [int]) -> int =
    if xs.any(v -> v > 0) { xs.first } else { 0 };

main() -> (int, int, bool, int) = {
    a = first_or_zero([7, 8, 9]);
    b = first_or_zero([]);
    m: Map(Utf8String, int) = {"a" -> 1, "bb" -> 2};
    m_ok = m.all((k, v) -> k.len == v) && m.nonEmpty;
    m_cnt = m.count((k, v) -> v >= 2);
    (a, b, m_ok, m_cnt)
};
"#;
    assert_4way(
        "wave_q1_narrow_map",
        src,
        "tuple:(int:7,int:0,bool:true,int:1)",
    )?;
    Ok(())
}

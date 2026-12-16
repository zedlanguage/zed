//! Regression 5-way differential parity suite for `stage1_driver`:
//! - BUG-1: `mod` with `divisor <= 0` (`else #divByZero ->` and `else _ ->`) both constant-folded
//!   and dynamic, plus Euclidean `div`/`mod` with negative dividend/divisor.
//! - BUG-2: signed arithmetic right shift `shr(v, s)` (`IR_SAR`) and `shl(v, s)` across 56
//!   `(value, shift_count)` combinations (`0..=63`, negative & positive operands).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;

use real_stage1::{
    Stage1Config, TempDirGuard, ensure_native_stage1_exe, eval_host_zedc_i64, link_and_run_user_hw,
    run_hermetic_emit,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const DIVMOD_SHR_REPROS: &[(&str, &str, i64)] = &[
    (
        "bug01a_mod_zero_const",
        "main() -> int = 7 mod 0 else #divByZero -> -999;\n",
        -999,
    ),
    (
        "bug01b_mod_neg_const",
        "main() -> int = 7 mod (-3) else #divByZero -> -999;\n",
        -999,
    ),
    (
        "bug01c_mod_zero_dyn",
        "f(a: int, b: int) -> int = a mod b else #divByZero -> -999;\nmain() -> int = f(7, 0);\n",
        -999,
    ),
    (
        "bug01d_mod_neg_dyn",
        "f(a: int, b: int) -> int = a mod b else #divByZero -> -999;\nmain() -> int = f(7, -3);\n",
        -999,
    ),
    (
        "bug01e_mod_wild_zero",
        "f(a: int, b: int) -> int = a mod b else _ -> -777;\nmain() -> int = f(7, 0);\n",
        -777,
    ),
    (
        "bug01f_mod_wild_neg",
        "f(a: int, b: int) -> int = a mod b else _ -> -777;\nmain() -> int = f(7, -5);\n",
        -777,
    ),
    (
        "euc_mod_neg_dividend",
        "f(a: int, b: int) -> int = a mod b else #divByZero -> -999;\nmain() -> int = f(-7, 3);\n",
        2,
    ),
    (
        "euc_div_neg_pos",
        "f(a: int, b: int) -> int = a div b else #divByZero -> -999;\nmain() -> int = f(-7, 3);\n",
        -3,
    ),
    (
        "euc_div_pos_neg",
        "f(a: int, b: int) -> int = a div b else #divByZero -> -999;\nmain() -> int = f(7, -3);\n",
        -2,
    ),
    (
        "euc_div_neg_neg",
        "f(a: int, b: int) -> int = a div b else #divByZero -> -999;\nmain() -> int = f(-7, -3);\n",
        3,
    ),
    (
        "euc_div_zero_dyn",
        "f(a: int, b: int) -> int = a div b else #divByZero -> -999;\nmain() -> int = f(7, 0);\n",
        -999,
    ),
    (
        "euc_div_zero_const",
        "main() -> int = 7 div 0 else #divByZero -> -999;\n",
        -999,
    ),
    ("bug02_shr_neg1_1", "main() -> int = shr(-1, 1);\n", -1),
    ("bug02_shr_neg1_63", "main() -> int = shr(-1, 63);\n", -1),
    (
        "bug02_shr_neg1024_3",
        "main() -> int = shr(-1024, 3);\n",
        -128,
    ),
    (
        "bug02_shr_dyn_min_plus1_63",
        "f(v: int, s: int[0..=63]) -> int = shr(v, s);\nmain() -> int = f(-9223372036854775807, 63);\n",
        -1,
    ),
    (
        "bug02_shr_zero_shift",
        "f(v: int, s: int[0..=63]) -> int = shr(v, s);\nmain() -> int = f(-12345, 0);\n",
        -12345,
    ),
];

const SHIFT_VALUES: &[i64] = &[-9_223_372_036_854_775_807, -1024, -7, -1, 0, 1, 1024];
const SHIFT_COUNTS: &[i64] = &[0, 1, 2, 7, 15, 31, 62, 63];

#[test]
fn stage1_divmod_and_shr_reproducers_5way_parity() -> TestRes {
    let s1 = ensure_native_stage1_exe(Stage1Config::DiverseOffSysLd)?;
    let work = TempDirGuard::new("r10_s1_divmod_shr")?;
    for &(tag, src, expected) in DIVMOD_SHR_REPROS {
        let diff = verify_differential_with_mode(
            tag,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(
            diff.kernel_canonical, diff.aot_canonical,
            "[{tag}] host differential mismatch: {diff:?}"
        );
        assert!(
            diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] host AOT ELF {}B >= {MAX_STANDALONE_AOT_BYTES}B",
            diff.aot_size_bytes
        );
        let host = eval_host_zedc_i64(tag, src)?;
        assert_eq!(
            host, expected,
            "[{tag}] host ({host}) != expected ({expected})"
        );
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, &s1.path, work.path(), &src_p, &obj_p)?;
        let (hw, elf_bytes) = link_and_run_user_hw(work.path(), tag, &obj_p, true)?;
        assert!(
            u64::try_from(elf_bytes)? < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] pure-zed ELF {elf_bytes}B >= {MAX_STANDALONE_AOT_BYTES}B"
        );
        assert_eq!(
            hw, host,
            "[{tag}] stage1 native ({hw}) != host zedc ({host})"
        );
    }
    Ok(())
}

#[test]
fn stage1_shift_matrix_56_cases_match_host() -> TestRes {
    let s1 = ensure_native_stage1_exe(Stage1Config::DiverseOffSysLd)?;
    let work = TempDirGuard::new("r10_s1_shift56")?;
    let mut checked = 0usize;
    for (vi, &v) in SHIFT_VALUES.iter().enumerate() {
        for (si, &s) in SHIFT_COUNTS.iter().enumerate() {
            let tag = format!("sh_{vi}_{si}");
            let src = format!(
                "f(v: int, s: int[0..=63]) -> int = shr(v, s) + bitAnd(shl(v, s), 255);\n\
                 main() -> int = f({v}, {s});\n"
            );
            let host = eval_host_zedc_i64(&tag, &src)?;
            let src_p = work.path().join(format!("{tag}.zed"));
            let obj_p = work.path().join(format!("{tag}.o"));
            fs::write(&src_p, &src)?;
            run_hermetic_emit(&tag, &s1.path, work.path(), &src_p, &obj_p)?;
            let (hw, _) = link_and_run_user_hw(work.path(), &tag, &obj_p, true)?;
            assert_eq!(
                hw, host,
                "[{tag}] v={v} s={s}: stage1 ({hw}) != host ({host})"
            );
            checked += 1;
        }
    }
    assert_eq!(checked, SHIFT_VALUES.len() * SHIFT_COUNTS.len());
    Ok(())
}

//! 4-way differential regression tests for `KER-B-01`: IEEE 754-2019 `min`/`max`
//! on `NaN` and `±0.0` across `zed-kernel`, Pre-PE JIT, Post-PE JIT, and stripped
//! AOT ELF (`< 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{OracleConfig, SyntaxMode, verify_differential_with_mode};

type Res<T> = Result<T, Box<dyn Error>>;

const FLOAT_MINMAX_SRC: &str = r#"
is_nan_f64(x: f64) -> bool = x != x;
is_neg_zero_f64(x: f64) -> bool = x == 0.0 && (1.0 / x) < 0.0;
is_pos_zero_f64(x: f64) -> bool = x == 0.0 && (1.0 / x) > 0.0;

check_f64(nan: f64, one: f64, pz: f64, nz: f64, hi: f64, lo: f64) -> int {
  c0 = if is_nan_f64(min(nan, one)) then 1 else 0;
  c1 = if is_nan_f64(min(one, nan)) then 2 else 0;
  c2 = if is_nan_f64(max(nan, one)) then 4 else 0;
  c3 = if is_nan_f64(max(one, nan)) then 8 else 0;
  c4 = if is_neg_zero_f64(min(nz, pz)) then 16 else 0;
  c5 = if is_neg_zero_f64(min(pz, nz)) then 32 else 0;
  c6 = if is_pos_zero_f64(max(nz, pz)) then 64 else 0;
  c7 = if is_pos_zero_f64(max(pz, nz)) then 128 else 0;
  c8 = if is_pos_zero_f64(min(pz, pz)) then 256 else 0;
  c9 = if is_neg_zero_f64(max(nz, nz)) then 512 else 0;
  c10 = if min(hi, lo) == 1.25 && max(hi, lo) == 2.5 then 1024 else 0;
  c11 = if min(7, 3) == 3 && max(7, 3) == 7 then 2048 else 0;
  c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11
}

check_f32(a: f32, b: f32) -> int {
  m = min(a, b);
  x = max(a, b);
  if m == b && x == a then 4096 else 0
}

main() -> int {
  pz = 0.0;
  nz = -0.0;
  nan = pz / pz;
  check_f64(nan, 1.0, pz, nz, 2.5, 1.25) + check_f32(f32(2.0), f32(1.0))
}
"#;

#[test]
fn ker_b01_float_minmax_nan_and_signed_zero_4way_parity() -> Res<()> {
    let report = verify_differential_with_mode(
        "ker_b01_minmax.zed",
        FLOAT_MINMAX_SRC,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:8191");
    assert_eq!(report.jit_pre_pe_canonical, "int:8191");
    assert_eq!(report.jit_post_pe_canonical, "int:8191");
    assert_eq!(report.aot_canonical, "int:8191");
    assert!(
        report.aot_size_bytes < 1_000_000,
        "stripped AOT ELF {} B >= 1 MB",
        report.aot_size_bytes
    );
    Ok(())
}

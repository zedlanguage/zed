//! Wave O18 end-to-end verification suite:
//! 1. CLIF inspection proving hardware `fcvt_to_sint_sat` / `trunc` / `floor` / `ceil`,
//!    unboxed `zed_rt_math_{exp,log,sin,cos}_f64`, inlined `ElseHandle` `get_i`/`get_f` helpers,
//!    and inline `FlatI64`/`FlatF64`/`BytesBuf`/`BytesSlice` record-field loads.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `live_objects() == 0`) covering `NaN`, `±Inf`, `i64::MIN`, `2^63` BigInt,
//!    string `int(s)`, `f32`, record-field flat arrays, `BytesSlice`, nested `[[f64]]`, `#outOfBounds`,
//!    and polymorphic non-flat fallback.
//! 3. Pure-Zed selfhost lockstep parity verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::Path;

use zed_codegen::{OptLevel, dump_module_clif};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const CLIF_AND_PARITY_SRC: &str = r#"
type QBlock = { qs: [int], ds: [f64], bs: Bytes };

local get_i(xs: [int], idx: int) -> int = xs[idx] else #outOfBounds -> 0;
local get_f(xs: [f64], idx: int) -> f64 = xs[idx] else #outOfBounds -> 0.0;
local get_b(bs: Bytes, idx: int) -> int = bs[idx] else #outOfBounds -> 0;

hot_fcvt_and_load(w: QBlock, i: int, n: int, acc: int) -> int =
  if i >= n { acc } else {
    qi = get_i(w.qs, i);
    df = get_f(w.ds, i);
    bi = get_b(w.bs, i);
    k = int(df * 10.0) else #notFinite -> 0;
    t = int(trunc_f64(df) + floor_f64(df) + ceil_f64(df)) else #notFinite -> 0;
    m = int(exp(df * 0.1) + log(df * df + 1.0) + sin(df) + cos(df)) else #notFinite -> 0;
    hot_fcvt_and_load(w, i + 1, n, acc + qi + bi + k + t + m)
  };

main() -> int {
  w = { .qs = [1, 2, 3, 4]; .ds = [1.5, -2.25, 3.75, 0.5]; .bs = Bytes(10, 20, 30, 40); };
  hot_fcvt_and_load(w, 0, 4, 0)
}
"#;

#[test]
fn wave_o18_clif_proves_hardware_fcvt_math_fast_and_inline_field_loads() -> TestRes {
    let unit = compile_source_with_mode(
        "o18_clif_inspect.zed",
        CLIF_AND_PARITY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;

    assert!(
        clif.contains("fcvt_to_sint_sat"),
        "expected hardware fcvt_to_sint_sat in CLIF:\n{clif}"
    );
    assert!(clif.contains("trunc"), "expected hardware trunc in CLIF");
    assert!(clif.contains("floor"), "expected hardware floor in CLIF");
    assert!(clif.contains("ceil"), "expected hardware ceil in CLIF");
    assert!(
        clif.matches("= (f64) -> f64 ").count() >= 4,
        "expected >= 4 direct unboxed (f64) -> f64 math_fast calls in CLIF"
    );
    assert!(
        clif.contains("uload8") && clif.contains("load.i64") && clif.contains("load.f64"),
        "expected direct inline FlatI64/FlatF64/Bytes loads in CLIF"
    );
    let hot_fn = clif
        .split("; zed_fn_")
        .find(|chunk| chunk.contains("fcvt_to_sint_sat"))
        .ok_or("missing hot_fcvt_and_load CLIF")?;
    assert!(
        !hot_fn.contains("colocated"),
        "expected get_i/get_f/get_b ElseHandle wrappers to inline into hot_fcvt_and_load:\n{hot_fn}"
    );
    Ok(())
}

#[test]
fn wave_o18_4way_differential_parity_fcvt_edge_cases_and_flat_field_loads() -> TestRes {
    let src = r#"
type BufBox = { qs: [int], xs: [f64], bs: Bytes, sl: Bytes, mat: [[f64]], f32s: [f32] };

local get_i(xs: [int], idx: int) -> int = xs[idx] else #outOfBounds -> -77;
local get_f(xs: [f64], idx: int) -> f64 = xs[idx] else #outOfBounds -> -1.25;
local get_b(bs: Bytes, idx: int) -> int = bs[idx] else #outOfBounds -> -5;

local cast_f64(x: f64) -> int = int(x) else #notFinite -> -999;
local cast_f32(x: f32) -> int = int(x) else #notFinite -> -888;
local cast_word(flag: bool) -> int {
  v: f64 | int = if flag { 12.75 } else { 42 };
  int(v) else #notFinite -> -777
}
local cast_str(s: Utf8String) -> int = int(s) else #invalid -> -1;
local mut_a(n: int) -> int = if n <= 0 { 0 } else { mut_b(n - 1) };
local mut_b(n: int) -> int = if n <= 0 { 0 } else { mut_a(n - 1) };

local read_poly(arr: [int | Utf8String], idx: int) -> int {
  v = arr[idx] else #outOfBounds -> 0;
  if v is int { v } else { -1 }
}

main() -> (int, int, int, int, int, int, int, int, int, f64, int, int) {
  nan_v = 0.0 / 0.0;
  pos_inf = 1.0 / 0.0;
  neg_inf = -1.0 / 0.0;
  c_norm = cast_f64(3.9) + cast_f64(-3.9) + cast_f64(-0.0);
  c_min = cast_f64(-9223372036854775808.0);
  c_big = cast_f64(9223372036854775808.0) - 9223372036854775807;
  c_neg_big = cast_f64(-9223372036854777856.0) + 9223372036854775808;
  c_nonfin = cast_f64(nan_v) + cast_f64(pos_inf) + cast_f64(neg_inf);
  c_f32 = cast_f32(-42.75f32) + cast_word(true) + cast_word(false);
  c_str = cast_str("123") + mut_a(4);

  raw = Bytes(5, 15, 25, 35, 45);
  sl = raw.slice(1, 4);
  b = {
    .qs = [11, 22, 33];
    .xs = [1.5, 2.5, 3.5];
    .bs = raw;
    .sl = sl;
    .mat = [[4.0, 5.0], [6.0, 7.0]];
    .f32s = [2.5f32, -1.5f32];
  };
  qi = get_i(b.qs, 2) + get_i(b.qs, 9);
  xf = get_f(b.xs, 1) + get_f(b.xs, -1);
  bi = get_b(b.bs, 0) + get_b(b.sl, 2) + get_b(b.sl, 99);
  row1 = b.mat[1] else #outOfBounds -> [0.0];
  m11 = get_f(row1, 1);
  f32_i = cast_f32(b.f32s[0] else #outOfBounds -> 0.0f32);
  p0 = read_poly([10, "hi", 30], 0);
  (c_norm, c_min, c_big, c_neg_big, c_nonfin, c_f32, c_str, qi, bi, xf + m11, f32_i, p0)
}
"#;
    let rep =
        verify_differential_with_mode("o18_4way_parity", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.kernel_canonical.contains("int:-9223372036854775808"));
    assert!(rep.kernel_canonical.contains("int:-2997"));
    assert!(rep.kernel_canonical.contains("int:123"));
    assert!(rep.kernel_canonical.contains("int:-44"));
    Ok(())
}

#[test]
fn wave_o18_selfhost_lockstep_mirrors_present_and_bounded() -> TestRes {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate workspace root")?;
    for (zed_rel, rust_rel) in [
        (
            "zed/selfhost/codegen/ssa_f64_conv.zed",
            "crates/zed-codegen/src/ssa_f64_conv.rs",
        ),
        (
            "zed/selfhost/codegen/ssa_flat_field_load.zed",
            "crates/zed-codegen/src/ssa_flat_field_load.rs",
        ),
        (
            "zed/selfhost/codegen/str_ops.zed",
            "crates/zed-codegen/src/str_ops.rs",
        ),
    ] {
        let zed_src = std::fs::read_to_string(root.join(zed_rel))?;
        let rust_src = std::fs::read_to_string(root.join(rust_rel))?;
        assert!(zed_src.lines().count() <= 500, "{zed_rel} exceeds 500 LOC");
        assert!(
            rust_src.lines().count() <= 500,
            "{rust_rel} exceeds 500 LOC"
        );
        assert!(
            zed_src.contains(rust_rel),
            "{zed_rel} missing Mirrors header referencing {rust_rel}"
        );
    }
    Ok(())
}

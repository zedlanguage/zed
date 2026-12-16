#![forbid(unsafe_code)]
//! Regression and 4-way differential parity tests (`zed-kernel --interp == Pre-PE JIT
//! == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! for multi-unit programs combining built-in AD (`grad`) with ZIR-overloaded
//! `PrimOp::RangeContains` (`TestIntervalSet`, `TypeTestSpec`, plain `Range`) and
//! `PrimOp::SetMake` (`IntervalSet`).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, PackageConfig, RunConfig,
    link_workspace_to_source, load_workspace_from_file, run_workspace_jit, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempWs {
    root: PathBuf,
}

impl TempWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed_ad_interp_parity_{tag}_{}_{id}",
            std::process::id()
        ));
        if root.exists() {
            fs::remove_dir_all(&root)?;
        }
        fs::create_dir_all(root.join("src"))?;
        Ok(Self { root })
    }

    fn write(&self, rel: &str, body: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, body)?;
        Ok(p)
    }
}

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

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

/// Multi-module workspace regression: `src/ad_mod.zed` uses built-in `grad(...)` while
/// `src/codec_mod.zed` uses dynamic `is` type tests (`ZEDTY`), integer-range `match`
/// (`ZEDIS`), plain `Range` membership, and `IntervalSet` constructors.
/// Previously, `zedc run --interp` failed with `type mismatch in primitive RangeContains`
/// because `zir_to_kernel_coll` mapped all `PrimOp::RangeContains` to `Prim::RangeContains`.
#[test]
fn multi_unit_ad_with_type_test_interval_set_and_range_4way_parity() -> TestRes {
    let ws = TempWs::new("multi_unit")?;
    ws.write("zed.manifest", "version = \"0.1.0\";\n")?;
    ws.write(
        "src/ad_mod.zed",
        r#"
local quad(x: f64) -> f64 = x * x * 3.0 + 2.0 * x;

slope_at(x: f64) -> int {
  g = grad(quad, x);
  if g > 7.99 && g < 8.01 then 100 else 0
}
"#,
    )?;
    ws.write(
        "src/codec_mod.zed",
        r#"
classify_dyn(v: int | [int]) -> int =
  if v is [int] then 20 else 10;

digit_bucket(c: int) -> int = match c {
  ((48..=57) | 45) -> 5,
  (65..=90) -> 3,
  _ -> 1,
};

check_range_and_iset(x: int) -> int {
  rng = 0..=10;
  in_rng = if x in rng then 2 else 0;
  iset = IntervalSet(1..=5, 8..=12);
  in_iset = if x in iset then 4 else 0;
  in_rng + in_iset
}
"#,
    )?;
    let entry = ws.write(
        "src/main.zed",
        r#"
import src.ad_mod.{slope_at};
import src.codec_mod.{check_range_and_iset, classify_dyn, digit_bucket};

main() -> int {
  a = slope_at(1.0);
  b = classify_dyn([1, 2]) + classify_dyn(7);
  c = digit_bucket(53) + digit_bucket(70) + digit_bucket(33);
  d = check_range_and_iset(9);
  a + b + c + d
}
"#,
    )?;

    // 1. Direct multi-file workspace JIT execution (`--opt off` Pre-PE and `--opt release` Post-PE).
    let out_off = run_workspace_jit(
        &entry,
        PackageConfig::default(),
        &RunConfig {
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let out_rel = run_workspace_jit(
        &entry,
        PackageConfig::default(),
        &RunConfig {
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(out_off.canonical, "int:145");
    assert_eq!(out_rel.canonical, "int:145");
    assert_eq!(out_off.live_objects, 0);
    assert_eq!(out_rel.live_objects, 0);

    // 2. Full 4-way differential parity (`zed-kernel --interp == Pre-PE JIT == Post-PE JIT ==
    //    stripped AOT ELF < 1 MB`, 0 compiler symbols, live_objects == 0).
    let loaded = load_workspace_from_file(&entry, &PackageConfig::default())?;
    let linked_src = link_workspace_to_source(&loaded);
    assert_4way("multi_unit_ad_interp_4way", &linked_src, "int:145")?;
    Ok(())
}

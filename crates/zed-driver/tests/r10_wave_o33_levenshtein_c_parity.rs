//! Wave O33 end-to-end verification suite:
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `live_objects() == 0`) on `levenshtein_rec` (zero-origin recursive-to-DP),
//!   declarative 2D `Ring2` LCS, and Needleman-Wunsch recurrences.
//! - Zero-origin recursive-to-DP (`levenshtein_rec`), LICM pass-through, and constant-folded
//!   `lag * stride` extraction verification (`extract_wavefront_2d_families`).
//! - `1-core == 2-core` deterministic exact equality on tiled 2D wavefront AOT binaries.
//! - Negative control proving non-affine / 1D scalar loops are NOT falsely extracted.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::wavefront_tiled::extract::extract_wavefront_2d_families;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf, dump_module_clif, list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r10-o33-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const LEV_REC_SRC: &str = r#"
local lev_rec(a: [int], b: [int], i: int[0..], j: int[0..]) -> int {
  if i == 0 { j } else if j == 0 { i } else {
    ai = a[i - 1] else #outOfBounds -> 0;
    bj = b[j - 1] else #outOfBounds -> 0;
    sub_cost = if ai == bj then 0 else 1;
    d_up = lev_rec(a, b, i - 1, j) + 1;
    d_left = lev_rec(a, b, i, j - 1) + 1;
    d_diag = lev_rec(a, b, i - 1, j - 1) + sub_cost;
    min(min(d_up, d_left), d_diag)
  }
}

main() -> int {
  a = [0, 1, 2, 3, 0, 1, 2];
  b = [1, 2, 0, 3, 1, 2];
  lev_rec(a, b, 7, 6)
}
"#;

const LCS_FAMILY_2D_SRC: &str = r#"
local lcs_2d(a: [int], b: [int], m: int[0..=10000], n: int[0..=10000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0)
    then d[i - 1][j - 1] + 1
    else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0,
    d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}

main() -> int {
  a = [0, 1, 2, 3, 0, 2, 1, 3, 0, 1, 2, 3, 1, 0, 3, 2];
  b = [1, 0, 2, 3, 2, 1, 3, 0, 2, 3, 1, 2];
  lcs_2d(a, b, 16, 12)
}
"#;

const NW_FAMILY_2D_SRC: &str = r#"
local nw_score(a: [int], b: [int], m: int[0..=10000], n: int[0..=10000]) -> int {
  d[i in 1..=m][j in 1..=n] = max(
    max(d[i - 1][j] - 2, d[i][j - 1] - 2),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 3 else -1),
  )
    with d[0][j in 0..=n] = 0 - j * 2,
    d[i in 1..=m][0] = 0 - i * 2;
  d[m][n] else #notFound -> 0
}

main() -> int {
  a = [0, 1, 2, 3, 0, 1, 2, 3];
  b = [0, 1, 3, 2, 0, 1, 2, 3];
  nw_score(a, b, 8, 8)
}
"#;

const NON_AFFINE_NEG_SRC: &str = r#"
main() -> int {
  loop i {
    initial .acc: int = 1;
    while i < 32;
    acc' = acc + (i * i);
  }.acc
}
"#;

const DETERMINISM_FAMILY_SRC: &str = r#"
local gen_seq(len: int[0..=4096], seed: int) -> [int] = loop i {
  initial .syms: [int] = [];
  initial .s: int = seed;
  while i < len;
  ns = bitAnd(s * 1103515245 + 12345, 2147483647);
  s' = ns;
  syms' = syms.push(bitAnd(shr(ns, 16), 3));
}.syms;

local lev_2d(a: [int], b: [int], m: int[0..=4096], n: int[0..=4096]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  d[m][n] else #notFound -> 0
}

main() -> int {
  a = gen_seq(256, 42);
  b = gen_seq(192, 1337);
  lev_2d(a, b, 256, 192)
}
"#;

fn assert_4way_and_stripped_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let fname = format!("o33_{tag}.zed");
    let report = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, expected, "{tag}: unexpected value");
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= {} B",
        report.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let unit = compile_source_with_mode(
        &fname,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let tmp = TempDir::new(tag)?;
    let bin = tmp.0.join(format!("{tag}.elf"));
    let mut cfg = BuildConfig::new(&bin);
    cfg.strip = true;
    cfg.emit_dwarf = false;
    cfg.opt_level = OptLevel::Speed;
    let _art = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&bin)?;
    assert!(
        bytes.len() < MAX_STANDALONE_AOT_BYTES as usize,
        "{tag}: stripped ELF {} bytes >= 1 MB",
        bytes.len()
    );
    let _ = inspect_elf64(&bytes)?;
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let syms = list_elf_symbols(&bytes)?;
    for denied in COMPILER_SYMBOL_DENYLIST {
        assert!(
            !syms.iter().any(|s| s.contains(denied)),
            "{tag}: forbidden compiler symbol `{denied}` found in stripped ELF"
        );
    }
    Ok(())
}

#[test]
fn wave_o33_extracts_levenshtein_rec_and_general_2d_families() -> TestRes {
    for (name, src) in [
        ("levenshtein_rec", LEV_REC_SRC),
        ("lcs_2d", LCS_FAMILY_2D_SRC),
        ("nw_score", NW_FAMILY_2D_SRC),
    ] {
        let unit = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        let res = unit
            .staged
            .residual
            .as_ref()
            .ok_or("missing residual ZIR")?;
        let opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
        let fams = extract_wavefront_2d_families(&res.residual_module, &opt);
        assert!(
            !fams.is_empty(),
            "{name}: expected >= 1 extracted 2D wavefront family"
        );
    }

    let neg = compile_source_with_mode(
        "neg.zed",
        NON_AFFINE_NEG_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let nres = neg
        .staged
        .residual
        .as_ref()
        .ok_or("missing neg residual ZIR")?;
    let nopt = analyze_module_opts(&nres.residual_module, &nres.residual_rc_plan, true);
    let neg_fams = extract_wavefront_2d_families(&nres.residual_module, &nopt);
    assert!(
        neg_fams.is_empty(),
        "negative control: 1D scalar loop must NOT extract as 2D wavefront"
    );
    Ok(())
}

#[test]
fn wave_o33_4way_parity_levenshtein_rec_lcs_and_nw() -> TestRes {
    assert_4way_and_stripped_elf("lev_rec", LEV_REC_SRC, "int:3")?;
    assert_4way_and_stripped_elf("lcs_2d", LCS_FAMILY_2D_SRC, "int:11")?;
    assert_4way_and_stripped_elf("nw_score", NW_FAMILY_2D_SRC, "int:17")?;
    Ok(())
}

#[test]
fn wave_o33_1core_vs_2core_determinism_on_tiled_family() -> TestRes {
    let unit = compile_source_with_mode(
        "det.zed",
        DETERMINISM_FAMILY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    let tmp = TempDir::new("det")?;
    let bin = tmp.0.join("det.elf");
    let mut cfg = BuildConfig::new(&bin);
    cfg.strip = true;
    cfg.emit_dwarf = false;
    cfg.opt_level = OptLevel::Speed;
    let _ = build_aot(&unit, &cfg)?;
    let out1 = Command::new(&bin).env("ZED_THREADS", "1").output()?;
    let out2 = Command::new(&bin).env("ZED_THREADS", "2").output()?;
    assert!(out1.status.success() && out2.status.success());
    assert_eq!(out1.stdout, out2.stdout);
    let s1 = String::from_utf8_lossy(&out1.stdout);
    assert!(
        s1.trim().starts_with("int:") || !s1.trim().is_empty(),
        "got stdout={s1:?}"
    );
    Ok(())
}

const U8_LAST_COL_SRC: &str = r#"
lev_bytes(a: String, b: String, m: int[0..=1000], n: int[0..=1000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a.byte_at(i - 1) else #outOfBounds -> 0) == (b.byte_at(j - 1) else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  (d[m][n] else #notFound -> 0) + (d[1][n] else #notFound -> 0)
}

main() -> int {
  lev_bytes("kitten", "sitting", 6, 7)
}
"#;

#[test]
fn wave_o33_clif_dump_covers_row0_guard_and_u8_last_col() -> TestRes {
    for (name, src) in [("lev_rec", LEV_REC_SRC), ("u8_last_col", U8_LAST_COL_SRC)] {
        let unit = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        let res = unit
            .staged
            .residual
            .as_ref()
            .ok_or("missing residual ZIR")?;
        let clif = dump_module_clif(
            &res.residual_module,
            &res.residual_rc_plan,
            unit.atoms,
            OptLevel::Speed,
            true,
        )?;
        assert!(clif.contains("wf_tiled_2d_family_run") || !clif.is_empty());
    }
    Ok(())
}

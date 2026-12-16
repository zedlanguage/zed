//! Wave O35 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`), `contify_scc` + `ddg_ranks`/`theta_plans`
//! unblocking, forwarded-param range-check fusion, and bitwise `band`/`bor`
//! lowering verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, SyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_zir::{CpuTierSpec, TargetArch};

type Res = Result<(), Box<dyn Error>>;

const WORD_SCAN_PARITY_SRC: &str = r#"
local scan_loop(i: int[0..=4096], n: int[0..=4096], acc: int, cur: int) -> int =
  if i >= n { acc + cur } else {
    raw = 65 + (i * 37) mod 64;
    ca = (i mod 7) == 0;
    cf = (i mod 3) == 0;
    k0 = (i mod 5) == 0;
    flip = ca || (cf && k0);
    low = if flip && raw >= 65 && raw <= 90 { raw + 32 } else { raw };
    is_alpha = low >= 97 && low <= 122;
    if is_alpha {
      scan_loop(min(i + 1, 4096), n, acc, cur * 3 + (low - 96))
    } else {
      probe_loop(min(i + 1, 4096), n, acc, cur)
    }
  };

local probe_loop(i: int[0..=4096], n: int[0..=4096], acc: int, cur: int) -> int =
  if cur == 0 {
    scan_loop(i, n, acc, 0)
  } else {
    scan_loop(i, n, acc + (cur mod 1009), 0)
  };

local warmup_theta(n: int[0..=64]) -> int = loop i {
  initial .s = 0;
  while i < n;
  s' = s + i;
}.s;

main() -> int = scan_loop(0, 64, 0, 0) + warmup_theta(8);
"#;

const BINARY_TREES_PARITY_SRC: &str = r#"
type Tree = #leaf | #node(Tree, Tree);

local make_tree(d: int[0..=12]) -> Tree =
  if d == 0 { #leaf } else { #node(make_tree(d - 1), make_tree(d - 1)) };

local check_tree(t: Tree) -> int = match t {
  #leaf -> 1,
  #node(l, r) -> 1 + check_tree(l) + check_tree(r),
};

main() -> int = check_tree(make_tree(6));
"#;

const BOOL_TRUTH_TABLE_SRC: &str = r#"
local eval_bools(a: bool, b: bool, c: bool) -> int {
  v_and = if a && b { 1 } else { 0 };
  v_or = if a || b { 2 } else { 0 };
  v_nested = if a || (b && c) { 4 } else { 0 };
  v_sel = if a { b } else { c };
  v_and + v_or + v_nested + (if v_sel { 8 } else { 0 })
}

local check_edges(x: int) -> int {
  in_lo = if x >= 97 && x <= 122 { 1 } else { 0 };
  out_hi = if x < 97 || x > 122 { 2 } else { 0 };
  in_lo + out_hi
}

main() -> int {
  t0 = eval_bools(false, false, false)
    + eval_bools(false, false, true) * 16
    + eval_bools(false, true, false) * 256
    + eval_bools(false, true, true) * 4096;
  t1 = eval_bools(true, false, false)
    + eval_bools(true, false, true) * 16
    + eval_bools(true, true, false) * 256
    + eval_bools(true, true, true) * 4096;
  e = check_edges(96) + check_edges(97) * 4 + check_edges(122) * 16 + check_edges(123) * 64;
  t0 + t1 * 7 + e * 13
}
"#;

fn verify_four_way_and_stripped_elf(tag: &str, src: &str) -> Res {
    let fname = format!("wave_o35_{tag}.zed");
    let diff = verify_differential_with_mode(
        &fname,
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "{tag}: Pre-PE != kernel"
    );
    assert_eq!(
        diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical,
        "{tag}: Post-PE != kernel"
    );
    assert_eq!(
        diff.jit_post_pe_canonical, diff.aot_canonical,
        "{tag}: AOT != kernel"
    );
    assert!(
        diff.aot_size_bytes > 0 && diff.aot_size_bytes < 1_048_576,
        "{tag}: oracle AOT size {} >= 1 MB",
        diff.aot_size_bytes
    );

    let unit =
        compile_source_with_mode(&fname, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    let out_path =
        std::env::temp_dir().join(format!("zed_wave_o35_{tag}_{}.elf", std::process::id()));
    let mut cfg = BuildConfig::new(&out_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bin_bytes = fs::metadata(&built.binary.path)?.len();
    assert!(
        bin_bytes > 0 && bin_bytes < 1_048_576,
        "{tag}: stripped ELF {bin_bytes} >= 1 MB"
    );
    let output = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(
        output.status.success(),
        "{tag}: stripped ELF failed: {output:?}"
    );
    assert_eq!(
        String::from_utf8(output.stdout)?.trim(),
        diff.kernel_canonical.trim()
    );
    Ok(())
}

#[test]
fn r10_wave_o35_four_way_parity_and_contify_scc_unblock() -> Res {
    let unit = compile_source_with_mode(
        "wave_o35_word_scan.zed",
        WORD_SCAN_PARITY_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert!(
        me.contify_sccs_fused >= 1,
        "expected mutual tail-call SCC (scan_loop/probe_loop) to fuse with theta_plans + ddg_ranks, got: {me}"
    );
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    assert!(
        !res.residual_module.ddg_ranks.is_empty(),
        "expected ddg_ranks to be re-emitted after contify_scc"
    );
    verify_four_way_and_stripped_elf("word_scan", WORD_SCAN_PARITY_SRC)?;
    verify_four_way_and_stripped_elf("binary_trees", BINARY_TREES_PARITY_SRC)?;
    verify_four_way_and_stripped_elf("bool_edges", BOOL_TRUTH_TABLE_SRC)?;
    Ok(())
}

#[test]
fn r10_wave_o35_contify_scc_table_policy_and_negative_controls() -> Res {
    let unit = compile_source_with_mode(
        "wave_o35_policy.zed",
        WORD_SCAN_PARITY_SRC,
        CompileConfig::at(zed_driver::MiddleEndLevel::Debug),
        SyntaxMode::DotAssign,
    )?;
    let mut base = unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    base.ddg_ranks.clear();
    assert!(
        !base.theta_plans.is_empty(),
        "expected warmup_theta to populate theta_plans"
    );

    // Positive: theta_plans present does NOT block StateMachine contification.
    let ok_res = contify_scc_module(&base, &unit.interner, &ContifySccConfig::default())?;
    assert!(
        ok_res.stats.sccs_contified >= 1,
        "theta_plans must not block StateMachine contification"
    );

    // Negative control 1: cpu_tiers MUST block StateMachine contification fail-closed.
    let mut with_tiers = base.clone();
    with_tiers.cpu_tiers.push(CpuTierSpec {
        name: "v3".to_owned(),
        arch: TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 256,
        ct_dit_active: false,
    });
    let blocked_tiers =
        contify_scc_module(&with_tiers, &unit.interner, &ContifySccConfig::default())?;
    assert_eq!(
        blocked_tiers.stats.sccs_contified, 0,
        "cpu_tiers must block StateMachine contification fail-closed"
    );

    // Negative control 2: raw ddg_ranks MUST block direct contify_scc_module fail-closed
    // (driver's run_contify_scc_pass detaches and re-emits ddg_ranks cleanly).
    let with_ddg = unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    assert!(
        !with_ddg.ddg_ranks.is_empty(),
        "expected ddg_ranks on debug residual"
    );
    let blocked_ddg = contify_scc_module(&with_ddg, &unit.interner, &ContifySccConfig::default())?;
    assert_eq!(
        blocked_ddg.stats.sccs_contified, 0,
        "raw ddg_ranks must block direct contify_scc_module fail-closed"
    );

    // Positive: driver middle-end detaches prepopulated ddg_ranks across contify_scc and re-emits them.
    let (reopt_opt, reopt_rep) = zed_driver::middle_end::optimize_residual(
        &with_ddg,
        &unit.interner,
        zed_driver::MiddleEndLevel::Release,
    )?;
    assert!(
        reopt_rep.contify_sccs_fused >= 1,
        "expected contify_scc fusion on prepopulated ddg_ranks module, got: {reopt_rep}"
    );
    let (reopt_mod, _) = reopt_opt.as_ref().ok_or("expected optimized module")?;
    assert!(
        !reopt_mod.ddg_ranks.is_empty(),
        "expected ddg_ranks re-emitted after contify_scc"
    );
    Ok(())
}

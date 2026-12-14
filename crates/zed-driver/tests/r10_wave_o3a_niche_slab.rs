//! Wave O3-A (`P0-5`) end-to-end 4-way differential parity, CLIF lowering verification,
//! boundary materialization, and `i64::MAX + 1` / `i64::MIN - 1` overflow negative-control
//! tests for 24-byte `NichedPairNode` slabs and small-int `Add`/`Sub` fast paths.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_function_codegen,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_o3a_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_4way_parity(tag: &str, src: &str, expected_stdout: &str) -> TestRes {
    let report = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        report.kernel_canonical, expected_stdout,
        "{tag}: kernel mismatch"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, expected_stdout,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected_stdout,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(
        report.aot_canonical, expected_stdout,
        "{tag}: AOT canonical mismatch"
    );

    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.0.join(tag);
    let mut build_cfg = BuildConfig::new(&bin);
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.strip = true;
    let built = build_aot(&unit, &build_cfg)?;
    let size = fs::metadata(&built.binary.path)?.len();
    assert!(
        size < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {size} B >= 1 MB"
    );
    let elf_bytes = fs::read(&built.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;

    let out = Command::new(&built.binary.path).output()?;
    assert!(
        out.status.success(),
        "{tag}: AOT binary exited with {:?}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    assert_eq!(stdout, expected_stdout, "{tag}: AOT stdout mismatch");
    Ok(())
}

const BINARY_TREES_SRC: &str = r#"
type Tree = #leaf | (Tree, Tree);

make_tree(d: int[0..=20]) -> Tree = if d == 0 {
  #leaf
} else {
  (make_tree(d - 1), make_tree(d - 1))
};

check_tree(t: Tree, acc: int[0..]) -> int[0..] = match t {
  #leaf -> acc + 1,
  (#leaf, #leaf) -> acc + 3,
  (l, r) -> check_tree(r, check_tree(l, acc + 1)),
};

run_depth(d: int[0..=20]) -> int[0..] {
  t = make_tree(d);
  check_tree(t, 0)
}

main() -> int[0..] {
  run_depth(0) + run_depth(1) + run_depth(8) + run_depth(10)
}
"#;

#[test]
fn r10_wave_o3a_binary_trees_4way_parity_and_niched_clif() -> TestRes {
    // Expected: (2^1 - 1) + (2^2 - 1) + (2^9 - 1) + (2^11 - 1) = 1 + 3 + 511 + 2047 = 2562.
    run_4way_parity("bt_parity", BINARY_TREES_SRC, "int:2562")?;

    // Verify make_tree lowers to 1-register I64 NichedPtr and represents #leaf as 0.
    let unit = compile_source_with_mode(
        "bt_clif.zed",
        BINARY_TREES_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let (zir, rc_plan) = (&res.residual_module, &res.residual_rc_plan);
    let make_sym = unit
        .interner
        .get("make_tree")
        .ok_or("missing make_tree symbol")?;
    let info = inspect_function_codegen(
        zir,
        rc_plan,
        unit.atoms,
        Some(&unit.interner),
        make_sym,
        InspectConfig {
            emit: EmitKind::Clif,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    assert!(
        info.clif.contains("-> i64 tail {"),
        "make_tree should return a single i64 NichedPtr register, got:\n{}",
        info.clif
    );
    assert!(
        info.clif.contains("iconst.i64 0"),
        "make_tree should represent #leaf as 0, got:\n{}",
        info.clif
    );
    Ok(())
}

#[test]
fn r10_wave_o3a_small_int_overflow_negative_control() -> TestRes {
    let src = r#"
add_one(x: int[0..]) -> int[0..] = x + 1;
sub_one(x: int) -> int = x - 1;

main() -> (int[0..], int) {
  hi = add_one(9223372036854775807);
  lo = sub_one(-9223372036854775808);
  (hi, lo)
}
"#;
    run_4way_parity(
        "small_int_ovf",
        src,
        "tuple:(int:9223372036854775808,int:-9223372036854775809)",
    )
}

#[test]
fn r10_wave_o3a_niched_tree_boundary_materialization() -> TestRes {
    let src = r#"
type Tree = #leaf | (Tree, Tree);

make_tree(d: int[0..=10]) -> Tree = if d == 0 {
  #leaf
} else {
  (make_tree(d - 1), make_tree(d - 1))
};

main() -> Tree = make_tree(2);
"#;
    let report =
        verify_differential_with_mode("bt_boundary", src, &OracleConfig::default(), DotAssign)?;
    let expected = report.kernel_canonical.clone();
    assert!(
        expected.starts_with("tuple:(tuple:(atom:"),
        "expected materialized depth-2 tree canonical output, got: {expected}"
    );
    run_4way_parity("bt_boundary", src, &expected)
}

#[test]
fn r10_wave_o3a_stack_guarded_port_unit_token_4way_parity() -> TestRes {
    let src = r#"
probe_port(n: int[0..=8]) -> int {
  if n == 0 {
    0
  } else {
    r = readFile("/nonexistent/sandbox.txt") else #permissionDenied -> "denied" else _ -> "other";
    step = if r == "denied" { 1 } else { 0 };
    step + probe_port(n - 1)
  }
}

@fuel(16)
fueled_port(n: int[0..=8]) -> int | #fuelExhausted {
  if n == 0 {
    0
  } else {
    r = now() else #permissionDenied -> 2 else _ -> 0;
    r + fueled_port(n - 1)
  }
}

main() -> (int, int) {
  a = probe_port(4);
  b = fueled_port(3) else #fuelExhausted -> -1;
  (a, b)
}
"#;
    run_4way_parity("stack_guard_port_unit", src, "tuple:(int:4,int:6)")
}

//! Regression suite for `match_plan` / `match_gen` switch-chain collapsing:
//! peeled intermediate `else` region parameters (`env_aliases`) must stay bound
//! when lowering collapsed arms and default branches so nested `Gamma`/`ElseHandle`
//! nodes in the default arm read the exact outer values across all 4 execution tiers.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_match_env_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const MODE2_REPRO_SRC: &str = r#"
local vfs_path_safe(raw: Utf8String) -> bool {
  bs = raw.bytes();
  st = loop i {
    initial .ok = true;
    while i < bs.len && ok;
    b = bs[i] else #outOfBounds -> 0;
    if b == 0 {
      ok' = false;
    } else if b == 58 {
      ok' = false;
    } else if b == 46 && i + 1 < bs.len && (bs[i + 1] else #outOfBounds -> 0) == 46 {
      ok' = false;
    };
  };
  st.ok
}

main() -> int = {
  a = if !vfs_path_safe("../etc/passwd") then 1 else 0;
  b = if !vfs_path_safe("a/..b") then 2 else 0;
  c = if vfs_path_safe("a/b.txt") then 4 else 0;
  d = if !vfs_path_safe("c:foo") then 8 else 0;
  a + b + c + d
};
"#;

#[test]
fn peeled_else_if_switch_chain_preserves_env_aliases_across_4way_parity() -> TestRes {
    let rep = verify_differential_with_mode(
        "r10_match_env_repro.zed",
        MODE2_REPRO_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:15");
    assert_eq!(rep.jit_pre_pe_canonical, "int:15");
    assert_eq!(rep.jit_post_pe_canonical, "int:15");
    assert_eq!(rep.aot_canonical, "int:15");

    let unit = compile_source_with_mode(
        "r10_match_env_repro.zed",
        MODE2_REPRO_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for opt_level in [OptLevel::Fast, OptLevel::Speed] {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let sym = unit.interner.get("main").ok_or("missing main")?;
        let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("not int")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "RC leak at {opt_level:?}");
        assert_eq!(val, 15, "wrong value at {opt_level:?}");
    }

    let tmp = TempDirGuard::new("aot")?;
    let exe_path = tmp.path().join("repro_bin");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let bytes = fs::read(&exe_path)?;
    assert!(
        (bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} > {MAX_STANDALONE_AOT_BYTES}",
        bytes.len()
    );
    let info = inspect_elf64(&bytes)?;
    for sym in &info.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied));
        }
    }
    let out = Command::new(&exe_path).output()?;
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    let num_str = stdout.strip_prefix("int:").unwrap_or(&stdout);
    assert_eq!(num_str, "15");
    Ok(())
}

#[test]
fn peeled_lut_match_with_outer_string_env_alias_preserves_rc_and_4way_parity() -> TestRes {
    let src = r#"
classify(k: int, tag: Utf8String) -> int = {
  s = tag ++ "_held";
  if k == 0 {
    10
  } else if k == 1 {
    20
  } else if k == 2 {
    30
  } else if k == 3 {
    40
  } else if k == 4 {
    50
  } else {
    s.len
  }
};

main() -> int = classify(0, "a") + classify(2, "bb") + classify(4, "ccc") + classify(9, "dddd");
"#;
    let rep = verify_differential_with_mode(
        "r10_match_lut_env_alias.zed",
        src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:99");
    assert_eq!(rep.jit_pre_pe_canonical, "int:99");
    assert_eq!(rep.jit_post_pe_canonical, "int:99");
    assert_eq!(rep.aot_canonical, "int:99");
    Ok(())
}

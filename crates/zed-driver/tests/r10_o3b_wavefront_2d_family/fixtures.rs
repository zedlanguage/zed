//! Shared Zed source fixtures and 4-way evaluation helpers for `r10_o3b_wavefront_2d_family`.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::ElaboratedUnit;
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_zir::{ModuleRcPlan, ZirModule};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDir(pub PathBuf);
impl TempDir {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r10-o3b-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub const SEQ_PREFIX: &str = r#"
local type Sym = int[0..=3];
local type U31 = int[0..=2147483647];

local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = [];
  initial .state: U31 = seed;
  while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s;
  syms' = syms.push(bitAnd(shr(s, 16), 3));
};
"#;

pub const LEV_LCS_NW_SRC: &str = r#"
local lev_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  d[m][n] else #notFound -> 0
}

local lcs_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> 0)
    == (b[j - 1] else #outOfBounds -> 0)
  then d[i - 1][j - 1] + 1
  else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0,
    d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}

local nw_2d(
  a: [Sym],
  b: [Sym],
  m: int[0..=100000],
  n: int[0..=100000],
  match_s: int[-10..=10],
  mismatch_s: int[-10..=10],
  gap_s: int[-10..=10],
) -> int {
  d[i in 1..=m][j in 1..=n] = max(
    max(d[i - 1][j] + gap_s, d[i][j - 1] + gap_s),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then match_s else mismatch_s),
  )
    with d[0][j in 0..=n] = gap_s * j,
    d[i in 1..=m][0] = gap_s * i;
  d[m][n] else #notFound -> 0
}
"#;

pub fn elab_source(src: &str) -> Result<(ElaboratedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "parse failed: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve failed: {:?}",
        resolved.errors
    );
    assert!(!typed.has_errors(), "typecheck failed: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok((elab, interner))
}

pub fn eval_kernel_entry(
    elab: &ElaboratedUnit,
    interner: &mut Interner,
) -> Result<String, Box<dyn Error>> {
    let entry = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, interner);
    let atoms = BuiltinAtoms::from_interner(interner);
    let val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        interner,
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = kernel_to_word(&mut ctx, &val)?;
    let s = format_word_canonical(&ctx, w.as_ref(&ctx.heap)?);
    ctx.heap.release(w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "kernel conversion leaked");
    Ok(s)
}

pub fn eval_jit_entry(
    zir: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &mut Interner,
) -> Result<String, Box<dyn Error>> {
    let atoms = AtomTable::from_interner(interner);
    let cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let out = run_zir_jit(zir, rc_plan, atoms, interner, &cfg, None)?;
    assert_eq!(out.live_objects, 0, "JIT execution leaked RC objects");
    Ok(out.canonical)
}

pub fn build_and_run_aot(
    zir: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &mut Interner,
    tag: &str,
    threads: Option<&str>,
) -> Result<(String, u64), Box<dyn Error>> {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let atoms = AtomTable::from_interner(interner);
    let obj = emit_module_object(
        zir,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(linked.size_bytes <= MAX_STANDALONE_AOT_BYTES);
    let elf = fs::read(&linked.path)?;
    let report = inspect_elf64(&elf)?;
    for sym in report.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!lower.contains(bad), "forbidden symbol `{sym}` in AOT ELF");
        }
    }
    let mut cmd = Command::new(&linked.path);
    if let Some(t) = threads {
        cmd.env("ZED_THREADS", t);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "AOT failed: status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok((
        String::from_utf8(out.stdout)?
            .trim_end_matches('\n')
            .to_owned(),
        linked.size_bytes,
    ))
}

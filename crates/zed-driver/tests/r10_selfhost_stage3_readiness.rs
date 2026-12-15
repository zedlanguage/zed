//! Step 10E: True Self-Hosted `zedc-Zed` Stage 3 Bootstrap Readiness & Wave O5-A Superopt
//! Liveness Regression Suite.
//!
//! Verifies:
//! 1. Hygiene (`<= 500` LOC, `<= 80` LOC/fn, `<= 110` cols, `0` `CanonFmt` drift) across all
//!    modified pure-Zed backend & `stage1_driver` modules.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `live_objects() == 0`) on Wave O5-A indirect-operand superopt liveness guards
//!    (`x64_full` `x64_lower_add3` + `decode(encode)` roundtrip and 3-field struct allocation).
//! 3. Live hermetic `Stage1 -> Stage2 == Stage3` self-compilation, zero-GC Perceus RC, & CLI.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use real_stage1::{
    Stage1Config, ensure_native_stage1_exe, link_stage_cli_exe, repo_root, run_hermetic_emit,
    sha256_hex, stage_combined_workspace,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, compile_workspace_file, emit_aot_object,
    format_source_verified, inspect_elf64, link_aot_object, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::Decl;

type Res<T> = Result<T, Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Res<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_s3_ready_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_zed_hygiene(rel_path: &str) -> Res<()> {
    let full = repo_root().join(rel_path);
    let src = fs::read_to_string(&full)?;
    let lines: Vec<&str> = src.lines().collect();
    assert!(
        lines.len() <= 500,
        "{rel_path}: {} LOC exceeds 500",
        lines.len()
    );
    for (idx, line) in lines.iter().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{rel_path}:{}: {} cols > 110",
            idx + 1,
            line.chars().count()
        );
    }
    let formatted = format_source_verified(rel_path, &src)?;
    assert_eq!(
        formatted.formatted, src,
        "{rel_path}: CanonFmt drift detected"
    );
    let mut interner = Interner::new();
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{rel_path}: parse errors");
    let starts: Vec<usize> = std::iter::once(0)
        .chain(src.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let line_of = |pos: usize| starts.partition_point(|&s| s <= pos);
    for &raw_id in &parsed.top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(id) {
            id = *decl;
        }
        if !matches!(
            parsed.arena.decl(id),
            Some(Decl::Function { .. } | Decl::Method { .. })
        ) {
            continue;
        }
        if let Some(sp) = parsed.arena.decl_span(id) {
            let loc = line_of(sp.end.as_usize().saturating_sub(1))
                .saturating_sub(line_of(sp.start.as_usize()))
                + 1;
            assert!(loc <= 80, "{rel_path}: fn has {loc} LOC > 80");
        }
    }
    Ok(())
}

fn verify_stripped_elf(tag: &str, unit: &CompiledUnit, expected: &str) -> Res<()> {
    let tmp = TempDir::new(tag)?;
    let exe = tmp.0.join(tag);
    let cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe)
    };
    let obj = emit_aot_object(unit, &cfg)?;
    let linked = link_aot_object(&obj, &cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} B >= 1 MB",
        linked.binary.size_bytes
    );
    let elf = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leak");
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT exit {:?}", out.status);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
    Ok(())
}

fn run_4way_workspace(tag: &str, entry: &Path, expected: i64) -> Res<()> {
    let cw_pre = compile_workspace_file(
        entry,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Off,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw_pre.has_errors(),
        "[{tag}] pre-PE compile errors:\n{}",
        cw_pre.render_diagnostics(DiagFormat::Plain)
    );
    let cw_post = compile_workspace_file(
        entry,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            middle_end: MiddleEndLevel::Release,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw_post.has_errors(),
        "[{tag}] post-PE compile errors:\n{}",
        cw_post.render_diagnostics(DiagFormat::Plain)
    );
    let unit_pre = cw_pre.require_compiled()?;
    let unit_post = cw_post.require_compiled()?;
    let run_cfg = RunConfig::default();
    let res_pre = run_jit(unit_pre, &run_cfg, None)?;
    let res_post = run_jit(unit_post, &run_cfg, None)?;
    assert_eq!(res_pre.surface, format!("{expected}"), "[{tag}] pre-PE JIT");
    assert_eq!(
        res_post.surface,
        format!("{expected}"),
        "[{tag}] post-PE JIT"
    );
    assert_eq!(res_pre.live_objects, 0, "[{tag}] pre-PE Perceus leak");
    assert_eq!(res_post.live_objects, 0, "[{tag}] post-PE Perceus leak");
    verify_stripped_elf(tag, unit_post, &format!("int:{expected}"))?;
    Ok(())
}

/// Verifies hygiene + `CanonFmt` on every modified pure-Zed module in Step 10E.
#[test]
fn r10_stage3_modified_modules_hygiene() -> Res<()> {
    for rel in [
        "zed/backend/x64_full/superopt_peephole.zed",
        "zed/backend/x64_full/lower.zed",
        "zed/backend/arm64_full/superopt_peephole.zed",
        "zed/selfhost/stage1_driver/main.zed",
        "zed/selfhost/stage1_driver/rc_lower.zed",
        "zed/selfhost/stage1_driver/rc_meta.zed",
        "zed/selfhost/stage1_driver/rc_pass.zed",
        "zed/selfhost/stage1_driver/rc_pass_emit.zed",
        "zed/selfhost/stage1_driver/rc_pass_live.zed",
    ] {
        check_zed_hygiene(rel)?;
    }
    Ok(())
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
/// `live_objects() == 0`) on the Wave O5-A `x64_full` superopt liveness guard (expired indirect
/// producer operands in `x64_lower_add3` + `decode(encode)` roundtrip) and 3-field struct parity.
#[test]
fn r10_stage3_x64_superopt_liveness_4way_parity() -> Res<()> {
    let tmp = TempDir::new("x64_live_4way")?;
    let x64_src = repo_root().join("zed/backend/x64_full");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    for entry in fs::read_dir(&x64_src)? {
        let p = entry?.path();
        if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.0.join(name))?;
        }
    }
    let harness = r#"//! 4-way regression for Wave O5-A x64_full superopt liveness guards.
import bytes_util.{OP_LEA_SIB};
import inst.{inst_rr};
import decode.{decode_stream};
import ir.{IR_ADD, IR_CONST_I64, IR_PARAM, IR_RET, IrFunc, RegAllocPlan, TY_I64};
import superopt_peephole.{
  analyze_x64_superopt,
  try_lower_x64_superopt,
};

local mk_expired_add3_fn() -> IrFunc {
  // v0 = param 0 (a), v1 = param 1 (b), v2 = a + b (last use of a, b),
  // v3 = const 1, v4 = v2 + v3 (3-op add where a, b expired at v2), v5 = ret v4.
  IrFunc(
    num_blocks: 1,
    block_start: [0],
    block_len: [6],
    ops: [IR_PARAM, IR_PARAM, IR_ADD, IR_CONST_I64, IR_ADD, IR_RET],
    types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 1, 0, 0, 2, 4],
    a1: [0, 0, 1, 0, 3, 0],
    a2: [0, 0, 0, 0, 0, 0],
    imm: [0, 0, 0, 1, 0, 0],
    secret: [0, 0, 0, 0, 0, 0],
    call_args: [],
    phi_srcs: [],
    phi_dsts: [],
    cryptosafe: false,
    host_features: 0,
  )
}

main() -> int {
  f = mk_expired_add3_fn();
  ana = analyze_x64_superopt(f, [0, 0, 0, 0, 0, 0]);
  ra = RegAllocPlan(
    vreg_reg: [7, 6, 6, 7, 6, -1],
    vreg_spill: [-1, -1, -1, -1, -1, -1],
    callee_regs: [],
    callee_count: 0,
    spill_slots: 0,
    max_out_stack: 0,
    sub_rsp: 0,
  );
  code = match try_lower_x64_superopt([], f, ra, ana, 4, IR_ADD, 2, 3, 0) {
    #noMatch -> [],
    bs -> bs,
  };
  match decode_stream(code) {
    #decodeError -> 0,
    insts -> {
      has_lea = loop k {
        initial .hit = false;
        while k < insts.len;
        ins = insts[k] else #outOfBounds -> inst_rr(0, 0, 0);
        if ins.op == OP_LEA_SIB { hit' = true; };
      }.hit;
      if insts.len > 0 && !has_lea then 1 else 0
    },
  }
}
"#;
    let entry = tmp.0.join("harness.zed");
    fs::write(&entry, harness)?;
    run_4way_workspace("x64_superopt_liveness", &entry, 1)?;

    let rt_harness = r#"//! 4-way regression for Wave O5-A x64_full superopt roundtrip check.
import superopt_peephole.{x64_superopt_roundtrip_check};

main() -> int = x64_superopt_roundtrip_check();
"#;
    let rt_entry = tmp.0.join("rt_harness.zed");
    fs::write(&rt_entry, rt_harness)?;
    run_4way_workspace("x64_superopt_roundtrip", &rt_entry, 7)?;

    // Also verify full 4-way kernel vs Pre-PE JIT vs Post-PE JIT vs AOT ELF differential on
    // a 3-field struct allocation kernel (exact reproducer for `file_id_new` decode failure).
    let struct_src = r#"//! 3-field struct allocation parity check.
struct S3 { a: int, b: int, c: int }
mk(x: int) -> S3 = S3(a: x, b: 1, c: 2);
main() -> int {
  s = mk(39);
  s.a + s.b + s.c
}
"#;
    let report = verify_differential_with_mode(
        "s3_struct.zed",
        struct_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:42");
    assert_eq!(report.jit_pre_pe_canonical, "int:42");
    assert_eq!(report.jit_post_pe_canonical, "int:42");
    assert_eq!(report.aot_canonical, "int:42");
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

/// Live hermetic `Stage1 -> Stage2 == Stage3` fixpoint, `ZED_S1_VERIFY_LIVE_ZERO=1`, & CLI checks.
#[test]
fn r10_stage3_live_bootstrap_and_cli_readiness() -> Res<()> {
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let work = TempDir::new("s2_s3_cli")?;
    let ws_a = stage_combined_workspace("r10_s3_a")?;
    let ws_b = stage_combined_workspace("r10_s3_b")?;

    let s2_o = work.0.join("stage2.o");
    let s2_exe = work.0.join("stage2");
    run_hermetic_emit(
        "r10_s1_to_s2",
        &s1.path,
        ws_a.path(),
        &ws_a.path().join("stage1_driver/main.zed"),
        &s2_o,
    )?;
    link_stage_cli_exe(&work.0, "stage2", &s2_o, &s2_exe, true)?;

    // Stage 2 CLI checks (zero Rust compiler invoked):
    let ver = Command::new(&s2_exe)
        .env("ZED_S1_VERIFY_LIVE_ZERO", "1")
        .arg("--version")
        .output()?;
    assert!(ver.status.success());
    assert!(String::from_utf8(ver.stdout)?.contains("zed-stage1 0.1.0"));

    let tgts = Command::new(&s2_exe).arg("targets").output()?;
    assert!(tgts.status.success());
    let tgts_out = String::from_utf8(tgts.stdout)?;
    let expected_tgts = concat!(
        "x86_64-linux aarch64-linux x86_64-macos aarch64-macos ",
        "x86_64-windows aarch64-windows wasm32-wasi"
    );
    for t in expected_tgts.split(' ') {
        assert!(tgts_out.contains(t), "stage2 targets missing `{t}`");
    }

    let chk = Command::new(&s2_exe)
        .env("ZED_S1_VERIFY_LIVE_ZERO", "1")
        .args(["check", "--deny-warnings", "--dot-assign"])
        .arg(ws_a.path().join("stage1_driver/main.zed"))
        .output()?;
    assert!(
        chk.status.success(),
        "stage2 check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );
    assert!(String::from_utf8(chk.stdout)?.contains("main=true"));

    // Positive + negative `fmt --check` controls on Stage 2:
    let unfmt = work.0.join("unfmt.zed");
    fs::write(&unfmt, "f(x:int)->int=x+1;\n")?;
    let drift = Command::new(&s2_exe)
        .args(["fmt", "--check"])
        .arg(&unfmt)
        .output()?;
    assert!(
        !drift.status.success(),
        "unformatted file must fail --check"
    );
    let formatted = Command::new(&s2_exe).arg("fmt").arg(&unfmt).output()?;
    assert!(formatted.status.success());
    let canon = work.0.join("canon.zed");
    fs::write(&canon, &formatted.stdout)?;
    let clean = Command::new(&s2_exe)
        .args(["fmt", "--check"])
        .arg(&canon)
        .output()?;
    assert!(clean.status.success(), "canonical file must pass --check");

    // Negative controls: unknown subcommand exits 2, broken syntax fails `check` fail-closed.
    let bad_cmd = Command::new(&s2_exe).arg("nonexistent-subcmd").output()?;
    assert_eq!(bad_cmd.status.code(), Some(2));
    let bad_zed = work.0.join("bad.zed");
    fs::write(&bad_zed, "f(x: int) -> int = {;\n")?;
    let bad_chk = Command::new(&s2_exe).arg("check").arg(&bad_zed).output()?;
    assert!(!bad_chk.status.success(), "broken syntax must fail check");

    // Hermetic Stage 2 -> Stage 3 bit-identical fixpoint:
    let s3_o = work.0.join("stage3.o");
    let s3_exe = work.0.join("stage3");
    let s3_run = Command::new(&s2_exe)
        .current_dir(ws_b.path())
        .env_clear()
        .envs([
            ("PATH", "/nonexistent"),
            ("SOURCE_DATE_EPOCH", "0"),
            ("ZED_S1_VERIFY_LIVE_ZERO", "1"),
        ])
        .args([
            "emit-obj",
            &ws_b.path().join("stage1_driver/main.zed").to_string_lossy(),
            &s3_o.to_string_lossy(),
        ])
        .output()?;
    assert!(
        s3_run.status.success(),
        "[r10_s2_to_s3] failed: {}",
        String::from_utf8_lossy(&s3_run.stderr)
    );
    link_stage_cli_exe(&work.0, "stage3", &s3_o, &s3_exe, true)?;

    let s2_o_sha = sha256_hex(&s2_o)?;
    let s3_o_sha = sha256_hex(&s3_o)?;
    let s2_sha = sha256_hex(&s2_exe)?;
    let s3_sha = sha256_hex(&s3_exe)?;
    assert_ne!(s1.sha256, s2_sha, "Stage1 must differ from Stage2");
    assert_eq!(s2_o_sha, s3_o_sha, "Stage2.o != Stage3.o");
    assert_eq!(s2_sha, s3_sha, "Stage2 != Stage3");
    Ok(())
}

/// Verifies `rt_shim.c` has zero GC / `setjmp`, compiles with `-std=c99 -O2 -Wall -Wextra -Werror`,
/// exits `0` on balanced drop, and exits `86` on a leak when `ZED_S1_VERIFY_LIVE_ZERO=1`.
#[test]
fn r10_stage3_rt_shim_zero_gc_perceus_rc() -> Res<()> {
    let shim = repo_root().join("zed/selfhost/stage1_driver/rt_shim.c");
    let src = fs::read_to_string(&shim)?;
    for bad in [
        "s1_gc_collect",
        "setjmp",
        "S1GcBlk",
        "S1GcLarge",
        "g_stack_hi",
    ] {
        assert!(!src.contains(bad), "rt_shim.c still contains `{bad}`");
    }
    for req in [
        "s1_rc_dup",
        "s1_rc_drop",
        "s1_rc_live_objects",
        "s1_box_set",
        "S1_RC_IMMORTAL",
        "ZED_S1_VERIFY_LIVE_ZERO",
    ] {
        assert!(src.contains(req), "rt_shim.c missing `{req}`");
    }
    let tmp = TempDir::new("rt_shim_rc")?;
    let (drv, bin) = (tmp.0.join("drv.c"), tmp.0.join("rc_neg"));
    let drv_c = concat!(
        "extern long long s1_box_alloc(long long,long long);extern void s1_rc_drop(long long);\n",
        "int main(int c,char**v){(void)v;long long p=s1_box_alloc(2,0);if(c==1)s1_rc_drop(p);return 0;}\n"
    );
    fs::write(&drv, drv_c)?;
    let cc = Command::new("cc")
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .args([&shim, &drv])
        .arg("-o")
        .arg(&bin)
        .output()?;
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    assert!(
        Command::new(&bin)
            .env("ZED_S1_VERIFY_LIVE_ZERO", "1")
            .status()?
            .success()
    );
    assert_eq!(
        Command::new(&bin)
            .env("ZED_S1_VERIFY_LIVE_ZERO", "1")
            .arg("leak")
            .status()?
            .code(),
        Some(86)
    );
    Ok(())
}

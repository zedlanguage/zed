//! `R3-03a2` / `wire-zed-opt-pipeline`: `compile_source` runs the zed-opt
//! middle end (algebraic laws, Weld fusion, compaction, combined-certificate
//! replay, refcount re-planning, fold plans, e-graph certificate replay) on
//! real on-disk `.zed` programs.
//!
//! `Legacy` programs are single on-disk files. `DotAssign` programs are the
//! on-disk `zed/selfhost/{span,hash}` packages, staged next to a small entry
//! file under `CARGO_TARGET_TMPDIR` and linked into one source, because no
//! standalone on-disk file parses in `DotAssign` mode.
//!
//! For each program:
//! - the `Release` middle end applies more than zero rewrites with a non-empty
//!   certificate, `Debug` runs the location-preserving subset, `Off` skips;
//! - the 4-way oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//!   AOT ELF < 1 MB`) agrees across `Off`, `Debug`, and `Release`;
//! - the `Release` stripped ELF defines and imports no compiler symbols, and
//!   JIT runs end with `live_objects == 0`.
//!
//! Error paths: a missing manifest prelude, an entry-less module, an
//! interleaved unit that exceeds its wave budget, and a module run with
//! another module's RC plan are reported, not hidden, at every middle-end level.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, HeartbeatConeRunner,
    MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, MiddleEndReport, OracleConfig, OracleReport,
    PackageConfig, RunConfig, compile_source_with_mode, compile_units_interleaved_parallel,
    compile_workspace_file, emit_aot_object, inspect_elf64, link_aot_object,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit, run_zir_jit,
    verify_differential_with_mode,
};
use zed_span::FileId;
use zed_stage::interleave::{InterleaveConfig, UnitSource};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

const LEVELS: [MiddleEndLevel; 3] = [
    MiddleEndLevel::Off,
    MiddleEndLevel::Debug,
    MiddleEndLevel::Release,
];

const SELFHOST_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

fn disk(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed")
        .join(rel)
}

/// One program under test: its tag, full source, and syntax mode.
struct Program {
    tag: String,
    src: String,
    mode: SyntaxMode,
}

/// A single on-disk file compiled in `Legacy` mode.
fn legacy(rel: &str) -> Result<Program, Box<dyn Error>> {
    Ok(Program {
        tag: rel.replace(['/', '.'], "_"),
        src: fs::read_to_string(disk(rel))?,
        mode: SyntaxMode::DotAssign,
    })
}

/// Copies the on-disk `zed/selfhost/<pkg>` packages next to `entry` under
/// `CARGO_TARGET_TMPDIR/r3_wire_opt_dot/<tag>` and returns the entry path.
/// Files are overwritten on every run.
fn stage_selfhost(tag: &str, pkgs: &[&str], entry: &str) -> Result<PathBuf, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("r3_wire_opt_dot")
        .join(tag);
    for pkg in pkgs {
        fs::create_dir_all(root.join(pkg))?;
        for ent in fs::read_dir(disk("selfhost").join(pkg))? {
            let path = ent?.path();
            if path.extension().is_some_and(|e| e == "zed") {
                fs::copy(
                    &path,
                    root.join(pkg).join(path.file_name().ok_or("no name")?),
                )?;
            }
        }
    }
    fs::write(root.join("zed.manifest"), SELFHOST_MANIFEST)?;
    let entry_path = root.join("entry.zed");
    fs::write(&entry_path, entry)?;
    Ok(entry_path)
}

/// On-disk `zed/selfhost` packages linked into one `DotAssign` source.
fn dot_assign(tag: &str, pkgs: &[&str], entry: &str) -> Result<Program, Box<dyn Error>> {
    let entry_path = stage_selfhost(tag, pkgs, entry)?;
    let ws = load_workspace_from_file(&entry_path, &dot_config(MiddleEndLevel::Release))?;
    if ws.has_errors() {
        let shown = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        return Err(shown.into());
    }
    Ok(Program {
        tag: tag.to_owned(),
        src: link_workspace_to_source(&ws),
        mode: SyntaxMode::DotAssign,
    })
}

fn dot_config(level: MiddleEndLevel) -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        middle_end: level,
        ..PackageConfig::default()
    }
}

const SPAN_ENTRY: &str = "import span.lib.{span_facade_smoke};
import span.tests.{span_run_all_tests};

main() -> int = span_facade_smoke() + span_run_all_tests();
";

const HASH_ENTRY: &str = "import hash.lib.{hash_facade_smoke};
import hash.tests.{hash_run_all_tests};

main() -> int = hash_facade_smoke() + hash_run_all_tests();
";

fn compile_at(p: &Program, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let (rel, mode) = (&p.tag, p.mode);
    let unit = compile_source_with_mode(rel, &p.src, CompileConfig::at(level), mode)?;
    assert!(
        !unit.has_errors(),
        "[{rel} {mode:?}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn report_of(unit: &CompiledUnit) -> Result<MiddleEndReport, Box<dyn Error>> {
    Ok(unit
        .middle_end
        .ok_or("compiled unit has no middle-end report")?)
}

fn oracle_at(p: &Program, level: MiddleEndLevel) -> Result<OracleReport, Box<dyn Error>> {
    let tag = format!("wire_opt_{}_{level:?}", p.tag);
    let cfg = OracleConfig {
        middle_end: level,
        ..OracleConfig::default()
    };
    Ok(verify_differential_with_mode(&tag, &p.src, &cfg, p.mode)?)
}

/// Builds the stripped AOT ELF for `unit`, rejects compiler symbols, runs it,
/// and returns its trimmed stdout.
fn stripped_elf_output(tag: &str, unit: &CompiledUnit) -> Result<String, Box<dyn Error>> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_pipeline");
    fs::create_dir_all(&dir)?;
    let cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(dir.join(tag))
    };
    let linked = link_aot_object(&emit_aot_object(unit, &cfg)?, &cfg)?;
    eprintln!("[{tag}] stripped ELF {} bytes", linked.binary.size_bytes);
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] {} bytes",
        linked.binary.size_bytes
    );
    let elf = inspect_elf64(&fs::read(&linked.binary.path)?)?;
    let names = elf.defined.iter().map(|s| s.name.as_str());
    for name in names.chain(elf.undefined.iter().map(String::as_str)) {
        for &bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !name.contains(bad),
                "[{tag}] compiler symbol `{name}` in stripped ELF"
            );
        }
    }
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] ELF run failed: {out:?}");
    Ok(String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned())
}

/// Checks the middle-end counters of `p` at every level.
fn assert_levels(p: &Program, min_rewrites: usize) -> Result<CompiledUnit, Box<dyn Error>> {
    let (rel, mode) = (&p.tag, p.mode);
    let off = report_of(&compile_at(p, MiddleEndLevel::Off)?)?;
    assert_eq!(
        (off.applied, off.skipped, off.rewrites()),
        (false, Some("disabled"), 0)
    );
    assert_eq!(off.nodes_before, off.nodes_after, "[{rel} {mode:?}] {off}");
    let dbg = report_of(&compile_at(p, MiddleEndLevel::Debug)?)?;
    assert!(
        dbg.applied && dbg.skipped.is_none(),
        "[{rel} {mode:?}] {dbg}"
    );
    assert_eq!(
        (dbg.fold_plans, dbg.egraph_funcs, dbg.fusions),
        (0, 0, 0),
        "[{rel}] {dbg}"
    );
    let unit = compile_at(p, MiddleEndLevel::Release)?;
    let rel_rep = report_of(&unit)?;
    eprintln!("[{rel} {mode:?}] {dbg}\n[{rel} {mode:?}] {rel_rep}");
    assert!(
        rel_rep.applied && rel_rep.skipped.is_none(),
        "[{rel} {mode:?}] {rel_rep}"
    );
    assert!(
        rel_rep.rewrites() >= min_rewrites,
        "[{rel} {mode:?}] {rel_rep}"
    );
    assert!(rel_rep.cert_steps > 0, "[{rel} {mode:?}] {rel_rep}");
    assert!(
        rel_rep.law_rewrites >= dbg.law_rewrites,
        "[{rel} {mode:?}] {dbg} vs {rel_rep}"
    );
    let shown = rel_rep.to_string();
    assert!(
        shown.starts_with("middle-end: level=Release applied=true"),
        "{shown}"
    );
    Ok(unit)
}

/// Middle-end counters, JIT `live_objects == 0`, and the stripped `Release`
/// ELF of `p`; returns the unoptimized (`Off`) JIT output.
fn assert_wired(p: &Program, min_rewrites: usize) -> Result<String, Box<dyn Error>> {
    let (rel, mode) = (&p.tag, p.mode);
    let unit = assert_levels(p, min_rewrites)?;
    let base = run_jit(
        &compile_at(p, MiddleEndLevel::Off)?,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(base.live_objects, 0, "[{rel} {mode:?}]");
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{rel} {mode:?}]");
    assert_eq!(out.canonical, base.canonical, "[{rel} {mode:?}]");
    assert_eq!(
        stripped_elf_output(rel, &unit)?,
        base.canonical,
        "[{rel} {mode:?}]"
    );
    Ok(base.canonical)
}

/// The 4-way oracle of `p` at `level` agrees with the unoptimized output.
fn assert_oracle(p: &Program, level: MiddleEndLevel, unoptimized: &str) -> TestRes {
    let (rel, mode) = (&p.tag, p.mode);
    let rep = oracle_at(p, level)?;
    eprintln!(
        "[{rel} {mode:?} {level:?}] 4-way AOT {} bytes",
        rep.aot_size_bytes
    );
    let lanes = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        lanes.iter().all(|l| *l == unoptimized),
        "[{rel} {mode:?} {level:?}] {rep:?}"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{rel} {level:?}] {rep:?}"
    );
    assert!(rep.max_check_executions <= 1, "[{rel} {level:?}] {rep:?}");
    Ok(())
}

/// Full end-to-end check of one `Legacy` program at every level.
fn assert_legacy(rel: &str, min_rewrites: usize) -> TestRes {
    let p = legacy(rel)?;
    let base = assert_wired(&p, min_rewrites)?;
    for level in LEVELS {
        assert_oracle(&p, level, &base)?;
    }
    Ok(())
}

/// Unoptimized JIT output of a `DotAssign` program.
fn unoptimized(p: &Program) -> Result<String, Box<dyn Error>> {
    let out = run_jit(
        &compile_at(p, MiddleEndLevel::Off)?,
        &RunConfig::default(),
        None,
    )?;
    Ok(out.canonical)
}

/// One oracle level of a staged selfhost package, as its own test so each
/// piece stays well under the 60 s per-test limit.
fn dot_oracle(tag: &str, pkg: &str, entry: &str, level: MiddleEndLevel) -> TestRes {
    let p = dot_assign(tag, &[pkg], entry)?;
    assert_oracle(&p, level, &unoptimized(&p)?)
}

#[test]
fn t01_handle_table_legacy() -> TestRes {
    assert_legacy("bootstrap_full/rt/retained_port/handle_table.zed", 10)
}

#[test]
fn t02_selfhost_span_dot_assign() -> TestRes {
    assert_wired(&dot_assign("span", &["span"], SPAN_ENTRY)?, 30).map(drop)
}

#[test]
fn t02_span_oracle_off() -> TestRes {
    dot_oracle("span_off", "span", SPAN_ENTRY, MiddleEndLevel::Off)
}

#[test]
fn t02_span_oracle_debug() -> TestRes {
    dot_oracle("span_debug", "span", SPAN_ENTRY, MiddleEndLevel::Debug)
}

#[test]
fn t02_span_oracle_release() -> TestRes {
    dot_oracle("span_release", "span", SPAN_ENTRY, MiddleEndLevel::Release)
}

#[test]
fn t03_math_legacy() -> TestRes {
    assert_legacy("lib/math.zed", 10)
}

#[test]
fn t04_selfhost_hash_dot_assign() -> TestRes {
    assert_wired(&dot_assign("hash", &["hash"], HASH_ENTRY)?, 30).map(drop)
}

#[test]
fn t04_hash_oracle_off() -> TestRes {
    dot_oracle("hash_off", "hash", HASH_ENTRY, MiddleEndLevel::Off)
}

#[test]
fn t04_hash_oracle_debug() -> TestRes {
    dot_oracle("hash_debug", "hash", HASH_ENTRY, MiddleEndLevel::Debug)
}

#[test]
fn t04_hash_oracle_release() -> TestRes {
    dot_oracle("hash_release", "hash", HASH_ENTRY, MiddleEndLevel::Release)
}

#[test]
fn t05_codec_wire_legacy() -> TestRes {
    assert_legacy("lib/codec_wire.zed", 50)
}

#[test]
fn t06_workspace_loader_carries_level() -> TestRes {
    let legacy_path = disk("bootstrap_full/rt/retained_port/handle_table.zed");
    let dot_path = stage_selfhost("span_ws", &["span"], SPAN_ENTRY)?;
    for (path, mode) in [
        (legacy_path, SyntaxMode::DotAssign),
        (dot_path, SyntaxMode::DotAssign),
    ] {
        let mut seen = Vec::new();
        // `Debug` runs the location-preserving subset, which may rewrite nothing.
        for level in LEVELS {
            let cfg = PackageConfig {
                syntax_mode: mode,
                ..dot_config(level)
            };
            let ws = compile_workspace_file(&path, cfg)?;
            let rep = report_of(ws.require_compiled()?)?;
            assert_eq!(rep.level, level);
            seen.push((rep.applied, rep.rewrites()));
        }
        let applied: Vec<bool> = seen.iter().map(|s| s.0).collect();
        assert_eq!(applied, [false, true, true], "{mode:?}");
        assert!(seen[0].1 == 0 && seen[2].1 > 0, "{mode:?} {seen:?}");
        assert!(seen[1].1 <= seen[2].1, "{mode:?} {seen:?}");
    }
    assert_eq!(PackageConfig::default().middle_end, MiddleEndLevel::Release);
    Ok(())
}

#[test]
fn t07_cryptosafe_module_is_left_unoptimized() -> TestRes {
    let all_cs = Program {
        tag: "all_cryptosafe_unit".into(),
        src: "@cryptosafe\nmain(x: int) -> int = x + 0;\n".into(),
        mode: SyntaxMode::DotAssign,
    };
    let unit = compile_at(&all_cs, MiddleEndLevel::Release)?;
    let rep = report_of(&unit)?;
    assert_eq!(
        (rep.applied, rep.skipped),
        (false, Some("cryptosafe_funcs")),
        "{rep}"
    );
    assert_eq!((rep.rewrites(), rep.nodes_before), (0, rep.nodes_after));
    assert!(
        rep.to_string().ends_with(" skipped=cryptosafe_funcs"),
        "{rep}"
    );
    let mixed = compile_at(&legacy("lib/crypto/x25519.zed")?, MiddleEndLevel::Release)?;
    let mrep = report_of(&mixed)?;
    assert!(mrep.applied && mrep.skipped.is_none(), "{mrep}");
    Ok(())
}

#[test]
fn t08_compile_errors_produce_no_report() -> TestRes {
    let unit = compile_source_with_mode(
        "bad.zed",
        "main() -> int = 1 + true;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(unit.has_errors());
    assert!(unit.middle_end.is_none());
    Ok(())
}

#[test]
fn t09_missing_manifest_prelude_is_reported_at_every_level() -> TestRes {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("r3_wire_opt_dot/missing_prelude");
    fs::create_dir_all(&dir)?;
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"absent.prel\";\n",
    )?;
    let main = dir.join("main.zed");
    fs::write(&main, "main() -> int = 1;\n")?;
    for level in LEVELS {
        let cfg = PackageConfig {
            middle_end: level,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&main, &cfg)?;
        assert!(ws.has_errors(), "{level:?}");
        let shown = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        assert!(shown.contains("absent.prel"), "{level:?}: {shown}");
    }
    Ok(())
}

#[test]
fn t10_entryless_module_compiles_but_does_not_run() -> TestRes {
    for level in LEVELS {
        let unit = compile_source_with_mode(
            "nofn.zed",
            "helper(x: int) -> int = x + 1;\n",
            CompileConfig::at(level),
            SyntaxMode::Legacy,
        )?;
        assert!(!unit.has_errors(), "{level:?}");
        assert_eq!(report_of(&unit)?.level, level);
        let elaborated = RunConfig {
            use_residual: false,
            ..RunConfig::default()
        };
        assert!(run_jit(&unit, &elaborated, None).is_err(), "{level:?}");
        assert!(
            run_jit(&unit, &RunConfig::default(), None).is_err(),
            "{level:?}"
        );
    }
    Ok(())
}

/// An effectful program whose fact waves run at least once (as in the
/// zed-stage wave-budget test), so `max_waves = 0` is exceeded.
const WAVE_SRC: &str = "DEBUG = false;\n\
log_side(x: int) -> int { log <- Utf8String(x); x }\n\
maybe_log(flag: bool, x: int) -> int = if flag { log_side(x) } else { x * 2 + 1 };\n\
helper(n: int) -> int = maybe_log(DEBUG, n) + maybe_log(false, n);\n\
main() -> int = helper(10);\n";

#[test]
fn t11_interleaved_staging_error_propagates() -> TestRes {
    let units = [UnitSource {
        unit_id: 0,
        file_id: FileId(0),
        name: "u.zed".into(),
        source: WAVE_SRC.into(),
    }];
    let icfg = InterleaveConfig {
        max_waves: 0,
        ..InterleaveConfig::default()
    };
    let ccfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    let runner = HeartbeatConeRunner::new(1)?;
    let ok = compile_units_interleaved_parallel(
        &units,
        &[],
        InterleaveConfig::default(),
        ccfg,
        &runner,
    )?;
    assert_eq!(ok.units.len(), 1);
    let res = compile_units_interleaved_parallel(&units, &[], icfg, ccfg, &runner);
    assert!(res.is_err(), "max_waves = 0 must fail the unit");
    Ok(())
}

#[test]
fn t12_mismatched_rc_plan_is_refused_at_every_level() -> TestRes {
    let a_src =
        "f(x: int) -> int = x * 3;\ng(x: int) -> int = f(x) + 1;\nmain() -> int = g(f(2));\n";
    for level in LEVELS {
        let cc = CompileConfig::at(level);
        let a = compile_source_with_mode("a.zed", a_src, cc, SyntaxMode::Legacy)?;
        let b = compile_source_with_mode("b.zed", "main() -> int = 1;\n", cc, SyntaxMode::Legacy)?;
        let (ea, eb) = (a.elaborated().ok_or("a")?, b.elaborated().ok_or("b")?);
        let run = RunConfig::default();
        let ok = run_zir_jit(&ea.module, &ea.rc_plan, a.atoms, &a.interner, &run, None)?;
        assert_eq!(ok.canonical, "int:19", "{level:?}");
        let bad = run_zir_jit(&ea.module, &eb.rc_plan, a.atoms, &a.interner, &run, None);
        let msg = bad
            .err()
            .ok_or("mismatched RC plan must be refused")?
            .to_string();
        assert!(msg.contains("RC plan"), "{level:?}: {msg}");
    }
    Ok(())
}

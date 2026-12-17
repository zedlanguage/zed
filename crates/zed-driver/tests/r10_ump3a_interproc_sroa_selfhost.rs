//! UMP-3A selfhost mirror hygiene/CanonFmt and differential parity + stripped AOT ELF audit
//! (`zed/selfhost/opt/interproc_sroa/**`).
//!
//! Verifies:
//! - Every `.zed` file under `zed/selfhost/opt/interproc_sroa/` passes strict file hygiene
//!   (`<= 500` LOC, `<= 110` cols, `<= 80` LOC/fn, `///` docs, `Mirrors:`) and `CanonFmt` idempotence.
//! - End-to-end differential parity (`JIT (Fast) == stripped AOT ELF < 1 MB`, `0` debug bytes,
//!   `0` compiler symbols, `0` RPATHs, `live_objects() == 0`) across Parameter SROA (record/tuple/map),
//!   Return SROA, chained Return->Parameter SROA, `@cryptosafe`/exported isolation controls, and
//!   `verify_interproc_sroa_cert` forgery rejection.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost workspace staging helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod selfhost_helpers;

use std::fs;
use std::process::Command;

use selfhost_helpers::{
    StagedWorkspace, TestRes, check_file_hygiene, dot_pkg_config, opt_dir, zed_files,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

#[test]
fn ump3a_selfhost_interproc_sroa_hygiene_and_canon_fmt() -> TestRes {
    let dir = opt_dir().join("interproc_sroa");
    let files = zed_files(&dir)?;
    assert_eq!(files.len(), 9, "expected 9 .zed files in interproc_sroa/");
    for path in &files {
        let rel = path.strip_prefix(&dir)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        let mode = SyntaxMode::DotAssign;
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut int1, mode);
        assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
        let canon = format_source_canonical_with_mode(FileId(0), &src, mode)?;
        let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
        assert_eq!(canon.formatted, again.formatted, "{rel}: CanonFmt drift");
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
        assert!(p2.errors.is_empty(), "{rel}: {:?}", p2.errors);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
            mode,
        )
        .map_err(|m| format!("{rel}: AST drift: {m:?}"))?;
        assert!(!canon.changed, "{rel}: not canonically formatted");
    }
    Ok(())
}

#[test]
fn ump3a_selfhost_interproc_sroa_4way_parity_and_elf() -> TestRes {
    let entry = concat!(
        "//! Selfhost UMP-3A inter-procedural SROA differential parity driver.\n",
        "import opt.interproc_sroa.sroa_pmu_bench.{bench_o1_sroa_config};\n",
        "import opt.interproc_sroa.sroa_test.{\n",
        "  test_cert_forgery_rejection,\n",
        "  test_negative_isolation_controls,\n",
        "  test_param_sroa_record_and_idempotent,\n",
        "  test_param_sroa_tuple_and_map,\n",
        "  test_return_param_chain_sroa,\n",
        "};\n\n",
        "/// Entry point executing all UMP-3A selfhost verification suites.\n",
        "main() -> bool = test_param_sroa_record_and_idempotent()\n",
        "  && test_param_sroa_tuple_and_map()\n",
        "  && test_return_param_chain_sroa()\n",
        "  && test_negative_isolation_controls()\n",
        "  && test_cert_forgery_rejection()\n",
        "  && bench_o1_sroa_config(8) == 24;\n",
    );
    let tag = "ump3a_selfhost_interproc_sroa";
    let ws = StagedWorkspace::new(tag)?;
    let entry_path = ws.write_entry("four_way_entry.zed", entry)?;
    let linked = {
        let loaded = load_workspace_from_file(&entry_path, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        link_workspace_to_source(&loaded)
    };
    // Note: uses `MiddleEndLevel::Off` pending upstream fix for `rc_specialize` (`49c01524`)
    // `rc_spec_cert` rejection on 2700-fn linked selfhost modules at `Release`.
    let unit = {
        let cfg = CompileConfig {
            middle_end: MiddleEndLevel::Off,
            ..CompileConfig::default()
        };
        compile_source_with_mode(tag, &linked, cfg, SyntaxMode::DotAssign)?
    };
    drop(linked);
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);

    // 1. Native Cranelift JIT (`OptLevel::Fast`) + Perceus RC leak check (`live_objects == 0`).
    let jit_fast = run_jit(
        &unit,
        &RunConfig {
            opt_level: OptLevel::Fast,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(jit_fast.surface, "true", "{tag}: JIT Fast expected true");
    assert_eq!(jit_fast.live_objects, 0, "{tag}: Perceus RC leak (Fast)");

    // 2. Stripped standalone AOT ELF (`< 1 MB`, `0` debug bytes, `0` compiler symbols, `0` RPATHs).
    let bin_path = ws.root.join("ump3a_aot_bin");
    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.opt_level = OptLevel::Fast;
    let built = build_aot(&unit, &bcfg)?;
    drop(unit);
    let aot_run = Command::new(&built.binary.path).output()?;
    assert!(aot_run.status.success(), "{tag}: AOT ELF exit failure");
    let aot_stdout = String::from_utf8_lossy(&aot_run.stdout).trim().to_string();
    assert_eq!(aot_stdout, jit_fast.surface, "{tag}: AOT != JIT");

    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[ump3a_selfhost_elf] jit={} aot={} stripped={} B debug={} B live_objects={}",
        jit_fast.surface, aot_stdout, elf.total_bytes, audit.debug_bytes, jit_fast.live_objects
    );
    assert!(
        elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped ELF {} B >= 1 MB",
        elf.total_bytes
    );
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped ELF has debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{tag}: unexpected RPATH/RUNPATH"
    );
    let compiler_crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| compiler_crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols: {bad_syms:?}");
    Ok(())
}

//! End-to-end tests for `R9-01b/canon-fmt` (`design/02-03 §§4–7`):
//! 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE Residual JIT ==
//!    stripped standalone AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths,
//!    `live_objects() == 0`) comparing messy unformatted programs against their
//!    canonically formatted outputs.
//! 2. Recursive source-tree discovery & formatting (`format_path`) with
//!    lexicographic ordering, `.git`/`build`/`target`/symlink skipping, POSIX mode
//!    preservation, zero leftover sibling temp files, idempotence, and per-file
//!    failure isolation on syntax errors.
//! 3. Fail-closed AST-mismatch abort & per-file isolation via `format_path_with`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    FormatFileStatus, FormatOutput, MAX_STANDALONE_AOT_BYTES, RunConfig, discover_zed_files,
    format_path, format_path_with, format_source, format_source_verified, format_word_canonical,
    inspect_elf64, kernel_to_word, run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved, mix_staged_unit,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_canon_fmt_{tag}_{}_{}",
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

fn verify_four_way_parity(tag: &str, src: &str, expected: &str) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(staged.resolved.errors.is_empty(), "[{tag}] resolve errors");
    assert!(!staged.typed.has_errors(), "[{tag}] type errors");

    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix residual")?;

    // Tier 1: zed-kernel reference interpreter (`live_objects() == 0`).
    let entry_term = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel heap leak");
    assert_eq!(kernel_canon, expected, "[{tag}] Tier 1 zed-kernel mismatch");

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Residual JIT (`live_objects() == 0` enforced by `run_zir_jit`).
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &pre_cfg,
        None,
    )?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &post_cfg,
        None,
    )?;
    assert_eq!(
        pre_out.canonical, expected,
        "[{tag}] Tier 2 Pre-PE JIT mismatch"
    );
    assert_eq!(
        post_out.canonical, expected,
        "[{tag}] Tier 3 Post-PE JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols, 0 host rpaths).
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let obj = emit_module_object(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} >= {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{}` leaked into stripped AOT ELF",
                sym.name
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&linked.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT ELF failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn four_way_differential_parity_before_and_after_canonical_formatting() -> TestRes {
    let programs: &[(&str, &str, &str)] = &[
        (
            "arith_if_comments",
            "// messy arithmetic with comments\r\n\
             /// doc comment\r\n\
             classify(n:int)->int {\r\n\
             \tif n<0 { -n } // negative\r\n\
             \telse if n==0 { 10 } // zero\r\n\
             \telse { n*2+1 } // positive\r\n\
             }\r\n\
             main()->int = classify(-5)+classify(0)+classify(13);\r\n",
            "int:42",
        ),
        (
            "long_wrapping_and_match",
            "score(alpha_input:int,beta_input:int,gamma_input:int,delta_input:int)->int {\n\
               local total = alpha_input+beta_input+gamma_input+delta_input;\n\
               match total { 0 -> 1, 42 -> 100, _ -> total * 2 }\n\
             }\n\
             main()->int = score(10,11,12,9);\n",
            "int:100",
        ),
        (
            "pow_precedence_and_recursion",
            "/* nested /* comment */ preserved */\n\
             fib(n:int)->int = if n<=1 { n } else { fib(n-1)+fib(n-2) };\n\
             main()->int = 2 ^ 3 + fib(8);\n",
            "int:29",
        ),
    ];

    for &(tag, messy, expected) in programs {
        let out1 = format_source(tag, messy)?;
        assert!(out1.changed, "[{tag}] messy source should change");
        let out2 = format_source(tag, &out1.formatted)?;
        assert!(!out2.changed, "[{tag}] second format must be a fixed point");
        assert_eq!(out1.formatted, out2.formatted);

        verify_four_way_parity(&format!("{tag}_orig"), messy, expected)?;
        verify_four_way_parity(&format!("{tag}_fmt"), &out1.formatted, expected)?;
    }
    Ok(())
}

#[test]
fn recursive_tree_walk_per_file_isolation_atomic_replace_and_skips() -> TestRes {
    let tmp = TempDirGuard::new("tree_walk")?;
    let root = tmp.path();

    // Valid unformatted files (root + nested).
    let a_path = root.join("a.zed");
    let nested_dir = root.join("pkg/sub");
    fs::create_dir_all(&nested_dir)?;
    let b_path = nested_dir.join("b.zed");
    let clean_path = root.join("clean.zed");
    let broken_path = root.join("broken.zed");

    // Skipped directories and non-`.zed` files.
    for skip_dir in [".git", ".hidden", "build", "target"] {
        let d = root.join(skip_dir);
        fs::create_dir_all(&d)?;
        fs::write(d.join("skip.zed"), "x=1+2;\n")?;
    }
    fs::write(root.join("README.md"), "not zed\n")?;

    let messy_a = "// leading note\nf(x:int)->int = x+1;\n";
    let messy_b = "g(a:int,b:int)->int = a*b+2;\n";
    let already_clean = "h(x: int) -> int = x + 1;\n";
    let broken_src = "bad(x = ;\n";

    fs::write(&a_path, messy_a)?;
    fs::write(&b_path, messy_b)?;
    fs::write(&clean_path, already_clean)?;
    fs::write(&broken_path, broken_src)?;

    // Preserve explicit non-default Unix permissions across atomic replacement.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&a_path, fs::Permissions::from_mode(0o640))?;
    }

    // Create a symlink to confirm directory walk skips symlinks safely.
    #[cfg(unix)]
    {
        let _ = std::os::unix::fs::symlink(&nested_dir, root.join("link_loop"));
    }

    // 1. Lexicographic discovery skipping hidden/build/target/symlinks/non-`.zed`.
    let discovered = discover_zed_files(root)?;
    assert_eq!(
        discovered,
        vec![
            a_path.clone(),
            broken_path.clone(),
            clean_path.clone(),
            b_path.clone()
        ]
    );

    // 2. `--check` mode touches zero files on disk and reports exact counts.
    let check_rep = format_path(root, true)?;
    assert_eq!(check_rep.formatted, 0);
    assert_eq!(check_rep.unchanged, 1);
    assert_eq!(check_rep.needs_format, 2);
    assert_eq!(check_rep.failed, 1);
    assert!(!check_rep.is_clean(true));
    assert!(
        check_rep
            .render_summary(true)
            .contains("2 need formatting, 1 failed")
    );
    assert_eq!(fs::read_to_string(&a_path)?, messy_a);
    assert_eq!(fs::read_to_string(&b_path)?, messy_b);
    assert_eq!(fs::read_to_string(&broken_path)?, broken_src);

    // 3. Real formatting mode: formats `a.zed` & `pkg/sub/b.zed`, skips `clean.zed`,
    //    isolates `broken.zed` leaving it byte-for-byte untouched!
    let fmt_rep = format_path(root, false)?;
    assert_eq!(fmt_rep.formatted, 2);
    assert_eq!(fmt_rep.unchanged, 1);
    assert_eq!(fmt_rep.needs_format, 0);
    assert_eq!(fmt_rep.failed, 1);
    assert!(!fmt_rep.is_clean(false));
    let summary = fmt_rep.render_summary(false);
    assert!(summary.contains("2 formatted, 1 unchanged, 1 failed"));
    assert_eq!(
        fs::read_to_string(&a_path)?,
        "// leading note\nf(x: int) -> int = x + 1;\n"
    );
    assert_eq!(
        fs::read_to_string(&b_path)?,
        "g(a: int, b: int) -> int = a * b + 2;\n"
    );
    assert_eq!(fs::read_to_string(&clean_path)?, already_clean);
    assert_eq!(fs::read_to_string(&broken_path)?, broken_src);

    // Skipped directories were never touched.
    for skip_dir in [".git", ".hidden", "build", "target"] {
        assert_eq!(
            fs::read_to_string(root.join(skip_dir).join("skip.zed"))?,
            "x=1+2;\n"
        );
    }

    // Verify Unix permission preservation and zero leftover `.zedc-tmp-*` files.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(fs::metadata(&a_path)?.permissions().mode() & 0o777, 0o640);
    }
    for entry in fs::read_dir(root)? {
        let name = entry?.file_name();
        assert!(
            !name.to_string_lossy().starts_with(".zedc-tmp-"),
            "leftover temp file: {name:?}"
        );
    }

    // 4. Remove broken file and confirm second pass is 100% clean & unchanged.
    fs::remove_file(&broken_path)?;
    let rep2 = format_path(root, false)?;
    assert!(rep2.is_clean(false));
    assert_eq!(rep2.formatted, 0);
    assert_eq!(rep2.unchanged, 3);
    assert_eq!(rep2.failed, 0);
    let check2 = format_path(root, true)?;
    assert!(check2.is_clean(true));
    Ok(())
}

#[test]
fn fail_closed_ast_mismatch_aborts_corrupted_file_and_formats_valid_siblings() -> TestRes {
    let tmp = TempDirGuard::new("ast_mismatch_isolation")?;
    let root = tmp.path();
    let good1 = root.join("01_good.zed");
    let poisoned = root.join("02_poisoned.zed");
    let good2 = root.join("03_good.zed");

    let orig_good1 = "a(x:int)->int = x+1;\n";
    let orig_poisoned = "b(x:int)->int = x+1;\n";
    let orig_good2 = "c(x:int)->int = x+3;\n";
    fs::write(&good1, orig_good1)?;
    fs::write(&poisoned, orig_poisoned)?;
    fs::write(&good2, orig_good2)?;

    // Simulated buggy formatter mutates semantics (`x + 1` -> `x + 2`) on `02_poisoned.zed` only.
    let rep = format_path_with(root, false, |name, src| {
        if name.contains("02_poisoned.zed") {
            return Ok(FormatOutput {
                formatted: "b(x: int) -> int = x + 2;\n".to_owned(),
                changed: true,
            });
        }
        format_source_verified(name, src)
    })?;

    assert_eq!(rep.formatted, 2);
    assert_eq!(rep.failed, 1);
    assert!(!rep.is_clean(false));
    assert_eq!(rep.files[0].status, FormatFileStatus::Formatted);
    assert!(
        matches!(&rep.files[1].status, FormatFileStatus::Failed(msg) if msg.contains("AST equality")),
        "expected fail-closed AST equality error, got {:?}",
        rep.files[1].status
    );
    assert_eq!(rep.files[2].status, FormatFileStatus::Formatted);

    // Corrupted file MUST remain byte-for-byte untouched on disk while siblings were formatted.
    assert_eq!(fs::read_to_string(&good1)?, "a(x: int) -> int = x + 1;\n");
    assert_eq!(fs::read_to_string(&poisoned)?, orig_poisoned);
    assert_eq!(fs::read_to_string(&good2)?, "c(x: int) -> int = x + 3;\n");

    // Non-existent path returns clean I/O error.
    assert!(format_path(&root.join("missing_dir"), false).is_err());

    // Single-file discovery + formatting + Unix special device & permission-error paths.
    let single = root.join("single.zed");
    fs::write(&single, "s(x:int)->int = x+1;\n")?;
    assert_eq!(discover_zed_files(&single)?, vec![single.clone()]);
    let srep = format_path(&single, false)?;
    assert_eq!(srep.formatted, 1);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        // `/dev/null` is a char device (neither regular file nor directory).
        assert!(discover_zed_files(Path::new("/dev/null")).is_err());

        // Unreadable file inside a directory triggers per-file read error cleanly.
        let perm_dir = root.join("perm_check");
        fs::create_dir_all(&perm_dir)?;
        let unreadable = perm_dir.join("unreadable.zed");
        fs::write(&unreadable, "x = 1;\n")?;
        fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o000))?;
        let pre_rep = format_path(&perm_dir, false)?;
        let _ = fs::set_permissions(&unreadable, fs::Permissions::from_mode(0o644));
        assert_eq!(pre_rep.failed, 1);

        // Read-only directory prevents atomic sibling temp creation -> fails closed cleanly.
        let ro_dir = root.join("ro_dir");
        fs::create_dir_all(&ro_dir)?;
        let ro_file = ro_dir.join("ro.zed");
        fs::write(&ro_file, "r(x:int)->int = x+1;\n")?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
        let ro_rep = format_path(&ro_dir, false)?;
        let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755));
        assert_eq!(ro_rep.failed, 1);
        assert_eq!(fs::read_to_string(&ro_file)?, "r(x:int)->int = x+1;\n");
    }
    Ok(())
}

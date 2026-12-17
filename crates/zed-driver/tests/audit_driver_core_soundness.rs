//! Deep pre-`v0.0.1` security, soundness, determinism, and 4-way parity audit
//! for `crates/zed-driver/src/*` core pipeline, package loader, linker,
//! workspace FS/atomic writes, pin workflow, manifest capabilities, and agent tools.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_syntax::SyntaxMode;

use zed_driver::{
    BuildConfig, CompileConfig, EditOp, EditOptions, FormatOutput, JsonWriter,
    MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, atomic_write_file, build_aot,
    build_mock_port_host, compile_source, default_cli_caps, discover_zed_files, edit_file,
    format_path, format_path_with, format_source_verified_with_mode, hash_source_hex,
    inspect_elf64, is_elf_magic, pin_workspace, run_jit, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-drv-core-audit-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn t01_format_tree_rejects_symlink_root_and_symlink_file() -> TestRes {
    let tmp = TempDir::new("fmt_sym")?;
    let real_dir = tmp.path.join("real");
    fs::create_dir_all(&real_dir)?;
    let good_file = real_dir.join("ok.zed");
    fs::write(&good_file, "main()->int=1+2;\n")?;

    let files = discover_zed_files(&real_dir)?;
    assert_eq!(files, vec![good_file.clone()]);

    let rep_check = format_path(&real_dir, true)?;
    assert_eq!(rep_check.files.len(), 1);
    assert_eq!(rep_check.needs_format, 1);

    let rep_write = format_path(&real_dir, false)?;
    assert_eq!(rep_write.files.len(), 1);
    assert_eq!(rep_write.formatted, 1);
    assert_eq!(format_path(&real_dir, true)?.needs_format, 0);

    #[cfg(unix)]
    {
        let sym_dir = tmp.path.join("sym_dir");
        std::os::unix::fs::symlink(&real_dir, &sym_dir)?;
        assert!(
            discover_zed_files(&sym_dir).is_err(),
            "discover_zed_files must reject symlink root directory"
        );
        assert!(
            format_path(&sym_dir, true).is_err(),
            "format_path must reject symlink root directory"
        );

        let victim = tmp.path.join("victim.zed");
        fs::write(&victim, "main()->int=9;\n")?;
        let sym_file = tmp.path.join("sym_file.zed");
        std::os::unix::fs::symlink(&victim, &sym_file)?;
        assert!(
            discover_zed_files(&sym_file).is_err(),
            "discover_zed_files must reject symlink file root"
        );
        assert!(
            format_path(&sym_file, false).is_err(),
            "format_path must reject symlink file target"
        );
        assert_eq!(fs::read_to_string(&victim)?, "main()->int=9;\n");
    }
    Ok(())
}

#[test]
fn t02_atomic_write_file_rejects_symlink_and_directory_targets() -> TestRes {
    let tmp = TempDir::new("atomic_sym")?;
    let target = tmp.path.join("normal.zed");
    atomic_write_file(&target, b"main() -> int = 1;\n")?;
    assert_eq!(fs::read_to_string(&target)?, "main() -> int = 1;\n");

    let dir_target = tmp.path.join("a_dir");
    fs::create_dir_all(&dir_target)?;
    assert!(
        atomic_write_file(&dir_target, b"nope").is_err(),
        "atomic_write_file must reject directory targets"
    );

    #[cfg(unix)]
    {
        let victim = tmp.path.join("victim.txt");
        fs::write(&victim, b"SECRET_KEEP")?;
        let sym = tmp.path.join("link.zed");
        std::os::unix::fs::symlink(&victim, &sym)?;
        assert!(
            atomic_write_file(&sym, b"OVERWRITTEN").is_err(),
            "atomic_write_file must reject symlink targets"
        );
        assert_eq!(fs::read(&victim)?, b"SECRET_KEEP");
    }
    Ok(())
}

#[test]
fn t03_agent_edit_rejects_symlinks_standalone_and_in_package() -> TestRes {
    let tmp = TempDir::new("edit_sym")?;
    let src = "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(1, 2);\n";
    let victim = tmp.path.join("outside_victim.zed");
    fs::write(&victim, src)?;
    let hash = hash_source_hex(src);

    let opts = EditOptions {
        expect_hash: hash,
        op: EditOp::ReplaceDecl {
            name: "add".to_owned(),
            body: "add(a: int, b: int) -> int = a + b + 1;".to_owned(),
        },
        dry_run: false,
        force: false,
    };

    #[cfg(unix)]
    {
        let sym_standalone = tmp.path.join("sym_standalone.zed");
        std::os::unix::fs::symlink(&victim, &sym_standalone)?;
        assert!(
            edit_file(&sym_standalone, &opts).is_err(),
            "standalone edit_file must reject symlink target"
        );
        assert_eq!(fs::read_to_string(&victim)?, src);

        let pkg = tmp.path.join("pkg");
        fs::create_dir_all(&pkg)?;
        fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
        let sym_in_pkg = pkg.join("main.zed");
        std::os::unix::fs::symlink(&victim, &sym_in_pkg)?;
        assert!(
            edit_file(&sym_in_pkg, &opts).is_err(),
            "package edit_file must reject symlink target escaping package root"
        );
        assert_eq!(fs::read_to_string(&victim)?, src);
    }

    // Verify regular in-package edit still succeeds cleanly.
    let ok_pkg = tmp.path.join("ok_pkg");
    fs::create_dir_all(&ok_pkg)?;
    fs::write(ok_pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let ok_main = ok_pkg.join("main.zed");
    fs::write(&ok_main, src)?;
    let out = edit_file(&ok_main, &opts)?;
    assert_eq!(out.edits_applied, 1);
    assert!(fs::read_to_string(&ok_main)?.contains("a + b + 1"));
    Ok(())
}

#[test]
fn t04_pin_workspace_rejects_symlink_root_and_symlink_pins_file() -> TestRes {
    let tmp = TempDir::new("pin_sym")?;
    let pkg = tmp.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("main.zed"), "main() -> int = 7;\n")?;

    // Baseline clean pin succeeds.
    let rep = pin_workspace(&pkg, false, true)?;
    assert_eq!(rep.entries.len(), 1);

    #[cfg(unix)]
    {
        let sym_pkg = tmp.path.join("sym_pkg");
        std::os::unix::fs::symlink(&pkg, &sym_pkg)?;
        assert!(
            pin_workspace(&sym_pkg, true, false).is_err(),
            "pin_workspace must reject symlink root"
        );

        let outside_pins = tmp.path.join("outside.pins");
        fs::write(&outside_pins, "dep = blake3:0000\n")?;
        let pins_path = pkg.join("zed.pins");
        let _ = fs::remove_file(&pins_path);
        std::os::unix::fs::symlink(&outside_pins, &pins_path)?;
        assert!(
            pin_workspace(&pkg, true, false).is_err(),
            "pin_workspace must fail closed on symlink zed.pins"
        );
    }
    Ok(())
}

#[test]
fn t05_manifest_caps_mock_host_rejects_symlink_spec() -> TestRes {
    let tmp = TempDir::new("caps_sym")?;
    let real_spec = tmp.path.join("mock.spec");
    fs::write(
        &real_spec,
        "clock=1700000000000000000,1000000,1000\nstdin=hello\n",
    )?;

    let host = build_mock_port_host(default_cli_caps(), Some(&real_spec))?;
    drop(host);

    #[cfg(unix)]
    {
        let sym_spec = tmp.path.join("sym.spec");
        std::os::unix::fs::symlink(&real_spec, &sym_spec)?;
        assert!(
            build_mock_port_host(default_cli_caps(), Some(&sym_spec)).is_err(),
            "build_mock_port_host must reject symlink spec path"
        );
    }
    Ok(())
}

#[test]
fn t06_json_writer_escapes_control_chars_and_injection_payloads() -> TestRes {
    let mut w = JsonWriter::with_capacity(128);
    w.begin_obj();
    w.field_str("payload", "a\"b\\c\n\r\t\x00\x1f</script>");
    w.end_obj();
    let out = w.finish();
    assert!(out.starts_with("{\"payload\":\""));
    assert!(out.ends_with("\"}"));
    assert!(!out.contains('\n'));
    assert!(!out.contains('\r'));
    assert!(!out.contains('\0'));
    assert!(out.contains("\\u0000"));
    assert!(out.contains("\\u001f"));
    assert!(out.contains("\\\""));
    assert!(out.contains("\\\\"));
    Ok(())
}

#[test]
fn t07_four_way_differential_parity_stripped_aot_and_zero_leaks() -> TestRes {
    let src = "\
fib(n: int) -> int =
    if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };

@cryptosafe
ct_mix(a: int, b: int) -> int = a * 3 + b * 5;

main() -> int = fib(10) + ct_mix(4, 6);
";
    let cfg = OracleConfig::default();
    let rep = verify_differential("audit_driver_core_4way", src, &cfg)?;
    assert_eq!(rep.kernel_canonical, "int:97");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF must be < 1 MB, got {} bytes",
        rep.aot_size_bytes
    );

    // Deterministic compilation + explicit stripped ELF inspection + live_objects == 0.
    let unit1 = compile_source("det.zed", src, CompileConfig::default())?;
    let unit2 = compile_source("det.zed", src, CompileConfig::default())?;
    assert!(!unit1.has_errors());
    assert!(!unit2.has_errors());
    assert_eq!(
        unit1
            .residual()
            .map(|r| (r.pre_spec_hash, r.residual_module.nodes.len())),
        unit2
            .residual()
            .map(|r| (r.pre_spec_hash, r.residual_module.nodes.len()))
    );

    let run = run_jit(&unit1, &RunConfig::default(), None)?;
    assert_eq!(run.canonical, "int:97");
    assert_eq!(run.live_objects, 0, "JIT run must have live_objects == 0");

    let tmp = TempDir::new("aot_elf")?;
    let bin = tmp.path.join("det_bin");
    let build = build_aot(&unit1, &BuildConfig::new(&bin))?;
    assert!(build.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let bytes = fs::read(&bin)?;
    assert!(is_elf_magic(&bytes), "AOT output must be valid ELF64");
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "stripped AOT ELF must have 0 DWARF debug bytes"
    );
    let forbidden_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
        .filter(|n| {
            n.contains("zed_driver")
                || n.contains("zed_codegen")
                || n.contains("cranelift")
                || n.contains("zed_parser")
        })
        .collect();
    assert!(
        forbidden_syms.is_empty(),
        "stripped AOT ELF must have 0 compiler symbols, got {forbidden_syms:?}"
    );
    let raw_str = String::from_utf8_lossy(&bytes);
    assert!(
        !raw_str.contains("RPATH") && !raw_str.contains("RUNPATH"),
        "stripped AOT ELF must have 0 RPATH/RUNPATH strings"
    );
    Ok(())
}

#[test]
fn t08_driver_core_coverage_closure() -> TestRes {
    // 1. `format_source_verified_with_mode` (valid + syntax error) and `format_path_with` AST mismatch guard.
    let ok_fmt = format_source_verified_with_mode(
        "ok.zed",
        "main()->int=1;
",
        SyntaxMode::DotAssign,
    )?;
    assert!(ok_fmt.changed);
    assert!(
        format_source_verified_with_mode("bad.zed", "main( ->", SyntaxMode::DotAssign).is_err()
    );

    let tmp = TempDir::new("cov_close")?;
    let f = tmp.path.join("m.zed");
    fs::write(
        &f,
        "main() -> int = 1;
",
    )?;
    let mismatch = format_path_with(&f, false, |_name, _src| {
        Ok(FormatOutput {
            formatted: "main() -> int = 2;
"
            .to_owned(),
            changed: true,
        })
    })?;
    assert_eq!(mismatch.failed, 1);

    // 2. Standalone dry-run edit + package edit compile-error rejection (`force: false`).
    let standalone = tmp.path.join("solo.zed");
    let solo_src = "f(x: int) -> int = x + 1;
";
    fs::write(&standalone, solo_src)?;
    let dry = edit_file(
        &standalone,
        &EditOptions {
            expect_hash: hash_source_hex(solo_src),
            op: EditOp::ReplaceDecl {
                name: "f".to_owned(),
                body: "f(x: int) -> int = x + 2;".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(!dry.written);
    assert_eq!(fs::read_to_string(&standalone)?, solo_src);

    let pkg = tmp.path.join("err_pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let pkg_main = pkg.join("main.zed");
    let pkg_src = "f(x: int) -> int = x + 1;
main() -> int = f(1);
";
    fs::write(&pkg_main, pkg_src)?;
    let bad_edit = edit_file(
        &pkg_main,
        &EditOptions {
            expect_hash: hash_source_hex(pkg_src),
            op: EditOp::ReplaceDecl {
                name: "f".to_owned(),
                body: "f(x: int) -> int = true;".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    );
    assert!(
        bad_edit.is_err(),
        "type-error package edit must fail when force=false"
    );

    // 3. `pin_workspace` with existing valid `zed.pins` and nested entry discovery.
    let sub_pkg = tmp.path.join("sub_pin_pkg");
    fs::create_dir_all(sub_pkg.join("sub"))?;
    fs::write(sub_pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        sub_pkg.join("sub/helper.zed"),
        "h() -> int = 1;
",
    )?;
    let rep1 = pin_workspace(&sub_pkg, false, true)?;
    assert_eq!(rep1.entries.len(), 1);
    let rep2 = pin_workspace(&sub_pkg, true, false)?;
    assert_eq!(rep2.entries.len(), 1);

    // 4. `atomic_write_file` overwrite existing + nonexistent parent failure.
    let ov = tmp.path.join("ov.zed");
    atomic_write_file(&ov, b"v1\n")?;
    atomic_write_file(&ov, b"v2\n")?;
    assert_eq!(fs::read_to_string(&ov)?, "v2\n");
    assert!(atomic_write_file(&ov.join("child.zed"), b"x").is_err());
    assert!(atomic_write_file(&ov.join("sub/child.zed"), b"x").is_err());
    assert!(atomic_write_file(std::path::Path::new(""), b"x").is_err());

    // 5. `read_to_string_nofollow` non-regular file (directory) rejection + standalone write/error edges.
    assert!(build_mock_port_host(default_cli_caps(), Some(&tmp.path)).is_err());
    assert!(
        edit_file(
            &tmp.path,
            &EditOptions {
                expect_hash: "0".repeat(64),
                op: EditOp::Rename {
                    old: "a".to_owned(),
                    new: "b".to_owned()
                },
                dry_run: true,
                force: false,
            }
        )
        .is_err()
    );
    let written = edit_file(
        &standalone,
        &EditOptions {
            expect_hash: hash_source_hex(solo_src),
            op: EditOp::ReplaceDecl {
                name: "f".to_owned(),
                body: "f(x: int) -> int = x + 3;".to_owned(),
            },
            dry_run: false,
            force: false,
        },
    )?;
    assert!(written.written);
    assert!(
        edit_file(
            &tmp.path.join("nonexistent.zed"),
            &EditOptions {
                expect_hash: "0".repeat(64),
                op: EditOp::Rename {
                    old: "a".to_owned(),
                    new: "b".to_owned()
                },
                dry_run: true,
                force: false,
            }
        )
        .is_err()
    );
    Ok(())
}

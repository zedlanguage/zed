//! Public API edge-case integration coverage for port parity, artifact sizing,
//! workspace filesystem/locking, structural workspace queries, semantic edits,
//! test runner errors, and cross-unit linker shims.

use std::error::Error;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::AtomTable;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::PortCaps;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, PortOp, PrimOp, RegionKind, ZirType, plan_module_rc,
};

use zed_driver::{
    BuildConfig, CompileConfig, EditOp, EditOptions, PackageConfig, QueryMode, RunConfig,
    atomic_write_file, build_aot, compile_source, compile_workspace_file, discover_package_root,
    edit_file, edit_source, hash_source_hex, query_file, render_size_report, resolve_unit_file,
    run_tests_file, run_tests_source, size_elf_bytes, size_path, size_source, unit_path_from_file,
    verify_port_replay_parity,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-pub-cov-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn push_elf_shdr(b: &mut Vec<u8>, h: (u32, u32, u64), sp: (u64, u64, u32, u64)) {
    b.extend_from_slice(&h.0.to_le_bytes());
    b.extend_from_slice(&h.1.to_le_bytes());
    b.extend_from_slice(&h.2.to_le_bytes());
    b.extend_from_slice(&0u64.to_le_bytes());
    b.extend_from_slice(&sp.0.to_le_bytes());
    b.extend_from_slice(&sp.1.to_le_bytes());
    b.extend_from_slice(&sp.2.to_le_bytes());
    b.extend_from_slice(&0u32.to_le_bytes());
    b.extend_from_slice(&1u64.to_le_bytes());
    b.extend_from_slice(&sp.3.to_le_bytes());
}

#[test]
fn public_port_replay_print_carrier_mismatch_and_size_edges() -> TestRes {
    // 1. oracle_port: clock==42_000 returns Int(1) in JIT vs Bool(true) in AOT with empty stdout,
    //    passing Silent AOT and failing PrintResult carrier verification cleanly.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let clock_sym = interner.intern("clock");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, st0) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, clk) = b.emit_port_call(
        rid,
        clock_sym,
        PortOp::Sync,
        &[st0],
        &[
            EdgeFact::typed(ZirType::State(clock_sym)),
            EdgeFact::typed(ZirType::Int),
        ],
        sp,
    )?;
    let (_, exp_clk) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(42_000)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, is_sim) = b.emit_prim(
        rid,
        PrimOp::Eq,
        &[clk[1], exp_clk],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (b_false, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, real_v) = b.emit_const(
        b_false,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(b_false, &[real_v])?;
    let (b_true, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sim_v) = b.emit_const(
        b_true,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(b_true, &[sim_v])?;
    let (_, chosen) = b.emit_gamma(
        rid,
        is_sim,
        &[],
        &[b_false, b_true],
        &[EdgeFact::typed(ZirType::Unknown)],
        sp,
    )?;
    b.set_region_results(rid, &[chosen[0]])?;
    let carrier_mod = b.finish();
    let carrier_rc = plan_module_rc(&carrier_mod)?;
    let clk_caps = PortCaps {
        clock: true,
        ..PortCaps::default()
    };
    assert!(
        verify_port_replay_parity(
            "carrier_div",
            &carrier_mod,
            &carrier_rc,
            atoms,
            &interner,
            clk_caps.clone(),
        )
        .is_err()
    );
    assert!(
        verify_port_replay_parity(
            "bad\0tag",
            &carrier_mod,
            &carrier_rc,
            atoms,
            &interner,
            clk_caps,
        )
        .is_err()
    );

    // 2. agent_size: ELF magic binary, bad/missing/R1-unsupported `.zed`, prelude + bigint hints,
    //    stripped ELF, zero-size sym, `.debug_info` hint, and >1MB budget hint.
    let tmp = TempDir::new("size_fs")?;
    let ok_u = compile_source("ok.zed", "main() -> int = 1;\n", CompileConfig::default())?;
    let exe_p = tmp.0.join("ok_bin");
    let built = build_aot(&ok_u, &BuildConfig::new(&exe_p))?;
    let bin_rep = size_path(&built.binary.path)?;
    assert_eq!(bin_rep.input_kind, "elf_binary");
    assert!(render_size_report(&bin_rep, false).contains("size "));
    assert!(render_size_report(&bin_rep, true).contains("zedc.size.v1"));
    assert!(size_path(&tmp.0.join("missing.zed")).is_err());
    let bad_utf8 = tmp.0.join("bad_utf8.zed");
    fs::write(&bad_utf8, [0xFFu8, 0xFE, 0x00, 0x01])?;
    assert!(size_path(&bad_utf8).is_err());

    let pkg = tmp.0.join("sz_pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let bad_p = pkg.join("bad.zed");
    fs::write(&bad_p, "main() -> int = true;\n")?;
    assert!(size_path(&bad_p).is_err());
    let unsup_p = pkg.join("unsup.zed");
    fs::write(
        &unsup_p,
        "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n",
    )?;
    assert!(size_path(&unsup_p).is_err());
    assert!(
        size_source(
            "u.zed",
            "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n"
        )
        .is_err()
    );
    assert!(size_source("e.zed", "main() -> int = true;\n").is_err());
    let prel_rep = size_source(
        "p.zed",
        "@export f(x: int) -> int = clamp(x, 0, 5);\nmain() -> int = f(10);\n",
    )?;
    assert!(!prel_rep.items.is_empty());
    let big_rep = size_source(
        "b.zed",
        "@export f(x: int) -> int = x + 1000000000000000000000000;\nmain() -> int = f(1);\n",
    )?;
    assert!(render_size_report(&big_rep, false).contains("size "));
    assert!(size_elf_bytes("bad.o", b"not-elf").is_err());

    // Synthetic ELF with `.debug_info`, zero-size `.text` symbol, and >1MB size for hints.
    let mut big_elf = vec![0u8; 64];
    big_elf[0..4].copy_from_slice(b"\x7fELF");
    big_elf[4] = 2;
    big_elf[5] = 1;
    let strtab = b"\0.shstrtab\0.text\0.debug_info\0zero_fn\0";
    big_elf.extend_from_slice(strtab);
    let sym_off = big_elf.len() as u64;
    let mut ent = [0u8; 24];
    ent[0..4].copy_from_slice(&29u32.to_le_bytes());
    ent[4] = 0x12;
    ent[6..8].copy_from_slice(&2u16.to_le_bytes());
    big_elf.extend_from_slice(&ent);
    big_elf.resize(1_000_064, 0);
    let shoff = big_elf.len() as u64;
    big_elf[40..48].copy_from_slice(&shoff.to_le_bytes());
    big_elf[58..60].copy_from_slice(&64u16.to_le_bytes());
    big_elf[60..62].copy_from_slice(&5u16.to_le_bytes());
    big_elf[62..64].copy_from_slice(&1u16.to_le_bytes());
    push_elf_shdr(&mut big_elf, (0, 0, 0), (0, 0, 0, 0));
    push_elf_shdr(&mut big_elf, (1, 3, 0), (64, strtab.len() as u64, 0, 0));
    push_elf_shdr(&mut big_elf, (11, 1, 0x6), (64, 8, 0, 0));
    push_elf_shdr(&mut big_elf, (17, 1, 0), (64, 16, 0, 0));
    push_elf_shdr(&mut big_elf, (1, 2, 0), (sym_off, 24, 1, 24));
    let big_elf_rep = size_elf_bytes("big.o", &big_elf)?;
    assert!(!big_elf_rep.within_1mb_budget);
    assert!(big_elf_rep.debug_bytes == 16);
    assert!(big_elf_rep.items.is_empty());

    // 3. workspace_fs public edges.
    assert!(discover_package_root(Path::new("")).is_none());
    assert!(discover_package_root(Path::new("/")).is_none());
    assert!(atomic_write_file(Path::new("/"), b"x").is_err());
    let ro_dir = tmp.0.join("ro_dir");
    fs::create_dir_all(&ro_dir)?;
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
    let ro_w = atomic_write_file(&ro_dir.join("f.zed"), b"x");
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755))?;
    assert!(ro_w.is_err());
    assert!(unit_path_from_file(Path::new("/a"), Path::new("/a")).is_err());
    assert!(unit_path_from_file(Path::new("/a"), Path::new("/a/1bad.zed")).is_err());
    assert_eq!(
        resolve_unit_file(Path::new("/a"), &["sub".to_owned(), "m".to_owned()]),
        Path::new("/a/sub/m.zed")
    );
    Ok(())
}

#[test]
fn public_query_edit_test_runner_and_shim_edges() -> TestRes {
    let tmp = TempDir::new("ws_all")?;

    // 1. agent_edit_verify: capture of existing unresolved ref + overloaded UFCS field skip.
    let cap_existing = "f() -> int = 1;\nmain() -> int = f() + g();\n";
    assert!(
        edit_source(
            "cap_ex.zed",
            cap_existing,
            &EditOptions {
                expect_hash: hash_source_hex(cap_existing),
                op: EditOp::Rename {
                    old: "f".to_owned(),
                    new: "g".to_owned(),
                },
                dry_run: true,
                force: false,
            },
        )
        .is_err()
    );
    let ov_ufcs = "\
struct Obj { inc2: int }
inc(x: int) -> int = x + 1;
inc(x: bool) -> int = 1;
use_obj() -> int = { local o = Obj(inc2: 5); o.inc2 };
main() -> int = inc(1) + inc(true) + use_obj();
";
    let ov_ed = edit_source(
        "ov_ufcs.zed",
        ov_ufcs,
        &EditOptions {
            expect_hash: hash_source_hex(ov_ufcs),
            op: EditOp::Rename {
                old: "inc".to_owned(),
                new: "inc2".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(ov_ed.formatted.contains("inc2(1)"));

    // 2. agent_query_ws: local overload error fallback (`selected_call == None`), port push, bad handle.
    let q_dir = tmp.0.join("q_ws");
    fs::create_dir_all(&q_dir)?;
    fs::write(q_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        q_dir.join("lib.zed"),
        "h() -> int = 1;\nk() -> int = h();\n",
    )?;
    let q_main = q_dir.join("main.zed");
    fs::write(
        &q_main,
        "\
import lib;
ov(x: int) -> int = x;
ov(x: bool) -> int = 1;
bad() -> int = \"nope\".ov() + ov(\"nope\") + lib.k();
main() -> int = lib.k();
",
    )?;
    let refs_ov = query_file(&q_main, &QueryMode::Refs("ov".to_owned()))?;
    assert!(!refs_ov.hits.is_empty());
    let calls_bad = query_file(&q_main, &QueryMode::Calls("bad".to_owned()))?;
    assert!(!calls_bad.hits.is_empty());
    let _ = query_file(&q_main, &QueryMode::UsesPort("stdout".to_owned()))?;
    assert!(query_file(&q_main, &QueryMode::Handle("#deadbeef".to_owned())).is_err());

    // 3. test_runner: unreadable manifest, standalone import, harness compile error, R1-unsupported.
    let rcfg = RunConfig::default();
    assert!(run_tests_file(&tmp.0.join("missing_t.zed"), &rcfg).is_err());
    let solo_imp = tmp.0.join("solo_imp.zed");
    fs::write(&solo_imp, "import missing_mod;\nmain() -> int = 1;\n")?;
    assert!(run_tests_file(&solo_imp, &rcfg).is_err());
    let bad_t_dir = tmp.0.join("bad_t_ws");
    fs::create_dir_all(&bad_t_dir)?;
    let bad_mf = bad_t_dir.join("zed.manifest");
    fs::write(&bad_mf, "version = \"0.1.0\";\n")?;
    let bad_t_main = bad_t_dir.join("main.zed");
    fs::write(
        &bad_t_main,
        "f(x: int) -> int = x;\ntest f { 1 -> { _ = 0::stdout; 1 } }\n",
    )?;
    assert!(run_tests_file(&bad_t_main, &rcfg).is_err());
    fs::set_permissions(&bad_mf, fs::Permissions::from_mode(0o000))?;
    let mf_err = run_tests_file(&bad_t_main, &rcfg);
    fs::set_permissions(&bad_mf, fs::Permissions::from_mode(0o644))?;
    assert!(mf_err.is_err());
    assert!(
        run_tests_source(
            "t_unsup.zed",
            "f(x: int) -> int = x;\ntest f { 1 -> { _ = 0::stdout; 1 } }\n",
            &rcfg,
        )
        .is_err()
    );
    assert!(
        run_tests_source(
            "t_r1.zed",
            "f(m: int) -> int = { _ = m::stdout else _ -> 0; 1 };\nmain() -> int = f(0);\n",
            &rcfg,
        )
        .is_err()
    );

    // 4. agent_edit_ws + unit_link_shims: multi-unit local/exported rename & add-param,
    //    error paths, selective import local method, and prelude-type method.
    let e_dir = tmp.0.join("edit_ws");
    fs::create_dir_all(&e_dir)?;
    fs::write(e_dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let base_p = e_dir.join("base.zed");
    let base_src = "\
struct Base { x: int }
local loc_fn(a: int) -> int = a;
pub_fn(a: int) -> int = loc_fn(a) + 1;
";
    fs::write(&base_p, base_src)?;
    let sib_uses = e_dir.join("uses.zed");
    fs::write(&sib_uses, "import base;\nmain() -> int = base.pub_fn(2);\n")?;
    let sib_idle = e_dir.join("idle.zed");
    fs::write(&sib_idle, "import base;\nmain() -> int = 1;\n")?;
    let base_h = hash_source_hex(base_src);

    // Local rename / add-param skip siblings cleanly (`entry.local == true` / `!is_exported`).
    let _ = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: base_h.clone(),
            op: EditOp::Rename {
                old: "loc_fn".to_owned(),
                new: "loc_fn2".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    let _ = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: base_h.clone(),
            op: EditOp::AddParam {
                func: "loc_fn".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "0".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    // Exported add-param updates `uses.zed` and skips `idle.zed`.
    let ap_out = edit_file(
        &base_p,
        &EditOptions {
            expect_hash: base_h.clone(),
            op: EditOp::AddParam {
                func: "pub_fn".to_owned(),
                param_name: "k".to_owned(),
                param_type: "int".to_owned(),
                default_expr: "5".to_owned(),
            },
            dry_run: true,
            force: false,
        },
    )?;
    assert!(ap_out.edits_applied >= 2);
    // Error paths in `edit_package_file`: bad syntax, unknown decl, unknown rename, R1 overlay err.
    for op in [
        EditOp::ReplaceDecl {
            name: "pub_fn".to_owned(),
            body: "pub_fn( -> ;".to_owned(),
        },
        EditOp::ReplaceDecl {
            name: "missing".to_owned(),
            body: "x() -> int = 1;".to_owned(),
        },
        EditOp::Rename {
            old: "missing".to_owned(),
            new: "other".to_owned(),
        },
        EditOp::AddParam {
            func: "missing".to_owned(),
            param_name: "k".to_owned(),
            param_type: "int".to_owned(),
            default_expr: "0".to_owned(),
        },
        EditOp::ReplaceDecl {
            name: "pub_fn".to_owned(),
            body: "pub_fn(a: int) -> int = { _ = a::stdout; a };".to_owned(),
        },
    ] {
        assert!(
            edit_file(
                &base_p,
                &EditOptions {
                    expect_hash: base_h.clone(),
                    op,
                    dry_run: true,
                    force: false,
                },
            )
            .is_err()
        );
    }

    // Read-only dir write failure and unreadable target read failure in `edit_file`.
    let no_read_opts = EditOptions {
        expect_hash: base_h.clone(),
        op: EditOp::ReplaceDecl {
            name: "loc_fn".to_owned(),
            body: "local loc_fn(a: int) -> int = a + 2;".to_owned(),
        },
        dry_run: false,
        force: false,
    };
    fs::set_permissions(&base_p, fs::Permissions::from_mode(0o000))?;
    let nr_ed = edit_file(&base_p, &no_read_opts);
    fs::set_permissions(&base_p, fs::Permissions::from_mode(0o644))?;
    assert!(nr_ed.is_err());
    fs::set_permissions(&e_dir, fs::Permissions::from_mode(0o555))?;
    let ro_ed = edit_file(&base_p, &no_read_opts);
    fs::set_permissions(&e_dir, fs::Permissions::from_mode(0o755))?;
    assert!(ro_ed.is_err());

    // unit_link_shims: entry `local Base.extra` + unmangled local struct method + prelude Pair method.
    let shim_m = e_dir.join("shim_main.zed");
    fs::write(
        &shim_m,
        "\
import base.{Base};
struct LocalS { y: int }
LocalS.m() -> int = this.y;
local Base.extra(p: int) -> int = this.x + p;
Pair.sum() -> int = this.first + this.second;
main() -> int = Base(x: 3).extra(4) + LocalS(y: 1).m() + Pair(first: 2, second: 5).sum();
",
    )?;
    let ws = compile_workspace_file(&shim_m, PackageConfig::default())?;
    assert!(!ws.has_errors());
    Ok(())
}

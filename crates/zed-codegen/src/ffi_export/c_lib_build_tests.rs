//! Direct unit tests for `ffi_export::c_lib_build` covering temp-dir collision
//! and I/O errors, missing export functions, arena-return `_free` symbol
//! collection, `ar -M` / `cc` failures, `DT_NEEDED` audit rejection, and
//! ELF audit error branches.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, RegionId, RegionKind,
    WorkQuantum, ZirModule, ZirType, plan_module_rc,
};

use super::{
    CLibraryConfig, TMP_CLIB_SEQ, audit_shared_library, audit_shared_library_bytes,
    build_c_library, build_shared_c_library, build_static_c_archive, collect_public_export_symbols,
    create_temp_build_dir, prepare_c_library_module, run_tool_checked, write_all_files,
    write_c_lib_build_inputs,
};
use crate::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
use crate::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportReturnMode, plan_c_exports,
};

type TestRes = Result<(), Box<dyn Error>>;
static CLIB_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_clib_unit_{tag}_{}_{}",
            std::process::id(),
            CLIB_TEST_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn minimal_module(name: &str) -> Result<(Interner, ZirModule), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(interner.intern(name), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        body,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(body, &[c])?;
    Ok((interner, b.finish()))
}

#[test]
fn c_lib_build_temp_dir_collision_and_io_error_paths() -> TestRes {
    let tmp = TmpDir::new("tmpdir")?;
    let fake_out = tmp.0.join("libprobe.so");

    // Pre-create the exact next temp directory name so create_temp_build_dir hits AlreadyExists => continue.
    let next_seq = TMP_CLIB_SEQ.load(Ordering::Relaxed);
    let colliding = tmp
        .0
        .join(format!(".zed_clib_tmp_{}_{}", std::process::id(), next_seq));
    fs::create_dir(&colliding)?;
    let guard = create_temp_build_dir(&fake_out)?;
    assert_ne!(guard.0, colliding);
    assert!(guard.0.is_dir());
    let _ = fs::remove_dir_all(&colliding);
    drop(guard);

    // Non-existent parent directory triggers Err(io_err(err)) inside create_temp_build_dir.
    let missing_parent = tmp.0.join("does_not_exist").join("libbad.so");
    assert!(create_temp_build_dir(&missing_parent).is_err());

    // write_all_files and write_c_lib_build_inputs error on directory path.
    assert!(write_all_files(&[(&tmp.0, b"nope")]).is_err());
    let blocked_dir = tmp.0.join("pfx.h");
    fs::create_dir(&blocked_dir)?;
    assert!(write_c_lib_build_inputs(&tmp.0, "pfx", "", "", "", b"").is_err());
    Ok(())
}

#[test]
fn c_lib_build_missing_fn_arena_symbol_and_archive_failures() -> TestRes {
    let tmp = TmpDir::new("fn_arch")?;
    let (interner, module) = minimal_module("real_fn")?;
    let rc = plan_module_rc(&module)?;
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);

    // 1. Arena-return function populates `{result_struct_name}_free` in collect_public_export_symbols.
    let arena_spec = ExportModuleSpec {
        prefix: "ar".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "real_fn".to_owned(),
            c_symbol: "ar_real_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::ContiguousDagArena,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };
    let (_cache, manifest) = plan_c_exports(&arena, &arena_spec)?;
    let syms = collect_public_export_symbols(&manifest);
    assert!(syms.iter().any(|s| s.ends_with("_free") && s != "ar_free"));

    // 2. Missing exported function fails closed in prepare_c_library_module & build_c_library.
    let missing_spec = ExportModuleSpec {
        prefix: "ms".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "ghost_fn".to_owned(),
            c_symbol: "ms_ghost_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };
    let (_c2, missing_manifest) = plan_c_exports(&arena, &missing_spec)?;
    assert!(prepare_c_library_module(&module, &missing_manifest, Some(&interner)).is_err());
    assert!(
        build_c_library(
            &module,
            &rc,
            &missing_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libms.so")),
        )
        .is_err()
    );

    // 3. build_static_c_archive failure paths: bad C source (cc fail) and missing object (ar -M fail).
    let bad_c = tmp.0.join("bad.c");
    let ok_c = tmp.0.join("ok.c");
    fs::write(&bad_c, "this is not valid C syntax ;;;\n")?;
    fs::write(&ok_c, "int ok_stub(void) { return 0; }\n")?;
    let missing_o = tmp.0.join("missing.o");
    let out_a = tmp.0.join("libfail.a");
    assert!(build_static_c_archive(&tmp.0, &missing_o, &bad_c, &ok_c, &missing_o, &out_a).is_err());
    assert!(build_static_c_archive(&tmp.0, &missing_o, &ok_c, &ok_c, &missing_o, &out_a).is_err());

    // 4. run_tool_checked fails cleanly when spawning an unknown binary.
    assert!(run_tool_checked(Command::new("zed_nonexistent_tool_xyz"), "probe").is_err());

    // 5. build_static_c_archive empty output path fails std::path::absolute("").
    assert!(
        build_static_c_archive(&tmp.0, &missing_o, &ok_c, &ok_c, &missing_o, Path::new(""))
            .is_err()
    );

    // 6. build_shared_c_library fails when exports.map path is pre-occupied by a directory.
    let shared_tmp = TmpDir::new("sh_map")?;
    fs::create_dir(shared_tmp.0.join("exports.map"))?;
    assert!(
        build_shared_c_library(
            &shared_tmp.0,
            &missing_o,
            &ok_c,
            &ok_c,
            &missing_o,
            &["foo".to_owned()],
            &CLibraryConfig::new(shared_tmp.0.join("libx.so")),
        )
        .is_err()
    );

    // 7. audit_shared_library missing file fails fs::read.
    assert!(audit_shared_library(&tmp.0.join("no_such_lib.so"), &[]).is_err());

    // 8. prepare_c_library_module rejects corrupt ZIR failing tree_shake_with_rc.
    let mut bad_zir = module.clone();
    if let Some(fdef) = bad_zir.funcs.get_mut(zed_zir::FuncId(0)) {
        fdef.body = RegionId(99);
    }
    assert!(prepare_c_library_module(&bad_zir, &manifest, Some(&interner)).is_err());
    Ok(())
}

#[test]
fn c_lib_build_pipeline_error_propagation_bridge_emit_tmpdir_and_headers() -> TestRes {
    let tmp = TmpDir::new("pipe_err")?;
    let (interner, module) = minimal_module("ok_fn")?;
    let rc = plan_module_rc(&module)?;
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let t_arr = arena.array(t_i64, 4);

    // 1. DirectValue returning CType::Array passes plan_c_exports & prepare_c_library_module,
    //    then fails inside emit_c_bridge_source (line 127).
    let bad_bridge_spec = ExportModuleSpec {
        prefix: "br".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "ok_fn".to_owned(),
            c_symbol: "br_ok_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_arr,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };
    assert!(
        build_c_library(
            &module,
            &rc,
            &bad_bridge_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libbr.so")),
        )
        .is_err()
    );

    let ok_spec = ExportModuleSpec {
        prefix: "ok".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "ok_fn".to_owned(),
            c_symbol: "ok_ok_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };

    // 2. @cryptosafe module with parallel CancelOnFalse ParFork passes tree_shake_with_rc and
    //    emit_c_bridge_source, then fails inside emit_module_object (line 138).
    let mut cs_syms = Interner::new();
    let mut pb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (pfid, pbody, _) = pb.begin_function(cs_syms.intern("ok_fn"), &[], true, sp)?;
    pb.set_entry(pfid);
    let (ra, _) = pb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, va) = pb.emit_const(ra, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    pb.set_region_results(ra, &[va])?;
    let (rb, _) = pb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, vb) = pb.emit_const(
        rb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    pb.set_region_results(rb, &[vb])?;
    let q = WorkQuantum::constant(200, 200, 0);
    let (_, _) = pb.emit_par_fork(
        pbody,
        ParForkEmitSpec {
            join_mode: JoinMode::CancelOnFalse,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[ra, rb],
            branch_quanta: vec![q, q],
            out_facts: &[EdgeFact::typed(ZirType::Bool)],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, rv) = pb.emit_const(
        pbody,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    pb.set_region_results(pbody, &[rv])?;
    let mut bad_cs_mod = pb.finish();
    bad_cs_mod.cryptosafe_funcs.push(pfid);
    let bad_cs_rc = plan_module_rc(&bad_cs_mod)?;
    assert!(
        build_c_library(
            &bad_cs_mod,
            &bad_cs_rc,
            &ok_spec,
            &arena,
            Some(&cs_syms),
            &CLibraryConfig::new(tmp.0.join("libcs_fail.so")),
        )
        .is_err()
    );

    // 3. Read-only output directory causes create_temp_build_dir to fail inside build_c_library (line 141).
    let ro_dir = tmp.0.join("ro_out");
    fs::create_dir(&ro_dir)?;
    fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
    let ro_res = build_c_library(
        &module,
        &rc,
        &ok_spec,
        &arena,
        Some(&interner),
        &CLibraryConfig::new(ro_dir.join("libro.so")),
    );
    let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755));
    assert!(ro_res.is_err());

    // 4. Pre-creating `<prefix>.h` as a directory causes final header write_all_files to fail (line 174).
    let hdr_dir = tmp.0.join("hdr_blocked");
    fs::create_dir(&hdr_dir)?;
    fs::create_dir(hdr_dir.join("ok.h"))?;
    assert!(
        build_c_library(
            &module,
            &rc,
            &ok_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(hdr_dir.join("libok_hdr.so")),
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn c_lib_build_audit_rejects_non_system_dt_needed_and_handles_local_undef() -> TestRes {
    let tmp = TmpDir::new("dtneed")?;
    let dep_c = tmp.0.join("dep.c");
    let dep_so = tmp.0.join("libw1b_custom_dep.so");
    fs::write(&dep_c, "int w1b_dep_fn(void) { return 3; }\n")?;
    let st1 = Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,-soname,libw1b_custom_dep.so"])
        .arg(&dep_c)
        .arg("-o")
        .arg(&dep_so)
        .status()?;
    assert!(st1.success());

    let user_c = tmp.0.join("user.c");
    let user_so = tmp.0.join("libw1b_custom_user.so");
    fs::write(
        &user_c,
        "extern int w1b_dep_fn(void);\nint w1b_user_fn(void) { return w1b_dep_fn(); }\n",
    )?;
    let st2 = Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,--no-as-needed", "-L"])
        .arg(&tmp.0)
        .arg(&user_c)
        .arg("-lw1b_custom_dep")
        .arg("-o")
        .arg(&user_so)
        .status()?;
    assert!(st2.success());

    let bytes = fs::read(&user_so)?;
    let err = audit_shared_library_bytes(&bytes, &["w1b_user_fn".to_owned()])
        .expect_err("non-system DT_NEEDED must be rejected");
    assert!(err.to_string().contains("DT_NEEDED"), "{err}");

    // Also test a valid ELF with an invalid/non-object archive cache path in build_c_library.
    let (interner, module) = minimal_module("ok_fn")?;
    let rc = plan_module_rc(&module)?;
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let spec = ExportModuleSpec {
        prefix: "ok".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "ok_fn".to_owned(),
            c_symbol: "ok_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };
    let mut cfg = CLibraryConfig::new(tmp.0.join("libok_bad_cache.so"));
    let blocker = tmp.0.join("cache_blocker");
    fs::write(&blocker, b"x")?;
    cfg.archive.cache_dir = Some(blocker.join("sub"));
    assert!(build_c_library(&module, &rc, &spec, &arena, Some(&interner), &cfg).is_err());
    Ok(())
}

#[test]
fn c_lib_build_handles_comma_in_dir_and_rejects_unsafe_mri_paths() -> TestRes {
    use crate::ffi_export::c_lib_build::mri_safe_path;
    assert!(mri_safe_path(Path::new("/tmp/ok_dir/libfoo.a")).is_ok());
    assert!(mri_safe_path(Path::new("")).is_err());
    assert!(mri_safe_path(Path::new("/tmp/bad\nSAVE/lib.a")).is_err());
    assert!(mri_safe_path(Path::new("/tmp/has space/lib.a")).is_err());
    assert!(mri_safe_path(Path::new("/tmp/has\"quote/lib.a")).is_err());
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bad_utf8 = std::ffi::OsStr::from_bytes(b"/tmp/bad\xff.a");
        assert!(mri_safe_path(Path::new(bad_utf8)).is_err());
    }

    let tmp = TmpDir::new("comma,dir")?;
    let (interner, module) = minimal_module("comma_fn")?;
    let rc = plan_module_rc(&module)?;
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let spec = ExportModuleSpec {
        prefix: "cm".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: "comma_fn".to_owned(),
            c_symbol: "comma_fn".to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty: t_i64,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    };
    let cfg = CLibraryConfig::new(tmp.0.join("libcm.so"));
    let built = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &cfg)?;
    assert!(built.library_path.exists());
    Ok(())
}

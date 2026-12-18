//! Direct unit tests for `ffi_export::c_lib_build` covering temp-dir collision
//! and I/O errors, missing export functions, arena-return `_free` symbol
//! collection, static `.a` / shared `.so` builds, `ar -M` / `cc` failures,
//! `DT_NEEDED` / `DT_RPATH` / corrupt-dynamic / non-standard-undef ELF audits.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use object::write::{Object as WriteObj, Symbol as WriteSymbol, SymbolSection};
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope, elf,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ModuleRcPlan, ParForkEmitSpec, RegionId,
    RegionKind, WorkQuantum, ZirModule, ZirType, plan_module_rc,
};

use super::{
    CLibraryConfig, TMP_CLIB_SEQ, audit_shared_library, audit_shared_library_bytes,
    build_c_library, build_shared_c_library, build_static_c_archive, collect_public_export_symbols,
    create_temp_build_dir, mri_safe_path, prepare_c_library_module, run_tool_checked,
    write_all_files, write_c_lib_build_inputs,
};
use crate::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena, CTypeId};
use crate::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportReturnMode, plan_c_exports,
};

static CLIB_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "zed_clib_unit_{tag}_{}_{}",
            std::process::id(),
            CLIB_TEST_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("ok");
        Self(fs::canonicalize(&dir).expect("ok"))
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
    let (fid, body, _) = b
        .begin_function(interner.intern(name), &[], true, sp)
        .expect("ok");
    b.set_entry(fid);
    let (_, c) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(7)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ok");
    b.set_region_results(body, &[c]).expect("ok");
    Ok((interner, b.finish()))
}

fn single_fn_spec(
    prefix: &str,
    zed_name: &str,
    c_symbol: &str,
    ret_c_ty: CTypeId,
    ret_mode: ExportReturnMode,
) -> ExportModuleSpec {
    ExportModuleSpec {
        prefix: prefix.to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            zed_name: zed_name.to_owned(),
            c_symbol: c_symbol.to_owned(),
            kind: ExportKind::C,
            params: Vec::new(),
            ret_c_ty,
            ret_mode,
            failure_atoms: Vec::new(),
            monomorph_args: Vec::new(),
        }],
    }
}

fn direct_spec(prefix: &str, zed_name: &str, ret_c_ty: CTypeId) -> ExportModuleSpec {
    single_fn_spec(
        prefix,
        zed_name,
        zed_name,
        ret_c_ty,
        ExportReturnMode::DirectValue,
    )
}

#[test]
fn c_lib_build_temp_dir_collision_and_io_error_paths() {
    let tmp = TmpDir::new("tmpdir");
    let next_seq = TMP_CLIB_SEQ.load(Ordering::Relaxed);
    let colliding = tmp
        .0
        .join(format!(".zed_clib_tmp_{}_{}", std::process::id(), next_seq));
    fs::create_dir(&colliding).expect("ok");
    let guard = create_temp_build_dir(&tmp.0.join("libprobe.so")).expect("ok");
    assert!(guard.0 != colliding && guard.0.is_dir());
    let _ = fs::remove_dir_all(&colliding);
    drop(guard);
    assert!(create_temp_build_dir(&tmp.0.join("does_not_exist/libbad.so")).is_err());
    assert!(write_all_files(&[(&tmp.0, b"nope")]).is_err());
    fs::create_dir(tmp.0.join("pfx.h")).expect("ok");
    assert!(write_c_lib_build_inputs(&tmp.0, "pfx", "", "", "", b"").is_err());
}

#[test]
fn c_lib_build_missing_fn_arena_symbol_and_prepare_errors() {
    let tmp = TmpDir::new("fn_prep");
    let (interner, module) = minimal_module("real_fn").expect("ok");
    let rc = plan_module_rc(&module).expect("ok");
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let arena_spec = single_fn_spec(
        "ar",
        "real_fn",
        "ar_real_fn",
        t_i64,
        ExportReturnMode::ContiguousDagArena,
    );
    let (_, manifest) = plan_c_exports(&arena, &arena_spec).expect("ok");
    let syms = collect_public_export_symbols(&manifest);
    assert!(syms.iter().any(|s| s.ends_with("_free") && s != "ar_free"));
    let missing_spec = direct_spec("ms", "ghost_fn", t_i64);
    let (_, missing_manifest) = plan_c_exports(&arena, &missing_spec).expect("ok");
    assert!(prepare_c_library_module(&module, &missing_manifest, Some(&interner)).is_err());
    let ms_cfg = CLibraryConfig::new(tmp.0.join("libms.so"));
    assert!(
        build_c_library(
            &module,
            &rc,
            &missing_spec,
            &arena,
            Some(&interner),
            &ms_cfg
        )
        .is_err()
    );
    // Empty prefix triggers `emit_c_lib_sources` -> `map_export_err`.
    let bad_pfx = direct_spec("", "real_fn", t_i64);
    let pfx_cfg = CLibraryConfig::new(tmp.0.join("libpfx.so"));
    assert!(build_c_library(&module, &rc, &bad_pfx, &arena, Some(&interner), &pfx_cfg).is_err());
    let mut bad_zir = module;
    if let Some(fdef) = bad_zir.funcs.get_mut(zed_zir::FuncId(0)) {
        fdef.body = RegionId(99);
    }
    assert!(prepare_c_library_module(&bad_zir, &manifest, Some(&interner)).is_err());
}

#[test]
fn c_lib_build_archive_shared_and_mri_failure_paths() {
    let tmp = TmpDir::new("arch_err");
    let (bad_c, ok_c) = (tmp.0.join("bad.c"), tmp.0.join("ok.c"));
    fs::write(&bad_c, "this is not valid C syntax ;;;\n").expect("ok");
    fs::write(&ok_c, "int ok_stub(void) { return 0; }\n").expect("ok");
    let (miss_o, out_a) = (tmp.0.join("missing.o"), tmp.0.join("libfail.a"));
    assert!(build_static_c_archive(&tmp.0, &miss_o, &bad_c, &ok_c, &miss_o, &out_a).is_err());
    assert!(build_static_c_archive(&tmp.0, &miss_o, &ok_c, &ok_c, &miss_o, &out_a).is_err());
    assert!(build_static_c_archive(&tmp.0, &miss_o, &ok_c, &ok_c, &miss_o, Path::new("")).is_err());
    let (sp_a, qt_o, dq_a) = (
        tmp.0.join("a b.a"),
        tmp.0.join("b'q.o"),
        tmp.0.join("b\"a.a"),
    );
    assert!(build_static_c_archive(&tmp.0, &miss_o, &ok_c, &ok_c, &miss_o, &sp_a).is_err());
    assert!(build_static_c_archive(&tmp.0, &qt_o, &ok_c, &ok_c, &miss_o, &out_a).is_err());
    assert!(build_static_c_archive(&tmp.0, &miss_o, &ok_c, &ok_c, &dq_a, &out_a).is_err());
    assert!(run_tool_checked(Command::new("zed_nonexistent_tool_xyz"), "probe").is_err());
    assert!(audit_shared_library(&tmp.0.join("no_such_lib.so"), &[]).is_err());
    let sh_tmp = TmpDir::new("sh_map");
    fs::create_dir(sh_tmp.0.join("exports.map")).expect("ok");
    let sh_cfg = CLibraryConfig::new(sh_tmp.0.join("libx.so"));
    let syms = ["foo".to_owned()];
    assert!(
        build_shared_c_library(&sh_tmp.0, &miss_o, &ok_c, &ok_c, &miss_o, &syms, &sh_cfg).is_err()
    );
}

fn build_cryptosafe_par_module() -> (Interner, ZirModule) {
    let (mut syms, mut pb, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let (pfid, pbody, _) = pb
        .begin_function(syms.intern("ok_fn"), &[], true, sp)
        .expect("ok");
    pb.set_entry(pfid);
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (ra, _) = pb
        .create_region(RegionKind::ParForkBranch, &[])
        .expect("ok");
    let (_, va) = pb
        .emit_const(ra, ConstVal::Bool(true), b_fact.clone(), sp)
        .expect("ok");
    pb.set_region_results(ra, &[va]).expect("ok");
    let (rb, _) = pb
        .create_region(RegionKind::ParForkBranch, &[])
        .expect("ok");
    let (_, vb) = pb
        .emit_const(rb, ConstVal::Bool(false), b_fact.clone(), sp)
        .expect("ok");
    pb.set_region_results(rb, &[vb]).expect("ok");
    let q = WorkQuantum::constant(200, 200, 0);
    let (_, _) = pb
        .emit_par_fork(
            pbody,
            ParForkEmitSpec {
                join_mode: JoinMode::CancelOnFalse,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[ra, rb],
                branch_quanta: vec![q, q],
                out_facts: &[b_fact],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .expect("ok");
    let (_, rv) = pb
        .emit_const(
            pbody,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ok");
    pb.set_region_results(pbody, &[rv]).expect("ok");
    let mut m = pb.finish();
    m.cryptosafe_funcs.push(pfid);
    (syms, m)
}

#[test]
fn c_lib_build_pipeline_error_propagation_bridge_emit_tmpdir_and_headers() {
    let tmp = TmpDir::new("pipe_err");
    let (interner, module) = minimal_module("ok_fn").expect("ok");
    let rc = plan_module_rc(&module).expect("ok");
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let t_arr = arena.array(t_i64, 4);
    let fails =
        |m: &ZirModule, r: &ModuleRcPlan, s: &ExportModuleSpec, n: &Interner, p: PathBuf| {
            build_c_library(m, r, s, &arena, Some(n), &CLibraryConfig::new(p)).is_err()
        };
    let file_parent = tmp.0.join("not_a_dir");
    fs::write(&file_parent, b"x").expect("ok");
    let ok_spec = direct_spec("ok", "ok_fn", t_i64);
    assert!(fails(
        &module,
        &rc,
        &ok_spec,
        &interner,
        file_parent.join("libx.so")
    ));
    let bad_br = direct_spec("br", "ok_fn", t_arr);
    assert!(fails(
        &module,
        &rc,
        &bad_br,
        &interner,
        tmp.0.join("libbr.so")
    ));
    let (cs_syms, bad_cs_mod) = build_cryptosafe_par_module();
    let bad_cs_rc = plan_module_rc(&bad_cs_mod).expect("ok");
    assert!(fails(
        &bad_cs_mod,
        &bad_cs_rc,
        &ok_spec,
        &cs_syms,
        tmp.0.join("c.so")
    ));
    if Path::new("/proc/self").is_dir() {
        assert!(fails(
            &module,
            &rc,
            &ok_spec,
            &interner,
            PathBuf::from("/proc/self/libro.so")
        ));
    }
    let mut bad_so = CLibraryConfig::new(tmp.0.join("dir_out.so"));
    bad_so.strip = false;
    fs::create_dir(&bad_so.output_path).expect("ok");
    assert!(build_c_library(&module, &rc, &ok_spec, &arena, Some(&interner), &bad_so).is_err());
    let hdr_dir = tmp.0.join("hdr_blocked");
    fs::create_dir_all(hdr_dir.join("ok.h")).expect("ok");
    assert!(fails(
        &module,
        &rc,
        &ok_spec,
        &interner,
        hdr_dir.join("libok_hdr.so")
    ));
}

fn synth_audit_elf(include_loos: bool) -> Vec<u8> {
    let mut obj = WriteObj::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text = obj.section_id(object::write::StandardSection::Text);
    let off = obj.append_section_data(text, &[0xc3], 1);
    let mut push = |name: &[u8], weak, section, kind, size, flags| {
        obj.add_symbol(WriteSymbol {
            name: name.to_vec(),
            value: off,
            size,
            kind,
            scope: SymbolScope::Dynamic,
            weak,
            section,
            flags,
        });
    };
    push(
        b"ok_exp",
        false,
        SymbolSection::Section(text),
        SymbolKind::Text,
        1,
        SymbolFlags::None,
    );
    push(
        b"g_undef",
        false,
        SymbolSection::Undefined,
        SymbolKind::Unknown,
        0,
        SymbolFlags::None,
    );
    push(
        b"w_undef",
        true,
        SymbolSection::Undefined,
        SymbolKind::Unknown,
        0,
        SymbolFlags::None,
    );
    if include_loos {
        let loos = SymbolFlags::Elf {
            st_info: elf::SymbolInfo::new(elf::SymbolBind(elf::STB_LOOS), elf::STT_FUNC),
            st_other: elf::SymbolOther(0),
        };
        push(
            b"os_undef",
            false,
            SymbolSection::Undefined,
            SymbolKind::Text,
            0,
            loos,
        );
    }
    obj.write().expect("ok")
}

#[test]
fn c_lib_build_audit_rejects_rpath_dt_needed_corrupt_dyn_and_handles_other_undef() {
    assert!(audit_shared_library_bytes(b"not-an-elf", &[]).is_err());
    let mut bad_dyn = WriteObj::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let dsec = bad_dyn.add_section(Vec::new(), b".dynamic".to_vec(), SectionKind::Data);
    bad_dyn.append_section_data(dsec, &[1, 2, 3], 1);
    let mut dyn_bytes = bad_dyn.write().expect("ok");
    let shoff = u64::from_le_bytes(dyn_bytes[40..48].try_into().expect("ok")) as usize;
    let shnum = u16::from_le_bytes(dyn_bytes[60..62].try_into().expect("ok")) as usize;
    for i in 1..shnum {
        let ty_off = shoff + i * 64 + 4;
        if u32::from_le_bytes(dyn_bytes[ty_off..ty_off + 4].try_into().expect("ok")) == 1 {
            dyn_bytes[ty_off..ty_off + 4].copy_from_slice(&6u32.to_le_bytes());
        }
    }
    assert!(audit_shared_library_bytes(&dyn_bytes, &[]).is_err());
    assert!(audit_shared_library_bytes(&synth_audit_elf(false), &["ok_exp".to_owned()]).is_ok());
    assert!(audit_shared_library_bytes(&synth_audit_elf(true), &["ok_exp".to_owned()]).is_err());
    let tmp = TmpDir::new("dtneed");
    let (dep_c, dep_so) = (tmp.0.join("dep.c"), tmp.0.join("libw1b_custom_dep.so"));
    fs::write(&dep_c, "int w1b_dep_fn(void) { return 3; }\n").expect("ok");
    let st1 = Command::new("cc")
        .args([
            "-shared",
            "-fPIC",
            "-Wl,-rpath,/tmp",
            "-Wl,-soname,libw1b_custom_dep.so",
        ])
        .arg(&dep_c)
        .arg("-o")
        .arg(&dep_so)
        .status()
        .expect("ok");
    assert!(st1.success() && audit_shared_library(&dep_so, &["w1b_dep_fn".to_owned()]).is_err());
    let (user_c, user_so) = (tmp.0.join("user.c"), tmp.0.join("libw1b_custom_user.so"));
    fs::write(
        &user_c,
        "extern int w1b_dep_fn(void);\nint w1b_u(void) { return w1b_dep_fn(); }\n",
    )
    .expect("ok");
    let st2 = Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,--no-as-needed", "-L"])
        .arg(&tmp.0)
        .arg(&user_c)
        .args(["-lw1b_custom_dep", "-o"])
        .arg(&user_so)
        .status()
        .expect("ok");
    assert!(st2.success());
    assert!(
        audit_shared_library_bytes(&fs::read(&user_so).expect("ok"), &["w1b_u".to_owned()])
            .is_err()
    );
}

#[test]
fn c_lib_build_static_overwrite_comma_dir_bad_cache_and_mri_paths() {
    assert!(mri_safe_path(Path::new("/tmp/ok_dir/libfoo.a")).is_ok());
    for bad in [
        "",
        "/tmp/b\n.a",
        "/tmp/a b.a",
        "/tmp/d\x7f.a",
        "/tmp/q\".a",
        "/tmp/q'.a",
        "/tmp/a,b.a",
    ] {
        assert!(mri_safe_path(Path::new(bad)).is_err());
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        assert!(mri_safe_path(Path::new(std::ffi::OsStr::from_bytes(b"/tmp/bad\xff.a"))).is_err());
    }
    let tmp = TmpDir::new("comma,dir");
    let (interner, module) = minimal_module("comma_fn").expect("ok");
    let rc = plan_module_rc(&module).expect("ok");
    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let spec = direct_spec("cm", "comma_fn", t_i64);
    let so_cfg = CLibraryConfig::new(tmp.0.join("libcm.so"));
    let so_art =
        build_c_library(&module, &rc, &spec, &arena, Some(&interner), &so_cfg).expect("ok");
    assert!(!so_art.is_static && so_art.library_path.exists());
    let comma_a = CLibraryConfig::new(tmp.0.join("libcm.a"));
    assert!(build_c_library(&module, &rc, &spec, &arena, Some(&interner), &comma_a).is_err());
    let ow_tmp = TmpDir::new("static_ow");
    let a_cfg = CLibraryConfig::new(ow_tmp.0.join("libcm.a"));
    let a1 = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &a_cfg).expect("ok");
    let a2 = build_c_library(&module, &rc, &spec, &arena, Some(&interner), &a_cfg).expect("ok");
    assert!(a1.is_static && a2.is_static && a1.abi_hash == a2.abi_hash);
    let blocker = tmp.0.join("cache_blocker");
    fs::write(&blocker, b"x").expect("ok");
    let mut bad_cache_cfg = CLibraryConfig::new(tmp.0.join("libbad_cache.so"));
    bad_cache_cfg.archive.cache_dir = Some(blocker.join("sub"));
    assert!(build_c_library(&module, &rc, &spec, &arena, Some(&interner), &bad_cache_cfg).is_err());
}

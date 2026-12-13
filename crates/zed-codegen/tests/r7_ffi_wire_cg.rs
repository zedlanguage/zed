//! Coverage tests for `zed-codegen` wired `@foreign` SSA lowering and
//! `@export("c")` `.so`/`.a` C-library bridge & build paths (`R7-03a`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CPrim, CTypeArena};
use zed_codegen::ffi_call::lower_ssa::{encode_ffi_desc, plan_foreign_import};
use zed_codegen::ffi_export::c_lib_build::audit_shared_library_bytes;
use zed_codegen::ffi_export::{
    CLibraryConfig, ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
    ExportReturnMode, build_c_library,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::ffi_arena::{DLDataType, DLDevice};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, ZirFfiPrim, ZirForeignImport, ZirType,
    plan_module_rc,
};

static CG_FFI_SEQ: AtomicU64 = AtomicU64::new(0);

type TestRes = Result<(), Box<dyn Error>>;

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_cg_ffi_wire_{tag}_{}_{}",
            std::process::id(),
            CG_FFI_SEQ.fetch_add(1, Ordering::Relaxed)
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

#[test]
fn lower_ssa_plan_and_encode_cover_all_prims_and_error_edges() -> TestRes {
    let all_prims = [
        ZirFfiPrim::Void,
        ZirFfiPrim::Bool,
        ZirFfiPrim::I8,
        ZirFfiPrim::U8,
        ZirFfiPrim::I16,
        ZirFfiPrim::U16,
        ZirFfiPrim::I32,
        ZirFfiPrim::U32,
        ZirFfiPrim::I64,
        ZirFfiPrim::U64,
        ZirFfiPrim::ISize,
        ZirFfiPrim::USize,
        ZirFfiPrim::F32,
        ZirFfiPrim::F64,
        ZirFfiPrim::Ptr,
        ZirFfiPrim::NullablePtr,
        ZirFfiPrim::Handle,
        ZirFfiPrim::NullableHandle,
    ];
    for &p in &all_prims {
        let params = if p == ZirFfiPrim::Void {
            Vec::new()
        } else {
            vec![p]
        };
        let imp = ZirForeignImport {
            func: FuncId(0),
            library: "9 weird/lib@x.so".to_owned(),
            symbol: "sym_x".to_owned(),
            isolated: false,
            commutes_all: true,
            params: params.clone(),
            param_consumes: vec![false; params.len()],
            ret: p,
            ret_must_consume: p == ZirFfiPrim::Handle,
            release_symbol: (p == ZirFfiPrim::NullableHandle).then(|| "rel_h".to_owned()),
            lost_atom: 1,
            signal_atom: 2,
            exit_atom: 3,
            none_atom: 4,
            ret_refinement: None,
        };
        let bytes = encode_ffi_desc(&imp)?;
        assert_eq!(&bytes[..4], b"ZFFI");
        assert_eq!(bytes[4] & 4, 4);
        let plan = plan_foreign_import(&imp)?;
        assert_eq!(plan.abi.params.len(), params.len());
    }

    // Also test non-mustConsume Handle with release_symbol == None + empty library name.
    let imp_none_rel = ZirForeignImport {
        func: FuncId(0),
        library: String::new(),
        symbol: "sym_h".to_owned(),
        isolated: true,
        commutes_all: false,
        params: vec![ZirFfiPrim::Handle],
        param_consumes: vec![true],
        ret: ZirFfiPrim::Handle,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: 1,
        signal_atom: 2,
        exit_atom: 3,
        none_atom: u32::MAX,
        ret_refinement: None,
    };
    assert!(plan_foreign_import(&imp_none_rel).is_err());

    // Error paths: > 255 params and > 65535-byte string.
    let too_many_params = ZirForeignImport {
        params: vec![ZirFfiPrim::I64; 256],
        param_consumes: vec![false; 256],
        ..imp_none_rel.clone()
    };
    assert!(encode_ffi_desc(&too_many_params).is_err());

    let too_long_str = ZirForeignImport {
        library: "a".repeat(70_000),
        ..imp_none_rel
    };
    assert!(encode_ffi_desc(&too_long_str).is_err());
    Ok(())
}

#[test]
fn c_lib_build_and_bridge_cover_all_scalar_types_opts_dlpack_and_errors() -> TestRes {
    let tmp = TmpDir::new("bridge")?;
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let add_fn = |b: &mut ModuleBuilder,
                  interner: &mut Interner,
                  name: &str,
                  params: &[ZirType],
                  ret_val: ConstVal,
                  ret_ty: ZirType|
     -> Result<FuncId, Box<dyn Error>> {
        let specs: Vec<ParamSpec> = params
            .iter()
            .enumerate()
            .map(|(i, t)| ParamSpec {
                name: Some(interner.intern(&format!("p{i}"))),
                fact: EdgeFact::typed(t.clone()),
            })
            .collect();
        let (fid, rid, _) = b.begin_function(interner.intern(name), &specs, true, sp)?;
        let (_, cv) = b.emit_const(rid, ret_val, EdgeFact::typed(ret_ty), sp)?;
        b.set_region_results(rid, &[cv])?;
        Ok(fid)
    };

    let _f_void = add_fn(
        &mut b,
        &mut interner,
        "f_void",
        &[],
        ConstVal::Unit,
        ZirType::Unit,
    )?;
    let _f_bool = add_fn(
        &mut b,
        &mut interner,
        "f_bool",
        &[ZirType::Bool],
        ConstVal::Bool(true),
        ZirType::Bool,
    )?;
    let _f_f32 = add_fn(
        &mut b,
        &mut interner,
        "f_f32",
        &[ZirType::F32],
        ConstVal::F32(zed_num::CanonF32::new(1.5)),
        ZirType::F32,
    )?;
    let _f_u32 = add_fn(
        &mut b,
        &mut interner,
        "f_u32",
        &[ZirType::Int, ZirType::Int],
        ConstVal::Int(Int::from(9)),
        ZirType::Int,
    )?;
    let _f_ptr = add_fn(
        &mut b,
        &mut interner,
        "f_ptr",
        &[ZirType::Int],
        ConstVal::Int(Int::zero()),
        ZirType::Int,
    )?;
    let _f_dl = add_fn(
        &mut b,
        &mut interner,
        "f_dl",
        &[],
        ConstVal::Int(Int::zero()),
        ZirType::Int,
    )?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;

    let mut arena = CTypeArena::new();
    let t_void = arena.prim(CPrim::Void);
    let t_bool = arena.prim(CPrim::Bool);
    let t_f32 = arena.prim(CPrim::F32);
    let t_u32 = arena.prim(CPrim::U32);
    let t_u8 = arena.prim(CPrim::U8);
    let t_ptr = arena.ptr(t_u8, false, true);
    let t_arr = arena.array(t_u32, 4);

    let spec = ExportModuleSpec {
        prefix: "cgcov".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![
            ExportFnSpec {
                zed_name: "f_void".to_owned(),
                c_symbol: "cgcov_f_void".to_owned(),
                kind: ExportKind::C,
                params: Vec::new(),
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "f_bool".to_owned(),
                c_symbol: "cgcov_f_bool".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "b".to_owned(),
                    c_ty: t_bool,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                }],
                ret_c_ty: t_bool,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "f_f32".to_owned(),
                c_symbol: "cgcov_f_f32".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "x".to_owned(),
                    c_ty: t_f32,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                }],
                ret_c_ty: t_f32,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "f_u32".to_owned(),
                c_symbol: "cgcov_f_u32".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "a".to_owned(),
                        c_ty: t_u32,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                    ExportParam {
                        name: "opt_b".to_owned(),
                        c_ty: t_u32,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: true,
                    },
                ],
                ret_c_ty: t_u32,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "f_ptr".to_owned(),
                c_symbol: "cgcov_f_ptr".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "p".to_owned(),
                    c_ty: t_ptr,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                }],
                ret_c_ty: t_ptr,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "f_dl".to_owned(),
                c_symbol: "cgcov_f_dl".to_owned(),
                kind: ExportKind::DlPack,
                params: Vec::new(),
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DlPackReadOnlyTensor {
                    dtype: DLDataType::F32,
                    device: DLDevice::CPU,
                    rank: 2,
                    read_only: true,
                    held_by_param: None,
                },
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
        ],
    };

    // Build `.a` twice (covering overwrite of existing `.a`!) and `.so` once.
    let a_path = tmp.0.join("libcgcov.a");
    let art1 = build_c_library(
        &module,
        &rc,
        &spec,
        &arena,
        Some(&interner),
        &CLibraryConfig::new(&a_path),
    )?;
    assert!(art1.is_static && art1.library_path.is_file());
    let art2 = build_c_library(
        &module,
        &rc,
        &spec,
        &arena,
        Some(&interner),
        &CLibraryConfig::new(&a_path),
    )?;
    assert_eq!(art1.abi_hash, art2.abi_hash);

    let so_path = tmp.0.join("libcgcov.so");
    let so_art = build_c_library(
        &module,
        &rc,
        &spec,
        &arena,
        Some(&interner),
        &CLibraryConfig::new(&so_path),
    )?;
    let so_bytes = fs::read(&so_art.library_path)?;
    assert!(audit_shared_library_bytes(&so_bytes, &so_art.exported_symbols).is_ok());
    assert!(audit_shared_library_bytes(&so_bytes, &["only_wrong_sym".to_owned()]).is_err());
    assert!(audit_shared_library_bytes(b"not-an-elf", &[]).is_err());

    // Audit negative controls: host rpath leak & unexpected non-libc DT_NEEDED.
    let tiny_c = tmp.0.join("tiny_audit.c");
    fs::write(&tiny_c, "int tiny_sym(void) { return 1; }\n")?;
    let rpath_so = tmp.0.join("lib_rpath.so");
    let st_rp = std::process::Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,-rpath,/tmp"])
        .arg(&tiny_c)
        .arg("-o")
        .arg(&rpath_so)
        .status()?;
    assert!(st_rp.success());
    assert!(audit_shared_library_bytes(&fs::read(&rpath_so)?, &["tiny_sym".to_owned()]).is_err());

    let dep_so = tmp.0.join("libdep_custom.so");
    let st_dep = std::process::Command::new("cc")
        .args(["-shared", "-fPIC", "-Wl,-soname,libdep_custom.so"])
        .arg(&tiny_c)
        .arg("-o")
        .arg(&dep_so)
        .status()?;
    assert!(st_dep.success());
    let need_c = tmp.0.join("need_audit.c");
    fs::write(
        &need_c,
        "extern int tiny_sym(void); int call_tiny(void) { return tiny_sym(); }\n",
    )?;
    let need_so = tmp.0.join("lib_need.so");
    let st_nd = std::process::Command::new("cc")
        .args(["-shared", "-fPIC", "-L"])
        .arg(&tmp.0)
        .arg(&need_c)
        .args(["-Wl,--no-as-needed", "-ldep_custom", "-o"])
        .arg(&need_so)
        .status()?;
    assert!(st_nd.success());
    assert!(audit_shared_library_bytes(&fs::read(&need_so)?, &["call_tiny".to_owned()]).is_err());

    // Unwritable target directory exercises `run_tool_checked` failure branch,
    // and file-as-parent exercises `ensure_parent_dir` failure, and dir-as-header
    // exercises `write_all_files` error path.
    let mut bad_out_cfg = CLibraryConfig::new(tmp.0.join("dir_as_file.so"));
    fs::create_dir_all(&bad_out_cfg.output_path)?;
    bad_out_cfg.strip = false;
    assert!(build_c_library(&module, &rc, &spec, &arena, Some(&interner), &bad_out_cfg).is_err());

    let reg_parent = tmp.0.join("not_a_dir");
    fs::write(&reg_parent, b"file")?;
    assert!(
        build_c_library(
            &module,
            &rc,
            &spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(reg_parent.join("libx.so"))
        )
        .is_err()
    );

    let dir_hdr_sub = tmp.0.join("hdr_clash");
    fs::create_dir_all(dir_hdr_sub.join("cgcov.h"))?;
    assert!(
        build_c_library(
            &module,
            &rc,
            &spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(dir_hdr_sub.join("libcgcov.a"))
        )
        .is_err()
    );

    // `link_executable_with_native_libs` negative controls: invalid path, missing lib, bad out dir.
    let mut entry_mod = module.clone();
    entry_mod.entry = Some(_f_void);
    let entry_rc = plan_module_rc(&entry_mod)?;
    let aot_obj = zed_codegen::emit_module_object(
        &entry_mod,
        &entry_rc,
        None,
        Some(&interner),
        &zed_codegen::AotConfig::default(),
    )?;
    let lcfg = zed_codegen::LinkConfig::new(tmp.0.join("linked_neg_bin"));
    assert!(
        zed_codegen::link_executable_with_native_libs(&aot_obj, &lcfg, &[PathBuf::new()]).is_err()
    );
    assert!(
        zed_codegen::link_executable_with_native_libs(
            &aot_obj,
            &lcfg,
            &[tmp.0.join("nonexistent_lib.a")]
        )
        .is_err()
    );
    assert!(
        zed_codegen::link_executable_with_native_libs(
            &aot_obj,
            &zed_codegen::LinkConfig::new(reg_parent.join("bin")),
            &[],
        )
        .is_err()
    );

    let mut bad_prefix = spec.clone();
    bad_prefix.prefix = String::new();
    assert!(
        build_c_library(
            &module,
            &rc,
            &bad_prefix,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libbad0.a"))
        )
        .is_err()
    );

    // Error paths: missing ZIR function, unsupported array param/return, invalid spec.
    let mut missing_fn_spec = spec.clone();
    missing_fn_spec.functions = vec![ExportFnSpec {
        zed_name: "does_not_exist".to_owned(),
        c_symbol: "cgcov_missing".to_owned(),
        kind: ExportKind::C,
        params: Vec::new(),
        ret_c_ty: t_void,
        ret_mode: ExportReturnMode::DirectValue,
        failure_atoms: Vec::new(),
        monomorph_args: Vec::new(),
    }];
    assert!(
        build_c_library(
            &module,
            &rc,
            &missing_fn_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libbad1.a"))
        )
        .is_err()
    );

    let mut bad_param_spec = spec.clone();
    bad_param_spec.functions = vec![ExportFnSpec {
        zed_name: "f_u32".to_owned(),
        c_symbol: "cgcov_badp".to_owned(),
        kind: ExportKind::C,
        params: vec![ExportParam {
            name: "a".to_owned(),
            c_ty: t_arr,
            contract: ExportParamContract::ByValueScalarOrStruct,
            has_default: false,
        }],
        ret_c_ty: t_u32,
        ret_mode: ExportReturnMode::DirectValue,
        failure_atoms: Vec::new(),
        monomorph_args: Vec::new(),
    }];
    assert!(
        build_c_library(
            &module,
            &rc,
            &bad_param_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libbad2.a"))
        )
        .is_err()
    );

    let mut bad_ret_spec = spec;
    bad_ret_spec.functions = vec![ExportFnSpec {
        zed_name: "f_void".to_owned(),
        c_symbol: "cgcov_badr".to_owned(),
        kind: ExportKind::C,
        params: Vec::new(),
        ret_c_ty: t_arr,
        ret_mode: ExportReturnMode::DirectValue,
        failure_atoms: Vec::new(),
        monomorph_args: Vec::new(),
    }];
    assert!(
        build_c_library(
            &module,
            &rc,
            &bad_ret_spec,
            &arena,
            Some(&interner),
            &CLibraryConfig::new(tmp.0.join("libbad3.a"))
        )
        .is_err()
    );
    Ok(())
}

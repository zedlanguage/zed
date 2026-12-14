//! Unit tests for crate-root `eval_i64_jit`, `emit_object`, and DWARF5 writer helpers.

use std::path::Path;

use cranelift_codegen::ir::{InstBuilder, MaybeRelSourceLoc, RelSourceLoc, SourceLoc};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use gimli::SectionId as GimliSection;
use gimli::write::{Address, Writer};
use object::{Object, ObjectSymbol};
use zed_span::{BytePos, SourceMap, Span};
use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

use super::*;

fn sample_graph() -> ZirGraph {
    ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(6),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(7),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::MulI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        }],
    }
}

#[test]
fn jit_compiles_and_executes_native_code() {
    let g = sample_graph();
    assert_eq!(eval_i64_jit(&g, OptLevel::Fast), Ok(42));
    assert_eq!(eval_i64_jit(&g, OptLevel::Speed), Ok(42));

    let arithmetic = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(50),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(10),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::SubI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
                ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(2), NodeId(3)],
                },
            ],
            result: Some(NodeId(4)),
        }],
    };
    assert_eq!(eval_i64_jit(&arithmetic, OptLevel::Fast), Ok(41));

    let unsupported = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::MakeTuple,
                inputs: vec![],
            }],
            result: Some(NodeId(0)),
        }],
    };
    assert_eq!(
        eval_i64_jit(&unsupported, OptLevel::Fast),
        Err(CodegenError::UnsupportedOp(ZirOp::MakeTuple))
    );
    let no_result = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![],
            result: None,
        }],
    };
    assert_eq!(
        eval_i64_jit(&no_result, OptLevel::Fast),
        Err(CodegenError::MissingResult)
    );
    let _linker = LinkerKind::detect();
}

#[test]
fn eval_i64_jit_detects_signed_overflow() {
    for (op, a, b) in [
        (ZirOp::AddI64, i64::MAX, 1),
        (ZirOp::SubI64, i64::MIN, 1),
        (ZirOp::MulI64, i64::MAX, 2),
    ] {
        let g = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(a),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(b),
                        inputs: vec![],
                    },
                    ZirNode {
                        op,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        };
        assert!(
            matches!(
                eval_i64_jit(&g, OptLevel::Fast),
                Err(CodegenError::Runtime(_))
            ),
            "expected overflow error for {op:?}({a}, {b})"
        );
        assert!(
            matches!(
                eval_i64_jit(&g, OptLevel::Speed),
                Err(CodegenError::Runtime(_))
            ),
            "expected Speed overflow error for {op:?}({a}, {b})"
        );
    }
}

#[test]
fn aot_emits_valid_elf_object_with_zed_root_symbol() {
    let bytes = emit_object(&sample_graph(), OptLevel::Fast).unwrap();
    let file = object::File::parse(&*bytes).unwrap();
    let has_root = file
        .symbols()
        .any(|sym| sym.name().is_ok_and(|name| name == "zed_root"));
    assert!(has_root);
}

#[test]
fn dwarf5_writer_and_srcloc_helpers_cover_constant_reloc_and_empty_funcs() {
    let base = SourceLoc::new(10);
    assert_eq!(
        crate::ssa_entry::resolve_mach_srcloc(MaybeRelSourceLoc::abs(SourceLoc::new(4)), base),
        SourceLoc::new(4)
    );
    let rel = RelSourceLoc::from_base_offset(base, SourceLoc::new(15));
    assert_eq!(
        crate::ssa_entry::resolve_mach_srcloc(MaybeRelSourceLoc::rel(rel), base),
        SourceLoc::new(15)
    );

    let mut w = crate::dwarf5::ElfDwarfWriter::new();
    w.write_address(Address::Constant(0x1234), 8).unwrap();
    w.write_offset_at(0, 12, GimliSection::DebugStr, 4).unwrap();
    assert_eq!(w.len(), 8);

    let isa = host_isa_pic(OptLevel::Fast).unwrap();
    let builder = ObjectBuilder::new(isa, "unit_dbg".to_owned(), default_libcall_names()).unwrap();
    let mut obj_mod = ObjectModule::new(builder);
    let sig = obj_mod.make_signature();
    let f_span = obj_mod
        .declare_function("f_span", Linkage::Local, &sig)
        .unwrap();
    let mut ctx = obj_mod.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let blk = fb.create_block();
        fb.switch_to_block(blk);
        fb.seal_block(blk);
        fb.ins().return_(&[]);
        fb.finalize(obj_mod.target_config());
    }
    obj_mod.define_function(f_span, &mut ctx).unwrap();
    let mut product = obj_mod.finish();
    let mut sm = SourceMap::new();
    let fid = sm
        .add_file("u.zed".to_owned(), "a\nb\n".to_owned())
        .unwrap();
    let dbg_funcs = vec![
        crate::ssa_lower::FuncDebugInfo {
            clif_id: f_span,
            name: "f_zero".to_owned(),
            span: Span::synthetic(),
            code_size: 0,
            line_locs: Vec::new(),
        },
        crate::ssa_lower::FuncDebugInfo {
            clif_id: f_span,
            name: "f_empty_locs".to_owned(),
            span: Span::new(fid, BytePos(2), BytePos(3)),
            code_size: 4,
            line_locs: Vec::new(),
        },
        crate::ssa_lower::FuncDebugInfo {
            clif_id: f_span,
            name: "f_span".to_owned(),
            span: Span::new(fid, BytePos(2), BytePos(3)),
            code_size: 4,
            line_locs: vec![
                (3, Span::new(fid, BytePos(2), BytePos(3))),
                (1, Span::new(fid, BytePos(0), BytePos(1))),
                (99, Span::new(fid, BytePos(0), BytePos(1))),
            ],
        },
    ];
    let summary =
        crate::dwarf5::emit_dwarf5_sections(&mut product, &dbg_funcs, Some(&sm), ".", "u").unwrap();
    assert_eq!(summary.functions, 2);
    assert_eq!(summary.line_rows, 4);
    // Verify CU emits `.debug_rnglists` (`DW_AT_ranges`) and DWARF5 file table Entry 1
    // (satisfying GNU binutils `addr2line`, `llvm-symbolizer`, and `eu-addr2line`).
    let obj_bytes = product.emit().unwrap();
    let parsed_obj = object::File::parse(&*obj_bytes).unwrap();
    assert!(
        parsed_obj.section_by_name(".debug_rnglists").is_some(),
        "DWARF5 CU must emit .debug_rnglists for DW_AT_ranges"
    );
    let lines = crate::dwarf5::inspect_dwarf5_lines(&obj_bytes).unwrap();
    assert_eq!(lines.len(), 4);
    assert!(lines.iter().all(|l| l.file == "u.zed"));
    assert_eq!(lines[1].line, 2);
    assert_eq!(lines[2].line, 1);

    // Cover non-dot `comp_dir` branch (`entry_dir = "."`) and empty-ranges branch (`code_size == 0`).
    let mut product_abs = ObjectModule::new(
        ObjectBuilder::new(
            host_isa_pic(OptLevel::Fast).unwrap(),
            "abs_dir",
            default_libcall_names(),
        )
        .unwrap(),
    )
    .finish();
    let empty_summary = crate::dwarf5::emit_dwarf5_sections(
        &mut product_abs,
        &[crate::ssa_lower::FuncDebugInfo {
            clif_id: f_span,
            name: "f_zero".to_owned(),
            span: Span::synthetic(),
            code_size: 0,
            line_locs: vec![],
        }],
        Some(&sm),
        "/tmp/zed_comp_dir",
        "u",
    )
    .unwrap();
    assert_eq!(empty_summary.functions, 0);

    // Cover resolve_reloc_symbol missing symbol & missing section error branches.
    let empty_secs = zed_hash::FastHashMap::default();
    assert!(matches!(
        crate::dwarf5::resolve_reloc_symbol(
            crate::dwarf5::DwarfRelocTarget::Sym(9),
            &[],
            &empty_secs
        ),
        Err(CodegenError::Dwarf(_))
    ));
    assert!(matches!(
        crate::dwarf5::resolve_reloc_symbol(
            crate::dwarf5::DwarfRelocTarget::Section(GimliSection::DebugStr),
            &[],
            &empty_secs
        ),
        Err(CodegenError::Dwarf(_))
    ));

    // Cover LinkerKind::SystemDriver detection and emit_object full op + error paths.
    assert_eq!(LinkerKind::detect_in_paths(None), LinkerKind::SystemDriver);
    assert_eq!(
        LinkerKind::detect_in_paths(Some(std::ffi::OsStr::new("/no/such/zed/bin"))),
        LinkerKind::SystemDriver
    );
    let bool_add_obj = emit_object(
        &ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstBool(true),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(5),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                    ZirNode {
                        op: ZirOp::SubI64,
                        inputs: vec![NodeId(2), NodeId(0)],
                    },
                ],
                result: Some(NodeId(3)),
            }],
        },
        OptLevel::Fast,
    );
    assert!(bool_add_obj.is_ok());
    assert!(matches!(
        emit_object(
            &ZirGraph {
                regions: vec![ZirRegion {
                    nodes: vec![ZirNode {
                        op: ZirOp::MakeTuple,
                        inputs: vec![],
                    }],
                    result: Some(NodeId(0)),
                }],
            },
            OptLevel::Fast
        ),
        Err(CodegenError::UnsupportedOp(ZirOp::MakeTuple))
    ));
    assert!(matches!(
        eval_i64_jit(
            &ZirGraph {
                regions: vec![ZirRegion {
                    nodes: vec![ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(99), NodeId(99)],
                    }],
                    result: Some(NodeId(0)),
                }],
            },
            OptLevel::Fast
        ),
        Err(CodegenError::InvalidZir(_))
    ));

    assert_eq!(
        crate::lld_link::ensure_parent_dir(Path::new("bare_exe_name")),
        Ok(())
    );
    assert_eq!(
        crate::lld_link::safe_cc_path(Path::new("-leading-dash")),
        std::path::PathBuf::from("./-leading-dash")
    );
    assert_eq!(
        crate::lld_link::safe_cc_path(Path::new("plain")),
        std::path::PathBuf::from("plain")
    );
    assert_eq!(
        crate::lld_link::safe_cc_path(Path::new("/tmp/-abs")),
        std::path::PathBuf::from("/tmp/-abs")
    );
    assert_eq!(
        crate::lld_link::temp_parent_dir(Path::new("bare_exe_name")),
        Path::new(".")
    );
    assert_eq!(
        crate::lld_link::temp_parent_dir(Path::new("/tmp/bare_exe_name")),
        Path::new("/tmp")
    );
    let tmp_dir = std::env::temp_dir().join(format!("zed-tmp-obj-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    // Pre-create colliding temp filename to cover `AlreadyExists => continue` retry branch!
    let next_seq = crate::lld_link::TMP_OBJ_SEQ.load(std::sync::atomic::Ordering::Relaxed);
    let collide = tmp_dir.join(format!("zed_link_tmp_{}_{next_seq}.o", std::process::id()));
    std::fs::write(&collide, b"taken").unwrap();
    let g = crate::lld_link::create_temp_object(&tmp_dir.join("out_exe"), b"obj").unwrap();
    assert_ne!(g.0, collide);
    drop(g);
    assert_eq!(
        std::fs::read(&collide).unwrap(),
        b"taken",
        "O_EXCL retry must preserve pre-existing colliding file untouched"
    );
    // Non-existent parent dir covers `Err(err) => return Err(io_err(err))`.
    assert!(matches!(
        crate::lld_link::create_temp_object(&tmp_dir.join("missing/sub/out_exe"), b"obj"),
        Err(CodegenError::Io(_))
    ));
    // Cover stage_archive_crate & install_built_archive error paths directly.
    assert!(
        crate::rt_archive::stage_archive_crate(&tmp_dir, &tmp_dir.join("st"), "a", "b").is_err()
    );
    assert!(
        crate::rt_archive::install_built_archive(
            &tmp_dir.join("no_built.a"),
            &tmp_dir.join("dst"),
            &tmp_dir.join("dst/tmp.a"),
            &tmp_dir.join("dst/final.a"),
        )
        .is_err()
    );
    // Cover dwarf5_read skipping non-Section/non-Text (SymbolKind::Data) relocations in .debug_info.
    let mut ro = object::write::Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let data_sec = ro.add_section(Vec::new(), b".data".to_vec(), object::SectionKind::Data);
    ro.append_section_data(data_sec, &[0u8; 8], 8);
    let data_sym = ro.add_symbol(object::write::Symbol {
        name: b"d_sym".to_vec(),
        value: 0,
        size: 8,
        kind: object::SymbolKind::Data,
        scope: object::SymbolScope::Compilation,
        weak: false,
        section: object::write::SymbolSection::Section(data_sec),
        flags: object::SymbolFlags::None,
    });
    let dbg_sec = ro.add_section(
        Vec::new(),
        b".debug_info".to_vec(),
        object::SectionKind::Debug,
    );
    ro.append_section_data(dbg_sec, &[0u8; 16], 1);
    ro.add_relocation(
        dbg_sec,
        object::write::Relocation {
            offset: 0,
            symbol: data_sym,
            addend: 0,
            flags: object::write::RelocationFlags::Generic {
                kind: object::write::RelocationKind::Absolute,
                encoding: object::write::RelocationEncoding::Generic,
                size: 64,
            },
        },
    )
    .unwrap();
    let _ = inspect_dwarf5_lines(&ro.write().unwrap());
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn proof_fold_covers_f32_const_ops_and_orphan_regions() {
    use zed_intern::Interner;
    use zed_num::CanonF32;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
        plan_module_rc,
    };

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (_, rid, _) = b
        .begin_function(interner.intern("f32_consts"), &[], true, sp)
        .unwrap();
    let (_, a) = b
        .emit_const(rid, ConstVal::F32(CanonF32::new(-4.0)), f32_f.clone(), sp)
        .unwrap();
    let (_, c) = b
        .emit_const(rid, ConstVal::F32(CanonF32::new(2.0)), f32_f.clone(), sp)
        .unwrap();
    let (_, n) = b
        .emit_prim(rid, PrimOp::Neg, &[a], f32_f.clone(), sp)
        .unwrap();
    let (_, ab) = b
        .emit_prim(rid, PrimOp::Abs, &[a], f32_f.clone(), sp)
        .unwrap();
    let (_, add) = b
        .emit_prim(rid, PrimOp::Add, &[n, c], f32_f.clone(), sp)
        .unwrap();
    let (_, sub) = b
        .emit_prim(rid, PrimOp::Sub, &[ab, c], f32_f.clone(), sp)
        .unwrap();
    let (_, mul) = b
        .emit_prim(rid, PrimOp::Mul, &[add, sub], f32_f.clone(), sp)
        .unwrap();
    let (_, div) = b
        .emit_prim(rid, PrimOp::Div, &[mul, c], f32_f.clone(), sp)
        .unwrap();
    let (_, rem) = b
        .emit_prim(rid, PrimOp::Mod, &[mul, c], f32_f.clone(), sp)
        .unwrap();
    let (_, eq) = b
        .emit_prim(rid, PrimOp::Eq, &[add, sub], bool_f.clone(), sp)
        .unwrap();
    let (_, ne) = b
        .emit_prim(rid, PrimOp::Ne, &[add, sub], bool_f.clone(), sp)
        .unwrap();
    let (_, lt) = b
        .emit_prim(rid, PrimOp::Lt, &[sub, add], bool_f.clone(), sp)
        .unwrap();
    let (_, le) = b
        .emit_prim(rid, PrimOp::Le, &[sub, add], bool_f.clone(), sp)
        .unwrap();
    let (_, gt) = b
        .emit_prim(rid, PrimOp::Gt, &[add, sub], bool_f.clone(), sp)
        .unwrap();
    let (_, ge) = b
        .emit_prim(rid, PrimOp::Ge, &[add, sub], bool_f, sp)
        .unwrap();
    let (_, _not_f) = b
        .emit_prim(rid, PrimOp::Not, &[a], EdgeFact::unknown(), sp)
        .unwrap();
    let (_, _pow_f) = b
        .emit_prim(rid, PrimOp::Pow, &[a, c], EdgeFact::unknown(), sp)
        .unwrap();
    let (_, tup) = b
        .emit_prim(
            rid,
            PrimOp::TupleMake,
            &[div, rem, eq, ne, lt, le, gt, ge],
            EdgeFact::unknown(),
            sp,
        )
        .unwrap();
    b.set_region_results(rid, &[tup]).unwrap();

    // Non-contified capturing Lambda receiving tainted indirect-call output covers proof_taint Lambda captures.
    let (_, r_cap, p_cap) = b
        .begin_function(
            interner.intern("cap_taint"),
            &[ParamSpec::new(EdgeFact::unknown())],
            true,
            sp,
        )
        .unwrap();
    let (_, ind_v) = b
        .emit_apply(
            r_cap,
            ApplyTarget::Indirect,
            &[p_cap[0]],
            &[EdgeFact::typed(ZirType::F64)],
            sp,
        )
        .unwrap();
    let (l_cap, l_p) = b
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        )
        .unwrap();
    b.set_region_results(l_cap, &[l_p[0]]).unwrap();
    let (_, clo) = b
        .emit_lambda(r_cap, l_cap, 0, 1, &[ind_v[0]], EdgeFact::unknown(), sp)
        .unwrap();
    b.set_region_results(r_cap, &[clo]).unwrap();

    let m = b.finish();
    let rc = plan_module_rc(&m).unwrap();
    let plan = analyze_module_opts(&m, &rc, true);
    assert!(plan.stats.const_folded >= 10, "{:?}", plan.stats);
    assert_eq!(plan.repr(l_p[0]), ValRepr::BoxedWord);

    // Cover the detached-region sweep in `region_preorder` directly.
    let mut b_orph = ModuleBuilder::new();
    let _ = b_orph.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let m_orph = b_orph.finish();
    assert_eq!(crate::proof_fold::region_preorder(&m_orph).len(), 1);
}

#[test]
fn archive_key_tracks_nested_sources_cargo_lock_and_crate_manifests() {
    use std::fs;
    let dir = std::env::temp_dir().join(format!("zed-arch-key-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("crates/zed-rt/src")).unwrap();
    fs::create_dir_all(dir.join("crates/zed-num/src/float")).unwrap();
    fs::create_dir_all(dir.join("crates/zed-codegen/src")).unwrap();
    fs::write(dir.join("Cargo.lock"), "v1").unwrap();
    fs::write(dir.join("crates/zed-rt/Cargo.toml"), "rt1").unwrap();
    fs::write(dir.join("crates/zed-num/Cargo.toml"), "num1").unwrap();
    fs::write(dir.join("crates/zed-rt/src/lib.rs"), "").unwrap();
    fs::write(dir.join("crates/zed-num/src/lib.rs"), "").unwrap();
    fs::write(dir.join("crates/zed-num/src/float/sub.rs"), "fn a() {}").unwrap();
    for name in crate::rt_archive_src::ARCHIVE_RT_MODULES {
        fs::write(
            dir.join("crates/zed-codegen/src")
                .join(format!("{name}.rs")),
            "",
        )
        .unwrap();
    }
    let k0 = crate::rt_archive::compute_archive_key(&dir, b"rustc 1.0", "toml", "lib").unwrap();
    fs::write(dir.join("crates/zed-num/src/float/sub.rs"), "fn b() {}").unwrap();
    let k1 = crate::rt_archive::compute_archive_key(&dir, b"rustc 1.0", "toml", "lib").unwrap();
    assert_ne!(k0, k1, "nested .rs mutation must invalidate cache key");
    fs::write(dir.join("Cargo.lock"), "v2").unwrap();
    let k2 = crate::rt_archive::compute_archive_key(&dir, b"rustc 1.0", "toml", "lib").unwrap();
    assert_ne!(k1, k2, "Cargo.lock mutation must invalidate cache key");
    fs::write(dir.join("crates/zed-rt/Cargo.toml"), "rt2").unwrap();
    let k3 = crate::rt_archive::compute_archive_key(&dir, b"rustc 1.0", "toml", "lib").unwrap();
    assert_ne!(
        k2, k3,
        "zed-rt Cargo.toml mutation must invalidate cache key"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn lld_link_uses_safe_icf_and_never_unsafe_icf_all() {
    use std::ffi::OsStr;
    let lld_cfg = LinkConfig {
        output_path: std::path::PathBuf::from("out_bin"),
        strip: true,
        linker: LinkerKind::Lld,
        archive: RuntimeArchiveConfig::default(),
    };
    let lld_args = crate::lld_link::build_link_args(
        &lld_cfg,
        Path::new("tmp.o"),
        Path::new("libzed_aot_rt.a"),
    );
    assert!(lld_args.iter().any(|a| a == OsStr::new("-fuse-ld=lld")));
    assert!(lld_args.iter().any(|a| a == OsStr::new("-Wl,--icf=safe")));
    assert!(!lld_args.iter().any(|a| a == OsStr::new("-Wl,--icf=all")));
    assert!(
        lld_args
            .iter()
            .any(|a| a == OsStr::new("-Wl,--gc-sections"))
    );
    assert!(lld_args.iter().any(|a| a == OsStr::new("-Wl,--as-needed")));
    assert!(lld_args.iter().any(|a| a == OsStr::new("-Wl,--strip-all")));
    assert!(
        lld_args
            .iter()
            .any(|a| a == OsStr::new("-Wl,--build-id=none"))
    );

    let sys_cfg = LinkConfig {
        output_path: std::path::PathBuf::from("-dash_out"),
        strip: false,
        linker: LinkerKind::SystemDriver,
        archive: RuntimeArchiveConfig::default(),
    };
    let sys_args = crate::lld_link::build_link_args(
        &sys_cfg,
        Path::new("-tmp.o"),
        Path::new("libzed_aot_rt.a"),
    );
    assert!(!sys_args.iter().any(|a| a == OsStr::new("-fuse-ld=lld")));
    assert!(
        !sys_args
            .iter()
            .any(|a| a.to_string_lossy().contains("--icf"))
    );
    assert!(!sys_args.iter().any(|a| a == OsStr::new("-Wl,--strip-all")));
    assert!(
        !sys_args
            .iter()
            .any(|a| a == OsStr::new("-Wl,--build-id=none"))
    );
    assert!(sys_args.iter().any(|a| a == OsStr::new("./-tmp.o")));
    assert!(sys_args.iter().any(|a| a == OsStr::new("./-dash_out")));
}

#[test]
fn s6_20_proof_fold_missing_metadata_tail_drop_residual_and_peeled_else_restitute_guard() {
    use zed_ds::Id;
    use zed_intern::Interner;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, ModuleBuilder, NodeKind, ParamSpec,
        PrimOp, RcOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    };

    // 1. `proof_fold.rs:341-356`: missing gamma/else slice metadata and OOB region index
    //    must conservatively report `has_calls == true` (never falsely elide stack checks!).
    let make_malformed = |make_kind: fn(RegionId) -> NodeKind| -> (ZirModule, RegionId) {
        let mut intr = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let (fid, root, _) = b.begin_function(intr.intern("f"), &[], true, sp).unwrap();
        b.set_entry(fid);
        let (aux_r, _) = b.create_region(RegionKind::ElseBody, &[]).unwrap();
        let (nid, v) = b
            .emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)
            .unwrap();
        b.set_region_results(root, &[v]).unwrap();
        let mut m = b.finish();
        m.nodes.get_mut(nid).unwrap().kind = make_kind(aux_r);
        (m, root)
    };
    for (label, make_kind) in [
        (
            "missing gamma_branches slice",
            (|_| NodeKind::Gamma {
                branches: IdSpan::new(99, 2),
            }) as fn(RegionId) -> NodeKind,
        ),
        (
            "missing else_arms slice",
            (|aux| NodeKind::ElseHandle {
                body: aux,
                arms: IdSpan::new(99, 1),
                default_arm: None,
            }) as fn(RegionId) -> NodeKind,
        ),
        (
            "OOB child region id",
            (|_| NodeKind::Theta {
                body: RegionId(999),
            }) as fn(RegionId) -> NodeKind,
        ),
    ] {
        let (m, root) = make_malformed(make_kind);
        let order = crate::proof_fold::region_preorder(&m);
        let hc = crate::proof_fold::compute_region_has_calls(&m, &order);
        assert!(
            hc[root.index()],
            "{label} must conservatively default to true"
        );
    }

    // 2. `tail_lower.rs:321`: `find_drop_pos` matches `RcOp::DropResidual { agg, .. }`.
    let v0 = ValueId(0);
    let v1 = ValueId(1);
    let ops = [
        RcOp::Dup(v0),
        RcOp::DropResidual {
            agg: v1,
            remaining_mask: 0b10,
        },
    ];
    assert_eq!(crate::tail_lower::find_drop_pos(&ops, v1), Some(1));
    assert_eq!(crate::tail_lower::find_drop_pos(&ops, v0), None);

    // 3. `match_plan.rs:171-172`: peeled `else`-region `region_has_restitute` guard
    //    blocks switch collapse when either `brs[0]` or `brs[1]` inside the peeled
    //    `else` region contains `RcOp::Restitute`, while the identical clean chain collapses.
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(zed_num::Int::from(0), zed_num::Int::from(10)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b
        .begin_function(
            interner.intern("peel_sw"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .unwrap();
    b.set_entry(fid);
    let (_, k0) = b
        .emit_const(
            root,
            ConstVal::Int(zed_num::Int::from(0)),
            int_f.clone(),
            sp,
        )
        .unwrap();
    let (_, p0) = b
        .emit_prim(root, PrimOp::Eq, &[ps[0], k0], bool_f.clone(), sp)
        .unwrap();
    let (then0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, r0) = b
        .emit_const(
            then0,
            ConstVal::Int(zed_num::Int::from(1)),
            int_f.clone(),
            sp,
        )
        .unwrap();
    b.set_region_results(then0, &[r0]).unwrap();
    let (else0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, k1) = b
        .emit_const(
            else0,
            ConstVal::Int(zed_num::Int::from(1)),
            int_f.clone(),
            sp,
        )
        .unwrap();
    let (_, p1) = b
        .emit_prim(else0, PrimOp::Eq, &[ps[0], k1], bool_f, sp)
        .unwrap();
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, r_def) = b
        .emit_const(br0, ConstVal::Int(zed_num::Int::from(3)), int_f.clone(), sp)
        .unwrap();
    b.set_region_results(br0, &[r_def]).unwrap();
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, r1) = b
        .emit_const(br1, ConstVal::Int(zed_num::Int::from(2)), int_f.clone(), sp)
        .unwrap();
    b.set_region_results(br1, &[r1]).unwrap();
    let (_, g1) = b
        .emit_gamma(
            else0,
            p1,
            &[],
            &[br0, br1],
            std::slice::from_ref(&int_f),
            sp,
        )
        .unwrap();
    b.set_region_results(else0, &[g1[0]]).unwrap();
    let (_, g0) = b
        .emit_gamma(root, p0, &[], &[else0, then0], &[int_f], sp)
        .unwrap();
    b.set_region_results(root, &[g0[0]]).unwrap();
    let m_clean = b.finish();
    let rc_clean = zed_zir::plan_module_rc(&m_clean).unwrap();
    let opt_clean = analyze_module_opts(&m_clean, &rc_clean, true);
    assert_eq!(
        analyze_module_switch_plans(&m_clean, &rc_clean, &opt_clean),
        vec![SwitchPlanSummary {
            arm_count: 2,
            key_count: 2
        }],
        "clean 2-arm chain must collapse into a 2-arm SwitchPlan"
    );

    for (branch_idx, rid) in [(0usize, br0), (1usize, br1)] {
        let mut rc_rest = rc_clean.clone();
        rc_rest
            .regions
            .get_mut(rid)
            .unwrap()
            .entry_ops
            .push(RcOp::Restitute {
                value: ps[0],
                source_node: NodeId(0),
                tag: oob,
            });
        assert!(
            analyze_module_switch_plans(&m_clean, &rc_rest, &opt_clean).is_empty(),
            "peeled else-region branch {branch_idx} with restitution must block switch collapse"
        );
    }
}

#[test]
fn s6_20_bad_scalar_prim_arity_returns_backend_error() {
    use zed_intern::Interner;
    use zed_zir::{EdgeFact, IdSpan, ModuleBuilder, ParamSpec, PrimOp, plan_module_rc};

    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b
        .begin_function(
            interner.intern("bad_add_arity"),
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
            ],
            true,
            sp,
        )
        .unwrap();
    b.set_entry(fid);
    let (add_nid, out) = b
        .emit_prim(root, PrimOp::Add, &[ps[0], ps[1]], unk, sp)
        .unwrap();
    b.set_region_results(root, &[out]).unwrap();
    let mut m = b.finish();
    let rc = plan_module_rc(&m).unwrap();
    let opt = analyze_module_opts(&m, &rc, false);
    // Mutate PrimOp::Add to 3 inputs after RC planning so lowering directly hits
    // `ssa_prim.rs:301` (`Err(CodegenError::Backend("invalid arity 3 for primitive Add"))`).
    let start = m.value_pool.len() as u32;
    m.value_pool.extend_from_slice(&ps);
    m.nodes.get_mut(add_nid).unwrap().inputs = IdSpan::new(start, 3);

    let isa = host_isa(OptLevel::Fast).unwrap();
    let obj_builder = ObjectBuilder::new(isa, "bad_arity_test", default_libcall_names()).unwrap();
    let mut obj = ObjectModule::new(obj_builder);
    let rt = crate::rt_symbols::declare_rt_symbols(&mut obj).unwrap();
    let err = crate::ssa_lower::lower_module(&m, &rc, &opt, &mut obj, rt, atoms, 0)
        .expect_err("3-arg PrimOp::Add must fail lowering with Backend error");
    assert!(
        matches!(err, CodegenError::Backend(ref msg) if msg.contains("invalid arity 3") && msg.contains("Add")),
        "unexpected error: {err:?}"
    );
}

#[test]
fn ssa_lower_propagates_lambda_and_par_bool_lowering_errors() {
    use zed_intern::Interner;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
    };

    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();

    let mut b_lam = ModuleBuilder::new();
    let (_, r_lam, _) = b_lam
        .begin_function(interner.intern("bad_lam"), &[], true, sp)
        .unwrap();
    let (lbody, lps) = b_lam
        .create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])
        .unwrap();
    let (_, bad_lam_op) = b_lam
        .emit_prim(
            lbody,
            PrimOp::BoxAllocZeroed,
            &[lps[0], lps[0]],
            unk.clone(),
            sp,
        )
        .unwrap();
    b_lam.set_region_results(lbody, &[bad_lam_op]).unwrap();
    let (_, lam_v) = b_lam
        .emit_lambda(r_lam, lbody, 1, 1, &[], unk.clone(), sp)
        .unwrap();
    b_lam.set_region_results(r_lam, &[lam_v]).unwrap();
    let m_lam = b_lam.finish();
    let rc_lam = plan_module_rc(&m_lam).unwrap();
    let opt_lam = analyze_module_opts(&m_lam, &rc_lam, false);
    let isa = host_isa(OptLevel::Fast).unwrap();
    let ob = ObjectBuilder::new(isa, "bad_lam_test", default_libcall_names()).unwrap();
    let mut obj = ObjectModule::new(ob);
    let rt = crate::rt_symbols::declare_rt_symbols(&mut obj).unwrap();
    let err_lam = crate::ssa_lower::lower_module(&m_lam, &rc_lam, &opt_lam, &mut obj, rt, atoms, 0)
        .expect_err("invalid BoxAllocZeroed inside lambda must fail lowering");
    assert!(
        matches!(err_lam, CodegenError::Backend(ref msg) if msg.contains("BoxAllocZeroed")),
        "unexpected lambda error: {err_lam:?}"
    );

    let mut b_pb = ModuleBuilder::new();
    let (_, r_pb, _) = b_pb
        .begin_function(interner.intern("bad_pb"), &[], true, sp)
        .unwrap();
    let (pb0, _) = b_pb.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
    let (_, c0) = b_pb
        .emit_const(
            pb0,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    let (_, bad_pb_op) = b_pb
        .emit_prim(pb0, PrimOp::BoxAllocZeroed, &[c0, c0], unk.clone(), sp)
        .unwrap();
    b_pb.set_region_results(pb0, &[bad_pb_op]).unwrap();
    let (pb1, _) = b_pb.create_region(RegionKind::ParBoolBranch, &[]).unwrap();
    let (_, c1) = b_pb
        .emit_const(
            pb1,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    b_pb.set_region_results(pb1, &[c1]).unwrap();
    let (_, pb_out) = b_pb
        .emit_par_bool(
            r_pb,
            zed_zir::ParBoolOp::And,
            false,
            &[],
            &[pb0, pb1],
            unk,
            sp,
        )
        .unwrap();
    b_pb.set_region_results(r_pb, &[pb_out]).unwrap();
    let m_pb = b_pb.finish();
    let rc_pb = plan_module_rc(&m_pb).unwrap();
    let opt_pb = analyze_module_opts(&m_pb, &rc_pb, false);
    let isa2 = host_isa(OptLevel::Fast).unwrap();
    let ob2 = ObjectBuilder::new(isa2, "bad_pb_test", default_libcall_names()).unwrap();
    let mut obj2 = ObjectModule::new(ob2);
    let rt2 = crate::rt_symbols::declare_rt_symbols(&mut obj2).unwrap();
    let err_pb = crate::ssa_lower::lower_module(&m_pb, &rc_pb, &opt_pb, &mut obj2, rt2, atoms, 0)
        .expect_err("invalid BoxAllocZeroed inside ParBool thunk must fail lowering");
    assert!(
        matches!(err_pb, CodegenError::Backend(ref msg) if msg.contains("BoxAllocZeroed")),
        "unexpected par_bool error: {err_pb:?}"
    );

    // Exercise `finalize_vec_backends` error propagation at `ssa_lower.rs:309`:
    // `strict_share = false` lets `ShareLowerIndex::build` succeed, while passing
    // `backends: Some(&bundle)` forces `finalize_vec_backends` to reject invalid ZIR.
    let mut m_bad_entry = ModuleBuilder::new().finish();
    m_bad_entry.entry = Some(zed_zir::FuncId(999));
    let rc_empty = zed_zir::ModuleRcPlan::default();
    let opt_empty = analyze_module_opts(&m_bad_entry, &rc_empty, false);
    let isa3 = host_isa(OptLevel::Fast).unwrap();
    let ob3 = ObjectBuilder::new(isa3, "bad_vec_fin_test", default_libcall_names()).unwrap();
    let mut obj3 = ObjectModule::new(ob3);
    let rt3 = crate::rt_symbols::declare_rt_symbols(&mut obj3).unwrap();
    let bundle = crate::ssa_vec_backends::BackendKernelBundle::default();
    let opts3 = crate::ssa_lower_frame::LowerOpts {
        strict_share: false,
        backends: Some(&bundle),
        ..crate::ssa_lower_frame::LowerOpts::default()
    };
    assert!(matches!(
        crate::ssa_lower::lower_module_inner(
            &m_bad_entry,
            &rc_empty,
            &opt_empty,
            &mut obj3,
            rt3,
            atoms,
            opts3,
        ),
        Err(CodegenError::Backend(_))
    ));
}

#[test]
fn is_single_boxed_word_return_accepts_boxed_or_niched_with_trailing_unit_tokens() {
    use crate::abi_map::ValRepr;
    use crate::tail_lower::is_single_boxed_word_return;

    assert!(is_single_boxed_word_return(&[ValRepr::BoxedWord]));
    assert!(is_single_boxed_word_return(&[
        ValRepr::BoxedWord,
        ValRepr::UnboxedUnit,
        ValRepr::UnboxedUnit,
    ]));
    assert!(is_single_boxed_word_return(&[ValRepr::NichedPtr(7)]));
    assert!(is_single_boxed_word_return(&[
        ValRepr::NichedPtr(7),
        ValRepr::UnboxedUnit,
    ]));
    assert!(!is_single_boxed_word_return(&[]));
    assert!(!is_single_boxed_word_return(&[ValRepr::UnboxedI64]));
    assert!(!is_single_boxed_word_return(&[
        ValRepr::BoxedWord,
        ValRepr::BoxedWord,
    ]));
    assert!(!is_single_boxed_word_return(&[
        ValRepr::NichedPtr(7),
        ValRepr::UnboxedUnit,
        ValRepr::UnboxedI64,
    ]));
}

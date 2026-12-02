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
    assert_eq!(summary.line_rows, 3);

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
    drop(g);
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
    for f in [
        "rt_shims.rs",
        "rt_atoms.rs",
        "rt_arith.rs",
        "rt_cmp.rs",
        "rt_coll.rs",
        "rt_coll_seq.rs",
        "rt_coll_map.rs",
        "rt_restitute.rs",
        "rt_join_seq.rs",
        "rt_join_seq_ops.rs",
        "rt_join_scan.rs",
        "rt_join_scan_par.rs",
        "rt_join_ops.rs",
        "rt_join_nway.rs",
    ] {
        fs::write(dir.join("crates/zed-codegen/src").join(f), "").unwrap();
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

//! Wave 2 upper-crate coverage closure suite for `zed-codegen`.
//!
//! Covers remaining branches across `rt_symbols.rs`, `linalg/emit.rs`,
//! `linalg/lower_bridge.rs`, `rt_linalg.rs`, `rt_linalg_buf.rs`,
//! `rt_type_test_ops.rs`, `rt_remap_nested.rs`, `ssa_gen.rs`, `rt_archive.rs`,
//! `obj_emit.rs`, `ssa_rt_compile.rs`, `tail_lower.rs`, `join_ops.rs`, and
//! `str_ops.rs` without editing any production `.rs` file.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use cranelift_codegen::ir::{AbiParam, types};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use zed_codegen::linalg::{
    BatchedMatDesc, DenseMatDesc, LinalgKernelOp, LinalgKernelPlan, ScalarElemType, StructuredKind,
    VecDesc, compile_linalg_kernel_jit, dump_linalg_kernel_clif, emit_linalg_bundle_object,
    emit_linalg_kernel_object,
};
use zed_codegen::rt_symbols::declare_rt_symbols;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, BackendKernelBundle, BodyBinOp, BodyInst,
    ExitReclaimPolicy, FuelLimits, JitConfig, JitModule, LoopBodyKind, LoopBodyProgram, OptLevel,
    RuntimeArchiveConfig, archive_cache_key, check_standalone_elf,
    compile_wavefront_hyperplane_jit, compute_loop_body_digest, decode_port_caps,
    derive_share_roots, emit_module_object, emit_module_object_with_backends,
    emit_module_object_with_exit_reclaim, emit_module_object_with_fuel,
    emit_module_object_with_fuel_and_exit_reclaim, emit_module_object_with_share_roots,
    emit_wavefront_hyperplane_object, encode_port_caps, ensure_runtime_archive,
    exec_frame_plan_via_cabi, exec_wavefront_hyperplane_jit, find_disallowed_symbols,
    inspect_elf_summary, list_elf_symbols, retention_to_abi_tag_cap,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_rt::{HyperplaneSchedule, OwnedWord, PortCaps, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, FrameVarWindowSpec,
    FrameWindowPlan, IntInterval, LayoutDim, LayoutSwizzle, LineageTransform, ModuleBuilder,
    NodeRemapInfo, OwnershipMode, ParamSpec, PrimOp, RegionKind, RemapMoveKind, SwizzleSpec,
    ThetaRetentionSpec, ThetaStepCountSpec, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirClassesMode, ZirEdgeInvertibility, ZirInjectivityCert, ZirLayout, ZirLinalgOp, ZirLinalgTag,
    ZirRemapOp, ZirStructuredKind, ZirType, ZirWitnessDetail, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_w2_cg_{tag}_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn any_f() -> EdgeFact {
    EdgeFact::unknown()
}

fn p_unk() -> ParamSpec {
    ParamSpec::new(EdgeFact::unknown())
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn f32_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn id_cert() -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([2u8; 32]),
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    }
}

fn ow_scalar(w: Word) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(OwnedWord::from_scalar(w)?)
}

fn alloc_vec_f64(ctx: &mut RtContext, xs: &[f64]) -> Result<OwnedWord, Box<dyn Error>> {
    let items: Vec<OwnedWord> = xs.iter().map(|&v| OwnedWord::f64(v)).collect();
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = ctx.heap.alloc_pvec_owned(&refs)?;
    for it in items {
        ctx.heap.release(it)?;
    }
    Ok(out)
}

fn alloc_mat_f64(ctx: &mut RtContext, rows: &[&[f64]]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut row_vals = Vec::with_capacity(rows.len());
    for r in rows {
        match alloc_vec_f64(ctx, r) {
            Ok(rv) => row_vals.push(rv),
            Err(err) => {
                for prev in row_vals {
                    let _ = ctx.heap.release(prev);
                }
                return Err(err);
            }
        }
    }
    let refs: Vec<&OwnedWord> = row_vals.iter().collect();
    let out = ctx.heap.alloc_pvec_owned(&refs);
    for rv in row_vals {
        let _ = ctx.heap.release(rv);
    }
    Ok(out?)
}

fn alloc_batch_f64(ctx: &mut RtContext, mats: &[&[&[f64]]]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut mat_vals = Vec::with_capacity(mats.len());
    for m in mats {
        match alloc_mat_f64(ctx, m) {
            Ok(mv) => mat_vals.push(mv),
            Err(err) => {
                for prev in mat_vals {
                    let _ = ctx.heap.release(prev);
                }
                return Err(err);
            }
        }
    }
    let refs: Vec<&OwnedWord> = mat_vals.iter().collect();
    let out = ctx.heap.alloc_pvec_owned(&refs);
    for mv in mat_vals {
        let _ = ctx.heap.release(mv);
    }
    Ok(out?)
}

fn release_all(ctx: &mut RtContext, vals: Vec<OwnedWord>) -> TestRes {
    for v in vals {
        ctx.heap.release(v)?;
    }
    Ok(())
}

// =========================================================================
// 1. `rt_symbols.rs`: trigger all 16 `?` error propagation arms
// =========================================================================

#[test]
fn rt_symbols_covers_all_16_declaration_error_arms() -> TestRes {
    let first_syms = [
        "zed_rt_inc_rc",
        "zed_rt_port_stdout_write",
        "zed_jit_pvec_push_owned",
        "zed_jit_seq_make_owned",
        "zed_rt_keypath_show",
        "zed_jit_str_from_codepoint_owned",
        "zed_rt_par_fold_seq_canonical",
        "zed_rt_pmu_open",
        "zed_rt_reactive_lut_index",
        "zed_rt_dbsp_apply",
        "zed_rt_memo_scope_exit",
        "zed_rt_rpc_frame_encode",
        "zed_rt_resource_acquire",
        "zed_rt_frame_ring_new",
        "zed_rt_compile_bind",
        "zed_rt_user_grammar_parse",
        "zed_rt_persist_store_op",
        "zed_jit_linalg_dyn_f64",
    ];
    let mut flag_builder = settings::builder();
    flag_builder.set("opt_level", "none")?;
    let flags = settings::Flags::new(flag_builder);
    for sym in first_syms {
        let isa_builder = cranelift_native::builder().map_err(|e| format!("native isa: {e}"))?;
        let isa = isa_builder.finish(flags.clone())?;
        let builder = JITBuilder::with_isa(isa, default_libcall_names());
        let mut jit = JITModule::new(builder);
        let mut bad_sig = jit.make_signature();
        for _ in 0..15 {
            bad_sig.params.push(AbiParam::new(types::I8));
        }
        let _ = jit.declare_function(sym, Linkage::Import, &bad_sig)?;
        let res = declare_rt_symbols(&mut jit);
        assert!(res.is_err(), "expected incompatible decl error on {sym}");
    }
    Ok(())
}

// =========================================================================
// 2. `linalg/emit.rs` + `linalg/lower_bridge.rs`: AOT object + all ops + errors
// =========================================================================

#[test]
fn linalg_emit_and_lower_bridge_cover_aot_swizzle_owned_drops_and_errors() -> TestRes {
    // 2a. `linalg/emit.rs` error paths & all op variants via JIT/AOT/CLIF dump.
    assert!(emit_linalg_bundle_object(&[], OptLevel::Fast).is_err());
    let p_solve = LinalgKernelPlan::new("w2_dyn_solve", LinalgKernelOp::DynSolve)?;
    let p_solve_dup = LinalgKernelPlan::new("w2_dyn_solve", LinalgKernelOp::DynSolve)?;
    assert!(emit_linalg_bundle_object(&[p_solve.clone(), p_solve_dup], OptLevel::Fast).is_err());

    let compiled_k = compile_linalg_kernel_jit(&p_solve, OptLevel::Fast)?;
    assert_eq!(compiled_k.symbol(), "w2_dyn_solve");
    assert_eq!(compiled_k.plan().symbol, "w2_dyn_solve");
    assert!(!compiled_k.entry_ptr().is_null());

    let clif_solve = dump_linalg_kernel_clif(&p_solve)?;
    assert!(clif_solve.contains("w2_dyn_solve"));
    let obj_solve = emit_linalg_kernel_object(&p_solve, OptLevel::Fast)?;
    assert!(!obj_solve.is_empty());

    let m22 = DenseMatDesc::row_major(2, 2, ScalarElemType::F64);
    let bm22 = BatchedMatDesc::contiguous(2, m22)?;
    let v2 = VecDesc::contiguous(2, ScalarElemType::F64);
    let extra_plans = [
        LinalgKernelPlan::new(
            "w2_gemm",
            LinalgKernelOp::Gemm {
                a: m22,
                b: m22,
                c: m22,
            },
        )?,
        LinalgKernelPlan::new(
            "w2_bgemm",
            LinalgKernelOp::BatchedGemm {
                a: bm22,
                b: bm22,
                c: bm22,
            },
        )?,
        LinalgKernelPlan::new(
            "w2_gemv",
            LinalgKernelOp::Gemv {
                a: m22,
                x: v2,
                y: v2,
            },
        )?,
        LinalgKernelPlan::new("w2_dot", LinalgKernelOp::Dot { u: v2, v: v2 })?,
        LinalgKernelPlan::new(
            "w2_outer",
            LinalgKernelOp::Outer {
                u: v2,
                v: v2,
                out: m22,
            },
        )?,
        LinalgKernelPlan::new(
            "w2_smm",
            LinalgKernelOp::StructuredMatmul {
                kind: StructuredKind::Diagonal,
                a: m22,
                b: m22,
                c: m22,
            },
        )?,
        LinalgKernelPlan::new(
            "w2_smv",
            LinalgKernelOp::StructuredMatvec {
                kind: StructuredKind::Symmetric,
                a: m22,
                x: v2,
                y: v2,
            },
        )?,
        LinalgKernelPlan::new("w2_dgemm", LinalgKernelOp::DynGemm)?,
        LinalgKernelPlan::new("w2_dbgemm", LinalgKernelOp::DynBatchedGemm)?,
        LinalgKernelPlan::new("w2_dgemv", LinalgKernelOp::DynGemv)?,
        LinalgKernelPlan::new("w2_ddot", LinalgKernelOp::DynDot)?,
        LinalgKernelPlan::new("w2_douter", LinalgKernelOp::DynOuter)?,
        LinalgKernelPlan::new(
            "w2_dsmm",
            LinalgKernelOp::DynStructuredMatmul {
                kind: StructuredKind::UpperTriangular,
            },
        )?,
        LinalgKernelPlan::new(
            "w2_dsmv",
            LinalgKernelOp::DynStructuredMatvec {
                kind: StructuredKind::LowerTriangular,
            },
        )?,
        LinalgKernelPlan::new("w2_c3", LinalgKernelOp::Cross3)?,
        LinalgKernelPlan::new("w2_c7", LinalgKernelOp::Cross7)?,
    ];
    let bundle_obj = emit_linalg_bundle_object(&extra_plans, OptLevel::Fast)?;
    assert!(!bundle_obj.is_empty());

    // 2b. `linalg/lower_bridge.rs`: AOT ObjectModule (with & without DWARF => ObjectModule + UnwindObjectModule)
    //     + LinearStrideStep (swizzle=None) + ExactAffineXor (swizzle=Some) + all dyn ops
    //     + arity mismatch fallback + fueled fallback + owned-param drop!
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let dim_atom = interner.intern("dimensionMismatch");
    let sing_atom = interner.intern("singularMatrix");
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(1, 0, 1, 4)?)?;

    let mut b = ModuleBuilder::new();
    let p2 = [p_unk(), p_unk()];
    let p1 = [p_unk()];

    let mut add_la_fn =
        |name: &str, arity: usize, op: ZirLinalgOp| -> Result<zed_zir::FuncId, Box<dyn Error>> {
            let sym = interner.intern(name);
            let ps = if arity == 1 { &p1[..] } else { &p2[..] };
            let (fid, r, _pv) = b.begin_function(sym, ps, true, sp)?;
            let (_, z) = b.emit_const(r, ConstVal::Unit, any_f(), sp)?;
            b.set_region_results(r, &[z])?;
            b.record_linalg_tag(ZirLinalgTag {
                func: fid,
                op,
                layout: None,
                dim_mismatch_atom: dim_atom,
                singular_atom: sing_atom,
            });
            Ok(fid)
        };

    let f_tiled_plain = add_la_fn(
        "la_tiled_plain",
        2,
        ZirLinalgOp::MatmulDense {
            m: Some(2),
            k: Some(2),
            n: Some(2),
            swizzle: None,
        },
    )?;
    let _f_tiled_sw = add_la_fn(
        "la_tiled_sw",
        2,
        ZirLinalgOp::MatmulDense {
            m: Some(2),
            k: Some(2),
            n: Some(2),
            swizzle: Some(sw),
        },
    )?;
    let _f_dgemm = add_la_fn(
        "la_dgemm",
        2,
        ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
    )?;
    let _f_dbgemm = add_la_fn(
        "la_dbgemm",
        2,
        ZirLinalgOp::MatmulBatched {
            batch: None,
            m: None,
            k: None,
            n: None,
        },
    )?;
    let _f_smm_d = add_la_fn(
        "la_smm_d",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Diagonal,
            n: None,
            rhs_cols: None,
        },
    )?;
    let _f_smm_u = add_la_fn(
        "la_smm_u",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::UpperTriangular,
            n: None,
            rhs_cols: None,
        },
    )?;
    let _f_smm_l = add_la_fn(
        "la_smm_l",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::LowerTriangular,
            n: None,
            rhs_cols: None,
        },
    )?;
    let _f_smm_s = add_la_fn(
        "la_smm_s",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Symmetric,
            n: None,
            rhs_cols: None,
        },
    )?;
    let _f_gemv = add_la_fn("la_gemv", 2, ZirLinalgOp::MatvecDense { m: None, k: None })?;
    let _f_smv_d = add_la_fn(
        "la_smv_d",
        2,
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::Diagonal,
            n: None,
        },
    )?;
    let _f_smv_s = add_la_fn(
        "la_smv_s",
        2,
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::Symmetric,
            n: None,
        },
    )?;
    let _f_dot = add_la_fn("la_dot", 2, ZirLinalgOp::Dot { k: None })?;
    let _f_outer = add_la_fn("la_outer", 2, ZirLinalgOp::Outer { m: None, n: None })?;
    let _f_c3 = add_la_fn("la_c3", 2, ZirLinalgOp::Cross3)?;
    let _f_c7 = add_la_fn("la_c7", 2, ZirLinalgOp::Cross7)?;
    let _f_solve = add_la_fn("la_solve", 2, ZirLinalgOp::Solve)?;
    let _f_inv = add_la_fn("la_inv", 1, ZirLinalgOp::Inv)?;
    // Arity mismatch on Inv (2 params instead of 1) -> hits `Ok(false)` line 346!
    let _f_bad_arity = add_la_fn("la_inv_bad_arity", 2, ZirLinalgOp::Inv)?;
    // Function whose params are Owned (returned verbatim -> Perceus infers Owned param!)
    let (f_owned_la, r_ol, pv_ol) =
        b.begin_function(interner.intern("la_owned_drop"), &p2, true, sp)?;
    b.set_region_results(r_ol, &[pv_ol[0]])?;
    b.record_linalg_tag(ZirLinalgTag {
        func: f_owned_la,
        op: ZirLinalgOp::Dot { k: None },
        layout: None,
        dim_mismatch_atom: dim_atom,
        singular_atom: sing_atom,
    });
    let (f_entry, r_e, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, z_e) = b.emit_const(r_e, ConstVal::Int(0.into()), int_f(), sp)?;
    b.set_region_results(r_e, &[z_e])?;
    b.set_entry(f_entry);
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    assert_eq!(
        rc.func_param_modes
            .get(f_owned_la)
            .and_then(|v| v.first())
            .copied(),
        Some(OwnershipMode::Owned)
    );

    let aot_no_dbg = emit_module_object(
        &module,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!aot_no_dbg.bytes.is_empty());

    let aot_with_dbg = emit_module_object(
        &module,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            emit_dwarf: true,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!aot_with_dbg.bytes.is_empty());

    // Fueled linalg function -> hits `fuel_worker.is_some()` line 324 `Ok(false)`!
    let mut fuel = FuelLimits::new();
    fuel.insert(f_tiled_plain, 100);
    let aot_fueled = emit_module_object_with_fuel(
        &module,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
        &fuel,
    )?;
    assert!(!aot_fueled.bytes.is_empty());

    // 2c. Overflow error arms in `compile_tiled_kernel` (lines 61, 69, 74, 89)!
    let overflow_cases = [
        (usize::MAX, 2usize, 2usize),
        (1, usize::MAX, 2),
        ((usize::MAX / 2) + 1, 1, 2),
        (1, (i64::MAX as usize / 8) + 1, 1),
    ];
    for (idx, (m, k, n)) in overflow_cases.into_iter().enumerate() {
        let mut bo = ModuleBuilder::new();
        let (fo, ro, _) =
            bo.begin_function(interner.intern(&format!("la_ov_{idx}")), &p2, true, sp)?;
        let (_, zo) = bo.emit_const(ro, ConstVal::Unit, any_f(), sp)?;
        bo.set_region_results(ro, &[zo])?;
        bo.record_linalg_tag(ZirLinalgTag {
            func: fo,
            op: ZirLinalgOp::MatmulDense {
                m: Some(m),
                k: Some(k),
                n: Some(n),
                swizzle: None,
            },
            layout: None,
            dim_mismatch_atom: dim_atom,
            singular_atom: sing_atom,
        });
        bo.set_entry(fo);
        let mo = bo.finish();
        let rco = plan_module_rc(&mo)?;
        let res_jit = JitModule::compile(&mo, &rco, JitConfig::default());
        assert!(res_jit.is_err(), "overflow case {idx} should fail");
        let res_aot = emit_module_object(
            &mo,
            &rco,
            None,
            None,
            &AotConfig {
                emit_dwarf: false,
                emit_main: false,
                ..AotConfig::default()
            },
        );
        assert!(res_aot.is_err(), "AOT overflow case {idx} should fail");
    }
    Ok(())
}

// =========================================================================
// 3. `rt_linalg.rs` + `rt_linalg_buf.rs`: all error paths, edge shapes, OOM
// =========================================================================

#[test]
fn rt_linalg_and_buf_cover_all_error_branches_and_oom() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let dim_atom = interner.intern("dimensionMismatch");
    let sing_atom = interner.intern("singularMatrix");
    let atoms = AtomTable::from_interner(&mut interner);

    let mut b = ModuleBuilder::new();
    let p2 = [p_unk(), p_unk()];
    let p1 = [p_unk()];

    let mut add_op =
        |name: &str, arity: usize, op: ZirLinalgOp| -> Result<zed_zir::FuncId, Box<dyn Error>> {
            let ps = if arity == 1 { &p1[..] } else { &p2[..] };
            let (fid, r, _) = b.begin_function(interner.intern(name), ps, true, sp)?;
            let (_, z) = b.emit_const(r, ConstVal::Unit, any_f(), sp)?;
            b.set_region_results(r, &[z])?;
            b.record_linalg_tag(ZirLinalgTag {
                func: fid,
                op,
                layout: None,
                dim_mismatch_atom: dim_atom,
                singular_atom: sing_atom,
            });
            Ok(fid)
        };

    let sw_rt = LayoutSwizzle::from_spec(SwizzleSpec::new(1, 0, 1, 4)?)?;
    let f_tiled = add_op(
        "rt_tiled",
        2,
        ZirLinalgOp::MatmulDense {
            m: Some(2),
            k: Some(2),
            n: Some(2),
            swizzle: None,
        },
    )?;
    let f_tiled_sw = add_op(
        "rt_tiled_sw",
        2,
        ZirLinalgOp::MatmulDense {
            m: Some(2),
            k: Some(2),
            n: Some(2),
            swizzle: Some(sw_rt.clone()),
        },
    )?;
    let f_gemm = add_op(
        "rt_gemm",
        2,
        ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
    )?;
    let f_bgemm = add_op(
        "rt_bgemm",
        2,
        ZirLinalgOp::MatmulBatched {
            batch: None,
            m: None,
            k: None,
            n: None,
        },
    )?;
    let f_gemv = add_op("rt_gemv", 2, ZirLinalgOp::MatvecDense { m: None, k: None })?;
    let f_dot = add_op("rt_dot", 2, ZirLinalgOp::Dot { k: None })?;
    let f_outer = add_op("rt_outer", 2, ZirLinalgOp::Outer { m: None, n: None })?;
    let f_smm_d = add_op(
        "rt_smm_d",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Diagonal,
            n: None,
            rhs_cols: None,
        },
    )?;
    let f_smm_m = add_op(
        "rt_smm_m",
        2,
        ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::UpperTriangular,
            n: None,
            rhs_cols: None,
        },
    )?;
    let f_smv_d = add_op(
        "rt_smv_d",
        2,
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::Diagonal,
            n: None,
        },
    )?;
    let f_smv_m = add_op(
        "rt_smv_m",
        2,
        ZirLinalgOp::MatvecStructured {
            kind: ZirStructuredKind::LowerTriangular,
            n: None,
        },
    )?;
    let f_c3 = add_op("rt_c3", 2, ZirLinalgOp::Cross3)?;
    let f_c7 = add_op("rt_c7", 2, ZirLinalgOp::Cross7)?;
    let f_solve = add_op("rt_solve", 2, ZirLinalgOp::Solve)?;
    let f_inv = add_op("rt_inv", 1, ZirLinalgOp::Inv)?;
    let f_tiled_lay_sw = {
        let (fid, r, _) = b.begin_function(interner.intern("rt_tiled_lay_sw"), &p2, true, sp)?;
        let (_, z) = b.emit_const(r, ConstVal::Unit, any_f(), sp)?;
        b.set_region_results(r, &[z])?;
        let lay_sw = ZirLayout::row_major(
            &[LayoutDim::from_usize(2), LayoutDim::from_usize(2)],
            &[None, None],
        )?
        .with_swizzle(sw_rt);
        b.record_linalg_tag(ZirLinalgTag {
            func: fid,
            op: ZirLinalgOp::MatmulDense {
                m: Some(2),
                k: Some(2),
                n: Some(2),
                swizzle: None,
            },
            layout: Some(lay_sw),
            dim_mismatch_atom: dim_atom,
            singular_atom: sing_atom,
        });
        fid
    };
    let f_tail_wrap = {
        let (fid, r, ps) = b.begin_function(interner.intern("rt_tail_wrap"), &p2, true, sp)?;
        let (_, out) = b.emit_apply(r, ApplyTarget::Direct(f_tiled), &ps, &[any_f()], sp)?;
        b.set_region_results(r, &[out[0]])?;
        fid
    };
    b.set_entry(f_gemm);

    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        },
    )?;

    let mut ctx = RtContext::new(256);
    let w_int = ow_scalar(Word::int(7))?;
    let w_bool = ow_scalar(Word::bool(true))?;
    let w_err = ow_scalar(Word::atom(atoms.div_by_zero))?;
    let v_empty = alloc_vec_f64(&mut ctx, &[])?;
    let v2 = alloc_vec_f64(&mut ctx, &[1.0, 2.0])?;
    let v3 = alloc_vec_f64(&mut ctx, &[1.0, 2.0, 3.0])?;
    let v7 = alloc_vec_f64(&mut ctx, &[1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])?;
    let v_bad_elem = ctx.heap.alloc_pvec_owned(&[&w_bool])?;
    let m_empty = ctx.heap.alloc_pvec_owned(&[])?;
    let m22 = alloc_mat_f64(&mut ctx, &[&[1.0, 0.0], &[0.0, 1.0]])?;
    let m_zero = alloc_mat_f64(&mut ctx, &[&[0.0, 0.0], &[0.0, 0.0]])?;
    let m_sing = alloc_mat_f64(&mut ctx, &[&[1.0, 2.0], &[2.0, 4.0]])?;
    let m_nan = alloc_mat_f64(&mut ctx, &[&[f64::NAN, 0.0], &[0.0, 1.0]])?;
    let m23 = alloc_mat_f64(&mut ctx, &[&[1.0, 2.0, 3.0], &[4.0, 5.0, 6.0]])?;
    let m_ragged = ctx.heap.alloc_pvec_owned(&[&v2, &v3])?;
    let m_bad_elem = ctx.heap.alloc_pvec_owned(&[&v_bad_elem])?;
    let m_row0_nonvec = ctx.heap.alloc_pvec_owned(&[&w_int])?;
    let m_row1_nonvec = ctx.heap.alloc_pvec_owned(&[&v2, &w_int])?;
    let b_empty = ctx.heap.alloc_pvec_owned(&[])?;
    let b_empty_mat = ctx.heap.alloc_pvec_owned(&[&m_empty])?;
    let b_bad0 = ctx.heap.alloc_pvec_owned(&[&w_int])?;
    let b_bad1 = ctx.heap.alloc_pvec_owned(&[&m22, &w_int])?;
    let b_mismatch = ctx.heap.alloc_pvec_owned(&[&m22, &m23])?;
    let b_ok1 = alloc_batch_f64(&mut ctx, &[&[&[1.0, 2.0], &[3.0, 4.0]]])?;
    let b_ok2 = alloc_batch_f64(
        &mut ctx,
        &[&[&[1.0, 0.0], &[0.0, 1.0]], &[&[1.0, 0.0], &[0.0, 1.0]]],
    )?;
    let rec_bad = ctx.heap.alloc_record_owned(&[(1, &w_int)])?;
    let rec_vec_ok = ctx.heap.alloc_record_owned(&[(1, &v2)])?;
    let rec_mat_ok = ctx.heap.alloc_record_owned(&[(1, &m22)])?;
    let rec_vec_bad = ctx.heap.alloc_record_owned(&[(1, &v_bad_elem)])?;
    let rec_mat_bad = ctx.heap.alloc_record_owned(&[(1, &m_bad_elem)])?;
    let rec_mat_23 = ctx.heap.alloc_record_owned(&[(1, &m23)])?;

    let run_atom = |ctx: &mut RtContext,
                    f: zed_zir::FuncId,
                    args: &[&OwnedWord]|
     -> Result<Option<u32>, Box<dyn Error>> {
        let out = jit.call_func_owned(f, ctx, args)?;
        let atom = out.as_raw_word().as_atom();
        ctx.heap.release(out)?;
        Ok(atom)
    };

    // Error atom propagation in both dyn & tiled shims:
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&w_err, &m22])?,
        Some(atoms.div_by_zero)
    );
    assert_eq!(
        run_atom(&mut ctx, f_tiled, &[&w_err, &m22])?,
        Some(atoms.div_by_zero)
    );

    // Tiled without & with swizzle (+ layout swizzle + tail-call wrapper): valid + bad type + bad dims!
    assert_eq!(run_atom(&mut ctx, f_tiled, &[&m22, &m22])?, None);
    assert_eq!(run_atom(&mut ctx, f_tiled_sw, &[&m22, &m22])?, None);
    assert_eq!(run_atom(&mut ctx, f_tiled_lay_sw, &[&m22, &m22])?, None);
    assert_eq!(run_atom(&mut ctx, f_tail_wrap, &[&m22, &m22])?, None);
    assert_eq!(
        run_atom(&mut ctx, f_tiled, &[&w_int, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_tiled, &[&m23, &m22])?,
        Some(dim_atom.0)
    );

    // DynGemm: non-mat, non-pvec rows, ragged, non-f64 elem, empty mat, mismatched dims
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&w_int, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&m_row0_nonvec, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&m_row1_nonvec, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&m_ragged, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&m_bad_elem, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemm, &[&m_empty, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_gemm, &[&m23, &m22])?, Some(dim_atom.0));

    // DynBatchedGemm: happy + non-pvec + bad mats + empty batch + mismatched dims
    assert_eq!(run_atom(&mut ctx, f_bgemm, &[&b_ok1, &b_ok1])?, None);
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&w_int, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_bad0, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_bad1, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_empty, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_empty_mat, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_mismatch, &b_ok1])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_bgemm, &[&b_ok1, &b_ok2])?,
        Some(dim_atom.0)
    );

    // DynGemv: non-mat, non-f64 vec, dim mismatch
    assert_eq!(
        run_atom(&mut ctx, f_gemv, &[&w_int, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_gemv, &[&m22, &v_bad_elem])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_gemv, &[&m22, &v3])?, Some(dim_atom.0));

    // DynDot & DynOuter: non-vec, dim mismatch
    assert_eq!(run_atom(&mut ctx, f_dot, &[&w_int, &v2])?, Some(dim_atom.0));
    assert_eq!(run_atom(&mut ctx, f_dot, &[&v2, &v3])?, Some(dim_atom.0));
    assert_eq!(
        run_atom(&mut ctx, f_outer, &[&w_int, &v2])?,
        Some(atoms.type_mismatch)
    );

    // Structured matmul/matvec (diag & mat): non-record, bad record, direct PVec unwrap, bad elem, dim mismatch
    assert_eq!(
        run_atom(&mut ctx, f_smm_d, &[&w_int, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smm_d, &[&rec_bad, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smm_d, &[&rec_vec_bad, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smm_d, &[&v_empty, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_smm_d, &[&v2, &m22])?, None);

    assert_eq!(
        run_atom(&mut ctx, f_smm_m, &[&rec_bad, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smm_m, &[&rec_mat_bad, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smm_m, &[&rec_mat_23, &m22])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_smm_m, &[&m22, &m22])?, None);

    assert_eq!(
        run_atom(&mut ctx, f_smv_d, &[&rec_bad, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smv_d, &[&rec_vec_bad, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_smv_d, &[&v3, &v2])?, Some(dim_atom.0));

    assert_eq!(
        run_atom(&mut ctx, f_smv_m, &[&rec_bad, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smv_m, &[&rec_mat_bad, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_smv_m, &[&rec_mat_23, &v2])?,
        Some(dim_atom.0)
    );

    // Cross3 / Cross7 / Solve / Inv + happy paths for all ops so single crate hash hits 100%!
    assert_eq!(run_atom(&mut ctx, f_dot, &[&v2, &v2])?, None);
    assert_eq!(run_atom(&mut ctx, f_outer, &[&v2, &v2])?, None);
    assert_eq!(run_atom(&mut ctx, f_smv_d, &[&rec_vec_ok, &v2])?, None);
    assert_eq!(run_atom(&mut ctx, f_smv_m, &[&rec_mat_ok, &v2])?, None);
    assert_eq!(run_atom(&mut ctx, f_c3, &[&v3, &v3])?, None);
    assert_eq!(run_atom(&mut ctx, f_c7, &[&v7, &v7])?, None);
    assert_eq!(run_atom(&mut ctx, f_solve, &[&m22, &v2])?, None);
    assert_eq!(
        run_atom(&mut ctx, f_solve, &[&m_zero, &v2])?,
        Some(sing_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_solve, &[&m_sing, &v2])?,
        Some(sing_atom.0)
    );
    assert_eq!(
        run_atom(&mut ctx, f_solve, &[&m_nan, &v2])?,
        Some(sing_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_inv, &[&m22])?, None);
    assert_eq!(run_atom(&mut ctx, f_inv, &[&m_zero])?, Some(sing_atom.0));
    assert_eq!(run_atom(&mut ctx, f_inv, &[&m_sing])?, Some(sing_atom.0));
    assert_eq!(run_atom(&mut ctx, f_inv, &[&m_nan])?, Some(sing_atom.0));
    assert_eq!(run_atom(&mut ctx, f_c3, &[&w_int, &v3])?, Some(dim_atom.0));
    assert_eq!(run_atom(&mut ctx, f_c3, &[&v2, &v3])?, Some(dim_atom.0));
    assert_eq!(run_atom(&mut ctx, f_c7, &[&v3, &v3])?, Some(dim_atom.0));
    assert_eq!(
        run_atom(&mut ctx, f_solve, &[&w_int, &v2])?,
        Some(dim_atom.0)
    );
    assert_eq!(run_atom(&mut ctx, f_solve, &[&m23, &v2])?, Some(dim_atom.0));
    assert_eq!(run_atom(&mut ctx, f_inv, &[&w_int])?, Some(dim_atom.0));
    assert_eq!(run_atom(&mut ctx, f_inv, &[&m23])?, Some(dim_atom.0));

    release_all(
        &mut ctx,
        vec![
            w_int,
            w_bool,
            w_err,
            v_empty,
            v2,
            v3,
            v7,
            v_bad_elem,
            m_empty,
            m22,
            m_zero,
            m_sing,
            m_nan,
            m23,
            m_ragged,
            m_bad_elem,
            m_row0_nonvec,
            m_row1_nonvec,
            b_empty,
            b_empty_mat,
            b_bad0,
            b_bad1,
            b_mismatch,
            b_ok1,
            b_ok2,
            rec_bad,
            rec_vec_ok,
            rec_mat_ok,
            rec_vec_bad,
            rec_mat_bad,
            rec_mat_23,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // OOM paths in `write_vec_f64`, `write_mat_f64`, `write_batch_mat_f64`!
    // Measure exact live bytes of each input, then probe small incremental headrooms.
    type OomInputsFn = fn(&mut RtContext) -> Result<Vec<OwnedWord>, Box<dyn Error>>;
    let measure_cap = |f: OomInputsFn| -> Result<u64, Box<dyn Error>> {
        let mut c = RtContext::with_limits(256, 200_000);
        let vals = f(&mut c)?;
        let rem = c.heap.remaining_budget().ok_or("expected budget")? as u64;
        release_all(&mut c, vals)?;
        Ok(200_000 - rem)
    };
    let base_vec = measure_cap(|c| {
        Ok(vec![
            alloc_mat_f64(c, &[&[1.0, 2.0], &[3.0, 4.0]])?,
            alloc_vec_f64(c, &[1.0, 1.0])?,
        ])
    })?;
    let base_mat = measure_cap(|c| {
        let r4 = [1.0, 2.0, 3.0, 4.0];
        Ok(vec![alloc_mat_f64(c, &[&r4, &r4, &r4, &r4])?])
    })?;
    let base_batch = measure_cap(|c| {
        let eye2: &[&[f64]] = &[&[1.0, 0.0], &[0.0, 1.0]];
        Ok(vec![alloc_batch_f64(c, &[eye2, eye2, eye2])?])
    })?;

    let mut hit_vec_oom = false;
    let mut hit_mat_oom = false;
    let mut hit_batch_oom = false;
    for extra in (0u64..=3200).step_by(64) {
        let mut c1 = RtContext::with_limits(256, base_vec + extra);
        if let (Ok(ma), Ok(vx)) = (
            alloc_mat_f64(&mut c1, &[&[1.0, 2.0], &[3.0, 4.0]]),
            alloc_vec_f64(&mut c1, &[1.0, 1.0]),
        ) {
            let r1 = jit.call_func_owned(f_gemv, &mut c1, &[&ma, &vx])?;
            if r1.as_raw_word().as_atom() == Some(atoms.alloc_failed) {
                hit_vec_oom = true;
            }
            c1.heap.release(r1)?;
            c1.heap.release(ma)?;
            c1.heap.release(vx)?;
            assert_eq!(c1.heap.live_objects(), 0);
        }

        let mut c2 = RtContext::with_limits(256, base_mat + extra);
        let r4 = [1.0, 2.0, 3.0, 4.0];
        if let Ok(m4) = alloc_mat_f64(&mut c2, &[&r4, &r4, &r4, &r4]) {
            let r2 = jit.call_func_owned(f_gemm, &mut c2, &[&m4, &m4])?;
            if r2.as_raw_word().as_atom() == Some(atoms.alloc_failed) {
                hit_mat_oom = true;
            }
            c2.heap.release(r2)?;
            c2.heap.release(m4)?;
            assert_eq!(c2.heap.live_objects(), 0);
        }

        let mut c3 = RtContext::with_limits(256, base_batch + extra);
        let eye2: &[&[f64]] = &[&[1.0, 0.0], &[0.0, 1.0]];
        if let Ok(bm) = alloc_batch_f64(&mut c3, &[eye2, eye2, eye2]) {
            let r3 = jit.call_func_owned(f_bgemm, &mut c3, &[&bm, &bm])?;
            if r3.as_raw_word().as_atom() == Some(atoms.alloc_failed) {
                hit_batch_oom = true;
            }
            c3.heap.release(r3)?;
            c3.heap.release(bm)?;
            assert_eq!(c3.heap.live_objects(), 0);
        }
    }
    assert!(hit_vec_oom && hit_mat_oom && hit_batch_oom);
    Ok(())
}

// =========================================================================
// 4. `rt_type_test_ops.rs`: all 17 carriers, IntBound/IntMod/IntSet/FloatBound,
//    All/Any edge cases, TaskStack overflow (>32 deep), malformed wire bytes
// =========================================================================

fn zedty_header(negated: bool, root: u32, count: u32) -> Vec<u8> {
    let mut b = Vec::with_capacity(64);
    b.extend_from_slice(b"ZEDTY\x01\x00\x00");
    b.push(u8::from(negated));
    b.extend_from_slice(&root.to_le_bytes());
    b.extend_from_slice(&count.to_le_bytes());
    b
}

/// Wraps a single node payload inside `Not(Not(node))` so `ssa_type_test`
/// never short-circuits it in SSA and always calls `zed_jit_type_test`.
fn wrap_not_not(node_bytes: &[u8]) -> Vec<u8> {
    let mut b = zedty_header(false, 2, 3);
    b.extend_from_slice(node_bytes);
    b.push(14);
    b.extend_from_slice(&0u32.to_le_bytes());
    b.push(14);
    b.extend_from_slice(&1u32.to_le_bytes());
    b
}

#[test]
fn rt_type_test_ops_covers_all_carriers_predicates_overflow_and_malformed() -> TestRes {
    let mut specs: Vec<(String, Vec<u8>)> = Vec::new();

    for code in (0u8..=16).chain(std::iter::once(99u8)) {
        specs.push((format!("car_{code}"), wrap_not_not(&[0, code])));
    }

    // IntBound (op 2): lo=10, hi=20 (flags=3)
    {
        let mut n = vec![2, 3];
        n.extend_from_slice(&10i64.to_le_bytes());
        n.extend_from_slice(&20i64.to_le_bytes());
        specs.push(("int_bound".to_owned(), wrap_not_not(&n)));
    }
    // IntMod (op 3): mod=5, rem=2; and invalid mod=0
    {
        let mut n = vec![3];
        n.extend_from_slice(&5i64.to_le_bytes());
        n.extend_from_slice(&2i64.to_le_bytes());
        specs.push(("int_mod_ok".to_owned(), wrap_not_not(&n)));

        let mut n0 = vec![3];
        n0.extend_from_slice(&0i64.to_le_bytes());
        n0.extend_from_slice(&0i64.to_le_bytes());
        specs.push(("int_mod_zero".to_owned(), wrap_not_not(&n0)));
    }
    // IntSet (op 4): 3 disjoint intervals [(0,5), (10,15), (20,25)]
    {
        let mut n = vec![4];
        n.extend_from_slice(&3u32.to_le_bytes());
        for (lo, hi) in [(0i64, 5i64), (10, 15), (20, 25)] {
            n.extend_from_slice(&lo.to_le_bytes());
            n.extend_from_slice(&hi.to_le_bytes());
        }
        specs.push(("int_set".to_owned(), wrap_not_not(&n)));
    }
    // FloatBound (op 5): lo=1.0, hi=5.0, may_nan=false (flags=3) & may_nan=true (flags=7)
    {
        let mut n1 = vec![5, 3];
        n1.extend_from_slice(&1.0f64.to_bits().to_le_bytes());
        n1.extend_from_slice(&5.0f64.to_bits().to_le_bytes());
        specs.push(("fbound_nonan".to_owned(), wrap_not_not(&n1)));

        let mut n2 = vec![5, 7];
        n2.extend_from_slice(&1.0f64.to_bits().to_le_bytes());
        n2.extend_from_slice(&5.0f64.to_bits().to_le_bytes());
        specs.push(("fbound_nan".to_owned(), wrap_not_not(&n2)));
    }
    // AtomPayload (op 8)
    {
        let mut b = zedty_header(false, 1, 2);
        b.extend_from_slice(&[0, 2]);
        b.push(8);
        b.extend_from_slice(&55u32.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        specs.push(("atom_pay".to_owned(), b));
    }
    // All (op 13) with 2 children, empty All, empty Any, oob child
    {
        let mut b = zedty_header(false, 2, 3);
        b.extend_from_slice(&[0, 2]);
        b.extend_from_slice(&[0, 16]);
        b.push(13);
        b.extend_from_slice(&2u32.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&1u32.to_le_bytes());
        specs.push(("all_2".to_owned(), b));

        let mut b_ea = zedty_header(false, 0, 1);
        b_ea.push(13);
        b_ea.extend_from_slice(&0u32.to_le_bytes());
        specs.push(("all_empty".to_owned(), b_ea));

        let mut b_eo = zedty_header(false, 0, 1);
        b_eo.push(12);
        b_eo.extend_from_slice(&0u32.to_le_bytes());
        specs.push(("any_empty".to_owned(), b_eo));

        let mut b_oob = zedty_header(false, 0, 1);
        b_oob.push(13);
        b_oob.extend_from_slice(&1u32.to_le_bytes());
        b_oob.extend_from_slice(&99u32.to_le_bytes());
        specs.push(("all_oob".to_owned(), b_oob));

        // Non-empty Any (op 12) with 2 children [Bool, Int] -> hits Task::Any in eval_comb_node & step_comb_cont!
        let mut b_any2 = zedty_header(false, 2, 3);
        b_any2.extend_from_slice(&[0, 1]);
        b_any2.extend_from_slice(&[0, 2]);
        b_any2.push(12);
        b_any2.extend_from_slice(&2u32.to_le_bytes());
        b_any2.extend_from_slice(&0u32.to_le_bytes());
        b_any2.extend_from_slice(&1u32.to_le_bytes());
        specs.push(("any_2".to_owned(), b_any2));

        // Record (op 10) with 1 field (key=1, pred=node 0 Int) -> hits skip_node op 10!
        let mut b_rec = zedty_header(false, 1, 2);
        b_rec.extend_from_slice(&[0, 2]);
        b_rec.push(10);
        b_rec.push(0); // closed
        b_rec.extend_from_slice(&1u32.to_le_bytes());
        b_rec.extend_from_slice(&1u32.to_le_bytes());
        b_rec.extend_from_slice(&0u32.to_le_bytes());
        specs.push(("rec_1".to_owned(), b_rec));
    }
    // Deep Not chain (40 nodes > INLINE_CAP=32) -> hits TaskStack overflow push & pop!
    {
        let depth = 40u32;
        let mut b = zedty_header(false, depth, depth + 1);
        b.extend_from_slice(&[0, 2]);
        for i in 0..depth {
            b.push(14);
            b.extend_from_slice(&i.to_le_bytes());
        }
        specs.push(("deep_not".to_owned(), b));
    }
    // Malformed / truncated wire bytes covering every bounds check in `rt_type_test_ops.rs`!
    {
        let mut b = zedty_header(false, 0, 1);
        b.push(0xFF);
        specs.push(("bad_op".to_owned(), b));

        // Truncated node stream (count=2, only 1 node present -> `skip_node` b.get(pos)? line 185)
        let mut b_tr_eof = zedty_header(false, 1, 2);
        b_tr_eof.extend_from_slice(&[0, 2]);
        specs.push(("tr_eof".to_owned(), b_tr_eof));

        // Truncated IntSet (op 4): missing len, and overflow/short interval payload
        let mut b_tr_is0 = zedty_header(false, 1, 2);
        b_tr_is0.push(4);
        specs.push(("tr_is0".to_owned(), b_tr_is0));
        let mut b_tr_is1 = zedty_header(false, 0, 1);
        b_tr_is1.push(4);
        b_tr_is1.extend_from_slice(&1u32.to_le_bytes());
        b_tr_is1.extend_from_slice(&[0u8; 4]);
        specs.push(("tr_is1".to_owned(), b_tr_is1));

        // Truncated IntBound (op 2) & IntMod (op 3) & FloatBound (op 5)
        let mut b_tr_ib = zedty_header(false, 0, 1);
        b_tr_ib.extend_from_slice(&[2, 3, 0, 0]);
        specs.push(("tr_ib".to_owned(), b_tr_ib));
        let mut b_tr_im = zedty_header(false, 0, 1);
        b_tr_im.extend_from_slice(&[3, 0, 0]);
        specs.push(("tr_im".to_owned(), b_tr_im));
        let mut b_tr_fb = zedty_header(false, 0, 1);
        b_tr_fb.extend_from_slice(&[5, 3, 0, 0]);
        specs.push(("tr_fb".to_owned(), b_tr_fb));

        // Truncated Any/All (op 12 / 13) & Record (op 10) & AtomPayload (op 8)
        let mut b_tr_all0 = zedty_header(false, 1, 2);
        b_tr_all0.push(13);
        specs.push(("tr_all0".to_owned(), b_tr_all0));
        let mut b_tr_all1 = zedty_header(false, 0, 1);
        b_tr_all1.push(13);
        b_tr_all1.extend_from_slice(&1u32.to_le_bytes());
        specs.push(("tr_all1".to_owned(), b_tr_all1));
        let mut b_tr_rec0 = zedty_header(false, 1, 2);
        b_tr_rec0.extend_from_slice(&[10, 0]);
        specs.push(("tr_rec0".to_owned(), b_tr_rec0));
        let mut b_tr_ap = zedty_header(false, 0, 1);
        b_tr_ap.push(8);
        specs.push(("tr_ap".to_owned(), b_tr_ap));
    }

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut fids: Vec<(String, zed_zir::FuncId)> = Vec::new();
    for (name, raw) in &specs {
        let (fid, r, ps) = mb.begin_function(interner.intern(name), &[p_unk()], true, sp)?;
        let (_, bc) = mb.emit_const(
            r,
            ConstVal::Bytes(raw.clone()),
            EdgeFact::typed(ZirType::Unit),
            sp,
        )?;
        let (_, res) = mb.emit_prim(r, PrimOp::RangeContains, &[bc, ps[0]], bool_f(), sp)?;
        mb.set_region_results(r, &[res])?;
        fids.push((name.clone(), fid));
    }
    mb.set_entry(fids[0].1);
    let module = mb.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;

    let mut ctx = RtContext::new(256);
    let w_unit = ow_scalar(Word::unit())?;
    let w_bool = ow_scalar(Word::bool(true))?;
    let w_int = ow_scalar(Word::int(12))?;
    let w_int_lo = ow_scalar(Word::int(2))?;
    let w_int_hi = ow_scalar(Word::int(22))?;
    let w_int_miss = ow_scalar(Word::int(17))?;
    let w_big = ctx.heap.alloc_bigint_owned(1, &[0, 1])?;
    let w_big_small = ctx.heap.alloc_bigint_owned(1, &[12])?;
    let w_f64 = OwnedWord::f64(2.5);
    let w_f64_lo = OwnedWord::f64(0.5);
    let w_f64_hi = OwnedWord::f64(9.5);
    let w_nan = OwnedWord::f64(f64::NAN);
    let w_str = ctx.heap.alloc_rope_str_owned("hi")?;
    let w_bytes = ctx.heap.alloc_bytes_owned(&[1, 2])?;
    let w_pvec = ctx.heap.alloc_pvec_owned(&[&w_int])?;
    let w_pset = ctx.heap.alloc_pset_owned(&[&w_int])?;
    let w_pmap = ctx.heap.alloc_pmap_owned(&[(&w_int, &w_int)])?;
    let w_range = ctx.heap.alloc_range_owned(0, 5, 1, false)?;
    let w_iset = ctx.heap.alloc_interval_set_owned(&[(1, 3)])?;
    let w_rec = ctx.heap.alloc_record_owned(&[(1, &w_int)])?;
    let w_tup = ctx.heap.alloc_tuple_owned(&[&w_int, &w_bool])?;
    let w_clo = ctx.heap.alloc_closure_owned(0, 1, &[])?;
    let w_atom = ow_scalar(Word::atom(55))?;
    let w_apay = ctx.heap.alloc_atom_payload_owned(55, &w_int)?;

    let find = |name: &str| -> Result<zed_zir::FuncId, Box<dyn Error>> {
        fids.iter()
            .find(|(n, _)| n == name)
            .map(|(_, f)| *f)
            .ok_or_else(|| format!("missing {name}").into())
    };
    let mut eval_b = |name: &str, w: &OwnedWord| -> Result<bool, Box<dyn Error>> {
        let out = jit.call_func_owned(find(name)?, &mut ctx, &[w])?;
        let bval = out.as_raw_word().as_bool().ok_or("expected bool")?;
        ctx.heap.release(out)?;
        Ok(bval)
    };

    assert!(eval_b("car_0", &w_unit)?);
    assert!(eval_b("car_1", &w_bool)?);
    assert!(eval_b("car_2", &w_int)?);
    assert!(eval_b("car_2", &w_big)?);
    assert!(!eval_b("car_3", &w_int)?);
    assert!(eval_b("car_4", &w_f64)?);
    assert!(eval_b("car_5", &w_str)?);
    assert!(eval_b("car_6", &w_bytes)?);
    assert!(!eval_b("car_6", &w_int)?);
    assert!(!eval_b("car_6", &w_rec)?);
    assert!(!eval_b("car_6", &w_apay)?);
    assert!(eval_b("car_7", &w_pvec)?);
    assert!(eval_b("car_8", &w_pset)?);
    assert!(eval_b("car_9", &w_pmap)?);
    assert!(eval_b("car_10", &w_range)?);
    assert!(eval_b("car_11", &w_iset)?);
    assert!(eval_b("car_12", &w_rec)?);
    assert!(eval_b("car_13", &w_tup)?);
    assert!(eval_b("car_14", &w_clo)?);
    assert!(eval_b("car_15", &w_atom)?);
    assert!(eval_b("car_16", &w_unit)?);
    assert!(!eval_b("car_99", &w_unit)?);

    assert!(eval_b("int_bound", &w_int)?);
    assert!(!eval_b("int_bound", &w_big)?);
    assert!(!eval_b("int_bound", &w_str)?);

    assert!(eval_b("int_mod_ok", &w_int)?);
    assert!(!eval_b("int_mod_ok", &w_big)?);
    assert!(!eval_b("int_mod_ok", &w_str)?);
    assert!(!eval_b("int_mod_zero", &w_int)?);

    assert!(eval_b("int_set", &w_int)?);
    assert!(eval_b("int_set", &w_int_lo)?);
    assert!(eval_b("int_set", &w_int_hi)?);
    assert!(!eval_b("int_set", &w_int_miss)?);
    assert!(eval_b("int_set", &w_big_small)?);
    assert!(!eval_b("int_set", &w_big)?);
    assert!(!eval_b("int_set", &w_str)?);

    assert!(eval_b("fbound_nonan", &w_f64)?);
    assert!(!eval_b("fbound_nonan", &w_f64_lo)?);
    assert!(!eval_b("fbound_nonan", &w_f64_hi)?);
    assert!(!eval_b("fbound_nonan", &w_nan)?);
    assert!(!eval_b("fbound_nonan", &w_int)?);
    assert!(eval_b("fbound_nan", &w_nan)?);

    assert!(eval_b("atom_pay", &w_apay)?);
    assert!(eval_b("all_2", &w_int)?);
    assert!(eval_b("any_2", &w_int)?);
    assert!(eval_b("rec_1", &w_rec)?);
    assert!(eval_b("all_empty", &w_int)?);
    assert!(!eval_b("any_empty", &w_int)?);
    assert!(!eval_b("all_oob", &w_int)?);
    assert!(eval_b("deep_not", &w_int)?);
    assert!(!eval_b("bad_op", &w_int)?);
    for tr_name in [
        "tr_eof", "tr_is0", "tr_is1", "tr_ib", "tr_im", "tr_fb", "tr_all0", "tr_all1", "tr_rec0",
        "tr_ap",
    ] {
        assert!(!eval_b(tr_name, &w_int)?);
        assert!(!eval_b(tr_name, &w_f64)?);
        assert!(!eval_b(tr_name, &w_apay)?);
    }

    release_all(
        &mut ctx,
        vec![
            w_unit,
            w_bool,
            w_int,
            w_int_lo,
            w_int_hi,
            w_int_miss,
            w_big,
            w_big_small,
            w_f64,
            w_f64_lo,
            w_f64_hi,
            w_nan,
            w_str,
            w_bytes,
            w_pvec,
            w_pset,
            w_pmap,
            w_range,
            w_iset,
            w_rec,
            w_tup,
            w_clo,
            w_atom,
            w_apay,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

// =========================================================================
// 5. `rt_remap_nested.rs`: depths 1/2/4, invoke_closure_many (5 args),
//    prefix filtering, collisions, empty maps, abort/error paths
// =========================================================================

fn map_type(depth: usize) -> ZirType {
    let mut ty = ZirType::Int;
    for _ in 0..depth {
        ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ty));
    }
    ty
}

#[test]
fn rt_remap_nested_covers_many_args_prefixes_collisions_and_all_errors() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let atoms = AtomTable::from_interner(&mut interner);
    let user_err = interner.intern("myUserErr");

    let mut b = ModuleBuilder::new();
    let mut ri_remaps: Vec<NodeRemapInfo> = Vec::new();
    let p1 = [p_unk()];
    let p2 = [p_unk(), p_unk()];
    let p3 = [p_unk(), p_unk(), p_unk()];
    let p4 = [p_unk(), p_unk(), p_unk(), p_unk()];
    let p5 = [p_unk(), p_unk(), p_unk(), p_unk(), p_unk()];
    let kf_f = || {
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown, ZirType::Int],
            results: vec![ZirType::Unknown],
        })
    };
    let vf_f = || {
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        })
    };

    let emit_ri = |b: &mut ModuleBuilder,
                   ri_remaps: &mut Vec<NodeRemapInfo>,
                   r: zed_zir::RegionId,
                   inputs: &[zed_zir::ValueId],
                   out_d: usize|
     -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let out_f = EdgeFact::typed(map_type(out_d));
        let (nid, out) = b.emit_prim(r, PrimOp::Reindex, inputs, out_f, sp)?;
        ri_remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: inputs.len() == 3,
            },
            cert: Some(id_cert()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        Ok(out)
    };

    // 1. in_d=1, out_d=2, no val_fn, 1-arg key_fn `(k) -> (k, k)`
    let (f_1_2_novf, r, pv) = b.begin_function(
        interner.intern("ri_1_2_novf"),
        &[ParamSpec::typed(None, map_type(1))],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p1)?;
    let (_, tp) = b.emit_prim(rl, PrimOp::TupleMake, &[pl[0], pl[0]], any_f(), sp)?;
    b.set_region_results(rl, &[tp])?;
    let (_, lam_k) = b.emit_lambda(r, rl, 1, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam_k], 2)?;
    b.set_region_results(r, &[out])?;

    // 2. in_d=1, out_d=2, 1-arg key_fn + 1-arg val_fn `(v) -> v + 1`
    let (f_1_2_vf, r, pv) = b.begin_function(
        interner.intern("ri_1_2_vf"),
        &[ParamSpec::typed(None, map_type(1))],
        true,
        sp,
    )?;
    let (rl1, pl1) = b.create_region(RegionKind::Lambda, &p1)?;
    let (_, tp1) = b.emit_prim(rl1, PrimOp::TupleMake, &[pl1[0], pl1[0]], any_f(), sp)?;
    b.set_region_results(rl1, &[tp1])?;
    let (_, lam_k1) = b.emit_lambda(r, rl1, 1, 1, &[], kf_f(), sp)?;
    let (rl2, pl2) = b.create_region(RegionKind::Lambda, &p1)?;
    let (_, c1) = b.emit_const(rl2, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, add1) = b.emit_prim(rl2, PrimOp::Add, &[pl2[0], c1], any_f(), sp)?;
    b.set_region_results(rl2, &[add1])?;
    let (_, lam_v1) = b.emit_lambda(r, rl2, 1, 1, &[], vf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam_k1, lam_v1], 2)?;
    b.set_region_results(r, &[out])?;

    // 3. in_d=4, out_d=2, 5-arg key_fn `(k1, k2, k3, k4, v) -> (k1, k4)` -> hits `invoke_closure_many` (5 > 4)!
    let (f_4_2_k5, r, pv) = b.begin_function(
        interner.intern("ri_4_2_k5"),
        &[ParamSpec::typed(None, map_type(4))],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p5)?;
    let (_, tk5) = b.emit_prim(rl, PrimOp::TupleMake, &[pl[0], pl[3]], any_f(), sp)?;
    b.set_region_results(rl, &[tk5])?;
    let (_, lam) = b.emit_lambda(r, rl, 5, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    // 4. in_d=2, out_d=2, 3-arg key_fn `(k1, k2, v) -> (k1, k2)` (skips empty inner map via `entry.leaf.is_none()`)
    let (f_2_2_k3, r, pv) = b.begin_function(
        interner.intern("ri_2_2_k3"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p3)?;
    let (_, tk3) = b.emit_prim(rl, PrimOp::TupleMake, &[pl[0], pl[1]], any_f(), sp)?;
    b.set_region_results(rl, &[tk3])?;
    let (_, lam) = b.emit_lambda(r, rl, 3, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    // 5. in_d=2, out_d=2, 2-arg prefix key_fn: k0==1 -> `(1,)`, else -> `(1, 10)` (hits `is_prefix_path` + `cmp_path_canon`!)
    let (f_2_2_pref, r, pv) = b.begin_function(
        interner.intern("ri_2_2_pref"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, k0_pf) = b.emit_prim(rl, PrimOp::TupleGet(0), &[pl[0]], int_f(), sp)?;
    let (_, c1_pf) = b.emit_const(rl, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, is_short) = b.emit_prim(rl, PrimOp::Eq, &[k0_pf, c1_pf], bool_f(), sp)?;
    let (rg_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1f) = b.emit_const(rg_f, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, g2f) = b.emit_const(rg_f, ConstVal::Int(10.into()), int_f(), sp)?;
    let (_, gt_full) = b.emit_prim(rg_f, PrimOp::TupleMake, &[g1f, g2f], any_f(), sp)?;
    b.set_region_results(rg_f, &[gt_full])?;
    let (rg_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1t) = b.emit_const(rg_t, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, gt_short) = b.emit_prim(rg_t, PrimOp::TupleMake, &[g1t], any_f(), sp)?;
    b.set_region_results(rg_t, &[gt_short])?;
    let (_, g_res) = b.emit_gamma(rl, is_short, &[], &[rg_f, rg_t], &[any_f()], sp)?;
    b.set_region_results(rl, &[g_res[0]])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    // 6. in_d=2, out_d=1, 2-arg key_fn returning Unit (skips empty inner map & yields empty pmap!)
    let (f_2_1_unit, r, pv) = b.begin_function(
        interner.intern("ri_2_1_unit"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, cu) = b.emit_const(rl, ConstVal::Unit, any_f(), sp)?;
    b.set_region_results(rl, &[cu])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 1)?;
    b.set_region_results(r, &[out])?;

    // 6b. in_d=2, out_d=2, 2-arg key_fn returning Unit (hits decode_out_path line 303!)
    let (f_2_2_unit, r, pv) = b.begin_function(
        interner.intern("ri_2_2_unit"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, cu2) = b.emit_const(rl, ConstVal::Unit, any_f(), sp)?;
    b.set_region_results(rl, &[cu2])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    // 7. in_d=2, out_d=1, 2-arg key_fn returning k1 (leaf entry at out_d=1)
    let (f_2_1_int, r, pv) = b.begin_function(
        interner.intern("ri_2_1_int"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, k0) = b.emit_prim(rl, PrimOp::TupleGet(0), &[pl[0]], any_f(), sp)?;
    b.set_region_results(rl, &[k0])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 1)?;
    b.set_region_results(r, &[out])?;

    // 8. in_d=1, out_d=2, constant `(1, 1)` -> `#collision`!
    let (f_1_2_coll, r, pv) = b.begin_function(
        interner.intern("ri_1_2_coll"),
        &[ParamSpec::typed(None, map_type(1))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, cc1) = b.emit_const(rl, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, tcc) = b.emit_prim(rl, PrimOp::TupleMake, &[cc1, cc1], any_f(), sp)?;
    b.set_region_results(rl, &[tcc])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    // 9. Error cases on in_d=2, out_d=2: user atom, non-heap int, non-tuple str, empty tuple, 3-tuple,
    //    4-arg bad arity (key_fn & val_fn), and raw external key_fn/val_fn params (non-closure & null closure)!
    let (f_2_2_uatom, r, pv) = b.begin_function(
        interner.intern("ri_2_2_uatom"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, ua) = b.emit_const(rl, ConstVal::Atom(user_err), any_f(), sp)?;
    b.set_region_results(rl, &[ua])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_int, r, pv) = b.begin_function(
        interner.intern("ri_2_2_int"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, ni) = b.emit_const(rl, ConstVal::Int(9.into()), any_f(), sp)?;
    b.set_region_results(rl, &[ni])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_str, r, pv) = b.begin_function(
        interner.intern("ri_2_2_str"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, ns) = b.emit_const(rl, ConstVal::Str("not_tup".to_owned()), any_f(), sp)?;
    b.set_region_results(rl, &[ns])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_etup, r, pv) = b.begin_function(
        interner.intern("ri_2_2_etup"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, et) = b.emit_prim(rl, PrimOp::TupleMake, &[], any_f(), sp)?;
    b.set_region_results(rl, &[et])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_long3, r, pv) = b.begin_function(
        interner.intern("ri_2_2_long3"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p2)?;
    let (_, lc1) = b.emit_const(rl, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, lt) = b.emit_prim(rl, PrimOp::TupleMake, &[lc1, lc1, lc1], any_f(), sp)?;
    b.set_region_results(rl, &[lt])?;
    let (_, lam) = b.emit_lambda(r, rl, 2, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_bad_kf, r, pv) = b.begin_function(
        interner.intern("ri_2_2_bad_kf"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &p4)?;
    let (_, zv) = b.emit_const(rl, ConstVal::Int(0.into()), int_f(), sp)?;
    b.set_region_results(rl, &[zv])?;
    let (_, lam) = b.emit_lambda(r, rl, 4, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_2_2_bad_vf, r, pv) = b.begin_function(
        interner.intern("ri_2_2_bad_vf"),
        &[ParamSpec::typed(None, map_type(2))],
        true,
        sp,
    )?;
    let (rlk, plk) = b.create_region(RegionKind::Lambda, &p3)?;
    let (_, tk3v) = b.emit_prim(rlk, PrimOp::TupleMake, &[plk[0], plk[1]], any_f(), sp)?;
    b.set_region_results(rlk, &[tk3v])?;
    let (_, lam_k3) = b.emit_lambda(r, rlk, 3, 1, &[], kf_f(), sp)?;
    let (rlv, _) = b.create_region(RegionKind::Lambda, &p4)?;
    let (_, zv2) = b.emit_const(rlv, ConstVal::Int(0.into()), int_f(), sp)?;
    b.set_region_results(rlv, &[zv2])?;
    let (_, lam_v4) = b.emit_lambda(r, rlv, 4, 1, &[], vf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam_k3, lam_v4], 2)?;
    b.set_region_results(r, &[out])?;

    // Raw external args for non-closure key_fn / non-closure val_fn / null-ptr 5-arg closure!
    let (f_1_2_ext_kf, r, pv) = b.begin_function(
        interner.intern("ri_1_2_ext_kf"),
        &[ParamSpec::typed(None, map_type(1)), ParamSpec::new(kf_f())],
        true,
        sp,
    )?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], pv[1]], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_1_2_ext_vf, r, pv) = b.begin_function(
        interner.intern("ri_1_2_ext_vf"),
        &[ParamSpec::typed(None, map_type(1)), ParamSpec::new(vf_f())],
        true,
        sp,
    )?;
    let (rl, pl) = b.create_region(RegionKind::Lambda, &p1)?;
    let (_, tp) = b.emit_prim(rl, PrimOp::TupleMake, &[pl[0], pl[0]], any_f(), sp)?;
    b.set_region_results(rl, &[tp])?;
    let (_, lam_k) = b.emit_lambda(r, rl, 1, 1, &[], kf_f(), sp)?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], lam_k, pv[1]], 2)?;
    b.set_region_results(r, &[out])?;

    let (f_4_2_ext_kf, r, pv) = b.begin_function(
        interner.intern("ri_4_2_ext_kf"),
        &[ParamSpec::typed(None, map_type(4)), ParamSpec::new(kf_f())],
        true,
        sp,
    )?;
    let out = emit_ri(&mut b, &mut ri_remaps, r, &[pv[0], pv[1]], 2)?;
    b.set_region_results(r, &[out])?;

    b.set_entry(f_1_2_novf);
    let mut module = b.finish();
    module.remaps.extend(ri_remaps);
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        },
    )?;

    let mut ctx = RtContext::new(256);
    let k1 = ow_scalar(Word::int(1))?;
    let k2 = ow_scalar(Word::int(2))?;
    let k3 = ow_scalar(Word::int(3))?;
    let k4 = ow_scalar(Word::int(4))?;
    let v10 = ow_scalar(Word::int(10))?;
    let v20 = ow_scalar(Word::int(20))?;
    let w_err = ow_scalar(Word::atom(atoms.div_by_zero))?;

    let map_empty = ctx.heap.alloc_pmap_owned(&[])?;
    let map1 = ctx.heap.alloc_pmap_owned(&[(&k1, &v10), (&k2, &v20)])?;
    let map2_inner = ctx.heap.alloc_pmap_owned(&[(&k2, &v10)])?;
    let map2_inner2 = ctx.heap.alloc_pmap_owned(&[(&k2, &v10), (&k3, &v20)])?;
    let map2_with_empty = ctx
        .heap
        .alloc_pmap_owned(&[(&k1, &map_empty), (&k2, &map2_inner)])?;
    let map2_shared_outer = ctx.heap.alloc_pmap_owned(&[(&k2, &map2_inner2)])?;
    let map2_only_empty = ctx.heap.alloc_pmap_owned(&[(&k1, &map_empty)])?;
    let m4_l3 = ctx.heap.alloc_pmap_owned(&[(&k4, &v10)])?;
    let m4_l2 = ctx.heap.alloc_pmap_owned(&[(&k3, &m4_l3)])?;
    let m4_l1 = ctx.heap.alloc_pmap_owned(&[(&k2, &m4_l2)])?;
    let map4 = ctx.heap.alloc_pmap_owned(&[(&k1, &m4_l1)])?;
    let c_null5 = ctx.heap.alloc_closure_owned(0, 5, &[])?;

    let mut run =
        |f: zed_zir::FuncId, args: &[&OwnedWord]| -> Result<Option<u32>, Box<dyn Error>> {
            let out = jit.call_func_owned(f, &mut ctx, args)?;
            let a = out.as_raw_word().as_atom();
            ctx.heap.release(out)?;
            Ok(a)
        };

    assert_eq!(run(f_1_2_novf, &[&map1])?, None);
    assert_eq!(run(f_1_2_vf, &[&map1])?, None);
    assert_eq!(run(f_4_2_k5, &[&map4])?, None);
    assert_eq!(run(f_2_2_k3, &[&map2_with_empty])?, None);
    assert_eq!(run(f_2_2_k3, &[&map2_shared_outer])?, None);
    assert_eq!(run(f_2_2_pref, &[&map2_with_empty])?, None);
    assert_eq!(run(f_2_2_pref, &[&map2_only_empty])?, None);
    assert_eq!(run(f_2_1_unit, &[&map2_only_empty])?, None);
    assert_eq!(run(f_2_2_unit, &[&map2_with_empty])?, None);
    assert_eq!(run(f_2_1_int, &[&map2_with_empty])?, None);
    assert_eq!(run(f_2_2_etup, &[&map2_only_empty])?, None);

    assert_eq!(run(f_1_2_coll, &[&map1])?, Some(atoms.collision));
    assert_eq!(run(f_1_2_novf, &[&w_err])?, Some(atoms.div_by_zero));
    assert_eq!(run(f_1_2_novf, &[&k1])?, Some(atoms.type_mismatch));
    assert_eq!(run(f_1_2_ext_kf, &[&map1, &k1])?, Some(atoms.type_mismatch));
    assert_eq!(run(f_1_2_ext_vf, &[&map1, &k1])?, Some(atoms.type_mismatch));
    assert_eq!(
        run(f_2_2_bad_kf, &[&map2_with_empty])?,
        Some(atoms.arity_mismatch)
    );
    assert_eq!(
        run(f_2_2_bad_vf, &[&map2_with_empty])?,
        Some(atoms.arity_mismatch)
    );
    assert_eq!(run(f_2_2_uatom, &[&map2_with_empty])?, Some(user_err.0));
    assert_eq!(
        run(f_2_2_int, &[&map2_with_empty])?,
        Some(atoms.type_mismatch)
    );
    assert_eq!(
        run(f_2_2_str, &[&map2_with_empty])?,
        Some(atoms.type_mismatch)
    );
    assert_eq!(
        run(f_2_2_long3, &[&map2_with_empty])?,
        Some(atoms.type_mismatch)
    );
    assert!(matches!(
        jit.call_func_owned(f_4_2_ext_kf, &mut ctx, &[&map4, &c_null5]),
        Err(zed_codegen::CodegenError::Runtime(msg)) if msg.contains("closure argument")
    ));

    release_all(
        &mut ctx,
        vec![
            k1,
            k2,
            k3,
            k4,
            v10,
            v20,
            w_err,
            map_empty,
            map1,
            map2_inner,
            map2_inner2,
            map2_with_empty,
            map2_shared_outer,
            map2_only_empty,
            m4_l3,
            m4_l2,
            m4_l1,
            map4,
            c_null5,
        ],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // OOM sweep inside `rt_remap_nested` to cover `release_build_stack`, `alloc_tuple` OOM (line 211),
    // `step_build_frame` empty-pmap OOM (line 454), and `build_nested_pmap_iter` OOM (lines 399-400, 412-413)!
    let mut hit_ri_oom = false;
    let base_ri = {
        let mut c0 = RtContext::with_limits(256, 200_000);
        let a1 = ow_scalar(Word::int(1))?;
        let a2 = ow_scalar(Word::int(2))?;
        let a10 = ow_scalar(Word::int(10))?;
        let me = c0.heap.alloc_pmap_owned(&[])?;
        let mi = c0.heap.alloc_pmap_owned(&[(&a2, &a10)])?;
        let m2 = c0.heap.alloc_pmap_owned(&[(&a1, &me), (&a2, &mi)])?;
        let rem = c0.heap.remaining_budget().ok_or("budget")? as u64;
        release_all(&mut c0, vec![a1, a2, a10, me, mi, m2])?;
        200_000 - rem
    };
    for extra in (0u64..=1200).step_by(32) {
        let mut co = RtContext::with_limits(256, base_ri + extra);
        let a1 = ow_scalar(Word::int(1))?;
        let a2 = ow_scalar(Word::int(2))?;
        let a10 = ow_scalar(Word::int(10))?;
        if let Ok(me) = co.heap.alloc_pmap_owned(&[]) {
            if let Ok(mi) = co.heap.alloc_pmap_owned(&[(&a2, &a10)]) {
                if let Ok(m2) = co.heap.alloc_pmap_owned(&[(&a1, &me), (&a2, &mi)]) {
                    let o1 = jit.call_func_owned(f_2_2_pref, &mut co, &[&m2])?;
                    if o1.as_raw_word().as_atom() == Some(atoms.alloc_failed) {
                        hit_ri_oom = true;
                    }
                    co.heap.release(o1)?;
                    let o2 = jit.call_func_owned(f_2_2_pref, &mut co, &[&me])?;
                    co.heap.release(o2)?;
                    if let Ok(m_only_empty) = co.heap.alloc_pmap_owned(&[(&a1, &me)]) {
                        let o3 = jit.call_func_owned(f_2_2_pref, &mut co, &[&m_only_empty])?;
                        co.heap.release(o3)?;
                        co.heap.release(m_only_empty)?;
                    }
                    co.heap.release(m2)?;
                }
                co.heap.release(mi)?;
            }
            co.heap.release(me)?;
        }
        release_all(&mut co, vec![a1, a2, a10])?;
        assert_eq!(co.heap.live_objects(), 0);
    }
    assert!(hit_ri_oom);
    Ok(())
}

// =========================================================================
// 6. `ssa_gen.rs` + `obj_emit.rs` + `ssa_rt_compile.rs`
//    + `tail_lower.rs` + `join_ops.rs` + `str_ops.rs`
// =========================================================================

#[test]
fn ssa_gen_obj_emit_ssa_rt_compile_tail_join_and_str_cover_all_gaps() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let atoms = AtomTable::from_interner(&mut interner);

    // 6a. `ssa_gen.rs`: wavefront kernel with param_count=5 on dims=2 (hits cur load + zero pad),
    //     schedule() + cell_fn(), dep mismatch Err(-2), FrameRing push errors, CollPatch non-const flags/atoms!
    let sched = HyperplaneSchedule::plan(&[1, 1], &[&[1, 0], &[0, 1]])?;
    let insts = vec![
        BodyInst::Param(0),
        BodyInst::Param(1),
        BodyInst::Param(2),
        BodyInst::Param(3),
        BodyInst::Param(4),
        BodyInst::Bin(BodyBinOp::Add, 0, 3),
        BodyInst::Bin(BodyBinOp::Add, 5, 4),
    ];
    let alpha = Digest::from_bytes([1u8; 32]);
    let body = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 5,
        insts: insts.clone(),
        result_slot: 6,
        has_guard_fail: false,
        module_alpha_digest: alpha,
        digest: compute_loop_body_digest(LoopBodyKind::Wavefront2D, 5, &insts, 6, false, alpha),
    };
    let wf_k = compile_wavefront_hyperplane_jit(sched.clone(), &body, OptLevel::Fast)?;
    assert_eq!(wf_k.schedule().dims(), 2);
    let _cb = wf_k.cell_fn();
    let wf_obj = emit_wavefront_hyperplane_object(&sched, &body, OptLevel::Fast)?;
    assert!(!wf_obj.is_empty());
    // Invalid `LoopBodyProgram` hits `body.validate_structural()?` in both JIT and AOT (lines 202, 240)!
    let mut bad_body = body.clone();
    bad_body.result_slot = 999;
    assert!(compile_wavefront_hyperplane_jit(sched.clone(), &bad_body, OptLevel::Fast).is_err());
    assert!(emit_wavefront_hyperplane_object(&sched, &bad_body, OptLevel::Fast).is_err());

    let mut grid = vec![0i64; 4];
    assert_eq!(
        exec_wavefront_hyperplane_jit(&wf_k, &[2, 2], &[&[1, 0, 0]], &mut grid, 1),
        Err(-2)
    );
    assert!(
        exec_wavefront_hyperplane_jit(&wf_k, &[2, 2], &[&[1, 0], &[0, 1]], &mut grid, 1).is_ok()
    );
    // Out-of-bounds grid size hits `Err(rc)` (line 302)!
    assert!(
        exec_wavefront_hyperplane_jit(&wf_k, &[2, 2], &[&[1, 0], &[0, 1]], &mut [], 1).is_err()
    );

    // All 4 `retention_to_abi_tag_cap` arms (lines 308-315) + happy `exec_frame_plan_via_cabi` (lines 364-368)!
    assert_eq!(
        retention_to_abi_tag_cap(ThetaRetentionSpec::InPlaceZero),
        (0, 0)
    );
    assert_eq!(
        retention_to_abi_tag_cap(ThetaRetentionSpec::FixedRing(3)),
        (1, 3)
    );
    assert_eq!(
        retention_to_abi_tag_cap(ThetaRetentionSpec::BoundedHistory(5)),
        (2, 5)
    );
    assert_eq!(
        retention_to_abi_tag_cap(ThetaRetentionSpec::FullHistory),
        (3, 0)
    );

    let fplan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 1,
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("x")),
        }],
        ThetaStepCountSpec::ExactConst(2),
        Some(2),
        false,
        Vec::new(),
        sp,
        &interner,
    )?;
    let mut fctx = RtContext::new(256);
    let ok_got = exec_frame_plan_via_cabi(
        &mut fctx,
        &fplan,
        &[&[Word::int(9)]],
        &[&[Word::int(11)], &[Word::int(22)]],
        1,
        0,
        atoms.out_of_bounds,
    )?;
    assert_eq!(ok_got.as_int(), Some(22));
    let bad_s = exec_frame_plan_via_cabi(
        &mut fctx,
        &fplan,
        &[&[Word::int(1), Word::int(2)]],
        &[],
        0,
        0,
        atoms.out_of_bounds,
    )?;
    assert!(!bad_s.is_unit());
    let bad_f = exec_frame_plan_via_cabi(
        &mut fctx,
        &fplan,
        &[],
        &[&[Word::int(1), Word::int(2)]],
        0,
        0,
        atoms.out_of_bounds,
    )?;
    assert!(!bad_f.is_unit());
    assert_eq!(fctx.heap.live_objects(), 0);

    // 6b. `obj_emit.rs`: encode_port_caps(log=true, pmu=true), malformed ELF errors (lines 146, 189, 248, 258),
    //     MissingEntry (line 394), emit_module_object_with_{backends,exit_reclaim,fuel_and_exit_reclaim}!
    let caps = PortCaps {
        log: true,
        pmu: true,
        ..PortCaps::default()
    };
    let enc_caps = encode_port_caps(&caps);
    assert_eq!(enc_caps, (1 << 4) | (1 << 5));
    assert!(decode_port_caps(enc_caps).pmu);
    assert!(list_elf_symbols(b"not-an-elf").is_err());
    assert!(find_disallowed_symbols(b"not-an-elf", &["zed_kernel"]).is_err());
    assert!(inspect_elf_summary(b"not-an-elf").is_err());
    assert!(check_standalone_elf(b"not-an-elf", &[], None).is_err());

    let mut mb_obj = ModuleBuilder::new();
    let (f_o, r_o, _) =
        mb_obj.begin_function(interner.intern("zed_kernel_probe_fn"), &[], true, sp)?;
    let (_, zo) = mb_obj.emit_const(r_o, ConstVal::Int(1.into()), int_f(), sp)?;
    mb_obj.set_region_results(r_o, &[zo])?;
    let mod_no_entry = mb_obj.finish();
    let rc_no_entry = plan_module_rc(&mod_no_entry)?;
    assert!(
        emit_module_object(
            &mod_no_entry,
            &rc_no_entry,
            None,
            None,
            &AotConfig::default()
        )
        .is_err()
    );
    let mut mod_obj = mod_no_entry;
    mod_obj.entry = Some(f_o);
    let rc_obj = plan_module_rc(&mod_obj)?;
    let share_roots = derive_share_roots(&mod_obj);
    let aot_cfg_o = AotConfig {
        module_name: "zed_kernel_probe".to_owned(),
        emit_dwarf: true,
        emit_main: true,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj_sr = emit_module_object_with_share_roots(
        &mod_obj,
        &rc_obj,
        None,
        Some(&interner),
        &aot_cfg_o,
        &share_roots,
    )?;
    let (_obj_bk, _bk_sum) = emit_module_object_with_backends(
        &mod_obj,
        &rc_obj,
        None,
        Some(&interner),
        &aot_cfg_o,
        &BackendKernelBundle::default(),
    )?;
    let _obj_er = emit_module_object_with_exit_reclaim(
        &mod_obj,
        &rc_obj,
        None,
        Some(&interner),
        &aot_cfg_o,
        ExitReclaimPolicy::ExitNoFreePure,
    )?;
    let _obj_fer = emit_module_object_with_fuel_and_exit_reclaim(
        &mod_obj,
        &rc_obj,
        None,
        Some(&interner),
        &aot_cfg_o,
        &FuelLimits::new(),
        ExitReclaimPolicy::FullTeardownVerify,
    )?;
    let elf_sum = inspect_elf_summary(&obj_sr.bytes)?;
    assert!(elf_sum.total_bytes > 0);
    assert!(check_standalone_elf(&obj_sr.bytes, &[], Some(1)).is_err());
    assert!(check_standalone_elf(&obj_sr.bytes, &["zed_kernel"], None).is_err());
    let hits = find_disallowed_symbols(&obj_sr.bytes, &["zed_kernel"])?;
    assert!(!hits.is_empty());

    // 6c. `tail_lower.rs`: stack-guarded function returning unboxed I64 -> lines 443-445!
    {
        let mut mb_t = ModuleBuilder::new();
        let (f_leaf, r_leaf, _) = mb_t.begin_function(interner.intern("t_leaf"), &[], true, sp)?;
        let (_, z_l) = mb_t.emit_const(r_leaf, ConstVal::Int(1.into()), int_f(), sp)?;
        mb_t.set_region_results(r_leaf, &[z_l])?;
        let (f_top, r_top, _) = mb_t.begin_function(interner.intern("t_top"), &[], true, sp)?;
        let (_, c_res) =
            mb_t.emit_apply(r_top, ApplyTarget::Direct(f_leaf), &[], &[int_f()], sp)?;
        let (_, one) = mb_t.emit_const(r_top, ConstVal::Int(1.into()), int_f(), sp)?;
        let (_, sum) = mb_t.emit_prim(r_top, PrimOp::Add, &[c_res[0], one], int_f(), sp)?;
        mb_t.set_region_results(r_top, &[sum, one])?;
        mb_t.set_entry(f_top);
        let mod_t = mb_t.finish();
        let rc_t = plan_module_rc(&mod_t)?;
        let res_t = JitModule::compile(
            &mod_t,
            &rc_t,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
        );
        assert!(res_t.is_err());
    }

    // 6d. Combined ZIR module covering `ssa_gen.rs` (CollPatch non-const flags/atoms),
    //     `ssa_rt_compile.rs` (1-arg RtCompile + Unit fid), `join_ops.rs` (Group, MapInverse,
    //     MapImage, Classes all 4 modes + default, Discard default + top_down, fueled join),
    //     and `str_ops.rs` (CodecApply, StrSplit/Lower/Upper/Trim, CastToInt/F64/F32 fast paths)!
    let mut mb = ModuleBuilder::new();
    let p_any = [p_unk()];
    let p_any2 = [p_unk(), p_unk()];
    let p_any3 = [p_unk(), p_unk(), p_unk()];

    let (f_cp1, r_cp1, v_cp1) =
        mb.begin_function(interner.intern("cp_param"), &p_any3, true, sp)?;
    let (_, cp1) = mb.emit_prim(
        r_cp1,
        PrimOp::CollPatch,
        &[v_cp1[0], v_cp1[1], v_cp1[2], v_cp1[2]],
        any_f(),
        sp,
    )?;
    mb.set_region_results(r_cp1, &[cp1])?;

    let (f_cp2, r_cp2, v_cp2) =
        mb.begin_function(interner.intern("cp_nonconst"), &p_any2, true, sp)?;
    let (_, add_nc) = mb.emit_prim(r_cp2, PrimOp::Add, &[v_cp2[0], v_cp2[1]], any_f(), sp)?;
    let (_, cp2) = mb.emit_prim(
        r_cp2,
        PrimOp::CollPatch,
        &[v_cp2[0], v_cp2[1], add_nc, add_nc],
        any_f(),
        sp,
    )?;
    mb.set_region_results(r_cp2, &[cp2])?;

    let (f_cp3, r_cp3, v_cp3) =
        mb.begin_function(interner.intern("cp_boolconst"), &p_any2, true, sp)?;
    let (_, bc_v) = mb.emit_const(r_cp3, ConstVal::Bool(true), bool_f(), sp)?;
    let (_, cp3) = mb.emit_prim(
        r_cp3,
        PrimOp::CollPatch,
        &[v_cp3[0], v_cp3[1], bc_v, bc_v],
        any_f(),
        sp,
    )?;
    // Also hit `const_i64` (Int), `const_atom_id` (Atom), and `pmap_patch` / `pvec_splice` in `ssa_gen.rs`!
    let (_, c_pmap) = mb.emit_const(r_cp3, ConstVal::Int(1.into()), int_f(), sp)?;
    let (_, c_splice) = mb.emit_const(r_cp3, ConstVal::Int(2.into()), int_f(), sp)?;
    let (_, c_atom) = mb.emit_const(
        r_cp3,
        ConstVal::Atom(interner.intern("typeMismatch")),
        any_f(),
        sp,
    )?;
    let (_, cp4) = mb.emit_prim(
        r_cp3,
        PrimOp::CollPatch,
        &[cp3, v_cp3[1], c_pmap, c_atom],
        any_f(),
        sp,
    )?;
    let (_, cp5) = mb.emit_prim(
        r_cp3,
        PrimOp::CollPatch,
        &[cp4, v_cp3[1], c_splice, c_atom],
        any_f(),
        sp,
    )?;
    mb.set_region_results(r_cp3, &[cp5])?;

    // ssa_rt_compile: Unit fid -> iconst -1 (arity AtLeast(4))
    let (f_rtc, r_rtc, _) = mb.begin_function(interner.intern("rtc_unit1"), &[], true, sp)?;
    let (_, u_v) = mb.emit_const(r_rtc, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, rtc_out) =
        mb.emit_prim(r_rtc, PrimOp::RtCompile, &[u_v, u_v, u_v, u_v], any_f(), sp)?;
    mb.set_region_results(r_rtc, &[rtc_out])?;

    // join_ops: Group, MapInverse, MapImage, Classes (all 4 modes), Discard (bottom_up + top_down)
    let mut pending_remaps: Vec<NodeRemapInfo> = Vec::new();
    let (f_grp, r_grp, v_grp) = mb.begin_function(interner.intern("j_grp"), &p_any2, true, sp)?;
    let (nid_grp, g_out) = mb.emit_prim(r_grp, PrimOp::Group, &v_grp, any_f(), sp)?;
    pending_remaps.push(NodeRemapInfo {
        node: nid_grp,
        op: ZirRemapOp::Group,
        cert: Some(id_cert()),
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    mb.set_region_results(r_grp, &[g_out])?;

    let (f_inv_m, r_im, v_im) = mb.begin_function(interner.intern("j_inv"), &p_any, true, sp)?;
    let (_, im_out) = mb.emit_prim(r_im, PrimOp::MapInverse, &v_im, any_f(), sp)?;
    mb.set_region_results(r_im, &[im_out])?;

    let (f_img, r_img, v_img) = mb.begin_function(interner.intern("j_img"), &p_any, true, sp)?;
    let (_, img_out) = mb.emit_prim(r_img, PrimOp::MapImage, &v_img, any_f(), sp)?;
    mb.set_region_results(r_img, &[img_out])?;

    let class_modes = [
        ZirClassesMode::PairSeq,
        ZirClassesMode::PairSet,
        ZirClassesMode::LinkMap,
        ZirClassesMode::AdjMap,
    ];
    for (idx, mode) in class_modes.into_iter().enumerate() {
        let (_, rc_fn, vc_fn) =
            mb.begin_function(interner.intern(&format!("j_cls_{idx}")), &p_any, true, sp)?;
        let (nid, co) = mb.emit_prim(rc_fn, PrimOp::Classes, &vc_fn, any_f(), sp)?;
        pending_remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Classes(mode),
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        mb.set_region_results(rc_fn, &[co])?;
    }

    let (_, r_d0, v_d0) = mb.begin_function(interner.intern("j_disc_bu"), &p_any2, true, sp)?;
    let (nid_d0, d0_out) = mb.emit_prim(r_d0, PrimOp::Discard, &v_d0, any_f(), sp)?;
    pending_remaps.push(NodeRemapInfo {
        node: nid_d0,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    mb.set_region_results(r_d0, &[d0_out])?;

    let (_, r_dt, v_dt) = mb.begin_function(interner.intern("j_disc_td"), &p_any2, true, sp)?;
    let (nid_dt, dt_out) = mb.emit_prim(r_dt, PrimOp::Discard, &v_dt, any_f(), sp)?;
    pending_remaps.push(NodeRemapInfo {
        node: nid_dt,
        op: ZirRemapOp::Discard { top_down: true },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::DropExplicit,
        may_collide: false,
    });
    mb.set_region_results(r_dt, &[dt_out])?;

    // str_ops: CodecApply, StrSplit, StrLower, StrUpper, StrTrim, CastToInt/F64/F32 fast paths!
    let (_, r_ca, v_ca) = mb.begin_function(interner.intern("s_codec"), &p_any3, true, sp)?;
    let (_, ca_o) = mb.emit_prim(r_ca, PrimOp::CodecApply, &v_ca, any_f(), sp)?;
    mb.set_region_results(r_ca, &[ca_o])?;

    let (_, r_sp, v_sp) = mb.begin_function(interner.intern("s_split"), &p_any2, true, sp)?;
    let (_, sp_o) = mb.emit_prim(r_sp, PrimOp::StrSplit, &v_sp, any_f(), sp)?;
    mb.set_region_results(r_sp, &[sp_o])?;

    // Cover all remaining join_ops & str_ops in single crate hash!
    let (_, r_jall, v_jall) = mb.begin_function(
        interner.intern("j_all_ops"),
        &[p_unk(), p_unk(), p_unk(), p_unk()],
        true,
        sp,
    )?;
    let (_, sm) = mb.emit_prim(r_jall, PrimOp::SeqMake, &[v_jall[0]], any_f(), sp)?;
    let (_, sc) = mb.emit_prim(r_jall, PrimOp::SeqConcat, &[sm, v_jall[1]], any_f(), sp)?;
    let (_, ss) = mb.emit_prim(
        r_jall,
        PrimOp::SeqSlice,
        &[sc, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    let (_, sbk) = mb.emit_prim(
        r_jall,
        PrimOp::SeqSliceByKey,
        &[ss, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    let (_, sso) = mb.emit_prim(r_jall, PrimOp::SeqSort, &[sbk, v_jall[1]], any_f(), sp)?;
    let (_, scb) = mb.emit_prim(r_jall, PrimOp::SeqChunkBy, &[sso, v_jall[1]], any_f(), sp)?;
    let arr_int_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_f64_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (_, srs1) = mb.emit_prim(
        r_jall,
        PrimOp::SeqRangeSummary,
        &[scb, v_jall[1], v_jall[2]],
        arr_int_f,
        sp,
    )?;
    let (_, srs2) = mb.emit_prim(
        r_jall,
        PrimOp::SeqRangeSummary,
        &[srs1, v_jall[1], v_jall[2]],
        arr_f64_f,
        sp,
    )?;
    let (_, sov) = mb.emit_prim(r_jall, PrimOp::SeqOrderedValues, &[srs2], any_f(), sp)?;
    let (_, psc) = mb.emit_prim(
        r_jall,
        PrimOp::PrefixScan,
        &[sov, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    let (_, j3) = mb.emit_prim(
        r_jall,
        PrimOp::Join3,
        &[psc, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    let (_, jd) = mb.emit_prim(
        r_jall,
        PrimOp::JoinDiff,
        &[j3, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    let (_, jn) = mb.emit_prim(
        r_jall,
        PrimOp::JoinNWay,
        &[jd, v_jall[1], v_jall[2]],
        any_f(),
        sp,
    )?;
    mb.set_region_results(r_jall, &[jn])?;

    for (name, op) in [
        ("s_low", PrimOp::StrLower),
        ("s_upp", PrimOp::StrUpper),
        ("s_trm", PrimOp::StrTrim),
        ("s_fcp", PrimOp::StrFromCodepoint),
        ("s_len", PrimOp::StrLen),
        ("s_blen", PrimOp::StrByteLen),
        ("s_bts", PrimOp::StrBytes),
        ("s_fbts", PrimOp::StrFromBytes),
        ("s_cps", PrimOp::StrCodepoints),
        ("s_cstr", PrimOp::CastToStr),
        ("s_cf32s", PrimOp::CastF32ToStr),
    ] {
        let (_, r_s, v_s) = mb.begin_function(interner.intern(name), &p_any, true, sp)?;
        let (_, so) = mb.emit_prim(r_s, op, &v_s, any_f(), sp)?;
        mb.set_region_results(r_s, &[so])?;
    }
    let (_, r_s2, v_s2) = mb.begin_function(interner.intern("s_char_byte"), &p_any3, true, sp)?;
    let (_, sca) = mb.emit_prim(r_s2, PrimOp::StrCharAt, &[v_s2[0], v_s2[1]], any_f(), sp)?;
    let (_, sba) = mb.emit_prim(r_s2, PrimOp::StrByteAt, &[v_s2[0], v_s2[1]], any_f(), sp)?;
    let (_, ssl) = mb.emit_prim(
        r_s2,
        PrimOp::StrSlice,
        &[v_s2[0], v_s2[1], v_s2[2]],
        any_f(),
        sp,
    )?;
    let (_, s2_out) = mb.emit_prim(r_s2, PrimOp::TupleMake, &[sca, sba, ssl], any_f(), sp)?;
    mb.set_region_results(r_s2, &[s2_out])?;

    let i64_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(0.into()),
            hi: Some(100.into()),
        }));
    let (f_casts, r_cs, v_cs) = mb.begin_function(
        interner.intern("s_casts"),
        &[
            ParamSpec::new(i64_f.clone()),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F32),
            p_unk(),
        ],
        true,
        sp,
    )?;
    let (_, ci) = mb.emit_prim(r_cs, PrimOp::CastToInt, &[v_cs[0]], i64_f, sp)?;
    let (_, ci_w) = mb.emit_prim(r_cs, PrimOp::CastToInt, &[v_cs[3]], any_f(), sp)?;
    let (_, cf64_f64) = mb.emit_prim(r_cs, PrimOp::CastToF64, &[v_cs[1]], f64_f(), sp)?;
    let (_, cf64_f32) = mb.emit_prim(r_cs, PrimOp::CastToF64, &[v_cs[2]], f64_f(), sp)?;
    let (_, cf64_i) = mb.emit_prim(r_cs, PrimOp::CastToF64, &[ci], f64_f(), sp)?;
    let (_, cf64_w) = mb.emit_prim(r_cs, PrimOp::CastToF64, &[v_cs[3]], any_f(), sp)?;
    let (_, cf32_f32) = mb.emit_prim(r_cs, PrimOp::CastToF32, &[v_cs[2]], f32_f(), sp)?;
    let (_, cf32_f64) = mb.emit_prim(r_cs, PrimOp::CastToF32, &[v_cs[1]], f32_f(), sp)?;
    let (_, cf32_i) = mb.emit_prim(r_cs, PrimOp::CastToF32, &[ci], f32_f(), sp)?;
    let (_, cf32_w) = mb.emit_prim(r_cs, PrimOp::CastToF32, &[v_cs[3]], any_f(), sp)?;
    let (_, sum_f) = mb.emit_prim(r_cs, PrimOp::Add, &[cf64_f64, cf64_f32], f64_f(), sp)?;
    let (_, sum_f2) = mb.emit_prim(r_cs, PrimOp::Add, &[sum_f, cf64_i], f64_f(), sp)?;
    let (_, tup_out) = mb.emit_prim(
        r_cs,
        PrimOp::TupleMake,
        &[ci_w, sum_f2, cf64_w, cf32_f32, cf32_f64, cf32_i, cf32_w],
        any_f(),
        sp,
    )?;
    mb.set_region_results(r_cs, &[tup_out])?;

    let _ = (f_cp1, f_cp2, f_cp3, f_rtc, f_inv_m, f_img, f_casts);
    mb.set_entry(f_grp);
    let mut mod_mix = mb.finish();
    mod_mix.remaps.extend(pending_remaps);
    let rc_mix = plan_module_rc(&mod_mix)?;

    let mut fuel_mix = FuelLimits::new();
    fuel_mix.insert(f_grp, 100);
    let _jit_mix = JitModule::compile_with_fuel(
        &mod_mix,
        &rc_mix,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
        &fuel_mix,
    )?;
    let obj_mix = emit_module_object_with_fuel(
        &mod_mix,
        &rc_mix,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
        &fuel_mix,
    )?;
    assert!(!obj_mix.bytes.is_empty());
    Ok(())
}

// =========================================================================
// 7. `rt_archive.rs`: archive_cache_key + safe subprocess env coverage
// =========================================================================

#[test]
fn rt_archive_covers_cache_key_and_toolchain_resolution() -> TestRes {
    if std::env::var_os("ZED_W2_RT_ARCHIVE_CHILD").is_some() {
        let tmp = TempDirGuard::new("rt_arch_child")?;
        let cfg = RuntimeArchiveConfig {
            workspace_root: Some(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")),
            cache_dir: Some(tmp.path().to_path_buf()),
        };
        if std::env::var_os("ZED_W2_RT_ARCHIVE_BUILD").is_some() {
            let res = ensure_runtime_archive(&cfg);
            assert!(res.is_err());
        } else {
            let key_res = archive_cache_key(&cfg);
            assert!(key_res.is_err());
        }
        return Ok(());
    }

    let key = archive_cache_key(&RuntimeArchiveConfig::default())?;
    assert_eq!(key.len(), 64);

    let exe = std::env::current_exe()?;
    let st1 = Command::new(&exe)
        .arg("--exact")
        .arg("rt_archive_covers_cache_key_and_toolchain_resolution")
        .arg("--nocapture")
        .env("ZED_W2_RT_ARCHIVE_CHILD", "1")
        .env("RUSTC", "/nonexistent_w2_dir/rustc")
        .env("CARGO_HOME", "/nonexistent_w2_dir/cargo_home")
        .env("HOME", "")
        .env("PATH", "")
        .status()?;
    assert!(st1.success());

    let rustc_out = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()?;
    if rustc_out.status.success() {
        let sysroot = String::from_utf8_lossy(&rustc_out.stdout).trim().to_owned();
        let rustc_bin = PathBuf::from(&sysroot).join("bin").join("rustc");
        if rustc_bin.is_file() {
            let st2 = Command::new(&exe)
                .arg("--exact")
                .arg("rt_archive_covers_cache_key_and_toolchain_resolution")
                .arg("--nocapture")
                .env("ZED_W2_RT_ARCHIVE_CHILD", "1")
                .env("ZED_W2_RT_ARCHIVE_BUILD", "1")
                .env("RUSTC", &rustc_bin)
                .env("CARGO", "/nonexistent_w2_dir/cargo")
                .env("CARGO_HOME", "/nonexistent_w2_dir/cargo_home")
                .env("HOME", "")
                .env("PATH", "")
                .status()?;
            assert!(st2.success());
        }
    }
    Ok(())
}

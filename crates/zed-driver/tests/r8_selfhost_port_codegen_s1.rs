//! Hygiene, `CanonFmt(DotAssign)`, 100% 67-file `Mirrors:` coverage, transitive reachability,
//! zero-diagnostic typechecks, live Rust-vs-Zed differential parity against `zed_codegen::*`,
//! live source-mutation negative control, and 4-way `< 1 MB` stripped AOT ELF audit for
//! `zed/selfhost/codegen/` Shard 1 (`abi_dual.rs .. lib.rs`).

#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_codegen_s1/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;

use helpers::{
    Oracle, StagedWorkspace, TestRes, check_canon_fmt, check_file_hygiene, codegen_dir,
    codegen_module, dot_pkg_config, hex_bytes, typecheck_batch, zed_files,
};
use zed_codegen::abi_dual::{
    DualNicheContext, TaggedWord, classify_dual_niche, compute_layout_witness, decode_niche_word,
    encode_niche_word, niche_raw_skips_rc,
};
use zed_codegen::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind, NewtonFuncKind,
    PolyEvalScheme, RemezFuncKind, RemezSpec, plan_bilinear_kernel, select_newton_plan,
    select_remez_plan,
};
use zed_codegen::c_abi::{
    ALL_C_ABI_TARGETS, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CPrim, CTypeArena,
    LayoutAttr, LayoutCache, classify_call_abi, compute_call_abi_digest, compute_type_abi_digest,
    solve_type_layout,
};
use zed_codegen::ffi_call::{
    ForeignExecutionModel, ForeignImportDecl, ForeignParamMarshaling, ForeignReturnMarshaling,
    NativeAuditMode, NativeLibraryArtifact, ObjectSymbolRecord, SealedBoundaryPolicy,
    SymbolBinding, SymbolVisibility, audit_dt_needed_closure, audit_sealed_object_symbols,
    compute_variant_manifest_digest, extract_elf_rpaths, hash_native_bytes, lower_foreign_call,
    parse_native_bundle_lock,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_abi_dump_json, emit_c_header, emit_c_wrappers, plan_c_exports,
};
use zed_codegen::intrinsics::{
    TargetIntrinsicLowering, effective_intrinsic_lowering, target_intrinsic_lowering,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{AtomTable, COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_jit, run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::ffi_arena::{DLDataType, DLDevice};
use zed_zir::{
    CpuTierSpec, DomainSummary, IntInterval, IntrinsicId, TargetArch, ZirType, cpu_feat,
};

const SHARD1_RUST_FILES: [&str; 67] = [
    "abi_dual.rs",
    "abi_dual/clif.rs",
    "abi_dual/codec.rs",
    "abi_dual/model.rs",
    "abi_dual/niche.rs",
    "abi_dual/plan.rs",
    "abi_map.rs",
    "approx_math.rs",
    "approx_math/coeffs.rs",
    "approx_math/emit.rs",
    "approx_math/exec.rs",
    "approx_math/ir_bilinear.rs",
    "approx_math/ir_common.rs",
    "approx_math/ir_pwl_newton.rs",
    "approx_math/ir_remez.rs",
    "approx_math/model.rs",
    "approx_math/plan.rs",
    "approx_math/plan_pwl.rs",
    "approx_math/reference.rs",
    "approx_math/types.rs",
    "atom_table.rs",
    "c_abi.rs",
    "c_abi/classify.rs",
    "c_abi/classify_targets.rs",
    "c_abi/emit.rs",
    "c_abi/emit_decl.rs",
    "c_abi/emit_declarator.rs",
    "c_abi/error.rs",
    "c_abi/layout.rs",
    "c_abi/layout_struct.rs",
    "c_abi/layout_union.rs",
    "c_abi/prim.rs",
    "c_abi/target.rs",
    "c_abi/types.rs",
    "closure_gen.rs",
    "code_inspect.rs",
    "coll_ops.rs",
    "dwarf5.rs",
    "dwarf5/frame.rs",
    "dwarf5_read.rs",
    "ffi_call.rs",
    "ffi_call/elf_note.rs",
    "ffi_call/error.rs",
    "ffi_call/native_lock.rs",
    "ffi_call/plan.rs",
    "ffi_call/plan_digest.rs",
    "ffi_call/plan_types.rs",
    "ffi_call/seal.rs",
    "ffi_call/seal_paths.rs",
    "ffi_call/variants.rs",
    "ffi_export.rs",
    "ffi_export/emit_helpers.rs",
    "ffi_export/emit_wrapper.rs",
    "ffi_export/header.rs",
    "ffi_export/header_layout.rs",
    "ffi_export/plan.rs",
    "ffi_export/plan_wrapper.rs",
    "ffi_export/spec.rs",
    "ffi_export/spec_validate.rs",
    "gpu.rs",
    "gpu/schedule.rs",
    "intrinsics.rs",
    "intrinsics_emit.rs",
    "intrinsics_emit/dispatch.rs",
    "jit.rs",
    "join_ops.rs",
    "lib.rs",
];

#[test]
fn every_codegen_s1_file_meets_hygiene_and_canon_fmt() -> TestRes {
    let base = codegen_dir();
    let files = zed_files(&base)?;
    assert!(files.len() >= 70, "expected >= 70 .zed files in codegen/");
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn all_67_shard1_rust_files_are_mirrored_and_transitively_reached() -> TestRes {
    let base = codegen_dir();
    let files = zed_files(&base)?;
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = codegen_module(path)?;
        let src = fs::read_to_string(path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-codegen/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
        let mut imps = BTreeSet::new();
        for line in src.lines() {
            if let Some(rest) = line.trim().strip_prefix("import codegen.") {
                let end = rest
                    .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
                    .unwrap_or(rest.len());
                let raw = rest[..end].trim_end_matches('.');
                if !raw.is_empty() {
                    imps.insert(format!("codegen.{raw}"));
                }
            }
        }
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    for expected in SHARD1_RUST_FILES {
        assert!(
            mirrored.contains(expected),
            "missing `Mirrors:` for crates/zed-codegen/src/{expected}"
        );
    }
    let roots = [
        "codegen.shard1",
        "codegen.shard2",
        "codegen.shard3",
        "codegen.delta_sync",
        "codegen.low_float_emit",
        "codegen.low_float_emit.encoders",
        "codegen.ssa_flat_field_load",
        "codegen.ssa_flat_licm",
        "codegen.ssa_theta_dispatch",
        "codegen.ssa_prim_boxed",
        "codegen.match_plan.skip",
        "codegen.ssa_prim_domain",
        "codegen.ssa_flat_mut",
        "codegen.ssa_range_opt",
        "codegen.ssa_slp",
        "codegen.ssa_bytes_fast",
        "codegen.ssa_loop_prealloc",
        "codegen.scalar_ret",
        "codegen.tests_s1.probe_abi",
        "codegen.tests_s1.probe_approx_gpu_intr",
        "codegen.tests_s1.probe_c_abi_dwarf",
        "codegen.tests_s1.probe_ffi",
        "codegen.tests_s2.probe_linalg",
        "codegen.tests_s2.probe_mlir_loop",
        "codegen.tests_s2.probe_proof_match",
        "codegen.tests_s2.probe_quant_par_rt",
        "codegen.tests_s3.probe_rt_ops",
        "codegen.tests_s3.probe_simd",
        "codegen.tests_s3.probe_strategy",
        "codegen.tests_s3.probe_wasm_ssa",
    ];
    let mut visited = BTreeSet::new();
    let mut q = VecDeque::new();
    for r in roots {
        if all_mods.contains(r) && visited.insert(r.to_owned()) {
            q.push_back(r.to_owned());
        }
    }
    while let Some(cur) = q.pop_front() {
        if let Some(nxts) = edges.get(&cur) {
            for nxt in nxts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    q.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(unreached.is_empty(), "unreached modules: {unreached:?}");
    Ok(())
}

#[test]
fn zero_diagnostic_typecheck_all_codegen_s1_modules() -> TestRes {
    let files = zed_files(&codegen_dir())?;
    let groups = 4usize;
    let per = files.len().div_ceil(groups);
    for g in 0..groups {
        let lo = (g * per).min(files.len());
        let hi = ((g + 1) * per).min(files.len());
        typecheck_batch(&format!("tc{g}"), &files[lo..hi])?;
    }
    Ok(())
}

#[test]
fn differential_parity_abi_tables_niche_and_approx_math() -> TestRes {
    let glue = r#"//! Differential probe driver for ABI tables, niche codecs, approx_math, and intrinsics.
import codegen.tests_s1.probe_abi as p_abi;

import codegen.tests_s1.probe_approx_gpu_intr as p_app;

/// Forwards `probe_atom_table_default_hex`.
probe_atom_table_default_hex() -> Utf8String = p_abi.probe_atom_table_default_hex();

/// Forwards `probe_atom_table_interned_hex`.
probe_atom_table_interned_hex() -> Utf8String = p_abi.probe_atom_table_interned_hex();

/// Forwards `probe_abi_dual_witness_hex`.
probe_abi_dual_witness_hex(kind_id: int) -> Utf8String = p_abi.probe_abi_dual_witness_hex(kind_id);

/// Forwards `probe_abi_dual_niche_roundtrip`.
probe_abi_dual_niche_roundtrip(is_atom: bool, val: int) -> Utf8String = p_abi.probe_abi_dual_niche_roundtrip(
  is_atom,
  val,
);

/// Forwards `probe_abi_and_runtime_surfaces`.
probe_abi_and_runtime_surfaces() -> Utf8String = p_abi.probe_abi_and_runtime_surfaces();

/// Forwards `probe_approx_remez_exp_digest`.
probe_approx_remez_exp_digest() -> Utf8String = p_app.probe_approx_remez_exp_digest();

/// Forwards `probe_approx_newton_rcp_digest`.
probe_approx_newton_rcp_digest() -> Utf8String = p_app.probe_approx_newton_rcp_digest();

/// Forwards `probe_approx_bilinear_digest`.
probe_approx_bilinear_digest() -> Utf8String = p_app.probe_approx_bilinear_digest();

/// Forwards `probe_approx_gpu_intrinsics_all`.
probe_approx_gpu_intrinsics_all() -> Utf8String = p_app.probe_approx_gpu_intrinsics_all();

/// Entry point.
main() -> int {
  1
}
"#;
    let sh = Oracle::compile(
        "diff_abi_approx",
        glue,
        &[
            "probe_atom_table_default_hex",
            "probe_atom_table_interned_hex",
            "probe_abi_dual_witness_hex",
            "probe_abi_dual_niche_roundtrip",
            "probe_abi_and_runtime_surfaces",
            "probe_approx_remez_exp_digest",
            "probe_approx_newton_rcp_digest",
            "probe_approx_bilinear_digest",
            "probe_approx_gpu_intrinsics_all",
        ],
    )?;

    assert_eq!(
        sh.call_str("probe_atom_table_default_hex", &[])?,
        hex_bytes(&AtomTable::default().to_le_bytes()),
    );
    let mut rust_int = Interner::new();
    let rust_tbl = AtomTable::from_interner(&mut rust_int);
    assert_eq!(
        sh.call_str("probe_atom_table_interned_hex", &[])?,
        hex_bytes(&rust_tbl.to_le_bytes()),
    );

    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    let expected_w = [
        compute_layout_witness(&ZirType::Int, Some(&dom)),
        compute_layout_witness(&ZirType::F64, None),
        compute_layout_witness(&ZirType::Array(Box::new(ZirType::Int)), None),
        compute_layout_witness(&ZirType::Unknown, None),
    ];
    for (idx, w) in expected_w.iter().enumerate() {
        let got = sh.call_str(
            "probe_abi_dual_witness_hex",
            &[Value::Int(Int::from(idx as i64))],
        )?;
        assert_eq!(got, hex_bytes(&w.layout_digest), "witness {idx}");
    }

    let niche_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(7)))]);
    let niche_dom =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(1_000_000)));
    let nplan = classify_dual_niche(&niche_ty, Some(&niche_dom), DualNicheContext::default());
    for (is_atom, val) in [(false, 42_i64), (true, 7_i64)] {
        let tw = if is_atom {
            TaggedWord::atom(val as u32)
        } else {
            TaggedWord::int(val)
        };
        let raw = encode_niche_word(&nplan, tw)?;
        let dec = decode_niche_word(&nplan, raw)?;
        let skips = usize::from(niche_raw_skips_rc(&nplan, raw));
        let exp = format!("{raw}:{}:{}:{skips}", dec.tag, dec.payload);
        let got = sh.call_str(
            "probe_abi_dual_niche_roundtrip",
            &[Value::Bool(is_atom), Value::Int(Int::from(val))],
        )?;
        assert_eq!(got, exp);
    }

    let r_exp = select_remez_plan(
        "k_exp",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: ApproxDomain::new(-0.25, 0.25)?,
            budget: ApproxBudget::Abs(1.0e-6),
            scheme: PolyEvalScheme::Horner,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    let r_exp_str = match &r_exp.op {
        zed_codegen::approx_math::ApproxMathOp::RemezPoly {
            degree,
            elide_range_reduction,
            ..
        } => format!(
            "{degree}:{}:{}",
            usize::from(*elide_range_reduction),
            hex_bytes(&r_exp.plan_digest)
        ),
        _ => unreachable!(),
    };
    assert_eq!(
        sh.call_str("probe_approx_remez_exp_digest", &[])?,
        r_exp_str
    );

    let r_rcp = select_newton_plan(
        "k_rcp",
        NewtonFuncKind::Rcp,
        ApproxFloatKind::F64,
        ApproxBudget::Rel(1.0e-5),
        TargetKind::X86_64Avx2,
        false,
    )?;
    let r_rcp_str = match &r_rcp.op {
        zed_codegen::approx_math::ApproxMathOp::NewtonRefine { strategy, .. } => {
            let it = match strategy {
                zed_codegen::approx_math::NewtonStrategy::Refined { iterations } => {
                    i64::from(*iterations)
                }
                zed_codegen::approx_math::NewtonStrategy::ExactIeeeFallback => -1,
            };
            format!("{it}:{}", hex_bytes(&r_rcp.plan_digest))
        }
        _ => unreachable!(),
    };
    assert_eq!(
        sh.call_str("probe_approx_newton_rcp_digest", &[])?,
        r_rcp_str
    );

    let r_bi = plan_bilinear_kernel(
        "k_strassen",
        BilinearKernelKind::StrassenWinograd2x2I64,
        TargetKind::X86_64Avx2,
        false,
        false,
    )?;
    assert_eq!(
        sh.call_str("probe_approx_bilinear_digest", &[])?,
        hex_bytes(&r_bi.plan_digest),
    );

    let nat_v3 = IntrinsicId::ALL
        .iter()
        .filter(|&&id| {
            target_intrinsic_lowering(TargetArch::X86_64, cpu_feat::X86_V3, id).is_native()
        })
        .count();
    let tier_dit = CpuTierSpec {
        name: "x86_v3".to_owned(),
        arch: TargetArch::X86_64,
        req_mask: cpu_feat::X86_V3 | cpu_feat::DIT_DOIT,
        vector_width_bits: 256,
        ct_dit_active: true,
    };
    let cs_sqrt = usize::from(matches!(
        effective_intrinsic_lowering(TargetArch::X86_64, &tier_dit, IntrinsicId::MathSqrt, true),
        TargetIntrinsicLowering::FallbackToZedBody
    ));
    assert_eq!(
        sh.call_str("probe_approx_gpu_intrinsics_all", &[])?,
        format!("1:2:2:1:1:1:{nat_v3}:{cs_sqrt}:1:fma"),
    );
    assert_eq!(
        sh.call_str("probe_abi_and_runtime_surfaces", &[])?,
        "1:1:2:vcode:1:1:3:42:1:23:21",
    );
    Ok(())
}

#[test]
fn differential_parity_c_abi_dwarf5_ffi_call_and_ffi_export() -> TestRes {
    let glue = r#"//! Differential probe driver for `c_abi`, `dwarf5`, `ffi_call`, and `ffi_export`.
import codegen.tests_s1.probe_c_abi_dwarf as p_cd;

import codegen.tests_s1.probe_ffi as p_ffi;

/// Forwards `probe_c_abi_struct_layout`.
probe_c_abi_struct_layout(target_idx: int, is_cpp: bool) -> Utf8String = p_cd.probe_c_abi_struct_layout(
  target_idx,
  is_cpp,
);

/// Forwards `probe_c_abi_call_digest`.
probe_c_abi_call_digest(target_idx: int) -> Utf8String = p_cd.probe_c_abi_call_digest(target_idx);

/// Forwards `probe_c_abi_composites`.
probe_c_abi_composites() -> Utf8String = p_cd.probe_c_abi_composites();

/// Forwards `probe_dwarf5_roundtrip_count`.
probe_dwarf5_roundtrip_count(n: int) -> int = p_cd.probe_dwarf5_roundtrip_count(n);

/// Forwards `probe_ffi_call_plan_digest`.
probe_ffi_call_plan_digest() -> Utf8String = p_ffi.probe_ffi_call_plan_digest();

/// Forwards `probe_ffi_call_closure_digest`.
probe_ffi_call_closure_digest() -> Utf8String = p_ffi.probe_ffi_call_closure_digest();

/// Forwards `probe_ffi_call_seal_and_variants`.
probe_ffi_call_seal_and_variants() -> Utf8String = p_ffi.probe_ffi_call_seal_and_variants();

/// Forwards `probe_ffi_export_bundle_digest`.
probe_ffi_export_bundle_digest() -> Utf8String = p_ffi.probe_ffi_export_bundle_digest();

/// Forwards `probe_variant_lookup_fixed`.
probe_variant_lookup_fixed(idx: int) -> int = p_ffi.probe_variant_lookup_fixed(idx);

/// Entry point.
main() -> int {
  1
}
"#;
    let sh = Oracle::compile(
        "diff_c_abi_ffi",
        glue,
        &[
            "probe_c_abi_struct_layout",
            "probe_c_abi_call_digest",
            "probe_c_abi_composites",
            "probe_dwarf5_roundtrip_count",
            "probe_ffi_call_plan_digest",
            "probe_ffi_call_closure_digest",
            "probe_ffi_call_seal_and_variants",
            "probe_ffi_export_bundle_digest",
            "probe_variant_lookup_fixed",
        ],
    )?;

    for (tidx, &target) in ALL_C_ABI_TARGETS.iter().enumerate() {
        for is_cpp in [false, true] {
            let std = if is_cpp {
                AbiStandard::Cpp11
            } else {
                AbiStandard::C11
            };
            let mut a = CTypeArena::new();
            let t_u8 = a.prim(CPrim::U8);
            let t_i64 = a.prim(CPrim::I64);
            let t_u32 = a.prim(CPrim::U32);
            let t_st = a.c_struct(
                "Packet",
                vec![
                    CFieldDef::new("a", t_u8),
                    CFieldDef::new("b", t_i64),
                    CFieldDef::new("flags", t_u32).with_bits(5),
                    CFieldDef::new("mode", t_u32).with_bits(3),
                ],
                LayoutAttr::DEFAULT,
            );
            let mut cache = LayoutCache::new(target, std);
            let lay = cache.solve_type(&a, t_st)?.clone();
            let dig = compute_type_abi_digest(&a, &cache, t_st)?;
            let exp = format!(
                "{}:{}:{}:{}",
                lay.size,
                lay.align,
                lay.fields[1].offset,
                dig.to_hex()
            );
            let got = sh.call_str(
                "probe_c_abi_struct_layout",
                &[Value::Int(Int::from(tidx as i64)), Value::Bool(is_cpp)],
            )?;
            assert_eq!(got, exp, "c_abi struct mismatch on {target:?}/{std:?}");
        }

        let mut a = CTypeArena::new();
        let t_f64 = a.prim(CPrim::F64);
        let t_i64 = a.prim(CPrim::I64);
        let t_v2 = a.c_struct(
            "Vec2",
            vec![CFieldDef::new("x", t_f64), CFieldDef::new("y", t_f64)],
            LayoutAttr::DEFAULT,
        );
        let sig = CFnPtrSig {
            params: vec![t_v2, t_i64],
            ret: t_v2,
            variadic: false,
        };
        let mut cache = LayoutCache::new(target, AbiStandard::C11);
        let plan = classify_call_abi(&a, &mut cache, &sig)?;
        let dig = compute_call_abi_digest(&a, &cache, t_v2, &plan)?;
        let exp = format!(
            "{}:{}:{}",
            plan.shadow_space_bytes,
            plan.stack_arg_bytes,
            dig.to_hex()
        );
        let got = sh.call_str(
            "probe_c_abi_call_digest",
            &[Value::Int(Int::from(tidx as i64))],
        )?;
        assert_eq!(got, exp, "c_abi call mismatch on {target:?}");
    }

    assert_eq!(sh.call_str("probe_c_abi_composites", &[])?, "16:20:1");
    assert_eq!(
        sh.call_int("probe_dwarf5_roundtrip_count", &[Value::Int(Int::from(12))])?,
        12
    );

    let mut a = CTypeArena::new();
    let t_i8 = a.prim(CPrim::I8);
    let t_cstr = a.ptr(t_i8, true, true);
    let t_i32 = a.prim(CPrim::I32);
    let decl = ForeignImportDecl {
        library: "sqlite3".to_owned(),
        symbol: "sqlite3_open".to_owned(),
        sig: CFnPtrSig {
            params: vec![t_cstr],
            ret: t_i32,
            variadic: false,
        },
        execution: ForeignExecutionModel::DedicatedThread {
            thread_tag: "sqlite".to_owned(),
        },
        commutes_all: false,
        param_marshaling: vec![ForeignParamMarshaling::BorrowedPtr {
            required_align: 1,
            nullable: false,
        }],
        return_marshaling: ForeignReturnMarshaling::OwnedHandle {
            release_fn: Some("sqlite3_close".to_owned()),
            must_consume_by: vec![],
            on_abort: None,
            keeps_param_indices: vec![],
            required_align: 1,
        },
        includes_lost_atom: true,
        requires_fp_isolation: true,
    };
    let mut fc_cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let fc_plan = lower_foreign_call(&a, &mut fc_cache, &decl)?;
    assert_eq!(
        sh.call_str("probe_ffi_call_plan_digest", &[])?,
        format!(
            "{}:{}:{}",
            fc_plan.prologue.len(),
            fc_plan.epilogue.len(),
            fc_plan.plan_digest.to_hex()
        ),
    );

    let b1 = vec![1u8, 2, 3, 4];
    let b2 = vec![5u8, 6, 7, 8];
    let d1 = hash_native_bytes(&b1);
    let d2 = hash_native_bytes(&b2);
    let pins = format!(
        "native x86_64-linux liba.so.1 {}\nnative x86_64-linux libb.so.1 {}\n",
        d1.to_hex(),
        d2.to_hex()
    );
    let lock = parse_native_bundle_lock(&pins)?;
    let mut arts = BTreeMap::new();
    arts.insert(
        "liba.so.1".to_owned(),
        NativeLibraryArtifact::with_needed(
            "liba.so.1",
            b1,
            vec!["libb.so.1".to_owned(), "libc.so.6".to_owned()],
        ),
    );
    arts.insert(
        "libb.so.1".to_owned(),
        NativeLibraryArtifact::with_needed("libb.so.1", b2, vec!["libc.so.6".to_owned()]),
    );
    let cl_rep = audit_dt_needed_closure(
        "x86_64-linux",
        &["liba.so.1".to_owned()],
        &arts,
        &lock,
        NativeAuditMode::Strict,
        true,
    )?;
    assert_eq!(
        sh.call_str("probe_ffi_call_closure_digest", &[])?,
        format!(
            "{}:{}",
            cl_rep.entries.len(),
            cl_rep.closure_digest.to_hex()
        ),
    );

    let pol = SealedBoundaryPolicy::with_standard_os_abi(
        vec!["my_api".to_owned()],
        vec!["sqlite3_open".to_owned()],
    );
    let syms = vec![
        ObjectSymbolRecord {
            name: "my_api".to_owned(),
            binding: SymbolBinding::Global,
            visibility: SymbolVisibility::Default,
            is_defined: true,
        },
        ObjectSymbolRecord {
            name: "sqlite3_open".to_owned(),
            binding: SymbolBinding::Global,
            visibility: SymbolVisibility::Default,
            is_defined: false,
        },
        ObjectSymbolRecord {
            name: "zed_rt_heap_alloc".to_owned(),
            binding: SymbolBinding::Local,
            visibility: SymbolVisibility::Default,
            is_defined: true,
        },
    ];
    let seal_rep = audit_sealed_object_symbols(&syms, &pol)?;
    let vdig = compute_variant_manifest_digest("x86_64-linux", b"AB", b"CD");
    assert_eq!(
        sh.call_str("probe_ffi_call_seal_and_variants", &[])?,
        format!("1:{}:linux:{}", seal_rep.digest.to_hex(), vdig.to_hex()),
    );

    let mut ea = CTypeArena::new();
    let e_i64 = ea.prim(CPrim::I64);
    let e_sz = ea.prim(CPrim::SizeT);
    let e_i8 = ea.prim(CPrim::I8);
    let e_cstr = ea.ptr(e_i8, true, true);
    let e_str = ea.c_struct(
        "mylib_str",
        vec![CFieldDef::new("len", e_sz), CFieldDef::new("ptr", e_cstr)],
        LayoutAttr::DEFAULT,
    );
    let e_void = ea.prim(CPrim::Void);
    let e_vptr = ea.ptr(e_void, false, true);
    let espec = ExportModuleSpec {
        prefix: "mylib".to_owned(),
        version: "1.2.3".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![e_str],
        functions: vec![
            ExportFnSpec {
                c_symbol: "mylib_sum".to_owned(),
                zed_name: "sum".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("msg", e_str)
                        .with_contract(ExportParamContract::LentUtf8String),
                    ExportParam::plain("scale", e_i64).with_default(),
                ],
                ret_c_ty: e_i64,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: vec![],
                failure_atoms: vec!["overflow".to_owned()],
            },
            ExportFnSpec {
                c_symbol: "mylib_tensor".to_owned(),
                zed_name: "tensor".to_owned(),
                kind: ExportKind::DlPack,
                params: vec![ExportParam::plain("n", e_i64)],
                ret_c_ty: e_vptr,
                ret_mode: ExportReturnMode::DlPackReadOnlyTensor {
                    dtype: DLDataType::F64,
                    device: DLDevice::CPU,
                    rank: 2,
                    read_only: true,
                    held_by_param: None,
                },
                monomorph_args: vec![],
                failure_atoms: vec![],
            },
        ],
    };
    let (ecache, eman) = plan_c_exports(&ea, &espec)?;
    let eh = emit_c_header(&ea, &ecache, &eman)?;
    let ec = emit_c_wrappers(&ea, &ecache, &eman)?;
    let ej = emit_abi_dump_json(&ea, &ecache, &eman)?;
    assert!(
        eh.contains("MYLIB_ABI_HASH")
            && ec.contains("mylib__valid_utf8")
            && ej.contains("mylib_sum")
    );
    assert_eq!(
        sh.call_str("probe_ffi_export_bundle_digest", &[])?,
        format!("1:{}", eman.abi_hash.to_hex()),
    );
    assert_eq!(
        sh.call_int("probe_variant_lookup_fixed", &[Value::Int(Int::from(3))])?,
        3
    );
    let _ = solve_type_layout(&ea, e_str, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    Ok(())
}

#[test]
fn live_mutation_negative_control_and_4way_stripped_aot_elf_audit() -> TestRes {
    let entry_src = r#"//! Live lean 4-way differential & `< 1 MB` AOT ELF entry for `codegen` Shard 1.
import codegen.atom_table.{atom_table_default, atom_table_to_le_bytes};

import codegen.c_abi.layout.{layout_cache_new, layout_cache_solve_type};

import codegen.c_abi.types.{c_arena_prim, c_arena_struct, c_field_new, c_type_arena_new, layout_attr_default};

import codegen.codegen_lib.{RootI64Graph, eval_root_i64};

import codegen.gpu.{validate_cuda_arch};

import codegen.intrinsics.{target_intrinsic_lowering};

import zir.intrinsics.{cpu_feat_popcnt};

/// Entry point exercising AtomTable, C-ABI struct layout, GPU arch validation, intrinsics, and RootI64Graph.
main() -> int {
  ab = atom_table_to_le_bytes(atom_table_default());
  a0, t_u8 = c_arena_prim(c_type_arena_new(), #u8);
  a1, t_i64 = c_arena_prim(a0, #i64);
  a2, t_st = c_arena_struct(
    a1,
    "Pair",
    [c_field_new("a", t_u8), c_field_new("b", t_i64)],
    layout_attr_default(),
  );
  c_sz = match layout_cache_solve_type(layout_cache_new(#sysVAmd64, #c11), a2, t_st) {
    #ok((_, lay)) -> lay.size,
    #err(_) -> 0,
  };
  gpu_ok = match validate_cuda_arch("sm_86") { #ok -> 1, #err(_) -> 0 };
  intr_ok = match target_intrinsic_lowering(#x86_64, cpu_feat_popcnt(), #bitPopcount) {
    #nativeInst(_) -> 1,
    #fallbackToZedBody -> 0,
  };
  g = RootI64Graph(ops: [#constI64(20), #constI64(22), #addI64(0, 1)], result: #some(2));
  root_v = match eval_root_i64(g) { #ok(v) -> v, #err(_) -> 0 };
  ab.len + c_sz + gpu_ok + intr_ok + root_v
}
"#;
    let ws = StagedWorkspace::new("4way_elf")?;
    let entry = ws.write_entry("four_way.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(!loaded.has_errors());
    let linked = link_workspace_to_source(&loaded);

    let rep = verify_differential_with_mode(
        "codegen_s1_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "codegen_s1_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak");

    let bin_path = ws.root.join("codegen_s1_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(elf.debug_bytes, 0);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let mut_ws = StagedWorkspace::new("mutation_neg")?;
    mut_ws.mutate("atom_table.zed", "div_by_zero: 1,", "div_by_zero: 99,")?;
    let mut_entry = mut_ws.write_entry(
        "mut_driver.zed",
        "//! Mutation probe.\nimport codegen.atom_table.{atom_table_default};\n/// Entry.\nmain() -> int {\n  atom_table_default().div_by_zero\n}\n",
    )?;
    let mut_out = run_workspace_jit(&mut_entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(mut_out.live_objects, 0);
    assert_eq!(mut_out.surface, "99");
    Ok(())
}

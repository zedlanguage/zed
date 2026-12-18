//! Unit tests for `ffi_call::lower_ssa` covering 6-target + Wasm32 psABI host
//! mapping (Win64 32-byte shadow space, ARM64 AAPCS64, SysV AMD64), `ZFFI`
//! descriptor encoding & bounds, parameter/return marshaling, library name
//! sanitization, and Cranelift JIT + AOT `@foreign` SSA stub lowering.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::ffi_runtime_desc::decode_ffi_desc;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, ZirFfiPrim, ZirFfiRetRefinement,
    ZirForeignImport, ZirType, plan_module_rc,
};

use super::*;
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit::{AotConfig, emit_module_object};

fn sample_import(library: &str, symbol: &str) -> ZirForeignImport {
    ZirForeignImport {
        func: FuncId(0),
        library: library.to_owned(),
        symbol: symbol.to_owned(),
        isolated: false,
        commutes_all: false,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    }
}

#[test]
fn six_target_and_wasm_abi_mapping_win64_shadow_space_and_arm64() {
    let cases = [
        ("linux", "x86_64", CAbiTarget::SysVAmd64, 0u64),
        ("macos", "x86_64", CAbiTarget::SysVAmd64, 0),
        ("linux", "aarch64", CAbiTarget::Aarch64Aapcs64, 0),
        ("macos", "aarch64", CAbiTarget::Aarch64Apple, 0),
        ("windows", "x86_64", CAbiTarget::Win64, 32),
        ("windows", "aarch64", CAbiTarget::Aarch64Windows, 0),
        ("wasi", "wasm32", CAbiTarget::Wasm32, 0),
    ];
    let mut imp8 = sample_import("/usr/lib/libmath.so", "eight_arg_kernel");
    imp8.params = vec![
        ZirFfiPrim::I64,
        ZirFfiPrim::F64,
        ZirFfiPrim::U32,
        ZirFfiPrim::F32,
        ZirFfiPrim::Ptr,
        ZirFfiPrim::NullablePtr,
        ZirFfiPrim::ISize,
        ZirFfiPrim::USize,
    ];
    imp8.param_consumes = vec![false; 8];

    for (os, arch, expected_target, expected_shadow) in cases {
        let target = c_abi_target_for_host(os, arch);
        assert_eq!(target, expected_target);
        let plan = plan_foreign_import_for_target(&imp8, target).expect("ok");
        assert_eq!(plan.abi.target, expected_target);
        assert_eq!(plan.abi.shadow_space_bytes, expected_shadow);
        assert_eq!(plan.abi.params.len(), 8);
    }
    // Win64 spills parameters 5..=8 onto stack (`4 * 8 = 32` stack arg bytes + `32` shadow bytes).
    let win_plan = plan_foreign_import_for_target(&imp8, CAbiTarget::Win64).expect("ok");
    assert_eq!(win_plan.abi.shadow_space_bytes, 32);
    assert!(win_plan.abi.stack_arg_bytes >= 32);
    // AAPCS64 keeps 6 GP + 2 FP arguments entirely in registers (`stack_arg_bytes == 0`).
    let arm_plan = plan_foreign_import_for_target(&imp8, CAbiTarget::Aarch64Aapcs64).expect("ok");
    assert_eq!(arm_plan.abi.stack_arg_bytes, 0);
}

#[test]
fn encode_ffi_desc_refinements_flags_roundtrip_and_length_errors() {
    let mut imp = sample_import("libm", "ranged");
    imp.ret_refinement = Some(ZirFfiRetRefinement {
        min: Some(-10),
        max: Some(100),
        non_empty: true,
        fail_atom: 7,
    });
    let b1 = encode_ffi_desc(&imp).expect("ok");
    let d1 = decode_ffi_desc(&b1)
        .ok_or("decode ranged desc")
        .expect("ok");
    assert_eq!(d1.symbol, "ranged");

    imp.ret_refinement = Some(ZirFfiRetRefinement {
        min: None,
        max: None,
        non_empty: false,
        fail_atom: 9,
    });
    let b2 = encode_ffi_desc(&imp).expect("ok");
    assert_eq!(b1.len(), b2.len());

    // Missing `param_consumes` tail defaults to `false`; all flags set round-trips cleanly.
    imp.isolated = true;
    imp.commutes_all = true;
    imp.ret_must_consume = true;
    imp.params = vec![ZirFfiPrim::Handle, ZirFfiPrim::I32];
    imp.param_consumes = vec![true];
    imp.release_symbol = Some("free_h".to_owned());
    imp.ret_refinement = None;
    let b3 = encode_ffi_desc(&imp).expect("ok");
    let d3 = decode_ffi_desc(&b3)
        .ok_or("decode flagged desc")
        .expect("ok");
    assert!(d3.isolated && (b3[4] & 4) == 4 && d3.ret_must_consume);

    // Error controls: > 255 params, > 65535-byte library, symbol, and release_symbol.
    let mut bad_arity = sample_import("libm", "f");
    bad_arity.params = vec![ZirFfiPrim::I8; 256];
    assert!(encode_ffi_desc(&bad_arity).is_err());

    let big = "x".repeat(65_536);
    let mut bad_lib = sample_import(&big, "f");
    assert!(encode_ffi_desc(&bad_lib).is_err());
    bad_lib.library = "libm".to_owned();
    bad_lib.symbol.clone_from(&big);
    assert!(encode_ffi_desc(&bad_lib).is_err());
    bad_lib.symbol = "f".to_owned();
    bad_lib.release_symbol = Some(big);
    assert!(encode_ffi_desc(&bad_lib).is_err());
}

#[test]
fn plan_foreign_import_covers_all_prims_marshaling_sanitization_and_errors() {
    assert_eq!(sanitize_logical_lib_name("/usr/lib/libz.so"), "libz.so");
    assert_eq!(sanitize_logical_lib_name("_priv_lib"), "_priv_lib");
    assert_eq!(sanitize_logical_lib_name(""), "lib_");
    assert_eq!(sanitize_logical_lib_name("/"), "_");
    assert_eq!(sanitize_logical_lib_name("9bad@name!"), "lib_9bad_name_");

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
    for p in all_prims {
        let is_h = matches!(p, ZirFfiPrim::Handle | ZirFfiPrim::NullableHandle);
        let mut imp = sample_import("9/lib@test.so", "prim_fn");
        imp.isolated = p == ZirFfiPrim::Bool;
        imp.commutes_all = true;
        imp.params = if p == ZirFfiPrim::Void {
            vec![]
        } else {
            vec![p]
        };
        imp.param_consumes.clear();
        imp.ret = p;
        imp.ret_must_consume = p == ZirFfiPrim::Handle;
        imp.release_symbol = (p == ZirFfiPrim::NullableHandle).then(|| "rel_fn".to_owned());
        imp.lost_atom = if is_h || imp.isolated { 1 } else { u32::MAX };
        let plan = plan_foreign_import(&imp).expect("ok");
        assert_eq!(
            plan.dispatch == CallDispatchKind::IsolatedChildRpc,
            imp.isolated
        );
    }

    // Consumed handle param + mustConsume handle with on_abort release symbol + failure controls.
    let mut h_imp = sample_import("", "take_and_make");
    h_imp.params = vec![ZirFfiPrim::Handle, ZirFfiPrim::NullableHandle];
    h_imp.param_consumes = vec![true, false];
    h_imp.ret = ZirFfiPrim::NullableHandle;
    h_imp.ret_must_consume = true;
    h_imp.release_symbol = Some("abort_rel".to_owned());
    h_imp.lost_atom = 1;
    assert!(plan_foreign_import(&h_imp).is_ok());

    let bad_sym = sample_import("libm", "");
    assert!(plan_foreign_import(&bad_sym).is_err());
    let mut missing_rel = h_imp;
    missing_rel.ret_must_consume = false;
    missing_rel.release_symbol = None;
    assert!(plan_foreign_import(&missing_rel).is_err());
}

#[test]
fn cranelift_jit_and_aot_lower_direct_isolated_zero_and_multi_result_stubs() {
    let mut names = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let i_fact = EdgeFact::typed(ZirType::Int);
    let f_fact = EdgeFact::typed(ZirType::F64);

    // 1. Non-foreign entry function -> `try_define_foreign_stub` returns `Ok(false)`.
    let (f_norm, r_norm, _) = b
        .begin_function(names.intern("norm_fn"), &[], true, sp)
        .expect("ok");
    let (_, c7) = b
        .emit_const(r_norm, ConstVal::Int(Int::from(7)), i_fact.clone(), sp)
        .expect("ok");
    b.set_region_results(r_norm, &[c7]).expect("ok");
    b.set_entry(f_norm);

    // 2. Direct 0-param, 0-result `@foreign` stub -> empty `spill_boxed_args` & 0-result return.
    let (f_zero, r_zero, _) = b
        .begin_function(names.intern("ffi_zero"), &[], true, sp)
        .expect("ok");
    b.set_region_results(r_zero, &[]).expect("ok");

    // 3. Isolated 2-param, 1-result `@foreign` stub -> stack-slot `spill_boxed_args` & isolated sym.
    let (f_iso, r_iso, p_iso) = b
        .begin_function(
            names.intern("ffi_iso"),
            &[ParamSpec::new(i_fact.clone()), ParamSpec::new(f_fact)],
            true,
            sp,
        )
        .expect("ok");
    b.set_region_results(r_iso, &[p_iso[0]]).expect("ok");

    // 4. Direct 1-param, 2-result `@foreign` stub -> `idx == 0` word + `idx > 0` `SsaVal::Unit`.
    let (f_multi, r_multi, p_multi) = b
        .begin_function(
            names.intern("ffi_multi"),
            &[ParamSpec::new(i_fact)],
            true,
            sp,
        )
        .expect("ok");
    let (_, cu) = b
        .emit_const(r_multi, ConstVal::Unit, EdgeFact::unknown(), sp)
        .expect("ok");
    b.set_region_results(r_multi, &[p_multi[0], cu])
        .expect("ok");

    let mut zir = b.finish();
    let mut imp_zero = sample_import("libc", "sched_yield");
    imp_zero.func = f_zero;
    imp_zero.params.clear();
    imp_zero.param_consumes.clear();
    imp_zero.ret = ZirFfiPrim::Void;

    let mut imp_iso = sample_import("libm", "ldexp");
    imp_iso.func = f_iso;
    imp_iso.isolated = true;
    imp_iso.lost_atom = 1;
    imp_iso.params = vec![ZirFfiPrim::I64, ZirFfiPrim::F64];
    imp_iso.param_consumes = vec![false, false];

    let mut imp_multi = sample_import("libc", "llabs");
    imp_multi.func = f_multi;

    zir.foreign_imports = vec![imp_zero, imp_iso, imp_multi];
    let rc = plan_module_rc(&zir).expect("ok");

    // JIT compile covers `register_ffi_rt_symbols` and `DescLoc::Imm`.
    let _jit = JitModule::compile(&zir, &rc, JitConfig::default()).expect("ok");

    // AOT object emit covers `mctx.atoms_data.is_some()` and `DescLoc::Global`.
    let aot_cfg = AotConfig {
        emit_dwarf: false,
        emit_main: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&zir, &rc, None, Some(&names), &aot_cfg).expect("ok");
    assert!(!obj.bytes.is_empty());

    // Error propagation in `try_define_foreign_stub`: bad plan (`symbol: ""`) and >65535B desc path.
    let mut bad_plan_zir = zir.clone();
    bad_plan_zir.foreign_imports[0].symbol.clear();
    assert!(emit_module_object(&bad_plan_zir, &rc, None, Some(&names), &aot_cfg).is_err());

    let mut bad_desc_zir = zir;
    bad_desc_zir.foreign_imports[0].library = format!("/{}/libm.so", "a".repeat(65_535));
    assert!(emit_module_object(&bad_desc_zir, &rc, None, Some(&names), &aot_cfg).is_err());
}

#[test]
fn cg02_foreign_result_stays_boxed_word_for_failure_atom_propagation() {
    use crate::abi_map::ValRepr;
    use crate::proof_opts::analyze_module_opts;
    use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, Word};
    use zed_zir::ApplyTarget;

    let mut names = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let i_fact = EdgeFact::typed(ZirType::Int);

    let (f_ext, r_ext, p_ext) = b
        .begin_function(
            names.intern("ext_fail"),
            &[ParamSpec::new(i_fact.clone())],
            true,
            sp,
        )
        .expect("ok");
    b.set_region_results(r_ext, &[p_ext[0]]).expect("ok");

    let (f_main, r_main, _) = b
        .begin_function(names.intern("main"), &[], true, sp)
        .expect("ok");
    let (_, c9) = b
        .emit_const(r_main, ConstVal::Int(Int::from(9)), i_fact.clone(), sp)
        .expect("ok");
    let (_, call_outs) = b
        .emit_apply(r_main, ApplyTarget::Direct(f_ext), &[c9], &[i_fact], sp)
        .expect("ok");
    b.set_region_results(r_main, &[call_outs[0]]).expect("ok");
    b.set_entry(f_main);

    let mut zir = b.finish();
    let mut imp = sample_import("/nonexistent/cg02_missing.so", "missing_sym");
    imp.func = f_ext;
    imp.lost_atom = 77;
    zir.foreign_imports = vec![imp];

    let rc = plan_module_rc(&zir).expect("ok");
    let opt = analyze_module_opts(&zir, &rc, true);
    assert_eq!(opt.repr(p_ext[0]), ValRepr::BoxedWord);
    assert_eq!(opt.repr(call_outs[0]), ValRepr::BoxedWord);

    let jit = JitModule::compile(&zir, &rc, JitConfig::default()).expect("ok");
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry(&mut rt).expect("ok");
    assert_eq!(
        res,
        Word::atom(77),
        "failed @foreign call must propagate #lost atom, never bit-cast to scalar int"
    );
}

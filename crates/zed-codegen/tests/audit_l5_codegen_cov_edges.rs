//! Targeted coverage edges for `emit_decl.rs`, `emit_wrapper.rs`, `c_lib_bridge.rs`,
//! and `wasm/lower.rs` in `zed-codegen`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CPrim, CTaggedVariant, CTypeArena,
    LayoutAttr, emit_c_type_decl, solve_all_layouts,
};
use zed_codegen::ffi_export::{
    CLibraryConfig, ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
    ExportReturnMode, build_c_library, emit_c_wrappers, plan_c_exports,
};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, lower_wat},
};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, ZirType as T, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);

#[test]
fn audit_l5_emit_decl_and_wrapper_edges() -> TestRes {
    // 1. emit_decl.rs: C11 enums with i64::MIN, negative, u64::MAX, and Bool repr
    let mut arena = CTypeArena::new();
    let e_neg = arena.c_enum(
        "e_neg",
        CPrim::I64,
        vec![
            CEnumVariant {
                name: "E_MIN".into(),
                value: i128::from(i64::MIN),
            },
            CEnumVariant {
                name: "E_NEG".into(),
                value: -5_000_000_000,
            },
        ],
    );
    let e_u64 = arena.c_enum(
        "e_u64",
        CPrim::U64,
        vec![CEnumVariant {
            name: "E_BIG".into(),
            value: i128::from(u64::MAX),
        }],
    );
    let e_bool = arena.c_enum(
        "e_bool",
        CPrim::Bool,
        vec![CEnumVariant {
            name: "E_TRUE".into(),
            value: 1,
        }],
    );
    let layouts = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let d_neg = emit_c_type_decl(&arena, &layouts, e_neg)?;
    let d_u64 = emit_c_type_decl(&arena, &layouts, e_u64)?;
    let d_bool = emit_c_type_decl(&arena, &layouts, e_bool)?;
    assert!(d_neg.contains("(-9223372036854775807LL - 1LL)") && d_neg.contains("-5000000000LL"));
    assert!(d_u64.contains("ULL") && d_bool.contains("bool"));

    // 2. emit_wrapper.rs: non-null ConstPtr + numeric LentSet + negative signed TaggedUnion tag
    let i32_t = arena.prim(CPrim::I32);
    let u64_t = arena.prim(CPrim::U64);
    let cptr_t = arena.ptr(i32_t, true, false);
    let set_t = arena.c_struct(
        "i32_set_t",
        vec![
            CFieldDef::new("items", cptr_t),
            CFieldDef::new("len", u64_t),
        ],
        LayoutAttr::default(),
    );
    let tu_t = arena.tagged_union(
        "neg_tu_t",
        CPrim::I64,
        vec![CTaggedVariant {
            name: "v_neg".into(),
            tag: -7,
            payload: Some(i32_t),
        }],
        LayoutAttr::default(),
    );
    let mod_spec = ExportModuleSpec {
        prefix: "edg".into(),
        version: "0.1.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![set_t, tu_t],
        functions: vec![ExportFnSpec {
            zed_name: "edge_fn".into(),
            c_symbol: "edg_edge_fn".into(),
            kind: ExportKind::C,
            params: vec![
                ExportParam {
                    name: "p".into(),
                    c_ty: cptr_t,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                },
                ExportParam {
                    name: "s".into(),
                    c_ty: set_t,
                    contract: ExportParamContract::LentSet,
                    has_default: false,
                },
                ExportParam {
                    name: "u".into(),
                    c_ty: tu_t,
                    contract: ExportParamContract::LentTaggedUnion {
                        valid_tags: vec![-7],
                    },
                    has_default: false,
                },
            ],
            ret_c_ty: i32_t,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: vec![],
            monomorph_args: vec![],
        }],
    };
    let (w_layouts, manifest) = plan_c_exports(&arena, &mod_spec)?;
    let wrap = emit_c_wrappers(&arena, &w_layouts, &manifest)?;
    assert!(wrap.contains("((int64_t)u.tag == -7LL)"));
    Ok(())
}

#[test]
fn audit_l5_c_lib_bridge_and_wasm_lower_edges() -> TestRes {
    // 3. c_lib_bridge.rs: f64 + i32 + LentUtf8String + failure_atoms + ContiguousDagArena + missing fn
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let _ = names.intern("badInput");
    let fn_sym = names.intern("bridge_f");
    let (fid, r, ps) = b.begin_function(
        fn_sym,
        &[
            ParamSpec::new(EdgeFact::typed(T::F64)),
            ParamSpec::new(EdgeFact::typed(T::Int)),
            ParamSpec::new(EdgeFact::typed(T::Str)),
        ],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    b.set_region_results(r, &[ps[0]])?;
    let mut zm = b.finish();
    zm.c_exports.push(zed_zir::ZirCExport {
        func: fid,
        zed_name: "bridge_f".into(),
        c_symbol: "brg_bridge_f".into(),
        arena_mode: false,
    });
    let rc = plan_module_rc(&zm)?;

    let mut arena = CTypeArena::new();
    let f64_t = arena.prim(CPrim::F64);
    let i32_t = arena.prim(CPrim::I32);
    let u8_t = arena.prim(CPrim::U8);
    let u64_t = arena.prim(CPrim::U64);
    let str_ptr = arena.ptr(u8_t, true, false);
    let str_t = arena.c_struct(
        "brg_str_t",
        vec![CFieldDef::new("ptr", str_ptr), CFieldDef::new("len", u64_t)],
        LayoutAttr::default(),
    );
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!("zed_audit_cg_brg_{}_{seq}", std::process::id()));
    fs::create_dir_all(&tmp)?;
    let br_spec = ExportModuleSpec {
        prefix: "brg".into(),
        version: "0.1.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![str_t],
        functions: vec![ExportFnSpec {
            zed_name: "bridge_f".into(),
            c_symbol: "brg_bridge_f".into(),
            kind: ExportKind::C,
            params: vec![
                ExportParam {
                    name: "x".into(),
                    c_ty: f64_t,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                },
                ExportParam {
                    name: "n".into(),
                    c_ty: i32_t,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                },
                ExportParam {
                    name: "s".into(),
                    c_ty: str_t,
                    contract: ExportParamContract::LentUtf8String,
                    has_default: false,
                },
            ],
            ret_c_ty: f64_t,
            ret_mode: ExportReturnMode::DirectValue,
            failure_atoms: vec!["badInput".into()],
            monomorph_args: vec![],
        }],
    };
    let _ = build_c_library(
        &zm,
        &rc,
        &br_spec,
        &arena,
        Some(&names),
        &CLibraryConfig::new(&tmp),
    );
    let miss_spec = ExportModuleSpec {
        functions: vec![ExportFnSpec {
            zed_name: "missing_fn".into(),
            c_symbol: "brg_missing_fn".into(),
            ..br_spec.functions[0].clone()
        }],
        ..br_spec
    };
    assert!(
        build_c_library(
            &zm,
            &rc,
            &miss_spec,
            &arena,
            Some(&names),
            &CLibraryConfig::new(&tmp),
        )
        .is_err()
    );
    let _ = fs::remove_dir_all(&tmp);

    // 4. wasm/lower.rs: Bool, finite F64/F32, Bytes, direct Apply, and Rat error
    let mut wb = ModuleBuilder::new();
    let mut wn = Interner::new();
    let watoms = AtomTable::from_interner(&mut wn);
    let (h_id, hr, _) = wb.begin_function(wn.intern("helper"), &[], false, Span::synthetic())?;
    let c_b = wb
        .emit_const(
            hr,
            ConstVal::Bool(true),
            EdgeFact::typed(T::Bool),
            Span::synthetic(),
        )?
        .1;
    let _ = wb.emit_const(
        hr,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(T::F64),
        Span::synthetic(),
    )?;
    let _ = wb.emit_const(
        hr,
        ConstVal::Bool(false),
        EdgeFact::typed(T::Bool),
        Span::synthetic(),
    )?;
    let _ = wb.emit_const(
        hr,
        ConstVal::F64(CanonF64::new(f64::NAN)),
        EdgeFact::typed(T::F64),
        Span::synthetic(),
    )?;
    let _ = wb.emit_const(
        hr,
        ConstVal::F32(CanonF32::new(1.5)),
        EdgeFact::typed(T::F32),
        Span::synthetic(),
    )?;
    let _ = wb.emit_const(
        hr,
        ConstVal::F32(CanonF32::new(f32::NAN)),
        EdgeFact::typed(T::F32),
        Span::synthetic(),
    )?;
    let _ = wb.emit_const(
        hr,
        ConstVal::Bytes(vec![1, 2]),
        EdgeFact::typed(T::Bytes),
        Span::synthetic(),
    )?;
    wb.set_region_results(hr, &[c_b])?;
    let (m_id, mr, _) = wb.begin_function(wn.intern("main"), &[], true, Span::synthetic())?;
    wb.set_entry(m_id);
    let call_vs = wb
        .emit_apply(
            mr,
            zed_zir::ApplyTarget::Direct(h_id),
            &[],
            &[EdgeFact::typed(T::Bool)],
            Span::synthetic(),
        )?
        .1;
    wb.set_region_results(mr, &[call_vs[0]])?;
    let (t_id, tr, tps) = wb.begin_function(
        wn.intern("tail_rec"),
        &[ParamSpec::new(EdgeFact::typed(T::Int))],
        false,
        Span::synthetic(),
    )?;

    let op_rd = wb
        .emit_const(
            mr,
            ConstVal::Int(Int::from(i64::from(zed_zir::port_ops::OP_FS_READ))),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    let st0 = wb
        .emit_const(
            mr,
            ConstVal::Unit,
            EdgeFact::typed(T::Unit),
            Span::synthetic(),
        )?
        .1;
    let p_str = wb
        .emit_const(
            mr,
            ConstVal::Str("x".into()),
            EdgeFact::typed(T::Str),
            Span::synthetic(),
        )?
        .1;
    let fs_sym = wn.intern("fs");
    let _ = wb.emit_node(
        mr,
        zed_zir::NodeKind::PortCall {
            port: fs_sym,
            op: zed_zir::PortOp::Sync,
        },
        &[st0, op_rd, p_str],
        &[EdgeFact::typed(T::State(fs_sym)), EdgeFact::typed(T::Str)],
        Span::synthetic(),
    )?;
    let _ = wb.emit_node(
        tr,
        zed_zir::NodeKind::LoadParam { index: 0 },
        &[],
        &[EdgeFact::typed(T::Int)],
        Span::synthetic(),
    )?;
    let t_res = wb
        .emit_apply(
            tr,
            zed_zir::ApplyTarget::Direct(t_id),
            &[tps[0]],
            &[EdgeFact::typed(T::Int)],
            Span::synthetic(),
        )?
        .1;
    let _ = wb.emit_node(
        tr,
        zed_zir::NodeKind::Return,
        &[t_res[0]],
        &[],
        Span::synthetic(),
    )?;
    wb.set_region_results(tr, &[t_res[0]])?;
    let cond = wb
        .emit_const(
            mr,
            ConstVal::Bool(true),
            EdgeFact::typed(T::Bool),
            Span::synthetic(),
        )?
        .1;
    let (then_r, _) = wb.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let tv = wb
        .emit_const(
            then_r,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    wb.set_region_results(then_r, &[tv])?;
    let (else_r, _) = wb.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let ev = wb
        .emit_const(
            else_r,
            ConstVal::Int(Int::from(2)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    wb.set_region_results(else_r, &[ev])?;
    let _ = wb.emit_gamma(
        mr,
        cond,
        &[],
        &[then_r, else_r],
        &[EdgeFact::typed(T::Int)],
        Span::synthetic(),
    )?;
    let arg0 = wb
        .emit_const(
            mr,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    let _ = wb.emit_apply(
        mr,
        zed_zir::ApplyTarget::Direct(t_id),
        &[arg0],
        &[EdgeFact::typed(T::Int)],
        Span::synthetic(),
    )?;
    let wat = lower_wat(&wb.finish(), &wn, watoms, WasmHost::Wasi)?;
    assert!(wat.contains("i64.const 18") && wat.contains("call $wasi_read_file"));

    let mut rb = ModuleBuilder::new();
    let (rid_f, rr, _) = rb.begin_function(wn.intern("main"), &[], true, Span::synthetic())?;
    rb.set_entry(rid_f);
    let c_rat = rb
        .emit_const(
            rr,
            ConstVal::Rat(Rat::from_int(Int::from(1))),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    rb.set_region_results(rr, &[c_rat])?;
    assert!(lower_wat(&rb.finish(), &wn, watoms, WasmHost::Wasi).is_err());
    let mut ib = ModuleBuilder::new();
    let (iid, ir, _) = ib.begin_function(wn.intern("main"), &[], true, Span::synthetic())?;
    ib.set_entry(iid);
    let c_big = ib
        .emit_const(
            ir,
            ConstVal::Int(Int::from(i128::MAX)),
            EdgeFact::typed(T::Int),
            Span::synthetic(),
        )?
        .1;
    ib.set_region_results(ir, &[c_big])?;
    assert!(lower_wat(&ib.finish(), &wn, watoms, WasmHost::Wasi).is_err());
    // Cover wasm/lower.rs line 70 (simd::dispatch Ok and Err paths)
    for ret_ty in [T::Int, T::Bytes] {
        let mut sb = ModuleBuilder::new();
        let (sid, sr, sps) = sb.begin_function(
            wn.intern("simd_dot"),
            &[
                ParamSpec::new(EdgeFact::typed(T::Bytes)),
                ParamSpec::new(EdgeFact::typed(T::Bytes)),
            ],
            false,
            Span::synthetic(),
        )?;
        let (mid, mreg, _) = sb.begin_function(wn.intern("main"), &[], true, Span::synthetic())?;
        sb.set_entry(mid);
        let mv = sb
            .emit_const(
                mreg,
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(T::Int),
                Span::synthetic(),
            )?
            .1;
        sb.set_region_results(mreg, &[mv])?;
        let rv = if ret_ty == T::Int {
            sb.emit_const(
                sr,
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(T::Int),
                Span::synthetic(),
            )?
            .1
        } else {
            sps[0]
        };
        sb.set_region_results(sr, &[rv])?;
        let mut sm = sb.finish();
        sm.intrinsics.push(zed_zir::IntrinsicTag {
            func: sid,
            id: zed_zir::IntrinsicId::SimdDotI8,
        });
        let res = lower_wat(&sm, &wn, watoms, WasmHost::Standalone);
        assert_eq!(res.is_ok(), ret_ty == T::Int);
    }
    Ok(())
}

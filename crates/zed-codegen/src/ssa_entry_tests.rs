//! Unit tests for `ssa_entry.rs` (`param_i64_bounds`, `expected_word_tag`,
//! `func_specialized_sig` missing-region path, `declare_top_funcs` conflict error,
//! and `intern_blob_in_func` empty-string path).

use std::error::Error;

use cranelift_codegen::ir::Signature;
use cranelift_codegen::isa::CallConv;
use cranelift_module::{Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncDef, IntInterval, ModuleBuilder, ParamSpec, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::{declare_top_funcs, expected_word_tag, param_i64_bounds};
use crate::abi_map::ValRepr;
use crate::proof_opts::analyze_module_opts;
use crate::ssa_lower_ext::LowerExtState;
use crate::{AotConfig, AtomTable, JitConfig, JitModule, OptLevel, emit_module_object};

#[test]
fn param_i64_bounds_covers_all_none_and_bounded_paths() -> Result<(), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let no_dom = EdgeFact::typed(ZirType::Int);
    let empty_dom = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::default()),
        ..EdgeFact::typed(ZirType::Int)
    };
    let lo_oob = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(i128::from(i64::MIN) - 1),
                Int::from(10i64),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let hi_oob = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(0i64),
                Int::from(i128::from(i64::MAX) + 1),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let full_i64 = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(i64::MIN),
                Int::from(i64::MAX),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let tight = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(42i64))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let (r, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(no_dom),
            ParamSpec::new(empty_dom),
            ParamSpec::new(lo_oob),
            ParamSpec::new(hi_oob),
            ParamSpec::new(full_i64),
            ParamSpec::new(tight),
        ],
    )?;
    mb.set_region_results(r, &[ps[0]])?;
    let mut interner = Interner::new();
    let f = mb.add_function(interner.intern("f"), r, true, sp)?;
    mb.set_entry(f);
    let zir = mb.finish();

    assert_eq!(param_i64_bounds(&zir, ps[5], ValRepr::BoxedWord), None);
    assert_eq!(
        param_i64_bounds(&zir, ValueId(u32::MAX), ValRepr::UnboxedI64),
        None
    );
    assert_eq!(param_i64_bounds(&zir, ps[0], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[1], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[2], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[3], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[4], ValRepr::UnboxedI64), None);
    assert_eq!(
        param_i64_bounds(&zir, ps[5], ValRepr::UnboxedI64),
        Some((0, 42))
    );
    assert!(expected_word_tag(ValRepr::UnboxedUnit).is_some());
    assert!(expected_word_tag(ValRepr::BoxedWord).is_none());

    // Exercise missing body region error in `func_specialized_sig` + `finish_top_func_body`.
    let mut bad_zir = ZirModule::new();
    let bad_fid = bad_zir.funcs.push(FuncDef {
        name: SymId(0),
        body: RegionId(99),
        exported: true,
        span: sp,
    });
    bad_zir.entry = Some(bad_fid);
    let bad_rc = plan_module_rc(&ZirModule::new())?;
    assert!(JitModule::compile(&bad_zir, &bad_rc, JitConfig::default()).is_err());

    // Exercise `declare_top_funcs` error arms on pre-existing conflicting symbol names.
    let isa = crate::host_isa_pic(OptLevel::Speed)?;
    for conflict_name in ["zed_fn_0", "zed_entry_0"] {
        let mut obj = ObjectModule::new(ObjectBuilder::new(
            isa.clone(),
            "conflict",
            cranelift_module::default_libcall_names(),
        )?);
        let bad_sig = Signature::new(CallConv::SystemV);
        obj.declare_function(conflict_name, Linkage::Export, &bad_sig)?;
        let opt = analyze_module_opts(&bad_zir, &bad_rc, false);
        let rest = zed_hash::FastHashMap::default();
        let ext = LowerExtState::default();
        assert!(declare_top_funcs(&bad_zir, &opt, &rest, &ext, &mut obj).is_err());
    }

    // Exercise `intern_blob_in_func` with an empty string constant in both JIT and AOT.
    let atoms = AtomTable::from_interner(&mut interner);
    let mut mb2 = ModuleBuilder::new();
    let (r2, _) = mb2.create_region(RegionKind::Function, &[])?;
    let empty_s = mb2
        .emit_const(
            r2,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?
        .1;
    mb2.set_region_results(r2, &[empty_s])?;
    let f2 = mb2.add_function(interner.intern("empty_s"), r2, true, sp)?;
    mb2.set_entry(f2);
    let m2 = mb2.finish();
    let rc2 = plan_module_rc(&m2)?;
    let _jit = JitModule::compile(
        &m2,
        &rc2,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let obj = emit_module_object(
        &m2,
        &rc2,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
            ..AotConfig::default()
        },
    )?;
    assert!(!obj.bytes.is_empty());
    Ok(())
}

#[test]
fn cov_dbsp_persist_store_rt_compile_and_memo() -> Result<(), Box<dyn std::error::Error>> {
    use zed_rt::RtContext;
    use zed_zir::{ApplyTarget, DomainSummary, IntInterval, PrimOp};
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1_000_000)),
    ));
    let mut b = ModuleBuilder::new();
    let (f_dbsp, r1, _) = b.begin_function(interner.intern("dbsp_f"), &[], true, sp)?;
    b.set_entry(f_dbsp);
    let (_, op0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, db_res) = b.emit_prim(
        r1,
        PrimOp::DbspApply,
        &[op0, op0, op0, op0],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r1, &[db_res])?;

    let (f_store, r2, _) = b.begin_function(interner.intern("store_f"), &[], true, sp)?;
    let (_, sop) = b.emit_const(r2, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, st_res) = b.emit_prim(r2, PrimOp::StoreOp, &[sop, sop], EdgeFact::unknown(), sp)?;
    b.set_region_results(r2, &[st_res])?;

    let (f_rtc, r3, _) = b.begin_function(interner.intern("rtc_f"), &[], true, sp)?;
    let (_, c_u) = b.emit_const(r3, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, rtc_res) = b.emit_prim(
        r3,
        PrimOp::RtCompile,
        &[c_u, c_u, c_u, c_u],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r3, &[rtc_res])?;

    let (f0, rm0, _) = b.begin_function(interner.intern("memo0"), &[], true, sp)?;
    let (_, c42) = b.emit_const(rm0, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
    b.set_region_results(rm0, &[c42])?;

    let (f1, rm1, ps1) = b.begin_function(
        interner.intern("memo1"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    b.set_region_results(rm1, &[ps1[0]])?;

    let err_sym = interner.intern("notFound");
    let (f_err, re, _) = b.begin_function(
        interner.intern("memo_err"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, ea) = b.emit_const(
        re,
        ConstVal::Atom(err_sym),
        EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp,
    )?;
    b.set_region_results(re, &[ea])?;

    let (f_drv, rd, _) = b.begin_function(interner.intern("drv"), &[], true, sp)?;
    let (_, a0) = b.emit_apply(
        rd,
        ApplyTarget::Direct(f0),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, b0) = b.emit_apply(
        rd,
        ApplyTarget::Direct(f0),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, sum0) = b.emit_prim(rd, PrimOp::Add, &[a0[0], b0[0]], int_f.clone(), sp)?;
    let (_, tup1) = b.emit_prim(
        rd,
        PrimOp::TupleMake,
        &[a0[0], b0[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, tup2) = b.emit_prim(
        rd,
        PrimOp::TupleMake,
        &[a0[0], b0[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _m1a) = b.emit_apply(
        rd,
        ApplyTarget::Direct(f1),
        &[tup1],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let (_, _m1b) = b.emit_apply(
        rd,
        ApplyTarget::Direct(f1),
        &[tup2],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let (_, _me) = b.emit_apply(
        rd,
        ApplyTarget::Direct(f_err),
        &[a0[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(rd, &[sum0])?;

    let mut m = b.finish();
    m.memoized_funcs.extend([f0, f1, f_err]);
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(1024);
    for fid in [f_dbsp, f_store, f_rtc] {
        let _ = jit.call_func_owned(fid, &mut ctx, &[])?;
    }
    let res = jit.call_func_owned(f_drv, &mut ctx, &[])?;
    assert_eq!(res.as_int(), Some(84));
    let _ = res;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn cov_coll_pair_atom_is_type_test_and_aot_blob_intern() -> Result<(), Box<dyn std::error::Error>> {
    use zed_rt::{OwnedWord, RtContext};
    use zed_zir::{
        DomainSummary, IntInterval, NodeKind, PrimOp, TypeTestCarrier, TypeTestNode, TypeTestSpec,
    };
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let ok_sym = interner.intern("ok");
    let none_sym = interner.intern("none");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(ok_sym)));
    let niched_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
        ZirType::Atom(Some(none_sym)),
    ]));

    let (fid, reg, ps) = b.begin_function(
        interner.intern("pair_tt_aot"),
        &[
            ParamSpec::new(int_f),
            ParamSpec::new(atom_f),
            ParamSpec::new(niched_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let bs = std::slice::from_ref(&bool_f);
    let (_, a_i64) = b.emit_node(
        reg,
        NodeKind::Prim(PrimOp::AtomIs(ok_sym)),
        &[ps[0]],
        bs,
        sp,
    )?;
    let (_, a_atom) = b.emit_node(
        reg,
        NodeKind::Prim(PrimOp::AtomIs(ok_sym)),
        &[ps[1]],
        bs,
        sp,
    )?;
    let (_, a_niche) = b.emit_node(
        reg,
        NodeKind::Prim(PrimOp::AtomIs(none_sym)),
        &[ps[2]],
        bs,
        sp,
    )?;
    let c_id = zed_intern::SymId(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM);
    let (_, a_cancel) = b.emit_node(reg, NodeKind::Prim(PrimOp::AtomIs(c_id)), &[ps[1]], bs, sp)?;

    let union_spec = TypeTestSpec {
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::Carrier(TypeTestCarrier::Bool),
            TypeTestNode::Union(vec![0, 1]),
        ],
        root: 2,
        negated: false,
    };
    let (_, tt_u) = b.emit_const(
        reg,
        ConstVal::Bytes(union_spec.encode()),
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, r_u) = b.emit_prim(
        reg,
        PrimOp::RangeContains,
        &[tt_u, ps[0]],
        bool_f.clone(),
        sp,
    )?;
    let int_spec = TypeTestSpec {
        nodes: vec![TypeTestNode::Carrier(TypeTestCarrier::Int)],
        root: 0,
        negated: false,
    };
    let (_, tt_n) = b.emit_const(
        reg,
        ConstVal::Bytes(int_spec.encode()),
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, r_n) = b.emit_prim(
        reg,
        PrimOp::RangeContains,
        &[tt_n, ps[2]],
        bool_f.clone(),
        sp,
    )?;
    let (_, _s_empty) = b.emit_const(reg, ConstVal::Str(String::new()), EdgeFact::unknown(), sp)?;
    let (_, _s_nonempty) = b.emit_const(
        reg,
        ConstVal::Str("aot_blob".into()),
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, acc1) = b.emit_prim(reg, PrimOp::Or, &[a_i64[0], a_atom[0]], bool_f.clone(), sp)?;
    let (_, acc2) = b.emit_prim(
        reg,
        PrimOp::Or,
        &[a_niche[0], a_cancel[0]],
        bool_f.clone(),
        sp,
    )?;
    let (_, acc3) = b.emit_prim(reg, PrimOp::Or, &[r_u, r_n], bool_f.clone(), sp)?;
    let (_, acc4) = b.emit_prim(reg, PrimOp::Or, &[acc1, acc2], bool_f.clone(), sp)?;
    let (_, out) = b.emit_prim(reg, PrimOp::Or, &[acc4, acc3], bool_f, sp)?;
    b.set_region_results(reg, &[out])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(1024);
    let (w0, w1, w2) = (
        OwnedWord::int(7),
        OwnedWord::atom(ok_sym.0),
        OwnedWord::atom(none_sym.0),
    );
    let res = jit.call_func_owned(fid, &mut ctx, &[&w0, &w1, &w2])?;
    assert_eq!(res.as_bool(), Some(true));
    let _ = res;
    assert_eq!(ctx.heap.live_objects(), 0);

    let aot_cfg = AotConfig {
        atoms,
        emit_dwarf: false,
        emit_main: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&m, &rc, None, Some(&interner), &aot_cfg)?;
    assert!(!obj.bytes.is_empty());
    Ok(())
}

#[test]
fn cov_range_bounds_and_bitmasks() {
    use crate::ssa_range_opt::{
        fuse_range_bounds, is_congruent_zero_bitmask, is_redundant_bitmask,
    };
    use zed_zir::PrimOp;
    for (a, l, h) in [
        (true, PrimOp::Ge, PrimOp::Le),
        (true, PrimOp::Ge, PrimOp::Lt),
        (true, PrimOp::Gt, PrimOp::Le),
        (true, PrimOp::Gt, PrimOp::Lt),
        (false, PrimOp::Lt, PrimOp::Gt),
        (false, PrimOp::Lt, PrimOp::Ge),
        (false, PrimOp::Le, PrimOp::Gt),
        (false, PrimOp::Le, PrimOp::Ge),
    ] {
        assert!(fuse_range_bounds(a, l, 5, h, 20).is_some());
    }
    assert!(fuse_range_bounds(true, PrimOp::Eq, 0, PrimOp::Le, 10).is_none());
    assert!(fuse_range_bounds(true, PrimOp::Gt, i64::MAX, PrimOp::Le, i64::MAX).is_none());
    assert!(is_redundant_bitmask(0xFF, 0, 200) && !is_redundant_bitmask(-1, 0, 1));
    assert!(is_congruent_zero_bitmask(3, 0, 8) && !is_congruent_zero_bitmask(3, 0, 6));
}

#![forbid(unsafe_code)]

use super::*;
use crate::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

#[test]
fn flat_field_load_predicates_cover_record_tuple_and_bytes() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, params) = mb
        .begin_function(
            interner.intern("f"),
            &[
                ParamSpec {
                    name: Some(interner.intern("b")),
                    fact: EdgeFact::typed(ZirType::Bytes),
                },
                ParamSpec {
                    name: Some(interner.intern("xs")),
                    fact: EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                },
            ],
            false,
            sp,
        )
        .expect("begin_fn");
    let (_, lp_b) = mb
        .emit_load_param(r, 0, EdgeFact::typed(ZirType::Bytes), sp)
        .expect("lp_b");
    let (_, c0) = mb
        .emit_const(
            r,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c0");
    let (_, rg) = mb
        .emit_prim(
            r,
            PrimOp::RecordGet(interner.intern("qs")),
            &[params[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )
        .expect("rg");
    let (_, tg) = mb
        .emit_prim(
            r,
            PrimOp::TupleGet(0),
            &[params[1]],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
            sp,
        )
        .expect("tg");
    let (_, gi) = mb
        .emit_prim(
            r,
            PrimOp::ArrayGet,
            &[rg, c0],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("gi");
    mb.set_region_results(r, &[gi]).expect("res");
    let zir = mb.finish();
    assert!(is_flat_field_or_nested_source(&zir, rg));
    assert!(is_flat_field_or_nested_source(&zir, tg));
    assert!(is_flat_field_or_nested_source(&zir, gi));
    assert!(!is_flat_field_or_nested_source(&zir, params[1]));
    assert!(!is_flat_field_or_nested_source(&zir, lp_b));
    assert!(!is_flat_field_or_nested_source(&zir, c0));
    assert!(should_use_flat_field_load(&zir, lp_b, ValRepr::UnboxedI64));
    assert!(!should_use_flat_field_load(
        &zir,
        params[1],
        ValRepr::UnboxedI64
    ));
}

#[test]
fn flat_field_load_executes_unboxed_tuple_get_i64_and_f64() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (_, r, _) = mb
        .begin_function(interner.intern("main"), &[], true, sp)
        .expect("main");
    let i_f = EdgeFact::typed(ZirType::Int);
    let f_f = EdgeFact::typed(ZirType::F64);
    let ai_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let af_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (_, v1) = mb
        .emit_const(r, ConstVal::Int(11.into()), i_f.clone(), sp)
        .expect("v1");
    let (_, f1) = mb
        .emit_const(
            r,
            ConstVal::F64(zed_num::CanonF64::new(2.5)),
            f_f.clone(),
            sp,
        )
        .expect("f1");
    let (_, ai) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[v1], ai_f.clone(), sp)
        .expect("ai");
    let (_, af) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[f1], af_f.clone(), sp)
        .expect("af");
    let (_, tup) = mb
        .emit_prim(r, PrimOp::TupleMake, &[ai, af], EdgeFact::default(), sp)
        .expect("tup");
    let (_, t0) = mb
        .emit_prim(r, PrimOp::TupleGet(0), &[tup], ai_f, sp)
        .expect("t0");
    let (_, t1) = mb
        .emit_prim(r, PrimOp::TupleGet(1), &[tup], af_f, sp)
        .expect("t1");
    let (_, idx0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f.clone(), sp)
        .expect("idx0");
    let (_, ei) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t0, idx0], i_f.clone(), sp)
        .expect("ei");
    let (_, ef) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[t1, idx0], f_f, sp)
        .expect("ef");
    let (_, fi) = mb
        .emit_prim(r, PrimOp::CastToInt, &[ef], i_f.clone(), sp)
        .expect("fi");
    let (_, out) = mb
        .emit_prim(r, PrimOp::Add, &[ei, fi], i_f, sp)
        .expect("out");
    mb.set_region_results(r, &[out]).expect("res");
    let zir = mb.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let args: [&OwnedWord; 0] = [];
    let res = jit
        .call_by_name_owned(interner.intern("main"), &mut ctx, &args)
        .expect("call");
    assert_eq!(res.as_int(), Some(13));
    ctx.heap.release(res).expect("release");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn flat_field_load_predicates_cover_defensive_oob_and_cycle_paths() {
    use zed_zir::{Node, NodeId, RegionId, ValueDef, ValueOrigin, ZirModule};

    let mut zir = ZirModule::default();
    // 1. OOB ValueId -> line 48
    assert!(!is_flat_field_or_nested_source(&zir, ValueId(999)));

    // 2. NodeOutput pointing to OOB NodeId -> line 53
    let v_bad_node = zir.values.push(ValueDef {
        origin: ValueOrigin::NodeOutput {
            node: NodeId(999),
            index: 0,
        },
        region: RegionId(0),
        name: None,
    });
    assert!(!is_flat_field_or_nested_source(&zir, v_bad_node));

    // 3. LoadParam pointing to OOB RegionId -> line 63
    let n_bad_reg = zir.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 0 },
        inputs: zed_zir::IdSpan::EMPTY,
        outputs: zed_zir::IdSpan::EMPTY,
        region: RegionId(999),
    });
    let v_bad_reg = zir.values.push(ValueDef {
        origin: ValueOrigin::NodeOutput {
            node: n_bad_reg,
            index: 0,
        },
        region: RegionId(999),
        name: None,
    });
    assert!(!is_flat_field_or_nested_source(&zir, v_bad_reg));

    // 4. LoadParam pointing to OOB param index -> line 66
    let r0 = zir.regions.push(zed_zir::Region {
        kind: zed_zir::RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let n_bad_idx = zir.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 5 },
        inputs: zed_zir::IdSpan::EMPTY,
        outputs: zed_zir::IdSpan::EMPTY,
        region: r0,
    });
    let v_bad_idx = zir.values.push(ValueDef {
        origin: ValueOrigin::NodeOutput {
            node: n_bad_idx,
            index: 0,
        },
        region: r0,
        name: None,
    });
    assert!(!is_flat_field_or_nested_source(&zir, v_bad_idx));

    // 5. Self-cycle LoadParam exceeding 8 hops -> line 76
    let n_cyc = zir.nodes.push(Node {
        kind: NodeKind::LoadParam { index: 0 },
        inputs: zed_zir::IdSpan::EMPTY,
        outputs: zed_zir::IdSpan::EMPTY,
        region: r0,
    });
    let v_cyc = zir.values.push(ValueDef {
        origin: ValueOrigin::NodeOutput {
            node: n_cyc,
            index: 0,
        },
        region: r0,
        name: None,
    });
    zir.regions.get_mut(r0).expect("r0").params.push(v_cyc);
    assert!(!is_flat_field_or_nested_source(&zir, v_cyc));
}

fn build_bytes_and_f32_module(interner: &mut Interner) -> ZirModule {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let i_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let af_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (_, r, ps) = mb
        .begin_function(
            interner.intern("bytes_and_f32"),
            &[ParamSpec::new(bytes_f), ParamSpec::new(b_f)],
            false,
            sp,
        )
        .expect("fn");
    let (_, idx0) = mb
        .emit_const(r, ConstVal::Int(0.into()), i_f.clone(), sp)
        .expect("idx0");
    let (_, c3) = mb
        .emit_const(r, ConstVal::F64(zed_num::CanonF64::new(3.0)), f64_f, sp)
        .expect("c3");
    let (_, af) = mb
        .emit_prim(r, PrimOp::ArrayMake, &[c3], af_f, sp)
        .expect("af");
    let (_, b0) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[ps[0], idx0], i_f.clone(), sp)
        .expect("b0");
    let (_, f32_v) = mb
        .emit_prim(r, PrimOp::ArrayGet, &[af, idx0], f32_f, sp)
        .expect("f32_v");
    let (_, f64_v) = mb
        .emit_prim(
            r,
            PrimOp::CastToF64,
            &[f32_v],
            EdgeFact::typed(ZirType::F64),
            sp,
        )
        .expect("f64_v");
    let (_, f32_i) = mb
        .emit_prim(r, PrimOp::CastToInt, &[f64_v], i_f.clone(), sp)
        .expect("f32_i");
    let _ = mb
        .emit_prim(
            r,
            PrimOp::ArrayGet,
            &[ps[0], idx0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("slow_b");
    let (_, sum) = mb
        .emit_prim(r, PrimOp::Add, &[b0, f32_i], i_f, sp)
        .expect("sum");
    mb.set_region_results(r, &[sum]).expect("res");
    mb.finish()
}

#[test]
fn flat_field_load_executes_unboxed_bytes_i64_f32_and_non_int_fallback() {
    let mut interner = Interner::new();
    let zir = build_bytes_and_f32_module(&mut interner);
    let rc = plan_module_rc(&zir).expect("rc");
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )
    .expect("jit");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let buf = ctx
        .heap
        .alloc_bytes_owned(b"ABCDEFGHIJKLMNOPQRST")
        .expect("alloc_bytes");
    let flag = OwnedWord::bool(false);
    let res = jit
        .call_by_name_owned(interner.intern("bytes_and_f32"), &mut ctx, &[&buf, &flag])
        .expect("call");
    assert_eq!(res.as_int(), Some(68), "got res={res:?}");
    ctx.heap.release(res).expect("rel_res");
    ctx.heap.release(buf).expect("rel_buf");
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn coll_may_be_array_or_bytes_covers_unions_unknown_and_large_module_non_loop() {
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    assert_eq!(coll_may_be_array_or_bytes(&arr_t), (true, false));
    assert_eq!(coll_may_be_array_or_bytes(&ZirType::Bytes), (false, true));
    assert_eq!(coll_may_be_array_or_bytes(&ZirType::Unknown), (true, true));
    assert_eq!(coll_may_be_array_or_bytes(&ZirType::Int), (false, false));
    assert_eq!(
        coll_may_be_array_or_bytes(&ZirType::Union(vec![arr_t.clone(), ZirType::Atom(None)])),
        (true, false)
    );
    assert_eq!(
        coll_may_be_array_or_bytes(&ZirType::Union(vec![arr_t, ZirType::Bytes])),
        (true, true)
    );

    // Execute both Unknown `(true, true)` field load (small module) and `> 64`-func non-loop gating.
    for pad_funcs in [0usize, 65usize] {
        let mut it = Interner::new();
        let sp = Span::synthetic();
        let i_f = EdgeFact::typed(ZirType::Int);
        let unk_f = EdgeFact::default();
        let mut mb = ModuleBuilder::new();
        for k in 0..pad_funcs {
            let (_, rp, _) = mb
                .begin_function(it.intern(&format!("pad_fld_{k}")), &[], true, sp)
                .expect("pad");
            let (_, z) = mb
                .emit_const(rp, ConstVal::Int(0.into()), i_f.clone(), sp)
                .expect("z");
            mb.set_region_results(rp, &[z]).expect("pad_res");
        }
        let (mfid, r, ps) = mb
            .begin_function(
                it.intern("probe_unk"),
                std::slice::from_ref(&ParamSpec::new(unk_f.clone())),
                true,
                sp,
            )
            .expect("probe_unk");
        mb.set_entry(mfid);
        let (_, idx0) = mb
            .emit_const(r, ConstVal::Int(0.into()), i_f.clone(), sp)
            .expect("idx0");
        let (_, tg) = mb
            .emit_prim(r, PrimOp::TupleGet(0), &[ps[0]], unk_f, sp)
            .expect("tg");
        let (_, elem) = mb
            .emit_prim(r, PrimOp::ArrayGet, &[tg, idx0], i_f, sp)
            .expect("elem");
        mb.set_region_results(r, &[elem]).expect("res");
        let zir = mb.finish();
        let rc = plan_module_rc(&zir).expect("rc");
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                atoms: AtomTable::from_interner(&mut it),
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )
        .expect("jit");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let v42 = OwnedWord::int(42);
        let arr = ctx.heap.alloc_array_owned(&[&v42]).expect("arr");
        let tup_a = ctx.heap.alloc_tuple_owned(&[&arr]).expect("tup_a");
        let out_a = jit
            .call_by_name_owned(it.intern("probe_unk"), &mut ctx, &[&tup_a])
            .expect("call_a");
        assert_eq!(out_a.as_int(), Some(42));
        let bytes = ctx
            .heap
            .alloc_bytes_owned(b"Z0123456789ABCDEF")
            .expect("bytes");
        let tup_b = ctx.heap.alloc_tuple_owned(&[&bytes]).expect("tup_b");
        let out_b = jit
            .call_by_name_owned(it.intern("probe_unk"), &mut ctx, &[&tup_b])
            .expect("call_b");
        assert_eq!(out_b.as_int(), Some(i64::from(b'Z')));
        for w in [out_a, out_b, tup_a, tup_b, arr, bytes] {
            ctx.heap.release(w).expect("rel");
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
fn guarded_field_unbox_and_const_scalar_cover_all_reprs() {
    use cranelift_codegen::ir::{InstBuilder, types};
    use cranelift_frontend::FunctionBuilder;

    use crate::abi_map::{SsaVal, ValRepr};
    use crate::proof_opts::ConstScalar;
    use crate::ssa_flat_else::ssa_flat_else_prefix::ssa_flat_else_field::{
        emit_guarded_field_unbox, guarded_const_scalar_val,
    };

    let mut func = cranelift_codegen::ir::Function::new();
    let mut fb_ctx = cranelift_frontend::FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    let slow = b.create_block();
    b.switch_to_block(entry);
    b.seal_block(entry);
    let vt = b.ins().iconst(types::I64, 1);
    let vp = b.ins().iconst(types::I64, 42);
    assert!(matches!(
        emit_guarded_field_unbox(&mut b, vt, vp, ValRepr::UnboxedI64, slow),
        SsaVal::I64(_)
    ));
    assert!(matches!(
        emit_guarded_field_unbox(&mut b, vt, vp, ValRepr::UnboxedF64, slow),
        SsaVal::F64(_)
    ));
    assert!(matches!(
        emit_guarded_field_unbox(&mut b, vt, vp, ValRepr::UnboxedBool, slow),
        SsaVal::Bool(_)
    ));
    assert!(matches!(
        emit_guarded_field_unbox(&mut b, vt, vp, ValRepr::BoxedWord, slow),
        SsaVal::Word(_, _)
    ));
    assert!(matches!(
        guarded_const_scalar_val(&mut b, ConstScalar::Int(5)),
        Some(SsaVal::I64(_))
    ));
    assert!(matches!(
        guarded_const_scalar_val(&mut b, ConstScalar::F64Bits(1.5_f64.to_bits())),
        Some(SsaVal::F64(_))
    ));
    assert!(matches!(
        guarded_const_scalar_val(&mut b, ConstScalar::F32Bits(1.5_f32.to_bits())),
        Some(SsaVal::F32(_))
    ));
    assert!(matches!(
        guarded_const_scalar_val(&mut b, ConstScalar::Bool(true)),
        Some(SsaVal::Bool(_))
    ));
    assert!(guarded_const_scalar_val(&mut b, ConstScalar::Unit).is_none());
    b.ins().jump(slow, &[]);
    b.switch_to_block(slow);
    b.seal_block(slow);
    b.ins().return_(&[]);
}

#[test]
fn prefix_nonheap_rejects_unknown_prim_node() -> Result<(), Box<dyn std::error::Error>> {
    use crate::proof_opts::analyze_module_opts;
    use crate::ssa_flat_else::ssa_flat_else_prefix::prefix_node_is_nonheap_on_fast_path;
    let (sp, mut it, unk) = (Span::synthetic(), Interner::new(), EdgeFact::default());
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) =
        mb.begin_function(it.intern("f"), &[ParamSpec::new(unk.clone())], true, sp)?;
    mb.set_entry(fid);
    let (nid, out) = mb.emit_prim(r0, PrimOp::StrLen, &[ps[0]], unk, sp)?;
    mb.set_region_results(r0, &[out])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    assert!(!prefix_node_is_nonheap_on_fast_path(&m, &opt, nid));
    Ok(())
}

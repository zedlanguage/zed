//! Large-module (`66`-function) and direct `FuncLowerCtx` coverage tests for
//! `ssa_coll.rs` and `ssa_prim_euclid.rs` (cold non-loop lowering, `Theta` hot
//! loop overrides, Perceus reuse shims, and defensive operand edge cases).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

use crate::abi_map::{AtomTable, ConstBlobPool, INTERNAL_RESOURCE_TAG, SsaVal, ValRepr};
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit::{AotConfig, emit_module_object};
use crate::proof_opts::{NodeOptInfo, analyze_module_opts};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_euclid_cov_tests::build_34_fn_module;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;
use crate::{OptLevel, ssa_coll, ssa_prim_euclid};

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn large_66_fn_module_and_direct_emitters_cover_cold_and_reuse_paths() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let tag_a = it.intern("fa");
    let tag_b = it.intern("fb");
    let tag_c = it.intern("fc");
    let any = EdgeFact::unknown();
    let b_f = EdgeFact::typed(ZirType::Bool);
    let i_mid = bounded(-50, 50);
    let i_div = bounded(-10, 10);
    let mut mb = ModuleBuilder::new();

    // 0: non-loop function in >64-fn module (hits compact cold paths)
    let (f0, r0, p0) = mb
        .begin_function(
            it.intern("cold_66"),
            &[
                ParamSpec::new(any.clone()),
                ParamSpec::new(any.clone()),
                ParamSpec::new(i_mid),
                ParamSpec::new(i_div),
            ],
            true,
            sp,
        )
        .expect("cold_66");
    mb.set_entry(f0);
    let (_, dup_t) = mb
        .emit_prim(
            r0,
            PrimOp::TupleMake,
            &[p0[0], p0[0], p0[0]],
            any.clone(),
            sp,
        )
        .expect("dup_t");
    let (_, tg) = mb
        .emit_prim(r0, PrimOp::TupleGet(0), &[dup_t], any.clone(), sp)
        .expect("tg");
    let (_, dq) = mb
        .emit_prim(r0, PrimOp::Div, &[p0[2], p0[3]], any.clone(), sp)
        .expect("dq");
    let (_, dm) = mb
        .emit_prim(r0, PrimOp::Mod, &[p0[2], p0[3]], any.clone(), sp)
        .expect("dm");
    let (_, eqw) = mb
        .emit_prim(r0, PrimOp::Eq, &[tg, p0[0]], b_f.clone(), sp)
        .expect("eqw");
    let (_, ai) = mb
        .emit_prim(r0, PrimOp::AtomIs(tag_a), &[p0[0]], b_f.clone(), sp)
        .expect("ai");
    let (_, c0) = mb
        .emit_const(r0, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("c0");
    let (_, arr) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[dq, dm], any.clone(), sp)
        .expect("arr");
    let (_, ag_fast) = mb
        .emit_prim(r0, PrimOp::ArrayGet, &[arr, c0], any.clone(), sp)
        .expect("ag_fast");
    let (_, ag_dyn) = mb
        .emit_prim(r0, PrimOp::ArrayGet, &[arr, p0[0]], any.clone(), sp)
        .expect("ag_dyn");
    let (_, asl) = mb
        .emit_prim(r0, PrimOp::ArraySlice, &[arr, c0, c0], any.clone(), sp)
        .expect("asl");
    let (_, aw) = mb
        .emit_prim(r0, PrimOp::AtomWrap(tag_a), &[ag_fast], any.clone(), sp)
        .expect("aw");
    let (_, atag) = mb
        .emit_prim(r0, PrimOp::AtomTag, &[aw], any.clone(), sp)
        .expect("atag");
    let (_, apay) = mb
        .emit_prim(r0, PrimOp::AtomPayload, &[aw], any.clone(), sp)
        .expect("apay");
    let ka = mb
        .emit_const(
            r0,
            ConstVal::Atom(tag_a),
            EdgeFact::typed(ZirType::Atom(Some(tag_a))),
            sp,
        )
        .expect("ka")
        .1;
    let kb = mb
        .emit_const(
            r0,
            ConstVal::Atom(tag_b),
            EdgeFact::typed(ZirType::Atom(Some(tag_b))),
            sp,
        )
        .expect("kb")
        .1;
    let kc = mb
        .emit_const(
            r0,
            ConstVal::Atom(tag_c),
            EdgeFact::typed(ZirType::Atom(Some(tag_c))),
            sp,
        )
        .expect("kc")
        .1;
    let (_, rec) = mb
        .emit_prim(
            r0,
            PrimOp::RecordMake,
            &[ka, asl, kb, atag, kc, apay],
            any.clone(),
            sp,
        )
        .expect("rec");
    let (_, rw) = mb
        .emit_prim(
            r0,
            PrimOp::RecordWith(tag_b),
            &[rec, ag_dyn],
            any.clone(),
            sp,
        )
        .expect("rw");
    let (_, rg) = mb
        .emit_prim(r0, PrimOp::RecordGet(tag_a), &[rw], any.clone(), sp)
        .expect("rg");
    let (_, out0) = mb
        .emit_prim(r0, PrimOp::TupleMake, &[rg, eqw, ai], any.clone(), sp)
        .expect("out0");
    mb.set_region_results(r0, &[out0]).expect("res0");

    // 1: Theta loop inside >64-fn module (`theta_depth > 0`)
    let (_, r1, p1) = mb
        .begin_function(
            it.intern("hot_66"),
            std::slice::from_ref(&ParamSpec::new(any.clone())),
            true,
            sp,
        )
        .expect("hot_66");
    let (th, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            std::slice::from_ref(&ParamSpec::new(any.clone())),
        )
        .expect("th");
    let (_, c_false) = mb
        .emit_const(th, ConstVal::Bool(false), b_f.clone(), sp)
        .expect("c_false");
    let (_, th_ai) = mb
        .emit_prim(th, PrimOp::AtomIs(tag_a), &[tps[0]], b_f, sp)
        .expect("th_ai");
    let (_, th_t) = mb
        .emit_prim(th, PrimOp::TupleMake, &[tps[0], th_ai], any.clone(), sp)
        .expect("th_t");
    mb.set_region_results(th, &[c_false, th_t]).expect("rth");
    let (_, tho) = mb
        .emit_theta(r1, th, &[p1[0]], std::slice::from_ref(&any), sp)
        .expect("theta");
    mb.set_region_results(r1, &tho).expect("res1");

    let f_pad = bounded(0, 10);
    for idx in 0..64 {
        let name = format!("pad66_{idx}");
        let (_, r, ps) = mb
            .begin_function(
                it.intern(&name),
                std::slice::from_ref(&ParamSpec::new(f_pad.clone())),
                true,
                sp,
            )
            .expect("pad66");
        mb.set_region_results(r, &[ps[0]]).expect("pad66_res");
    }

    let zir66 = mb.finish();
    assert_eq!(zir66.funcs.len(), 66);
    let rc66 = plan_module_rc(&zir66).expect("rc66");
    let atoms66 = AtomTable::from_interner(&mut it);
    let obj66 = emit_module_object(
        &zir66,
        &rc66,
        None,
        Some(&it),
        &AotConfig {
            atoms: atoms66,
            opt_level: OptLevel::Fast,
            ..AotConfig::default()
        },
    )
    .expect("obj66");
    assert!(!obj66.bytes.is_empty());

    let jit66 = JitModule::compile(
        &zir66,
        &rc66,
        JitConfig {
            atoms: atoms66,
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
        },
    )
    .expect("jit66");
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (a0, a1, a2, a3) = (
        OwnedWord::int(0),
        OwnedWord::int(1),
        OwnedWord::int(-7),
        OwnedWord::int(3),
    );
    let c_out = jit66
        .call_by_name_owned(it.intern("cold_66"), &mut ctx, &[&a0, &a1, &a2, &a3])
        .expect("cold_call");
    ctx.heap.release(c_out).expect("rel_cout");
    let h_out = jit66
        .call_by_name_owned(it.intern("hot_66"), &mut ctx, &[&a0])
        .expect("hot_call");
    ctx.heap.release(h_out).expect("rel_hout");
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut it34 = Interner::new();
    let (zir34, _, _) = build_34_fn_module(&mut it34);
    let rc34 = plan_module_rc(&zir34).expect("rc34");
    run_direct_coll_euclid(&zir34, &rc34);
}

fn exercise_direct_on_module<M: Module>(clif: &mut M, zir: &ZirModule, rc: &ModuleRcPlan) {
    let opt = analyze_module_opts(zir, rc, true);
    let rt = declare_rt_symbols(clif).expect("rt");
    let share = ShareLowerIndex::build(zir, None, false).expect("share");
    let mut mctx = LowerModuleCtx {
        zir,
        rc,
        opt: &opt,
        share,
        clif,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: DenseMap::new(),
        rest_funcs: FastHashMap::default(),
        lambdas: FastHashMap::default(),
        blobs: ConstBlobPool::default(),
        names: None,
        record_debug: false,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: crate::proof_opts::count_value_uses(zir),
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: LowerExtState::default(),
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(zir, true, None),
        wavefront_2d_families: FastHashMap::default(),
    };
    let mut func = Function::new();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.ins().iconst(types::I64, 0);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::default(),
    };

    let b0 = zir.funcs.get(FuncId(0)).expect("f0").body;
    let p0 = zir.regions.get(b0).expect("b0").params[0];
    let vi = fl.builder.ins().iconst(types::I64, 5);
    let vb = fl.builder.ins().iconst(types::I8, 1);
    let vf32 = fl.builder.ins().f32const(1.0);
    let vf64 = fl.builder.ins().f64const(2.0);
    fl.set_val(p0, SsaVal::Word(vi, vi));

    let _ = ssa_coll::unbox_owned_word(&mut fl, ValRepr::BoxedWord, vi, vi);
    let _ = ssa_coll::unbox_owned_word(&mut fl, ValRepr::UnboxedI64, vi, vi);
    let _ = ssa_coll::emit_word_seq_alloc(&mut fl, &[p0, p0], Some(p0), true);
    let _ = ssa_coll::emit_word_seq_alloc(&mut fl, &[p0, p0], Some(p0), false);
    let _ = ssa_coll::emit_word_seq_alloc(&mut fl, &[p0, p0], None, true);
    let _ = ssa_coll::emit_tuple_get(&mut fl, &[], 0, ValRepr::BoxedWord, false);
    for bad_idx in [u32::MAX, 200_000_000, (i32::MAX / 16) as u32] {
        let _ = ssa_coll::emit_tuple_get(&mut fl, &[p0], bad_idx, ValRepr::BoxedWord, false);
    }
    let _ = ssa_coll::emit_tuple_get(&mut fl, &[p0], 0, ValRepr::BoxedWord, true);
    fl.mctx.ext.o15b.active_borrowed_tuple_get = true;
    let _ = ssa_coll::emit_tuple_get(&mut fl, &[p0], 0, ValRepr::BoxedWord, false);
    fl.mctx.ext.o15b.active_borrowed_tuple_get = false;

    let _ = ssa_coll::emit_array_get(&mut fl, &[p0, p0], ValRepr::BoxedWord, false);
    let _ =
        ssa_coll::emit_array_get_slow(&mut fl, vi, vi, SsaVal::I64(vi), ValRepr::BoxedWord, true);
    let _ = ssa_coll::emit_array_get_slow(
        &mut fl,
        vi,
        vi,
        SsaVal::Word(vi, vi),
        ValRepr::BoxedWord,
        true,
    );
    let _ = ssa_coll::emit_array_len(&mut fl, &[p0], ValRepr::UnboxedI64);
    let _ = ssa_coll::emit_array_slice(&mut fl, &[], ValRepr::BoxedWord);
    let atom_tag_sym = fl.mctx.rt.atom_tag;
    let _ = ssa_coll::emit_unary_rt_word(&mut fl, &[], atom_tag_sym, ValRepr::BoxedWord);
    let _ = ssa_coll::emit_atom_wrap(&mut fl, 1, &[p0], Some(p0));
    let _ = ssa_coll::emit_record_make(&mut fl, &[p0, p0], Some(p0));
    let _ = crate::ssa_lower_ext::ssa_ump_reuse::can_elide_dismantle_take(&fl, None);
    let _ = crate::ssa_lower_ext::ssa_ump_reuse::can_elide_dismantle_take(&fl, Some(p0));
    if let Some((nid, _)) = fl.mctx.zir.nodes.iter_enumerated().next() {
        fl.mctx.ext.ump.active_node = Some(nid);
        let _ = crate::ssa_lower_ext::ssa_ump_reuse::can_elide_reuse(&fl, p0);
        let _ = crate::ssa_lower_ext::ssa_ump_reuse::can_elide_dismantle_take(&fl, Some(p0));
        if let Ok(mut plan) = zed_zir::plan_static_memory(fl.mctx.zir, fl.mctx.rc) {
            plan.node_elisions.insert(
                nid,
                zed_zir::NodeElisionPlan {
                    unconditional_reuse: true,
                    ..Default::default()
                },
            );
            fl.mctx.ext.ump.plan = Some(plan);
            let sym = crate::ssa_lower_ext::ssa_ump_reuse::select_record_make_reuse_sym(
                &mut fl, p0, vi, vi,
            );
            assert_eq!(sym, fl.mctx.rt.ump.record_make_reuse_unique);
            fl.mctx.ext.ump.plan = None;
        }
        fl.mctx.ext.ump.active_node = None;
    }
    let _ = ssa_coll::emit_record_get_slow(&mut fl, vi, vi, 0, true);
    let _ = ssa_coll::emit_record_get_slow(&mut fl, vi, vi, 0, false);
    let _ = ssa_coll::emit_record_get(&mut fl, &[p0], 0, ValRepr::BoxedWord, false);
    let _ = ssa_coll::emit_record_with_slow(&mut fl, vi, vi, 0, vi, vi);
    let _ = ssa_coll::emit_record_with(&mut fl, &[p0, p0], 0, ValRepr::BoxedWord);

    let _ = ssa_coll::emit_atom_is(&mut fl, 1, &[], ValRepr::UnboxedBool);
    let _ = ssa_coll::emit_is_any_atom(&mut fl, &[], ValRepr::UnboxedBool);
    for sv in [
        SsaVal::Unit,
        SsaVal::Bool(vb),
        SsaVal::I64(vi),
        SsaVal::F32(vf32),
        SsaVal::F64(vf64),
        SsaVal::Atom(vi),
        SsaVal::NichedPtr(vi, 2),
        SsaVal::Word(vi, vi),
    ] {
        fl.set_val(p0, sv);
        let _ = ssa_coll::emit_atom_is(&mut fl, 1, &[p0], ValRepr::UnboxedBool);
        let _ = ssa_coll::emit_atom_is(&mut fl, INTERNAL_RESOURCE_TAG, &[p0], ValRepr::UnboxedBool);
        let _ = ssa_coll::emit_is_any_atom(&mut fl, &[p0], ValRepr::UnboxedBool);
    }

    assert!(ssa_prim_euclid::try_emit_small_const(&mut fl, &ConstVal::Unit).is_none());
    let _ = ssa_prim_euclid::emit_guarded_euclid_div(&mut fl, vi, vi, Some(3), true, false, true);
    assert!(
        ssa_prim_euclid::emit_i64_div_or_mod(
            &mut fl,
            PrimOp::Add,
            &[p0, p0],
            (vi, vi),
            None,
            false,
            NodeOptInfo::default(),
        )
        .is_none()
    );
    assert!(ssa_prim_euclid::try_emit_small_word_eq(&mut fl, PrimOp::Lt, vi, vi, vi, vi).is_none());
}

fn run_direct_coll_euclid(zir: &ZirModule, rc: &ModuleRcPlan) {
    let isa1 = crate::host_isa(OptLevel::Fast).expect("isa1");
    let ob = ObjectBuilder::new(isa1, "coll_euc", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    exercise_direct_on_module(&mut obj, zir, rc);

    let isa2 = crate::host_isa(OptLevel::Fast).expect("isa2");
    let jb = JITBuilder::with_isa(isa2, default_libcall_names());
    let mut jit = JITModule::new(jb);
    exercise_direct_on_module(&mut jit, zir, rc);
}

//! Direct `FuncLowerCtx` unit tests for `ssa_restitute_ops.rs` across
//! `ObjectModule` and `JITModule`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Function, InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, NodeId, NodeRcOps, ParamSpec, PrimOp, RcOp,
    Region, RegionId, RegionKind, RestitutedCallSite, ShellRefill, ValueId, ZirModule, ZirType,
    plan_module_rc,
};

use super::{
    emit_else_fast_atom_check, emit_else_unhandled_drops, emit_extra_callee_tag_drops,
    emit_region_refills, has_dismantle_take, release_discarded_else_body_results,
    try_emit_pvec_pop_restitute,
};
use crate::OptLevel;
use crate::abi_map::{AtomTable, ConstBlobPool, SsaVal, ValRepr};
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;

fn exercise_direct_restitute_ops<M: Module>(
    clif: &mut M,
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    extra_regions: &[RegionId],
    r_multi: RegionId,
) {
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

    let f0_body = zir.funcs.get(FuncId(0)).expect("f0").body;
    let p0 = zir.regions.get(f0_body).expect("b0").params[0];
    let p1 = zir.regions.get(f0_body).expect("b0").params[1];
    let n0 = zir.regions.get(f0_body).expect("b0").nodes[0];
    let n1 = zir.regions.get(f0_body).expect("b0").nodes[1];
    let vi = fl.builder.ins().iconst(types::I64, 3);
    let w = SsaVal::Word(vi, vi);
    fl.set_val(p0, w);
    fl.set_val(p1, w);

    // 1. `emit_region_refills` (record + tuple)
    emit_region_refills(&mut fl, f0_body);

    // 2. `emit_else_unhandled_drops` across all filter & active arms
    emit_else_unhandled_drops(&mut fl, f0_body, RegionId(99_999), vi);
    for &rid in extra_regions {
        emit_else_unhandled_drops(&mut fl, f0_body, rid, vi);
    }
    emit_else_unhandled_drops(&mut fl, f0_body, f0_body, vi);

    // 3. `emit_extra_callee_tag_drops`
    emit_extra_callee_tag_drops(&mut fl, n0, &[p0], &[w]);
    fl.restitute_mask = Some(vi);
    emit_extra_callee_tag_drops(&mut fl, n0, &[p0], &[]);
    emit_extra_callee_tag_drops(&mut fl, n1, &[p0], &[w]);
    emit_extra_callee_tag_drops(&mut fl, n0, &[p0], &[w]);

    // 4. `has_dismantle_take` & `try_emit_pvec_pop_restitute`
    assert!(!has_dismantle_take(&fl, NodeId(99_999)));
    assert!(!has_dismantle_take(&fl, n1));
    assert!(has_dismantle_take(&fl, n0));
    assert!(try_emit_pvec_pop_restitute(&mut fl, n1, &[p0], ValRepr::BoxedWord).is_none());
    assert!(try_emit_pvec_pop_restitute(&mut fl, n0, &[p0], ValRepr::BoxedWord).is_some());
    assert!(try_emit_pvec_pop_restitute(&mut fl, n0, &[], ValRepr::UnboxedI64).is_some());

    // 5. `emit_else_fast_atom_check` (`all_cold = true` and `all_cold = false`)
    for all_cold in [true, false] {
        let ok_b = fl.builder.create_block();
        let disp_b = fl.builder.create_block();
        fl.builder.append_block_param(disp_b, types::I64);
        emit_else_fast_atom_check(&mut fl, vi, vi, ok_b, disp_b, all_cold);
        fl.builder.switch_to_block(ok_b);
        fl.builder.seal_block(ok_b);
        fl.builder.seal_block(disp_b);
    }

    // 6. `release_discarded_else_body_results`
    release_discarded_else_body_results(&mut fl, f0_body, f0_body, &[]);
    release_discarded_else_body_results(&mut fl, f0_body, f0_body, &[w]);
    release_discarded_else_body_results(
        &mut fl,
        RegionId(99_999),
        f0_body,
        &[w, SsaVal::I64(vi), w],
    );
    release_discarded_else_body_results(&mut fl, r_multi, f0_body, &[w, SsaVal::I64(vi), w, w]);
}

#[test]
fn direct_restitute_ops_cover_refills_unhandled_extra_tags_pvec_and_else_checks() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let tag_a = it.intern("restA");
    let tag_b = it.intern("restB");
    let i_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();

    let (_, r0, p0) = mb
        .begin_function(
            it.intern("f0"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(i_f.clone())],
            true,
            sp,
        )
        .expect("f0");
    let (n0, v_n0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[p0[1]], arr_f.clone(), sp)
        .expect("n0");
    let (n1, v_n1) = mb
        .emit_prim(r0, PrimOp::Add, &[p0[1], p0[1]], i_f.clone(), sp)
        .expect("n1");
    mb.set_region_results(r0, &[v_n0]).expect("rr0");

    let (_, r_multi, pm) = mb
        .begin_function(
            it.intern("f_multi"),
            &[ParamSpec::new(arr_f), ParamSpec::new(i_f)],
            true,
            sp,
        )
        .expect("f_multi");
    mb.set_region_results(r_multi, &[pm[0], pm[1], pm[1], pm[0]])
        .expect("rrm");

    let mut zir = mb.finish();
    let mut rc = plan_module_rc(&zir).expect("rc");

    // Synthetic detached regions for every `emit_else_unhandled_drops` filter branch
    let r_empty = zir.regions.push(Region {
        kind: RegionKind::ElseBody,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let r_oob_val = zir.regions.push(Region {
        kind: RegionKind::ElseBody,
        params: Vec::new(),
        nodes: Vec::new(),
        results: vec![ValueId(99_999)],
    });
    let r_parent_val = zir.regions.push(Region {
        kind: RegionKind::ElseBody,
        params: Vec::new(),
        nodes: Vec::new(),
        results: vec![p0[0]],
    });
    let r_unrest_node = {
        let rid = RegionId(u32::try_from(zir.regions.len()).expect("u32"));
        let vu = zir.values.push(zed_zir::ir::ValueDef {
            region: rid,
            origin: zed_zir::ValueOrigin::NodeOutput { node: n1, index: 0 },
            name: None,
        });
        let _ = v_n1;
        zir.regions.push(Region {
            kind: RegionKind::ElseBody,
            params: Vec::new(),
            nodes: vec![n1],
            results: vec![vu],
        })
    };
    let r_self_param = {
        let rid = RegionId(u32::try_from(zir.regions.len()).expect("u32"));
        let vp = zir.values.push(zed_zir::ir::ValueDef {
            region: rid,
            origin: zed_zir::ValueOrigin::RegionParam {
                region: rid,
                index: 0,
            },
            name: None,
        });
        zir.regions.push(Region {
            kind: RegionKind::ElseBody,
            params: vec![vp],
            nodes: Vec::new(),
            results: vec![vp],
        })
    };
    let extra_regions = [
        r_empty,
        r_oob_val,
        r_parent_val,
        r_self_param,
        r_unrest_node,
    ];

    rc.refill_sites.insert(
        r0,
        vec![
            ShellRefill {
                agg: p0[0],
                value: p0[1],
                field_name: Some(tag_a),
                field_index: 0,
                slot_mask: 1,
            },
            ShellRefill {
                agg: p0[0],
                value: p0[1],
                field_name: None,
                field_index: 1,
                slot_mask: 2,
            },
        ],
    );
    rc.restituted_calls.insert(
        n0,
        RestitutedCallSite {
            slot_mask: 1,
            tags: vec![tag_a],
            unhandled_drops: vec![(p0[0], tag_a)],
        },
    );
    rc.callee_restitute
        .extra_callee_tag_drops
        .insert((n0, 0, tag_a), 0);
    rc.callee_restitute
        .extra_callee_tag_drops
        .insert((n0, 99, tag_b), 0);
    rc.callee_restitute
        .extra_callee_tag_drops
        .insert((n0, 1, tag_b), 64);
    rc.node_ops.insert(
        n0,
        NodeRcOps {
            pre: vec![RcOp::DismantleTake {
                agg: p0[0],
                field_index: 0,
                slot_mask: 1,
                dst: v_n0,
            }],
            post: Vec::new(),
            input_modes: Vec::new(),
        },
    );

    let isa1 = crate::host_isa(OptLevel::Fast).expect("isa1");
    let ob = ObjectBuilder::new(isa1, "rest_ops", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    exercise_direct_restitute_ops(&mut obj, &zir, &rc, &extra_regions, r_multi);

    let isa2 = crate::host_isa(OptLevel::Fast).expect("isa2");
    let jb = JITBuilder::with_isa(isa2, default_libcall_names());
    let mut jit = JITModule::new(jb);
    exercise_direct_restitute_ops(&mut jit, &zir, &rc, &extra_regions, r_multi);

    // Also run on a >64-fn module (`!in_hot_loop_or_small_module`)
    let fdef0 = *zir.funcs.get(FuncId(0)).expect("fdef0");
    while zir.funcs.len() < 66 {
        zir.funcs.push(fdef0);
    }
    let isa3 = crate::host_isa(OptLevel::Fast).expect("isa3");
    let ob3 = ObjectBuilder::new(isa3, "rest_ops66", default_libcall_names()).expect("ob3");
    let mut obj3 = ObjectModule::new(ob3);
    exercise_direct_restitute_ops(&mut obj3, &zir, &rc, &extra_regions, r_multi);

    let isa4 = crate::host_isa(OptLevel::Fast).expect("isa4");
    let jb4 = JITBuilder::with_isa(isa4, default_libcall_names());
    let mut jit4 = JITModule::new(jb4);
    exercise_direct_restitute_ops(&mut jit4, &zir, &rc, &extra_regions, r_multi);
}

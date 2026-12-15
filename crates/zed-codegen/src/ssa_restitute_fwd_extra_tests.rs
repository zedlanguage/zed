#![forbid(unsafe_code)]

use cranelift_codegen::ir::{AbiParam, Function, Signature, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::par_fork::{ForkMode, JoinMode};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, IdSpan, ModuleBuilder, Node, NodeId, NodeKind,
    ParamSpec, PrimOp, RegionId, RegionKind, ZirModule, ZirType, plan_module_rc,
};

use super::{
    collect_func_callees, emit_tail_borrow_forwarder_ir, region_tree_node_count_capped,
    try_define_rest_forwarder, try_define_special_top_func,
};
use crate::OptLevel;
use crate::abi_map::{AtomTable, ConstBlobPool, ValRepr};
use crate::code_inspect::InspectCapture;
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::scalar_ret::{ScalarPairKind, ScalarRetSpec};
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::LowerModuleCtx;
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;
use crate::tail_call::tail_borrow::TailBorrowPlan;

#[test]
fn nested_par_fork_dag_schedule_and_oob_callees_are_walked_safely() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();

    let (fid, root, ps) = mb
        .begin_function(
            it.intern("walk_fn"),
            std::slice::from_ref(&ParamSpec::new(int_f.clone())),
            true,
            sp,
        )
        .expect("walk_fn");
    let (pf_br, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .expect("pf_br");
    let (_, a0) = mb
        .emit_prim(pf_br, PrimOp::Add, &[ps[0], ps[0]], int_f.clone(), sp)
        .expect("a0");
    mb.set_region_results(pf_br, &[a0]).expect("r_pf");

    let (dag_br, _) = mb
        .create_region(RegionKind::GammaBranch, &[])
        .expect("dag_br");
    let (_, a1) = mb
        .emit_prim(dag_br, PrimOp::Sub, &[ps[0], ps[0]], int_f, sp)
        .expect("a1");
    mb.set_region_results(dag_br, &[a1]).expect("r_dag");
    mb.set_region_results(root, &[ps[0]]).expect("r_root");

    let mut m = mb.finish();
    assert_eq!(collect_func_callees(&m, FuncId(999)), None);

    let start = u32::try_from(m.region_pool.len()).expect("u32");
    m.region_pool.push(pf_br);
    m.region_pool.push(dag_br);
    m.region_pool.push(RegionId(99_999));

    let pf_nid = m.nodes.push(Node {
        kind: NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: IdSpan::new(start, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: root,
    });
    let dag_nid = m.nodes.push(Node {
        kind: NodeKind::DagSchedule {
            fork_mode: ForkMode::Inline,
            chunks: IdSpan::new(start + 1, 2),
            schedule_idx: 0,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: root,
    });
    let oob_pf = m.nodes.push(Node {
        kind: NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: IdSpan::new(99_999, 1),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: root,
    });
    let oob_eh = m.nodes.push(Node {
        kind: NodeKind::ElseHandle {
            body: RegionId(99_999),
            arms: IdSpan::new(99_999, 1),
            default_arm: None,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
        region: root,
    });
    let rmut = m.regions.get_mut(root).expect("root_mut");
    rmut.nodes
        .extend([pf_nid, dag_nid, oob_pf, oob_eh, NodeId(99_999)]);

    assert_eq!(region_tree_node_count_capped(&m, root, 100), 7);
    assert_eq!(collect_func_callees(&m, fid), Some(Vec::new()));
}

struct FwdFixture {
    zir: ZirModule,
    f_big: (FuncId, RegionId),
    f_small: (FuncId, RegionId),
    f_cyc: (FuncId, RegionId),
    f_cyc_tb: (FuncId, RegionId),
    f_memo: (FuncId, RegionId),
}

fn build_fwd_fixture() -> FwdFixture {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();

    let (fid_big, r_big, p_big) = mb
        .begin_function(
            it.intern("f_big"),
            std::slice::from_ref(&ParamSpec::new(int_f.clone())),
            true,
            sp,
        )
        .expect("f_big");
    let (_, one) = mb
        .emit_const(r_big, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("one");
    let mut acc = p_big[0];
    for _ in 0..9 {
        acc = mb
            .emit_prim(r_big, PrimOp::Add, &[acc, one], int_f.clone(), sp)
            .expect("add")
            .1;
    }
    mb.set_region_results(r_big, &[acc]).expect("res_big");

    let (fid_small, r_small, p_small) = mb
        .begin_function(
            it.intern("f_small"),
            std::slice::from_ref(&ParamSpec::new(int_f.clone())),
            true,
            sp,
        )
        .expect("f_small");
    mb.set_region_results(r_small, &[p_small[0]])
        .expect("res_small");

    let (fid_cyc, r_cyc, p_cyc) = mb
        .begin_function(
            it.intern("f_cyc"),
            std::slice::from_ref(&ParamSpec::new(int_f.clone())),
            true,
            sp,
        )
        .expect("f_cyc");
    let (_, self_out) = mb
        .emit_apply(
            r_cyc,
            ApplyTarget::Direct(fid_cyc),
            &[p_cyc[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("self_apply");
    mb.set_region_results(r_cyc, &self_out).expect("res_cyc");

    let (fid_cyc_tb, r_cyc_tb, p_tb) = mb
        .begin_function(
            it.intern("f_cyc_tb"),
            std::slice::from_ref(&ParamSpec::new(arr_f.clone())),
            true,
            sp,
        )
        .expect("f_cyc_tb");
    let (_, alen) = mb
        .emit_prim(r_cyc_tb, PrimOp::ArrayLen, &[p_tb[0]], int_f.clone(), sp)
        .expect("alen");
    let (_, self_tb) = mb
        .emit_apply(
            r_cyc_tb,
            ApplyTarget::Direct(fid_cyc_tb),
            &[p_tb[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("self_tb");
    let (_, sum_tb) = mb
        .emit_prim(
            r_cyc_tb,
            PrimOp::Add,
            &[alen, self_tb[0]],
            int_f.clone(),
            sp,
        )
        .expect("sum_tb");
    mb.set_region_results(r_cyc_tb, &[sum_tb]).expect("res_tb");

    let (_, r_caller, p_c) = mb
        .begin_function(
            it.intern("tb_caller"),
            std::slice::from_ref(&ParamSpec::new(int_f.clone())),
            true,
            sp,
        )
        .expect("tb_caller");
    let (_, loc_arr) = mb
        .emit_prim(r_caller, PrimOp::ArrayMake, &[p_c[0]], arr_f, sp)
        .expect("loc_arr");
    let (_, tail_tb) = mb
        .emit_apply(
            r_caller,
            ApplyTarget::Direct(fid_cyc_tb),
            &[loc_arr],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("tail_tb");
    mb.set_region_results(r_caller, &tail_tb)
        .expect("res_caller");

    let (fid_memo, r_memo, p_memo) = mb
        .begin_function(
            it.intern("f_memo"),
            std::slice::from_ref(&ParamSpec::new(int_f)),
            true,
            sp,
        )
        .expect("f_memo");
    mb.set_region_results(r_memo, &[p_memo[0]])
        .expect("res_memo");

    let mut zir = mb.finish();
    zir.memoized_funcs.push(fid_memo);
    FwdFixture {
        zir,
        f_big: (fid_big, r_big),
        f_small: (fid_small, r_small),
        f_cyc: (fid_cyc, r_cyc),
        f_cyc_tb: (fid_cyc_tb, r_cyc_tb),
        f_memo: (fid_memo, r_memo),
    }
}

fn exercise_forwarder_paths<M: Module>(clif: &mut M, fx: &FwdFixture) {
    let rc = plan_module_rc(&fx.zir).expect("rc");
    let opt = analyze_module_opts(&fx.zir, &rc, true);
    let rt = declare_rt_symbols(clif).expect("rt");
    let share = ShareLowerIndex::build(&fx.zir, None, false).expect("share");
    let ext = LowerExtState {
        tail_borrow: TailBorrowPlan::build(&fx.zir, &rc),
        ..LowerExtState::default()
    };

    let mut sig = Signature::new(CallConv::Tail);
    sig.params.push(AbiParam::new(types::I64));
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let mut rest_sig = sig.clone();
    rest_sig.params.push(AbiParam::new(types::I64));

    let fn_cid = clif
        .declare_function("zed_fn_cov_big", Linkage::Local, &sig)
        .expect("fn_cid");
    let rest_cid = clif
        .declare_function("zed_fn_cov_big_rest", Linkage::Local, &rest_sig)
        .expect("rest_cid");

    let mut mctx = LowerModuleCtx {
        zir: &fx.zir,
        rc: &rc,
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
        record_debug: true,
        span_table: Vec::new(),
        debug_funcs: Vec::new(),
        val_uses: crate::proof_opts::count_value_uses(&fx.zir),
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(fx.zir.values.len()),
        ext,
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(&fx.zir, true, None),
        wavefront_2d_families: FastHashMap::default(),
    };
    let mk_meta = |(zir_id, body): (FuncId, RegionId)| FuncMeta {
        zir_id,
        name: zed_intern::SymId(0),
        body,
        span: Span::synthetic(),
        clif_id: fn_cid,
        wrapper_id: fn_cid,
    };
    let meta_big = mk_meta(fx.f_big);
    let mut fb_ctx = FunctionBuilderContext::new();

    assert!(!try_define_special_top_func(&mut mctx, meta_big, &mut fb_ctx).expect("special"));
    // Missing from `rest_funcs`
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 0, &mut fb_ctx)
            .expect("no_rest")
    );

    for (fid, _) in [fx.f_big, fx.f_small, fx.f_cyc, fx.f_cyc_tb, fx.f_memo] {
        mctx.rest_funcs.insert(fid, rest_cid);
    }

    // 1. `fuel_worker.is_some()`
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, Some(rest_cid), 0, &mut fb_ctx)
            .expect("fuel_w")
    );
    // 2. `fueled_rest_workers`
    mctx.ext.fueled_rest_workers.insert(fx.f_big.0, rest_cid);
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 0, &mut fb_ctx)
            .expect("fueled_rest")
    );
    mctx.ext.fueled_rest_workers.clear();
    // 3. `scalar.plan`
    mctx.ext.scalar.plan.funcs.insert(
        fx.f_big.0,
        ScalarRetSpec {
            kind: ScalarPairKind::Tuple2,
            elem_reprs: [ValRepr::UnboxedI64, ValRepr::UnboxedI64],
        },
    );
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 0, &mut fb_ctx)
            .expect("scalar")
    );
    mctx.ext.scalar.plan.funcs.clear();
    // 4. `is_memoized_func`
    assert!(
        !try_define_rest_forwarder(&mut mctx, mk_meta(fx.f_memo), &sig, None, 0, &mut fb_ctx)
            .expect("memo")
    );
    // 5. `clif_dump.is_some()`
    mctx.clif_dump = Some(String::new());
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 0, &mut fb_ctx).expect("dump")
    );
    mctx.clif_dump = None;
    // 6. `inspect_capture.is_some()`
    mctx.inspect_capture = Some(InspectCapture::default());
    assert!(
        !try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 0, &mut fb_ctx)
            .expect("inspect")
    );
    mctx.inspect_capture = None;
    // 7. Cyclic with `tail_count > 0` and with `has_tail_borrow_mask`
    assert!(
        !try_define_rest_forwarder(&mut mctx, mk_meta(fx.f_cyc), &sig, None, 1, &mut fb_ctx)
            .expect("cyc_tail")
    );
    assert!(mctx.ext.tail_borrow.has_mask(fx.f_cyc_tb.0));
    assert!(
        !try_define_rest_forwarder(&mut mctx, mk_meta(fx.f_cyc_tb), &sig, None, 0, &mut fb_ctx)
            .expect("cyc_tb")
    );
    // 8. `< REST_FORWARD_MIN_NODES`
    assert!(
        !try_define_rest_forwarder(&mut mctx, mk_meta(fx.f_small), &sig, None, 0, &mut fb_ctx)
            .expect("small")
    );
    // 9. Acyclic `>= REST_FORWARD_MIN_NODES` with `tail_count = 1` succeeds
    assert!(
        try_define_rest_forwarder(&mut mctx, meta_big, &sig, None, 1, &mut fb_ctx).expect("ok_fwd")
    );

    // 10. `emit_tail_borrow_forwarder_ir` error and OOB-region arms
    let mut tb_sig = Signature::new(CallConv::Tail);
    tb_sig.params.push(AbiParam::new(types::I64));
    tb_sig.params.push(AbiParam::new(types::I64));
    tb_sig.returns.push(AbiParam::new(types::I64));
    let rest0_cid = mctx
        .clif
        .declare_function("zed_fn_cov_0_rest", Linkage::Local, &tb_sig)
        .expect("rest0_cid");
    let mut func = Function::new();
    func.signature = tb_sig;
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let bps = builder.block_params(entry).to_vec();

    assert!(
        emit_tail_borrow_forwarder_ir(&mut mctx, &mut builder, meta_big, rest_cid, &[]).is_err()
    );
    assert!(
        emit_tail_borrow_forwarder_ir(&mut mctx, &mut builder, meta_big, rest_cid, &[bps[0]])
            .is_err()
    );
    assert!(
        emit_tail_borrow_forwarder_ir(&mut mctx, &mut builder, meta_big, rest_cid, &bps).is_err()
    );
    let oob_meta = mk_meta((fx.f_big.0, RegionId(99_999)));
    emit_tail_borrow_forwarder_ir(&mut mctx, &mut builder, oob_meta, rest0_cid, &bps)
        .expect("oob_body_ok");
}

#[test]
fn rest_forwarder_guards_and_tail_borrow_ir_errors_cover_all_branches() {
    let fx = build_fwd_fixture();
    let isa1 = crate::host_isa(OptLevel::Speed).expect("isa1");
    let ob = ObjectBuilder::new(isa1, "fwd_cov", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    exercise_forwarder_paths(&mut obj, &fx);

    let isa2 = crate::host_isa(OptLevel::Speed).expect("isa2");
    let jb = JITBuilder::with_isa(isa2, default_libcall_names());
    let mut jit = JITModule::new(jb);
    exercise_forwarder_paths(&mut jit, &fx);
}

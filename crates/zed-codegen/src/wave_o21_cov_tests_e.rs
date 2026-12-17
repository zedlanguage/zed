//! Targeted Wave O21 direct `FuncLowerCtx` & synthetic ZIR coverage tests (Part E):
//! closes remaining uncovered paths in `ssa_prim_small_int.rs`, `ssa_gamma_fuse.rs`,
//! `ssa_flat_mut_licm.rs`, `ssa_theta_thread.rs`, `ssa_theta_dispatch.rs`,
//! `ssa_slp.rs`, and `ssa_flat_else.rs` across both `ObjectModule` and `JITModule`.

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
use zed_span::Span;
use zed_zir::{
    DomainSummary, EdgeFact, FuncId, IdSpan, IntInterval, ModuleBuilder, NodeId, NodeRcOps,
    ParamSpec, PrimOp, RcOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::OptLevel;
use crate::abi_map::{AtomTable, ConstBlobPool, SsaVal, ValRepr};
use crate::jit::{JitConfig, JitModule};
use crate::obj_emit_main::define_atoms_rodata;
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_flat_mut_licm::{HoistedMutFlat, guard_mut_flat_get, guard_mut_flat_set};
use crate::ssa_flat_vec::FlatElemSsa;
use crate::ssa_gamma_fuse::try_emit_fused_same_cond_gammas;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx, lower_module_aot};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_prim_small_int::try_emit_word_small_int_binop;
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;
use crate::ssa_theta_dispatch::{SmLowerCtx, try_emit_state_machine_theta as try_sm};
use crate::ssa_theta_thread::{emit_sm_switch, emit_tail_gamma_dispatch};

struct Fixture {
    zir: ZirModule,
    rid: RegionId,
    n1: NodeId,
    n2: NodeId,
    p_bool: ValueId,
    p_int: ValueId,
}

fn build_fixture() -> Fixture {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let (_, rid, ps) = b
        .begin_function(
            it.intern("f"),
            &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("f");
    let (g1a, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1a");
    let (g1b, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1b");
    b.set_region_results(g1a, &[ps[1]]).expect("r1a");
    b.set_region_results(g1b, &[ps[1]]).expect("r1b");
    let (n1, _) = b
        .emit_gamma(
            rid,
            ps[0],
            &[],
            &[g1a, g1b],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("n1");
    let (g2a, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g2a");
    let (g2b, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g2b");
    b.set_region_results(g2a, &[ps[1]]).expect("r2a");
    b.set_region_results(g2b, &[ps[1]]).expect("r2b");
    let (n2, _) = b
        .emit_gamma(rid, ps[0], &[], &[g2a, g2b], &[int_f], sp)
        .expect("n2");
    b.set_region_results(rid, &[ps[1]]).expect("rf");
    Fixture {
        zir: b.finish(),
        rid,
        n1,
        n2,
        p_bool: ps[0],
        p_int: ps[1],
    }
}

fn lower_aot_and_jit_ok(zir: &ZirModule, it: &Interner) {
    let rc = zed_zir::plan_module_rc(zir).expect("rc");
    let opt = analyze_module_opts(zir, &rc, true);
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let ob = ObjectBuilder::new(isa, "o21_e", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    let rt = declare_rt_symbols(&mut obj).expect("rt");
    let atoms = AtomTable::default();
    let ad = define_atoms_rodata(&mut obj, atoms).expect("ad");
    let _ = lower_module_aot(zir, &rc, &opt, &mut obj, rt, atoms, ad, Some(it), false)
        .expect("lower_module_aot");
    let _ = JitModule::compile(zir, &rc, JitConfig::default()).expect("jit");
}

fn with_mod_fl<M: Module, F>(clif: &mut M, zir: &ZirModule, rc: &zed_zir::ModuleRcPlan, f: F)
where
    F: FnOnce(&mut FuncLowerCtx<'_, '_, M>),
{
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
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: LowerExtState::default(),
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(zir, true, None),
        wavefront_2d_families: FastHashMap::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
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
    f(&mut fl);
}

pub(super) fn with_both_mods(
    zir: &ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    f: impl Fn(&mut FuncLowerCtx<'_, '_, ObjectModule>),
    g: impl Fn(&mut FuncLowerCtx<'_, '_, JITModule>),
) {
    let isa1 = crate::host_isa(OptLevel::Speed).expect("isa1");
    let ob = ObjectBuilder::new(isa1, "o21_dir", default_libcall_names()).expect("ob");
    let mut obj = ObjectModule::new(ob);
    with_mod_fl(&mut obj, zir, rc, f);
    let isa2 = crate::host_isa(OptLevel::Speed).expect("isa2");
    let jb = JITBuilder::with_isa(isa2, default_libcall_names());
    let mut jit = JITModule::new(jb);
    with_mod_fl(&mut jit, zir, rc, g);
}

fn exercise_direct_emitters<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, fx: &Fixture) {
    let v_i64 = fl.builder.ins().iconst(types::I64, 7);
    let v_f64 = fl.builder.ins().f64const(1.5);
    let v_b = fl.builder.ins().iconst(types::I8, 1);
    let w = SsaVal::Word(v_i64, v_i64);
    let i = SsaVal::I64(v_i64);
    let b = SsaVal::Bool(v_b);
    fl.set_val(fx.p_bool, b);
    fl.set_val(fx.p_int, i);

    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Lt, &[w, w], ValRepr::UnboxedBool, 0).is_some()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Sub, &[w, w], ValRepr::BoxedWord, 0).is_some()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Mul, &[w, w], ValRepr::BoxedWord, 0).is_some()
    );
    for op in [
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        assert!(try_emit_word_small_int_binop(fl, op, &[w, w], ValRepr::BoxedWord, 0).is_some());
    }
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Add, &[i, i], ValRepr::BoxedWord, 0).is_some()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Add, &[w, i], ValRepr::BoxedWord, 0).is_some()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Add, &[i, w], ValRepr::BoxedWord, 0).is_some()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Add, &[b, i], ValRepr::BoxedWord, 0).is_none()
    );
    assert!(
        try_emit_word_small_int_binop(
            fl,
            PrimOp::Add,
            &[SsaVal::Unit, SsaVal::Unit],
            ValRepr::BoxedWord,
            0
        )
        .is_none()
    );
    assert!(
        try_emit_word_small_int_binop(fl, PrimOp::Div, &[w, w], ValRepr::BoxedWord, 0).is_none()
    );

    assert!(!try_emit_fused_same_cond_gammas(fl, fx.rid, fx.n1, fx.n2).expect("gf"));
    assert!(!try_emit_fused_same_cond_gammas(fl, fx.rid, NodeId(99_999), fx.n2).expect("gf_bad"));
    crate::ssa_ctrl::bind_region_params(fl, RegionId(99_999), &[]);
    let _ = crate::ssa_ctrl::emit_gamma(fl, IdSpan::EMPTY, &[], &[], Default::default());
    let _ = crate::ssa_ctrl::emit_gamma(fl, IdSpan::EMPTY, &[fx.p_bool], &[], Default::default());
    let _ = crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(
        fl,
        RegionId(99_999),
        &[fx.p_int],
        &[i],
    );

    let slow_blk = fl.builder.create_block();
    let mh = HoistedMutFlat {
        pre_ptr: v_i64,
        len: v_i64,
        obj_tag: v_i64,
        known_tag: None,
        invariant_ok: None,
    };
    guard_mut_flat_set(
        fl,
        v_i64,
        mh,
        None,
        v_i64,
        FlatElemSsa::I64(v_i64),
        false,
        slow_blk,
    );
    guard_mut_flat_set(
        fl,
        v_i64,
        mh,
        None,
        v_i64,
        FlatElemSsa::F64(v_f64),
        false,
        slow_blk,
    );
    guard_mut_flat_get(
        fl,
        v_i64,
        mh,
        Some(v_b),
        v_i64,
        ValRepr::UnboxedI64,
        false,
        slow_blk,
    );

    let b1 = fl.builder.create_block();
    let b2 = fl.builder.create_block();
    let b3 = fl.builder.create_block();
    let exit_blk = fl.builder.create_block();
    let sm3 = SmLowerCtx {
        state_blks: vec![b1, b2, b3],
        exit_blk,
        dispatch_blk: None,
        active_slots: Vec::new(),
        active_reprs: Vec::new(),
        active_heap_only: Vec::new(),
        out_reprs: Vec::new(),
        param_reprs: Vec::new(),
    };
    let sm2 = SmLowerCtx {
        state_blks: vec![b1, b2],
        exit_blk,
        dispatch_blk: None,
        active_slots: Vec::new(),
        active_reprs: Vec::new(),
        active_heap_only: Vec::new(),
        out_reprs: Vec::new(),
        param_reprs: Vec::new(),
    };
    emit_sm_switch(fl, w, &[], &sm3);
    let blk_s2 = fl.builder.create_block();
    fl.builder.switch_to_block(blk_s2);
    emit_sm_switch(fl, b, &[], &sm2);
    fl.builder.switch_to_block(b1);
    emit_tail_gamma_dispatch(fl, b, &[b1, b2, b3]).expect("tg_b3");
    fl.builder.switch_to_block(b2);
    emit_tail_gamma_dispatch(fl, w, &[b1, b2, b3]).expect("tg_w3");
    fl.builder.switch_to_block(b3);
    emit_tail_gamma_dispatch(fl, b, &[b1, b2]).expect("tg_b2");
    let blk_w2 = fl.builder.create_block();
    fl.builder.switch_to_block(blk_w2);
    emit_tail_gamma_dispatch(fl, w, &[b1, b2]).expect("tg_w2");
    assert!(emit_tail_gamma_dispatch(fl, w, &[]).is_err());
}

#[test]
fn covers_direct_small_int_thread_mut_licm_and_gamma_fuse_paths() {
    let fx = build_fixture();
    let mut rc = zed_zir::plan_module_rc(&fx.zir).expect("rc");
    rc.node_ops.insert(
        fx.n1,
        NodeRcOps {
            pre: Vec::new(),
            post: vec![RcOp::Drop(fx.p_int)],
            input_modes: Vec::new(),
        },
    );
    with_both_mods(
        &fx.zir,
        &rc,
        |fl| exercise_direct_emitters(fl, &fx),
        |fl| exercise_direct_emitters(fl, &fx),
    );
    for which in [1u8, 2, 3, 4] {
        let mut bfx = build_fixture();
        let brc = zed_zir::plan_module_rc(&bfx.zir).expect("brc");
        let bad = RegionId(99_999);
        match which {
            1 => bfx.zir.region_pool[1] = bad,
            2 => bfx.zir.region_pool[3] = bad,
            3 => bfx.zir.region_pool[0] = bad,
            _ => bfx.zir.region_pool.clear(),
        }
        with_both_mods(
            &bfx.zir,
            &brc,
            |fl| {
                let vb = fl.builder.ins().iconst(types::I8, 1);
                let vi = fl.builder.ins().iconst(types::I64, 5);
                fl.set_val(bfx.p_bool, SsaVal::Bool(vb));
                fl.set_val(bfx.p_int, SsaVal::I64(vi));
                let _ = try_emit_fused_same_cond_gammas(fl, bfx.rid, bfx.n1, bfx.n2);
            },
            |fl| {
                let vb = fl.builder.ins().iconst(types::I8, 1);
                let vi = fl.builder.ins().iconst(types::I64, 5);
                fl.set_val(bfx.p_bool, SsaVal::Bool(vb));
                fl.set_val(bfx.p_int, SsaVal::I64(vi));
                let _ = try_emit_fused_same_cond_gammas(fl, bfx.rid, bfx.n1, bfx.n2);
            },
        );
    }
}

fn run_four_file_guards<M: cranelift_module::Module>(
    fl: &mut crate::ssa_lower::FuncLowerCtx<'_, '_, M>,
    p_bool: zed_zir::ValueId,
    p_arr: zed_zir::ValueId,
    p_int: zed_zir::ValueId,
    g1a: RegionId,
    g1b: RegionId,
    bad_body: RegionId,
) {
    use crate::abi_map::{SsaVal, ValRepr};
    use cranelift_codegen::ir::{InstBuilder, types};
    let vb = fl.builder.ins().iconst(types::I8, 1);
    let vi = fl.builder.ins().iconst(types::I64, 5);
    let vf32 = fl.builder.ins().f32const(1.0);
    let w = SsaVal::Word(vi, vi);
    fl.set_val(p_bool, SsaVal::Bool(vb));
    fl.set_val(p_int, SsaVal::F32(vf32));
    fl.set_val(p_arr, w);

    let _ = crate::ssa_flat_else::try_emit_select_gamma(
        fl,
        p_bool,
        &[g1a, g1b],
        &[],
        &[],
        &[ValRepr::UnboxedF32],
    );
    fl.set_val(p_int, SsaVal::Atom(vi));
    let _ = crate::ssa_flat_else::try_emit_select_gamma(
        fl,
        p_bool,
        &[g1a, g1b],
        &[],
        &[],
        &[ValRepr::UnboxedAtom],
    );
    let _ = crate::ssa_flat_else::try_emit_select_gamma(
        fl,
        p_bool,
        &[RegionId(99_999), g1b],
        &[],
        &[],
        &[ValRepr::UnboxedI64],
    );
    let _ = crate::ssa_ctrl::emit_theta(fl, NodeId(0), RegionId(99_999), &[], &[]);
    let _ = crate::ssa_ctrl::emit_theta(fl, NodeId(0), g1a, &[], &[]);
    let _ = crate::ssa_ctrl::emit_else_handle(
        fl,
        RegionId(0),
        RegionId(99_999),
        IdSpan::EMPTY,
        None,
        &[],
        &[],
    );
    let _ = crate::ssa_ctrl::emit_direct_apply(fl, NodeId(0), FuncId(99_999), &[], &[]);
    let _ = crate::ssa_ctrl::emit_gamma(
        fl,
        IdSpan::new(0, 2),
        &[p_bool],
        &[p_int],
        Default::default(),
    );
    let _ = crate::ssa_flat_else::try_emit_fused_else_flat_op(fl, RegionId(99_999), &[], &[], &[]);
    let _ = crate::ssa_flat_else::try_emit_fused_else_flat_op(fl, bad_body, &[], &[], &[]);
    let sb = fl.builder.create_block();
    let mh = crate::ssa_flat_mut_licm::HoistedMutFlat {
        pre_ptr: vi,
        len: vi,
        obj_tag: vi,
        known_tag: None,
        invariant_ok: None,
    };
    crate::ssa_flat_mut_licm::guard_mut_flat_get(
        fl,
        vi,
        mh,
        None,
        vi,
        ValRepr::UnboxedI64,
        true,
        sb,
    );
    let _ = try_sm(fl, RegionId(99_999), &[p_int, p_int], &[]);
    let _ = try_sm(fl, bad_body, &[p_int, p_int], &[]);
    let _ = crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(
        fl,
        RegionId(99_999),
        &[p_arr],
        &[w],
    );
    let _ = crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(fl, bad_body, &[p_arr], &[]);
    let _ = crate::ssa_flat_mut_licm::hoist_theta_mut_flat_headers(fl, bad_body, &[p_arr], &[w]);
}

#[path = "wave_o21_cov_tests_f.rs"]
mod part_f;

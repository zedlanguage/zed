//! Extended unit tests for 2D fast-loop, skew-2x, and stack-1D escape soundness.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use super::ssa_fast_loop_2d::plan::matcher::{
    const_i64_pub, match_row_next_slot, match_single_push_elem, match_small_array_make,
};
use super::ssa_fast_loop_2d::plan::{BoundVal, Fast2dPlan};
use super::ssa_fast_loop_2d::ssa_fast_loop_2d_skew::step::{
    can_skew_2x, inner_carried_equals_push_elem, unpack_slice, used_only_by_index_or_cond,
};
use super::ssa_fast_loop_stack::escape::{
    is_empty_array_origin, is_non_escaping_array, is_stack_uniq_source,
    record_only_projected_locally, track_region_exit_users,
};

fn fact_any() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn match_and_skew_step_edge_cases() {
    use crate::abi_map::{SsaVal, ValRepr};
    use cranelift_codegen::ir::Value;
    use zed_rt::ObjTag;

    let vs: Vec<Value> = (0u32..8).map(Value::from_u32).collect();
    let reprs = [
        ValRepr::UnboxedI64,
        ValRepr::UnboxedF64,
        ValRepr::UnboxedBool,
        ValRepr::BoxedWord,
        ValRepr::NichedPtr(1),
        ValRepr::UnboxedUnit,
    ];
    let (unpacked, next_cur) = unpack_slice(&vs, 0, &reprs);
    assert_eq!(next_cur, 6);
    assert!(matches!(unpacked[0], SsaVal::I64(_)));
    assert!(matches!(unpacked[1], SsaVal::F64(_)));
    assert!(matches!(unpacked[2], SsaVal::Bool(_)));
    assert!(matches!(unpacked[3], SsaVal::Word(_, _)));
    assert!(matches!(unpacked[4], SsaVal::NichedPtr(_, 1)));
    assert!(matches!(unpacked[5], SsaVal::Unit));

    let mut it = Interner::new();
    let fa = it.intern("a");
    let fb = it.intern("b");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (body, ps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fact_any())])
        .expect("body");
    let (_, ka) = b
        .emit_const(body, ConstVal::Atom(fa), fact_any(), sp)
        .expect("ka");
    let (_, arr0) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr0");
    let (_, rec) = b
        .emit_prim(
            body,
            PrimOp::RecordMake,
            &[ps[0], ps[0], arr0, ps[0], ka, ps[0]],
            fact_any(),
            sp,
        )
        .expect("rec");
    let (_, rg_b) = b
        .emit_prim(body, PrimOp::RecordGet(fb), &[rec], fact_any(), sp)
        .expect("rgb");
    let (_, rg_empty) = b
        .emit_prim(body, PrimOp::RecordGet(fa), &[], fact_any(), sp)
        .expect("rge");
    let m = b.finish();
    assert_eq!(match_row_next_slot(&m, ValueId(999), &[ps[0]]), None);
    assert_eq!(match_row_next_slot(&m, rg_empty, &[ps[0]]), None);
    assert_eq!(match_row_next_slot(&m, rg_b, &[ps[0]]), None);
    assert!(match_small_array_make(&m, ValueId(999), body).is_none());
    assert_eq!(const_i64_pub(&m, ValueId(999)), None);

    let mut b = ModuleBuilder::new();
    let (_, fbody, _) = b.begin_function(fa, &[], false, sp).expect("fn");
    let (_, cond) = b
        .emit_const(fbody, ConstVal::Bool(true), fact_any(), sp)
        .expect("c");
    let (_, arr) = b
        .emit_prim(fbody, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, c1) = b
        .emit_const(fbody, ConstVal::Int(Int::from(1)), fact_any(), sp)
        .expect("c1");
    let (_, rg_const) = b
        .emit_prim(fbody, PrimOp::RecordGet(fa), &[c1], fact_any(), sp)
        .expect("rgc");
    let mut cur_eh = arr;
    for _ in 0..10 {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
        b.set_region_results(eb, &[cur_eh]).expect("ebr");
        let (_, outs) = b
            .emit_else_handle(fbody, eb, &[], None, &[], &[fact_any()], sp)
            .expect("eh");
        cur_eh = outs[0];
    }
    let mut cur_gp = arr;
    for _ in 0..9 {
        let (br, bps) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
            .expect("br");
        b.set_region_results(br, &[bps[0]]).expect("brr");
        let _ = b
            .emit_gamma(fbody, cond, &[cur_gp], &[br], &[fact_any()], sp)
            .expect("g");
        cur_gp = bps[0];
    }
    let (_, ka2) = b
        .emit_const(fbody, ConstVal::Atom(fa), fact_any(), sp)
        .expect("ka2");
    let (_, rec2) = b
        .emit_prim(fbody, PrimOp::RecordMake, &[ka2, arr], fact_any(), sp)
        .expect("rec2");
    let (_, rg2) = b
        .emit_prim(fbody, PrimOp::RecordGet(fa), &[rec2], fact_any(), sp)
        .expect("rg2");
    let mut deep_rg = rg2;
    for _ in 0..7 {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
        b.set_region_results(eb, &[deep_rg]).expect("ebr");
        let (_, outs) = b
            .emit_else_handle(fbody, eb, &[], None, &[], &[fact_any()], sp)
            .expect("eh");
        deep_rg = outs[0];
    }
    b.set_region_results(fbody, &[c1]).expect("res");
    let m = b.finish();
    let mut uniq = FastHashSet::default();
    uniq.insert(arr);
    assert!(!is_stack_uniq_source(&m, &uniq, cur_eh));
    assert!(!is_stack_uniq_source(&m, &uniq, rg_const));
    assert!(!is_stack_uniq_source(&m, &uniq, deep_rg));
    assert!(!is_empty_array_origin(&m, cur_gp));

    let v0 = Value::from_u32(0);
    let make_plan =
        |inner_body: RegionId, iv_idx: usize, push_slot: usize, seeds: usize| Fast2dPlan {
            outer_iv_idx: 0,
            outer_iv0: v0,
            outer_bound: BoundVal::Const(4),
            outer_inclusive: false,
            row_slot: 1,
            row_pvid: ValueId(0),
            row_init_tag: v0,
            row_init_ptr: v0,
            row_init_stack_uniq: false,
            want_tag: ObjTag::FlatI64,
            seed_make_nid: zed_zir::NodeId(0),
            seed_elems: vec![ValueId(0); seeds],
            inner_guard: None,
            inner_nid: zed_zir::NodeId(0),
            inner_body,
            inner_inputs: vec![],
            inner_outputs: vec![],
            inner_iv_idx: iv_idx,
            inner_push_slot: push_slot,
            inner_bound: BoundVal::Const(4),
            inner_inclusive: false,
            inner_row_max_off: 1,
            outer_reads: vec![],
            inner_ext_reads: vec![],
            pre_nodes: vec![],
            outer_cond_vid: ValueId(0),
            outer_next_iv_vid: ValueId(0),
        };
    assert!(!can_skew_2x(&m, &make_plan(RegionId(999), 0, 1, 2)));
    assert!(!can_skew_2x(&m, &make_plan(RegionId(999), 0, 1, 1)));

    let mk_inner = |kind: u8| {
        let mut b = ModuleBuilder::new();
        let (ib, ps) = b
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(fact_any()), ParamSpec::new(fact_any())],
            )
            .expect("ib");
        let (iv, push) = (ps[0], ps[1]);
        let (_, c1) = b
            .emit_const(ib, ConstVal::Int(Int::from(1)), fact_any(), sp)
            .expect("c1");
        let (_, cb) = b
            .emit_const(ib, ConstVal::Bool(true), fact_any(), sp)
            .expect("cb");
        match kind {
            0 => {
                let _ = b.emit_prim(ib, PrimOp::ArrayGet, &[push, iv], fact_any(), sp);
            }
            1 => {
                let _ = b.emit_prim(ib, PrimOp::ArrayPush, &[push, iv], fact_any(), sp);
            }
            2 => {
                let (_, add_v) = b
                    .emit_prim(ib, PrimOp::Add, &[iv, c1], fact_any(), sp)
                    .expect("add");
                let _ = b.emit_prim(ib, PrimOp::Mul, &[add_v, c1], fact_any(), sp);
            }
            3 => {
                let (br, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br");
                b.set_region_results(br, &[c1]).expect("brr");
                let _ = b.emit_gamma(ib, iv, &[], &[br], &[fact_any()], sp);
            }
            4 => {
                let (br, bps) = b
                    .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
                    .expect("br");
                let (_, mv) = b
                    .emit_prim(br, PrimOp::Mul, &[bps[0], c1], fact_any(), sp)
                    .expect("mv");
                b.set_region_results(br, &[mv]).expect("brr");
                let _ = b.emit_gamma(ib, cb, &[iv], &[br], &[fact_any()], sp);
            }
            _ => {
                let (br, bps) = b
                    .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
                    .expect("br");
                let (_, add_v) = b
                    .emit_prim(br, PrimOp::Add, &[bps[0], c1], fact_any(), sp)
                    .expect("add");
                let (_, lt_v) = b
                    .emit_prim(br, PrimOp::Lt, &[add_v, c1], fact_any(), sp)
                    .expect("lt");
                b.set_region_results(br, &[lt_v]).expect("brr");
                let _ = b.emit_gamma(ib, cb, &[iv], &[br], &[fact_any()], sp);
            }
        }
        (b.finish(), ib)
    };
    for kind in 0..5 {
        let (mz, ib) = mk_inner(kind);
        assert!(!can_skew_2x(&mz, &make_plan(ib, 0, 1, 1)), "kind {kind}");
    }
    let (mz_ok, ib_ok) = mk_inner(5);
    assert!(can_skew_2x(&mz_ok, &make_plan(ib_ok, 0, 1, 1)));
    assert!(!can_skew_2x(&mz_ok, &make_plan(ib_ok, 9, 1, 1)));
    assert!(!can_skew_2x(&mz_ok, &make_plan(ib_ok, 0, 9, 1)));
}

#[test]
fn push_elem_clif_iv_offset_and_skew_carried_helpers() {
    use super::ssa_fast_loop_opt::emit::match_clif_iv_plus_const;
    use super::ssa_fast_loop_stack::expect_bool_cond;
    use crate::abi_map::SsaVal;
    use cranelift_codegen::ir::{Function, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use zed_rt::ObjTag;

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (body, ps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fact_any()), ParamSpec::new(fact_any())],
        )
        .expect("body");
    let (_, c1) = b
        .emit_const(body, ConstVal::Int(Int::from(1)), fact_any(), sp)
        .expect("c1");
    let (_, p_bad1) = b
        .emit_prim(body, PrimOp::ArrayPush, &[ps[0]], fact_any(), sp)
        .expect("pb1");
    let (_, p_other) = b
        .emit_prim(body, PrimOp::ArrayPush, &[ps[1], c1], fact_any(), sp)
        .expect("po");
    let (_, p_ok) = b
        .emit_prim(body, PrimOp::ArrayPush, &[ps[0], c1], fact_any(), sp)
        .expect("pok");
    let m = b.finish();
    assert_eq!(match_single_push_elem(&m, ps[0], ps[0]), None);
    assert_eq!(match_single_push_elem(&m, ps[0], ValueId(999)), None);
    assert_eq!(match_single_push_elem(&m, ps[0], c1), None);
    assert_eq!(match_single_push_elem(&m, ps[0], p_bad1), None);
    assert_eq!(match_single_push_elem(&m, ps[0], p_other), None);
    assert_eq!(match_single_push_elem(&m, ps[0], p_ok), Some(c1));

    let (mut func, mut fb_ctx) = (Function::new(), FunctionBuilderContext::new());
    let mut fb = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let blk = fb.create_block();
    fb.append_block_param(blk, types::I64);
    fb.append_block_param(blk, types::I64);
    fb.switch_to_block(blk);
    fb.seal_block(blk);
    let (iv, other) = (fb.block_params(blk)[0], fb.block_params(blk)[1]);
    let (k1, k99) = (
        fb.ins().iconst(types::I64, 1),
        fb.ins().iconst(types::I64, 99),
    );
    let (iv_p1, p1_iv) = (fb.ins().iadd(iv, k1), fb.ins().iadd(k1, iv));
    let (iv_p99, iv_p_other) = (fb.ins().iadd(iv, k99), fb.ins().iadd(iv, other));
    let (other_p1, iv_mul) = (fb.ins().iadd(other, k1), fb.ins().imul(iv, k1));
    let iv_p_mul = fb.ins().iadd(iv, iv_mul);
    fb.ins().return_(&[]);

    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv, iv), Some(0));
    assert_eq!(match_clif_iv_plus_const(&func.dfg, other, iv), None);
    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv_p1, iv), Some(1));
    assert_eq!(match_clif_iv_plus_const(&func.dfg, p1_iv, iv), Some(1));
    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv_p99, iv), None);
    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv_p_other, iv), None);
    assert_eq!(match_clif_iv_plus_const(&func.dfg, other_p1, iv), None);
    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv_mul, iv), None);
    assert_eq!(match_clif_iv_plus_const(&func.dfg, iv_p_mul, iv), None);
    assert!(expect_bool_cond(SsaVal::Bool(iv), "b").is_ok());
    assert!(expect_bool_cond(SsaVal::I64(iv), "b").is_err());

    let mut plan = Fast2dPlan {
        outer_iv_idx: 0,
        outer_iv0: iv,
        outer_bound: BoundVal::Const(4),
        outer_inclusive: false,
        row_slot: 1,
        row_pvid: ValueId(0),
        row_init_tag: iv,
        row_init_ptr: iv,
        row_init_stack_uniq: false,
        want_tag: ObjTag::FlatI64,
        seed_make_nid: zed_zir::NodeId(0),
        seed_elems: vec![ValueId(0)],
        inner_guard: None,
        inner_nid: zed_zir::NodeId(0),
        inner_body: RegionId(999),
        inner_inputs: vec![],
        inner_outputs: vec![],
        inner_iv_idx: 0,
        inner_push_slot: 1,
        inner_bound: BoundVal::Const(4),
        inner_inclusive: false,
        inner_row_max_off: 1,
        outer_reads: vec![],
        inner_ext_reads: vec![],
        pre_nodes: vec![],
        outer_cond_vid: ValueId(0),
        outer_next_iv_vid: ValueId(0),
    };
    assert!(!inner_carried_equals_push_elem(&m, &plan, 0));
    assert!(!used_only_by_index_or_cond(&m, RegionId(999), ps[0]));
    plan.inner_body = body;
    assert!(!inner_carried_equals_push_elem(&m, &plan, 9));
    let mut b2 = ModuleBuilder::new();
    let (ib2, ps2) = b2
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fact_any()), ParamSpec::new(fact_any())],
        )
        .expect("ib2");
    b2.set_region_results(ib2, &[ps2[0], ps2[1]]).expect("res");
    let m2 = b2.finish();
    plan.inner_body = ib2;
    plan.inner_push_slot = 5;
    assert!(!inner_carried_equals_push_elem(&m2, &plan, 0));
    plan.inner_push_slot = 0;
    assert!(!inner_carried_equals_push_elem(&m2, &plan, 0));
}

#[test]
fn restore_opt_entry_and_escape_soundness_regressions() {
    use super::ssa_fast_loop_2d::inner::resolve_alias_2d;
    use super::ssa_fast_loop_stack::restore_opt_entry;

    let mut map: FastHashMap<u32, u32> = FastHashMap::default();
    restore_opt_entry(&mut map, 1, Some(42));
    assert_eq!(map.get(&1), Some(&42));
    restore_opt_entry(&mut map, 1, None);
    assert_eq!(map.get(&1), None);

    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    aliases.insert(ValueId(2), ValueId(1));
    aliases.insert(ValueId(1), ValueId(0));
    assert_eq!(resolve_alias_2d(ValueId(2), &aliases), ValueId(0));

    let empty_m = ModuleBuilder::new().finish();
    let mut tracked = FastHashSet::default();
    let mut queue = Vec::new();
    assert!(!record_only_projected_locally(
        &empty_m,
        &[RegionId(999)],
        ValueId(0),
        &mut tracked,
        &mut queue
    ));
    assert!(!track_region_exit_users(
        &empty_m,
        &[],
        RegionId(999),
        ValueId(0),
        &mut tracked,
        &mut queue
    ));

    let mut it = Interner::new();
    let (f_sym, a_sym) = (it.intern("f"), it.intern("a"));
    let sp = Span::synthetic();

    // 1. Array returned from ElseHandle handler arm / default arm escapes function.
    for via_default in [false, true] {
        let mut b = ModuleBuilder::new();
        let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
        let (_, arr) = b
            .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
            .expect("arr");
        let (_, c0) = b
            .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
            .expect("c0");
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
        b.set_region_results(eb, &[c0]).expect("ebr");
        let (arm, ap) = b
            .create_region(RegionKind::ElseHandler, &[ParamSpec::new(fact_any())])
            .expect("arm");
        b.set_region_results(arm, &[ap[0]]).expect("armr");
        let (_, outs) = if via_default {
            b.emit_else_handle(body, eb, &[], Some(arm), &[arr], &[fact_any()], sp)
        } else {
            b.emit_else_handle(
                body,
                eb,
                &[ElseArm {
                    atom: a_sym,
                    handler: arm,
                }],
                None,
                &[arr],
                &[fact_any()],
                sp,
            )
        }
        .expect("eh");
        b.set_region_results(body, &[outs[0]]).expect("fres");
        let m = b.finish();
        assert!(!is_non_escaping_array(&m, body, arr));
    }

    // 2. Theta back-edge escape: array created inside Theta body returned on next iteration via param.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fact_any())])
        .expect("tb");
    let (_, cond) = b
        .emit_const(tb, ConstVal::Bool(false), fact_any(), sp)
        .expect("cond");
    let (_, inner_arr) = b
        .emit_prim(tb, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("iarr");
    // Slot 0 returns `inner_arr`, so on next iteration `tps[0]` carries `inner_arr`, and `th_outs[0]` exits!
    let (_, bad_use) = b
        .emit_prim(tb, PrimOp::Add, &[tps[0], c0], fact_any(), sp)
        .expect("bad");
    let _ = bad_use;
    b.set_region_results(tb, &[cond, inner_arr]).expect("tbr");
    let (_, _th_outs) = b
        .emit_theta(body, tb, &[c0], &[fact_any()], sp)
        .expect("th");
    b.set_region_results(body, &[c0]).expect("fres");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, tb, inner_arr));

    // 3. RecordMake created in parent region but returned from a child Gamma branch -> escapes!
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, cond) = b
        .emit_const(body, ConstVal::Bool(true), fact_any(), sp)
        .expect("cond");
    let (_, ka) = b
        .emit_const(body, ConstVal::Atom(a_sym), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, rec) = b
        .emit_prim(body, PrimOp::RecordMake, &[ka, arr], fact_any(), sp)
        .expect("rec");
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br");
    b.set_region_results(br, &[rec]).expect("brr");
    let (_, g_outs) = b
        .emit_gamma(body, cond, &[], &[br], &[fact_any()], sp)
        .expect("g");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let _ = g_outs;
    b.set_region_results(body, &[c0]).expect("fres");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));
}

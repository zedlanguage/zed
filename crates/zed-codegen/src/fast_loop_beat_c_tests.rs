//! Targeted unit tests for 2D fast-loop, stack-1D escape analysis, match,
//! and row-alias helpers.

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use super::ssa_fast_loop_2d::collect_row_aliases;
use super::ssa_fast_loop_2d::plan::matcher::{
    const_i64_pub, match_row_next_slot, match_small_array_make,
};
use super::ssa_fast_loop_stack::escape::{
    is_empty_array_origin, is_non_escaping_array, is_stack_uniq_source,
};

fn fact_any() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn stack_escape_covers_record_else_gamma_lambda_and_origin_edges() {
    let mut it = Interner::new();
    let f_sym = it.intern("f");
    let field_a = it.intern("a");
    let field_b = it.intern("b");
    let sp = Span::synthetic();

    // 1. Array returned directly from function -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    b.set_region_results(body, &[arr]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));
    assert!(is_empty_array_origin(&m, arr));
    assert!(!is_empty_array_origin(&m, ValueId(999)));

    // 2. Array used as index in ArrayGet -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, get) = b
        .emit_prim(body, PrimOp::ArrayGet, &[c0, arr], fact_any(), sp)
        .expect("get");
    b.set_region_results(body, &[get]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 3. Array pushed as element in ArrayPush -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, p) = b
        .emit_prim(body, PrimOp::ArrayPush, &[arr, arr], fact_any(), sp)
        .expect("push");
    let (_, c0) = b
        .emit_const(body, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let _ = p;
    b.set_region_results(body, &[c0]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 4. Array in RecordMake: locally projected (non-escaping) vs returned record (escaping).
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, rec) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a, arr], fact_any(), sp)
        .expect("rec");
    let (_, proj) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[rec], fact_any(), sp)
        .expect("rg");
    let (_, alen) = b
        .emit_prim(body, PrimOp::ArrayLen, &[proj], fact_any(), sp)
        .expect("len");
    b.set_region_results(body, &[alen]).expect("res");
    let mut m = b.finish();
    assert!(is_non_escaping_array(&m, body, arr));
    // Mutate region result to return the record -> escapes!
    m.regions.get_mut(body).expect("body").results = vec![rec];
    assert!(!is_non_escaping_array(&m, body, arr));

    // RecordMake used by non-RecordGet (Add) -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, rec) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a, arr], fact_any(), sp)
        .expect("rec");
    let (_, bad) = b
        .emit_prim(body, PrimOp::Add, &[rec, k_a], fact_any(), sp)
        .expect("add");
    b.set_region_results(body, &[bad]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // RecordMake with 0 outputs -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let _ = b
        .emit_node(
            body,
            NodeKind::Prim(PrimOp::RecordMake),
            &[k_a, arr],
            &[],
            sp,
        )
        .expect("rec0");
    b.set_region_results(body, &[k_a]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 5. ElseHandle with handler arm + default arm inside a Lambda body (no FuncDef owning lam_body).
    let mut b = ModuleBuilder::new();
    let (outer, _) = b.create_region(RegionKind::Function, &[]).expect("outer");
    let (lam_body, _) = b.create_region(RegionKind::Function, &[]).expect("lam");
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("ebres");
    let (h1, hp) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(fact_any())])
        .expect("h1");
    b.set_region_results(h1, &[hp[0]]).expect("h1res");
    let (def_arm, dp) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(fact_any())])
        .expect("def");
    b.set_region_results(def_arm, &[dp[0]]).expect("defres");
    let (_, arr) = b
        .emit_prim(lam_body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, eh_outs) = b
        .emit_else_handle(
            lam_body,
            eb,
            &[ElseArm {
                atom: field_a,
                handler: h1,
            }],
            Some(def_arm),
            &[arr],
            &[fact_any()],
            sp,
        )
        .expect("eh");
    let (_, alen) = b
        .emit_prim(lam_body, PrimOp::ArrayLen, &[eh_outs[0]], fact_any(), sp)
        .expect("len");
    b.set_region_results(lam_body, &[alen]).expect("lres");
    let (_, lam_v) = b
        .emit_lambda(outer, lam_body, 0, 1, &[], fact_any(), sp)
        .expect("lam");
    b.set_region_results(outer, &[lam_v]).expect("ores");
    let (orphan, _) = b.create_region(RegionKind::Function, &[]).expect("orphan");
    let (_, o_arr) = b
        .emit_prim(orphan, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("oarr");
    let (_, oc) = b
        .emit_const(orphan, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("oc");
    b.set_region_results(orphan, &[oc]).expect("ores2");
    let m = b.finish();
    assert!(is_non_escaping_array(&m, lam_body, arr));
    assert!(is_non_escaping_array(&m, orphan, o_arr));

    // 6. Gamma selector using tracked array -> escapes.
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b.begin_function(f_sym, &[], false, sp).expect("fn");
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br0");
    let (_, c0) = b
        .emit_const(br0, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    b.set_region_results(br0, &[c0]).expect("br0res");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (_, g_outs) = b
        .emit_gamma(body, arr, &[], &[br0], &[fact_any()], sp)
        .expect("gamma");
    b.set_region_results(body, &[g_outs[0]]).expect("res");
    let m = b.finish();
    assert!(!is_non_escaping_array(&m, body, arr));

    // 7. `is_stack_uniq_source` tracing through Gamma, ElseHandle, RegionParam, RecordGet(Gamma(RecordMake)).
    let mut b = ModuleBuilder::new();
    let (_, body, fps) = b
        .begin_function(f_sym, &[ParamSpec::new(fact_any())], false, sp)
        .expect("fn");
    let (_, cond) = b
        .emit_const(body, ConstVal::Bool(true), fact_any(), sp)
        .expect("cond");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    let (br0, br0_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br0");
    let (_, br0_ka) = b
        .emit_const(br0, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("bka");
    let (_, br0_rec) = b
        .emit_prim(
            br0,
            PrimOp::RecordMake,
            &[br0_ka, br0_ps[0]],
            fact_any(),
            sp,
        )
        .expect("brec");
    b.set_region_results(br0, &[br0_rec]).expect("br0res");
    let (_, g_rec) = b
        .emit_gamma(body, cond, &[arr], &[br0], &[fact_any()], sp)
        .expect("grec");
    let (_, rg_a) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(field_a),
            &[g_rec[0]],
            fact_any(),
            sp,
        )
        .expect("rga");
    let (_, rg_b) = b
        .emit_prim(
            body,
            PrimOp::RecordGet(field_b),
            &[g_rec[0]],
            fact_any(),
            sp,
        )
        .expect("rgb");
    let (_, rg_empty) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[], fact_any(), sp)
        .expect("rge");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    b.set_region_results(eb, &[rg_a]).expect("ebres");
    let (_, eh_out) = b
        .emit_else_handle(body, eb, &[], None, &[], &[fact_any()], sp)
        .expect("eh");
    b.set_region_results(body, &[eh_out[0]]).expect("res");
    let m = b.finish();

    let mut uniq = FastHashSet::default();
    uniq.insert(arr);
    assert!(is_stack_uniq_source(&m, &uniq, eh_out[0]));
    assert!(is_stack_uniq_source(&m, &uniq, br0_ps[0]));
    assert!(is_empty_array_origin(&m, br0_ps[0]));
    assert!(!is_stack_uniq_source(&m, &uniq, rg_b));
    assert!(!is_stack_uniq_source(&m, &uniq, rg_empty));
    assert!(!is_stack_uniq_source(&m, &uniq, k_a));
    assert!(!is_stack_uniq_source(&m, &uniq, ValueId(999)));
    assert!(!is_stack_uniq_source(&m, &uniq, fps[0]));
    assert!(!is_empty_array_origin(&m, fps[0]));
}

#[test]
fn match_and_row_alias_helpers_cover_direct_and_negative_branches() {
    let mut it = Interner::new();
    let field_a = it.intern("a");
    let sp = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (body, ps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fact_any())])
        .expect("body");
    let p0 = ps[0];
    let (_, c_int) = b
        .emit_const(body, ConstVal::Int(Int::from(7)), fact_any(), sp)
        .expect("ci");
    let (_, c_bool) = b
        .emit_const(body, ConstVal::Bool(true), fact_any(), sp)
        .expect("cb");
    let (_, k_a) = b
        .emit_const(body, ConstVal::Atom(field_a), fact_any(), sp)
        .expect("ka");
    let (_, rg_p) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[p0], fact_any(), sp)
        .expect("rgp");
    let (_, rg_c) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[c_int], fact_any(), sp)
        .expect("rgc");
    let (_, rec_odd) = b
        .emit_prim(body, PrimOp::RecordMake, &[k_a], fact_any(), sp)
        .expect("rodd");
    let (_, rg_odd) = b
        .emit_prim(body, PrimOp::RecordGet(field_a), &[rec_odd], fact_any(), sp)
        .expect("rgodd");
    let (_, empty_arr) = b
        .emit_prim(body, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("earr");
    let (other_reg, _) = b.create_region(RegionKind::Function, &[]).expect("other");
    let (_, other_arr) = b
        .emit_prim(other_reg, PrimOp::ArrayMake, &[c_int], fact_any(), sp)
        .expect("oarr");

    // Gamma + ElseHandle forwarding for collect_row_aliases.
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    b.set_region_results(eb, &[ep[0]]).expect("ebres");
    let (br, bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br");
    b.set_region_results(br, &[bp[0]]).expect("brres");
    let _ = b
        .emit_else_handle(body, eb, &[], None, &[p0], &[fact_any()], sp)
        .expect("eh");
    let _ = b
        .emit_gamma(body, c_bool, &[p0], &[br], &[fact_any()], sp)
        .expect("gm");
    let m = b.finish();

    assert_eq!(const_i64_pub(&m, c_int), Some(7));
    assert_eq!(const_i64_pub(&m, c_bool), None);
    assert_eq!(const_i64_pub(&m, p0), None);

    assert_eq!(match_row_next_slot(&m, p0, &[c_int, p0]), Some(1));
    assert_eq!(match_row_next_slot(&m, p0, &[c_int]), None);
    assert_eq!(match_row_next_slot(&m, c_int, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_p, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_c, &[p0]), None);
    assert_eq!(match_row_next_slot(&m, rg_odd, &[p0]), None);

    assert!(match_small_array_make(&m, p0, body).is_none());
    assert!(match_small_array_make(&m, c_int, body).is_none());
    assert!(match_small_array_make(&m, empty_arr, body).is_none());
    assert!(match_small_array_make(&m, other_arr, body).is_none());

    let aliases = collect_row_aliases(&m, body, p0);
    assert!(aliases.contains(&p0));
    assert!(aliases.contains(&ep[0]));
    assert!(aliases.contains(&bp[0]));
    assert_eq!(collect_row_aliases(&m, RegionId(999), p0), vec![p0]);
}

#[test]
fn match_and_skew_step_edge_cases() {
    use super::ssa_fast_loop_2d::plan::{BoundVal, Fast2dPlan};
    use super::ssa_fast_loop_2d::ssa_fast_loop_2d_skew::step::{can_skew_2x, unpack_slice};
    use crate::abi_map::{SsaVal, ValRepr};
    use cranelift_codegen::ir::Value;
    use zed_rt::ObjTag;

    // 1. unpack_slice covers all ValRepr variants.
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

    // 2. match_row_next_slot / match_small_array_make / const_i64_pub with invalid IDs & missing fields.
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

    // 3. is_stack_uniq_source depth==0, non-RecordMake record_field_is_stack_uniq, and 9-deep Gamma chain.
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
    // 7-deep ElseHandle into RecordGet(RecordMake) so record_field_is_stack_uniq hits depth == 0.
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

    // 4. can_skew_2x rejection matrix.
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

    // Build inner bodies triggering each rejection arm in inner_iv_only_used_for_indexing_and_step.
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
                let _ = b
                    .emit_prim(ib, PrimOp::ArrayGet, &[push, iv], fact_any(), sp)
                    .expect("ag");
            }
            1 => {
                let _ = b
                    .emit_prim(ib, PrimOp::ArrayPush, &[push, iv], fact_any(), sp)
                    .expect("ap");
            }
            2 => {
                let (_, add_v) = b
                    .emit_prim(ib, PrimOp::Add, &[iv, c1], fact_any(), sp)
                    .expect("add");
                let _ = b
                    .emit_prim(ib, PrimOp::Mul, &[add_v, c1], fact_any(), sp)
                    .expect("mul");
            }
            3 => {
                let (br, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("br");
                b.set_region_results(br, &[c1]).expect("brr");
                let _ = b
                    .emit_gamma(ib, iv, &[], &[br], &[fact_any()], sp)
                    .expect("gm");
            }
            4 => {
                let (br, bps) = b
                    .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
                    .expect("br");
                let (_, mv) = b
                    .emit_prim(br, PrimOp::Mul, &[bps[0], c1], fact_any(), sp)
                    .expect("mv");
                b.set_region_results(br, &[mv]).expect("brr");
                let _ = b
                    .emit_gamma(ib, cb, &[iv], &[br], &[fact_any()], sp)
                    .expect("gm");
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
                let _ = b
                    .emit_gamma(ib, cb, &[iv], &[br], &[fact_any()], sp)
                    .expect("gm");
            }
        }
        (b.finish(), ib)
    };
    for kind in 0..5 {
        let (mz, ib) = mk_inner(kind);
        assert!(
            !can_skew_2x(&mz, &make_plan(ib, 0, 1, 1)),
            "kind {kind} should reject"
        );
    }
    let (mz_ok, ib_ok) = mk_inner(5);
    assert!(can_skew_2x(&mz_ok, &make_plan(ib_ok, 0, 1, 1)));
    assert!(!can_skew_2x(&mz_ok, &make_plan(ib_ok, 9, 1, 1)));
    assert!(!can_skew_2x(&mz_ok, &make_plan(ib_ok, 0, 9, 1)));
}

#[test]
fn push_elem_clif_iv_offset_and_skew_carried_helpers() {
    use super::ssa_fast_loop_2d::plan::matcher::match_single_push_elem;
    use super::ssa_fast_loop_2d::plan::{BoundVal, Fast2dPlan};
    use super::ssa_fast_loop_2d::ssa_fast_loop_2d_skew::step::{
        inner_carried_equals_push_elem, used_only_by_index_or_cond,
    };
    use super::ssa_fast_loop_opt::emit::match_clif_iv_plus_const;
    use super::ssa_fast_loop_stack::expect_bool_cond;
    use crate::abi_map::SsaVal;
    use cranelift_codegen::ir::{Function, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use zed_rt::ObjTag;

    // 1. match_single_push_elem covers non-NodeOutput, non-ArrayPush, bad arity, wrong receiver, and valid push.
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

    // 2. inner_carried_equals_push_elem & used_only_by_index_or_cond negative paths.
    let mut func = Function::new();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut fb = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let blk = fb.create_block();
    fb.append_block_param(blk, types::I64);
    fb.append_block_param(blk, types::I64);
    fb.switch_to_block(blk);
    fb.seal_block(blk);
    let iv = fb.block_params(blk)[0];
    let other = fb.block_params(blk)[1];
    let k1 = fb.ins().iconst(types::I64, 1);
    let k99 = fb.ins().iconst(types::I64, 99);
    let iv_p1 = fb.ins().iadd(iv, k1);
    let p1_iv = fb.ins().iadd(k1, iv);
    let iv_p99 = fb.ins().iadd(iv, k99);
    let iv_p_other = fb.ins().iadd(iv, other);
    let other_p1 = fb.ins().iadd(other, k1);
    let iv_mul = fb.ins().imul(iv, k1);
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
    // Give `body` results = [c1, ps[0], ps[1]] so slot 0 exists, push_slot 1 is RegionParam (non-NodeOutput).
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
fn restore_opt_entry_alias_chain_and_escape_invalid_regions() {
    use super::ssa_fast_loop_2d::inner::resolve_alias_2d;
    use super::ssa_fast_loop_stack::escape::{
        record_only_projected_locally, track_region_exit_users,
    };
    use super::ssa_fast_loop_stack::restore_opt_entry;
    use zed_hash::FastHashMap;

    let mut m: FastHashMap<u32, u32> = FastHashMap::default();
    restore_opt_entry(&mut m, 1, Some(42));
    assert_eq!(m.get(&1), Some(&42));
    restore_opt_entry(&mut m, 1, None);
    assert_eq!(m.get(&1), None);

    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    aliases.insert(ValueId(2), ValueId(1));
    aliases.insert(ValueId(1), ValueId(0));
    assert_eq!(resolve_alias_2d(ValueId(2), &aliases), ValueId(0));

    let empty_m = ModuleBuilder::new().finish();
    let mut tracked = FastHashSet::default();
    let mut queue = Vec::new();
    assert!(!record_only_projected_locally(
        &empty_m,
        RegionId(999),
        ValueId(0),
        &mut tracked,
        &mut queue
    ));
    track_region_exit_users(
        &empty_m,
        &[],
        RegionId(999),
        ValueId(0),
        &mut tracked,
        &mut queue,
    );
}

#[test]
fn parse_array_get_covers_arity_and_index_paths() {
    use super::ssa_fast_loop_2d::inner::parse_array_get;
    use zed_hash::FastHashMap;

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
    let (n_bad, _) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0]], fact_any(), sp)
        .expect("nbad");
    let (n_non_iv, _) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0], c1], fact_any(), sp)
        .expect("nnon");
    let (n_ok, out_ok) = b
        .emit_prim(body, PrimOp::ArrayGet, &[ps[0], ps[1]], fact_any(), sp)
        .expect("nok");
    let m = b.finish();
    let aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    assert_eq!(parse_array_get(&m, n_bad, ps[1], &aliases), None);
    assert_eq!(parse_array_get(&m, n_non_iv, ps[1], &aliases), None);
    assert_eq!(
        parse_array_get(&m, n_ok, ps[1], &aliases),
        Some((ps[0], ps[0], out_ok, 0))
    );
}

#[test]
fn stack_escape_track_opt_gamma_else_and_param_record_get() {
    use super::ssa_fast_loop_stack::escape::{is_non_escaping_array, track_opt};

    let mut tracked = FastHashSet::default();
    let mut queue = Vec::new();
    track_opt(None, &mut tracked, &mut queue);
    assert!(tracked.is_empty());
    track_opt(Some(&ValueId(7)), &mut tracked, &mut queue);
    assert!(tracked.contains(&ValueId(7)));

    let mut it = Interner::new();
    let fa = it.intern("a");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (_, fbody, fps) = b
        .begin_function(fa, &[ParamSpec::new(fact_any())], false, sp)
        .expect("fn");
    let (_, c_bool) = b
        .emit_const(fbody, ConstVal::Bool(true), fact_any(), sp)
        .expect("cb");
    let (_, c0) = b
        .emit_const(fbody, ConstVal::Int(Int::from(0)), fact_any(), sp)
        .expect("c0");
    let (_, arr) = b
        .emit_prim(fbody, PrimOp::ArrayMake, &[], fact_any(), sp)
        .expect("arr");
    // Gamma forwarding `arr` and reading it inside branch (non-escaping).
    let (br, bp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fact_any())])
        .expect("br");
    let (_, g_elem) = b
        .emit_prim(br, PrimOp::ArrayGet, &[bp[0], c0], fact_any(), sp)
        .expect("ge");
    b.set_region_results(br, &[g_elem]).expect("brr");
    let (_, g_outs) = b
        .emit_gamma(fbody, c_bool, &[arr], &[br], &[fact_any()], sp)
        .expect("gm");
    // ElseHandle forwarding `arr` and returning scalar.
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(fact_any())])
        .expect("eb");
    let (_, e_len) = b
        .emit_prim(eb, PrimOp::ArrayLen, &[ep[0]], fact_any(), sp)
        .expect("el");
    b.set_region_results(eb, &[e_len]).expect("ebr");
    let (_, eh_outs) = b
        .emit_else_handle(fbody, eb, &[], None, &[arr], &[fact_any()], sp)
        .expect("eh");
    // RecordGet on a function parameter (non-NodeOutput -> hits record_field_is_stack_uniq else).
    let (_, rg_param) = b
        .emit_prim(fbody, PrimOp::RecordGet(fa), &[fps[0]], fact_any(), sp)
        .expect("rgp");
    b.set_region_results(fbody, &[c0]).expect("fres");
    let m = b.finish();

    assert!(is_non_escaping_array(&m, fbody, arr));
    let _ = (g_outs, eh_outs);
    let uniq = FastHashSet::default();
    assert!(!is_stack_uniq_source(&m, &uniq, rg_param));
}

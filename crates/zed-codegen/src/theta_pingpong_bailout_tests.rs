//! Negative/bailout unit tests for outer-`Theta` ping-pong planning and alias checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, PrimOp, RcOp, RegionId, RegionKind, ValueId, ZirType,
};

use super::{TestRes, arr_f, bool_f, box_i64_f, i64_f, inspect_clifs, pspecs, unit_f};

/// Helper building an outer Theta whose inner step exercises specific plan/alias bailouts.
fn emit_bailout_loop(
    b: &mut ModuleBuilder,
    intern: &mut Interner,
    fr: RegionId,
    vals: [ValueId; 4],
    mode: u8,
) -> Result<ValueId, Box<dyn Error>> {
    let [z0, n, box_n, init_r] = vals;
    let sp = Span::synthetic();
    let a_f = arr_f(if mode == 10 {
        ZirType::Unit
    } else {
        ZirType::Int
    });
    let elem_f = if mode == 10 { unit_f() } else { i64_f() };
    let (ob, op) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let seed = if mode == 1 {
        op[1] // RegionParam, not ArrayMake
    } else if mode == 2 {
        b.emit_prim(ob, PrimOp::ArrayMake, &[op[0]; 5], a_f.clone(), sp)?
            .1
    } else {
        b.emit_prim(ob, PrimOp::ArrayMake, &[], a_f.clone(), sp)?.1
    };
    if mode == 3 {
        let _ = b.emit_prim(ob, PrimOp::ArrayLen, &[seed], i64_f(), sp)?;
    }
    let (_, one_o) = b.emit_const(ob, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let post_bnd = b.emit_prim(ob, PrimOp::Sub, &[n, one_o], i64_f(), sp)?.1;
    let (_, j0) = b.emit_const(ob, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (ib, ip) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    if mode == 4 {
        let _ = b.emit_prim(ib, PrimOp::ArrayLen, &[ip[1]], i64_f(), sp)?;
    }
    let (_, g) = b.emit_prim(ib, PrimOp::ArrayGet, &[op[1], ip[0]], elem_f.clone(), sp)?;
    let next_arr = if mode == 5 {
        ip[1] // RegionParam, not NodeOutput
    } else if mode == 16 {
        b.emit_prim(ib, PrimOp::ArrayPush, &[op[1], g], a_f.clone(), sp)?
            .1 // ArrayPush on wrong array
    } else if mode == 19 {
        b.emit_prim(ib, PrimOp::ArrayMake, &[g], a_f.clone(), sp)?.1 // NodeOutput, not ArrayPush
    } else {
        b.emit_prim(ib, PrimOp::ArrayPush, &[ip[1], g], a_f.clone(), sp)?
            .1
    };
    let step_c = if mode == 6 { 2 } else { 1 };
    let (_, step_v) = b.emit_const(ib, ConstVal::Int(Int::from(step_c)), i64_f(), sp)?;
    let (_, j_next) = if mode == 7 {
        b.emit_prim(ib, PrimOp::Sub, &[ip[0], step_v], i64_f(), sp)?
    } else if mode == 17 {
        b.emit_prim(ib, PrimOp::Add, &[ip[0], n], i64_f(), sp)?
    } else if mode == 20 {
        b.emit_prim(ib, PrimOp::Add, &[n, step_v], i64_f(), sp)?
    } else {
        b.emit_prim(ib, PrimOp::Add, &[ip[0], step_v], i64_f(), sp)?
    };
    let inner_bnd = match mode {
        8 => post_bnd,
        9 => box_n,
        11 => j_next, // bound inside inner_body
        _ => n,
    };
    let cmp_op = if mode == 12 { PrimOp::Eq } else { PrimOp::Lt };
    let (_, jc) = b.emit_prim(ib, cmp_op, &[j_next, inner_bnd], bool_f(), sp)?;
    b.set_region_results(ib, &[jc, j_next, next_arr])?;
    let (_, th) = b.emit_theta(ob, ib, &[j0, seed], &[i64_f(), a_f.clone()], sp)?;
    if mode == 13 {
        let _ = b.emit_prim(ob, PrimOp::ArrayLen, &[op[1]], i64_f(), sp)?;
    }
    if mode == 14 {
        let _ = b.emit_prim(ob, PrimOp::TupleMake, &[op[1]], unit_f(), sp)?;
    }
    let next_row = if mode == 15 {
        let f_a = intern.intern("a");
        let f_b = intern.intern("b");
        let (_, ka) = b.emit_const(ob, ConstVal::Atom(f_a), unit_f(), sp)?;
        let rf = EdgeFact::typed(ZirType::Record(vec![(
            f_a,
            ZirType::Array(Box::new(ZirType::Int)),
        )]));
        let (_, rec) = b.emit_prim(ob, PrimOp::RecordMake, &[ka, th[1]], rf, sp)?;
        b.emit_prim(ob, PrimOp::RecordGet(f_b), &[rec], a_f.clone(), sp)?
            .1
    } else if mode == 18 {
        let f_a = intern.intern("a");
        b.emit_prim(ob, PrimOp::RecordGet(f_a), &[op[1]], a_f.clone(), sp)?
            .1
    } else if mode == 0 {
        op[1] // unchanged prev
    } else {
        th[1]
    };
    let (_, i_next) = b.emit_prim(ob, PrimOp::Add, &[op[0], one_o], i64_f(), sp)?;
    let (_, ic) = b.emit_prim(ob, PrimOp::Lt, &[i_next, n], bool_f(), sp)?;
    b.set_region_results(ob, &[ic, i_next, next_row])?;
    let (_, out) = b.emit_theta(fr, ob, &[z0, init_r], &[i64_f(), a_f], sp)?;
    Ok(out[1])
}

#[test]
fn pingpong_plan_and_alias_negative_bailouts() -> TestRes {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let a_f = arr_f(ZirType::Int);
    let u_f = arr_f(ZirType::Unit);

    let (_, fr, fp) = b.begin_function(
        intern.intern("bailouts"),
        &pspecs(&[i64_f(), box_i64_f(), a_f.clone(), u_f]),
        true,
        sp,
    )?;
    let (n, box_n, mut cur, u_init) = (fp[0], fp[1], fp[2], fp[3]);
    let (_, z0) = b.emit_const(fr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    for mode in 0u8..=20 {
        let inp = if mode == 10 { u_init } else { cur };
        let out = emit_bailout_loop(&mut b, &mut intern, fr, [z0, n, box_n, inp], mode)?;
        if mode != 10 {
            cur = out;
        }
    }
    b.set_region_results(fr, &[cur])?;
    let clifs = inspect_clifs(b, true)?;
    assert_eq!(clifs.len(), 1);
    assert!(!clifs[0].contains("+12  ;"), "bailouts must not ping-pong");

    let mut st = super::super::PingPongState::default();
    let dummy_r = RegionId(0);
    st.claimed_slots.insert((dummy_r, 0));
    assert!(st.is_claimed(dummy_r, 0));
    st.clear();
    assert!(!st.is_claimed(dummy_r, 0));
    let (v0, v1, n0) = (ValueId(1), ValueId(2), NodeId(0));
    assert!(super::super::plan::alias::rc_op_mentions(RcOp::Dup(v0), v0));
    assert!(super::super::plan::alias::rc_op_mentions(
        RcOp::DropResidual {
            agg: v0,
            remaining_mask: 0
        },
        v0
    ));
    assert!(super::super::plan::alias::rc_op_mentions(
        RcOp::TryReuse {
            from: v0,
            target_node: n0
        },
        v0
    ));
    assert!(super::super::plan::alias::rc_op_mentions(
        RcOp::Restitute {
            value: v0,
            source_node: n0,
            tag: intern.intern("t")
        },
        v0
    ));
    assert!(!super::super::plan::alias::rc_op_mentions(
        RcOp::Drop(v1),
        v0
    ));
    Ok(())
}

#[test]
fn pingpong_alias_rc_plan_and_region_contains_bailouts() -> TestRes {
    use zed_zir::{ModuleRcPlan, plan_module_rc};
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let a_f = arr_f(ZirType::Int);

    // Build a clean ping-pong loop where prev is unused in inner (so plan_module_rc
    // puts Drop(prev) in outer_body.exit_ops) + one where prev is used in TupleMake before step,
    // plus one where seed is returned in outer_body results, plus one where bound is in Gamma child.
    let mut b = ModuleBuilder::new();
    let (_, fr, fp) = b.begin_function(
        intern.intern("alias_rc_edges"),
        &pspecs(&[i64_f(), a_f.clone()]),
        true,
        sp,
    )?;
    let (n, init_r) = (fp[0], fp[1]);
    let (_, z0) = b.emit_const(fr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;

    // Loop 1: prev unused in inner (Drop(prev) in outer exit_ops) -> exercises exit_ops Drop filter!
    let (ob1, op1) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (seed1_nid, seed1) = b.emit_prim(ob1, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, j01) = b.emit_const(ob1, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (ib1, ip1) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p1) = b.emit_prim(ib1, PrimOp::ArrayPush, &[ip1[1], ip1[0]], a_f.clone(), sp)?;
    let (_, one1) = b.emit_const(ib1, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn1) = b.emit_prim(ib1, PrimOp::Add, &[ip1[0], one1], i64_f(), sp)?;
    let (_, jc1) = b.emit_prim(ib1, PrimOp::Lt, &[jn1, n], bool_f(), sp)?;
    b.set_region_results(ib1, &[jc1, jn1, p1])?;
    let (_, th1) = b.emit_theta(ob1, ib1, &[j01, seed1], &[i64_f(), a_f.clone()], sp)?;
    let (_, one_o1) = b.emit_const(ob1, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, in1) = b.emit_prim(ob1, PrimOp::Add, &[op1[0], one_o1], i64_f(), sp)?;
    let (_, ic1) = b.emit_prim(ob1, PrimOp::Lt, &[in1, n], bool_f(), sp)?;
    b.set_region_results(ob1, &[ic1, in1, th1[1]])?;
    let (_, out1) = b.emit_theta(fr, ob1, &[z0, init_r], &[i64_f(), a_f.clone()], sp)?;

    // Loop 2: prev passed to TupleMake BEFORE step_nid -> hits check_prev_use_kind `_ => false`.
    let (ob2, op2) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, seed2) = b.emit_prim(ob2, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let _ = b.emit_prim(ob2, PrimOp::TupleMake, &[op2[1]], unit_f(), sp)?;
    let (_, j02) = b.emit_const(ob2, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (ib2, ip2) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p2) = b.emit_prim(ib2, PrimOp::ArrayPush, &[ip2[1], ip2[0]], a_f.clone(), sp)?;
    let (_, one2) = b.emit_const(ib2, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn2) = b.emit_prim(ib2, PrimOp::Add, &[ip2[0], one2], i64_f(), sp)?;
    let (_, jc2) = b.emit_prim(ib2, PrimOp::Lt, &[jn2, n], bool_f(), sp)?;
    b.set_region_results(ib2, &[jc2, jn2, p2])?;
    let (_, th2) = b.emit_theta(ob2, ib2, &[j02, seed2], &[i64_f(), a_f.clone()], sp)?;
    let (_, one_o2) = b.emit_const(ob2, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, in2) = b.emit_prim(ob2, PrimOp::Add, &[op2[0], one_o2], i64_f(), sp)?;
    let (_, ic2) = b.emit_prim(ob2, PrimOp::Lt, &[in2, n], bool_f(), sp)?;
    b.set_region_results(ob2, &[ic2, in2, th2[1]])?;
    let (_, out2) = b.emit_theta(fr, ob2, &[z0, out1[1]], &[i64_f(), a_f.clone()], sp)?;

    // Loop 3: seed returned in outer_body results (hits `reg.results.contains(&seed_vid)`).
    let (ob3, op3) = b.create_region(
        RegionKind::ThetaBody,
        &pspecs(&[i64_f(), a_f.clone(), a_f.clone()]),
    )?;
    let (_, seed3) = b.emit_prim(ob3, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, j03) = b.emit_const(ob3, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (ib3, ip3) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p3) = b.emit_prim(ib3, PrimOp::ArrayPush, &[ip3[1], ip3[0]], a_f.clone(), sp)?;
    let (_, one3) = b.emit_const(ib3, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn3) = b.emit_prim(ib3, PrimOp::Add, &[ip3[0], one3], i64_f(), sp)?;
    let (_, jc3) = b.emit_prim(ib3, PrimOp::Lt, &[jn3, n], bool_f(), sp)?;
    b.set_region_results(ib3, &[jc3, jn3, p3])?;
    let (_, th3) = b.emit_theta(ob3, ib3, &[j03, seed3], &[i64_f(), a_f.clone()], sp)?;
    let (_, one_o3) = b.emit_const(ob3, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, in3) = b.emit_prim(ob3, PrimOp::Add, &[op3[0], one_o3], i64_f(), sp)?;
    let (_, ic3) = b.emit_prim(ob3, PrimOp::Lt, &[in3, n], bool_f(), sp)?;
    b.set_region_results(ob3, &[ic3, in3, th3[1], seed3])?;
    let (_, init_s) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, out3) = b.emit_theta(
        fr,
        ob3,
        &[z0, out2[1], init_s],
        &[i64_f(), a_f.clone(), a_f.clone()],
        sp,
    )?;

    // Loop 4: Gamma-wrapped inner Theta whose bound is computed INSIDE `then_br`
    // (hits `region_contains(outer_body, then_br) == true` -> bailout!).
    let (ob4, op4) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, seed4) = b.emit_prim(ob4, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, j04) = b.emit_const(ob4, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, gc4) = b.emit_prim(ob4, PrimOp::Lt, &[j04, n], bool_f(), sp)?;
    let (eb4, ep4) =
        b.create_region(RegionKind::GammaBranch, &pspecs(std::slice::from_ref(&a_f)))?;
    b.set_region_results(eb4, &[ep4[0]])?;
    let (tb4, tp4) =
        b.create_region(RegionKind::GammaBranch, &pspecs(std::slice::from_ref(&a_f)))?;
    let (_, one_t4) = b.emit_const(tb4, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, child_bnd) = b.emit_prim(tb4, PrimOp::Sub, &[n, one_t4], i64_f(), sp)?;
    let (ib4, ip4) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p4) = b.emit_prim(ib4, PrimOp::ArrayPush, &[ip4[1], ip4[0]], a_f.clone(), sp)?;
    let (_, one4) = b.emit_const(ib4, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn4) = b.emit_prim(ib4, PrimOp::Add, &[ip4[0], one4], i64_f(), sp)?;
    let (_, jc4) = b.emit_prim(ib4, PrimOp::Lt, &[jn4, child_bnd], bool_f(), sp)?;
    b.set_region_results(ib4, &[jc4, jn4, p4])?;
    let (_, th4) = b.emit_theta(tb4, ib4, &[j04, tp4[0]], &[i64_f(), a_f.clone()], sp)?;
    b.set_region_results(tb4, &[th4[1]])?;
    let (_, g4) = b.emit_gamma(
        ob4,
        gc4,
        &[seed4],
        &[eb4, tb4],
        std::slice::from_ref(&a_f),
        sp,
    )?;
    let (_, one_o4) = b.emit_const(ob4, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, in4) = b.emit_prim(ob4, PrimOp::Add, &[op4[0], one_o4], i64_f(), sp)?;
    let (_, ic4) = b.emit_prim(ob4, PrimOp::Lt, &[in4, n], bool_f(), sp)?;
    b.set_region_results(ob4, &[ic4, in4, g4[0]])?;
    let (_, out4) = b.emit_theta(fr, ob4, &[z0, out3[1]], &[i64_f(), a_f.clone()], sp)?;
    // Loop 5: next_vid is RegionParam (slot swap), outer-defined node, outer-defined seed, and param cond.
    let (_, ext_arr) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, ext_seed) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, f_cond) = b.emit_const(fr, ConstVal::Bool(false), bool_f(), sp)?;
    let (ob5, op5) = b.create_region(
        RegionKind::ThetaBody,
        &pspecs(&[i64_f(), a_f.clone(), a_f.clone(), a_f.clone(), a_f.clone()]),
    )?;
    let (_, j05) = b.emit_const(ob5, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (ib5, ip5) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p5) = b.emit_prim(ib5, PrimOp::ArrayPush, &[ip5[1], ip5[0]], a_f.clone(), sp)?;
    let (_, one5) = b.emit_const(ib5, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn5) = b.emit_prim(ib5, PrimOp::Add, &[ip5[0], one5], i64_f(), sp)?;
    let (_, jc5) = b.emit_prim(ib5, PrimOp::Lt, &[jn5, n], bool_f(), sp)?;
    b.set_region_results(ib5, &[jc5, jn5, p5])?;
    let (_, th5) = b.emit_theta(ob5, ib5, &[j05, ext_seed], &[i64_f(), a_f.clone()], sp)?;
    let (ib6, ip6) = b.create_region(RegionKind::ThetaBody, &pspecs(&[bool_f(), a_f.clone()]))?;
    b.set_region_results(ib6, &[ip6[0], ip6[0], ip6[1]])?;
    let (_, seed6) = b.emit_prim(ob5, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, th6) = b.emit_theta(ob5, ib6, &[f_cond, seed6], &[bool_f(), a_f.clone()], sp)?;
    let (_, one_o5) = b.emit_const(ob5, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, in5) = b.emit_prim(ob5, PrimOp::Add, &[op5[0], one_o5], i64_f(), sp)?;
    let (_, ic5) = b.emit_prim(ob5, PrimOp::Lt, &[in5, n], bool_f(), sp)?;
    b.set_region_results(ob5, &[ic5, in5, op5[2], ext_arr, th5[1], th6[1]])?;
    let (_, out5) = b.emit_theta(
        fr,
        ob5,
        &[z0, out4[1], ext_arr, ext_seed, ext_arr],
        &[i64_f(), a_f.clone(), a_f.clone(), a_f.clone(), a_f.clone()],
        sp,
    )?;
    b.set_region_results(fr, &[out5[1]])?;

    let zir = b.finish();
    let rc_base = plan_module_rc(&zir)?;
    let run_with_rc = |rc: &ModuleRcPlan| -> TestRes {
        let _ = crate::inspect_module_codegen(
            &zir,
            rc,
            crate::AtomTable::default(),
            None,
            crate::InspectConfig {
                opt_level: crate::OptLevel::Speed,
                emit: crate::EmitKind::Clif,
                enable_proof_opts: true,
            },
        )?;
        Ok(())
    };
    run_with_rc(&rc_base)?;

    // Exercise RC-op bailouts on ob1 (entry_ops Dup(prev), exit_ops Dup(prev), entry_ops Drop(seed),
    // and child ib1 exit_ops Drop(prev)) without mutating valid ZIR.
    for mutate in 0u8..4 {
        let mut rc = rc_base.clone();
        match mutate {
            0 => {
                if let Some(r) = rc.regions.get_mut(ob1) {
                    r.entry_ops.insert(0, RcOp::Drop(op1[1]));
                    r.entry_ops.insert(0, RcOp::Dup(op1[1]));
                }
            }
            1 => {
                if let Some(r) = rc.regions.get_mut(ob1) {
                    r.entry_ops.retain(|op| *op != RcOp::Drop(op1[1]));
                    r.exit_ops
                        .extend([RcOp::Dup(op1[1]), RcOp::Drop(op1[1]), RcOp::Drop(op1[1])]);
                }
            }
            2 => {
                if let Some(nops) = rc.node_ops.get_mut(seed1_nid) {
                    nops.post.extend([RcOp::Dup(seed1), RcOp::Drop(seed1)]);
                }
            }
            _ => {
                if let Some(r) = rc.regions.get_mut(ob1) {
                    r.entry_ops.retain(|op| *op != RcOp::Drop(op1[1]));
                    r.exit_ops.push(RcOp::Drop(op1[1]));
                }
            }
        }
        run_with_rc(&rc)?;
    }
    Ok(())
}

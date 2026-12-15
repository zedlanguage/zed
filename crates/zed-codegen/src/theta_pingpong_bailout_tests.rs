//! Negative/bailout unit tests for outer-`Theta` ping-pong planning and alias checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ApplyTarget::Direct, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ModuleRcPlan, NodeId,
    PrimOp, RcOp, RegionId, RegionKind, ValueId, ZirType, plan_module_rc,
};

use super::{TestRes, arr_f, bool_f, box_i64_f, i64_f, inspect_clifs, pspecs, unit_f};
use crate::abi_map::declare_rt_symbols;
use crate::obj_emit_main::define_atoms_rodata;
use crate::proof_opts::analyze_module_opts;
use crate::ssa_lower::lower_module_inner;
use crate::ssa_lower_frame::LowerOpts;
use crate::ssa_lower_fuel::widen_zir_for_fuel;
use crate::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel, host_isa_pic};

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
    let el_ty = if mode == 10 {
        ZirType::Unit
    } else {
        ZirType::Int
    };
    let (a_f, elem_f) = (arr_f(el_ty), if mode == 10 { unit_f() } else { i64_f() });
    let (ob, op) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let seed_ins: &[ValueId] = if mode == 2 { &[op[0]; 5] } else { &[] };
    let seed = if mode == 1 {
        op[1]
    } else {
        b.emit_prim(ob, PrimOp::ArrayMake, seed_ins, a_f.clone(), sp)?
            .1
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
    let (ic, i_next) = emit_outer_iv_step(b, ob, op[0], n, sp)?;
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
    for op in [
        RcOp::Dup(v0),
        RcOp::DropResidual {
            agg: v0,
            remaining_mask: 0,
        },
        RcOp::TryReuse {
            from: v0,
            target_node: n0,
        },
        RcOp::Restitute {
            value: v0,
            source_node: n0,
            tag: intern.intern("t"),
        },
    ] {
        assert!(super::super::plan::alias::rc_op_mentions(op, v0));
    }
    assert!(!super::super::plan::alias::rc_op_mentions(
        RcOp::Drop(v1),
        v0
    ));
    Ok(())
}

/// Emits a standard `0..bnd` inner push-loop `Theta` returning `th[1]` (`[int]`).
fn emit_inner_push_theta(
    b: &mut ModuleBuilder,
    parent: RegionId,
    j0: ValueId,
    seed: ValueId,
    bnd: ValueId,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    let a_f = arr_f(ZirType::Int);
    let (ib, ip) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, p) = b.emit_prim(ib, PrimOp::ArrayPush, &[ip[1], ip[0]], a_f.clone(), sp)?;
    let (_, one) = b.emit_const(ib, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, jn) = b.emit_prim(ib, PrimOp::Add, &[ip[0], one], i64_f(), sp)?;
    let (_, jc) = b.emit_prim(ib, PrimOp::Lt, &[jn, bnd], bool_f(), sp)?;
    b.set_region_results(ib, &[jc, jn, p])?;
    Ok(b.emit_theta(parent, ib, &[j0, seed], &[i64_f(), a_f], sp)?
        .1[1])
}

/// Emits `(iv + 1 < n, iv + 1)` for an outer `Theta` body.
fn emit_outer_iv_step(
    b: &mut ModuleBuilder,
    ob: RegionId,
    iv: ValueId,
    n: ValueId,
    sp: Span,
) -> Result<(ValueId, ValueId), Box<dyn Error>> {
    let (_, one) = b.emit_const(ob, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, iv_next) = b.emit_prim(ob, PrimOp::Add, &[iv, one], i64_f(), sp)?;
    let (_, cond) = b.emit_prim(ob, PrimOp::Lt, &[iv_next, n], bool_f(), sp)?;
    Ok((cond, iv_next))
}

#[test]
fn pingpong_alias_rc_plan_and_region_contains_bailouts() -> TestRes {
    let mut intern = Interner::new();
    let sp = Span::synthetic();
    let a_f = arr_f(ZirType::Int);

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
    let r1 = emit_inner_push_theta(&mut b, ob1, j01, seed1, n, sp)?;
    let (ic1, in1) = emit_outer_iv_step(&mut b, ob1, op1[0], n, sp)?;
    b.set_region_results(ob1, &[ic1, in1, r1])?;
    let (_, out1) = b.emit_theta(fr, ob1, &[z0, init_r], &[i64_f(), a_f.clone()], sp)?;

    // Loop 2: prev passed to TupleMake BEFORE step_nid -> hits check_prev_use_kind `_ => false`.
    let (ob2, op2) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, seed2) = b.emit_prim(ob2, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let _ = b.emit_prim(ob2, PrimOp::TupleMake, &[op2[1]], unit_f(), sp)?;
    let (_, j02) = b.emit_const(ob2, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let r2 = emit_inner_push_theta(&mut b, ob2, j02, seed2, n, sp)?;
    let (ic2, in2) = emit_outer_iv_step(&mut b, ob2, op2[0], n, sp)?;
    b.set_region_results(ob2, &[ic2, in2, r2])?;
    let (_, out2) = b.emit_theta(fr, ob2, &[z0, out1[1]], &[i64_f(), a_f.clone()], sp)?;

    // Loop 3: seed returned in outer_body results (hits `reg.results.contains(&seed_vid)`).
    let af3 = [i64_f(), a_f.clone(), a_f.clone()];
    let (ob3, op3) = b.create_region(RegionKind::ThetaBody, &pspecs(&af3))?;
    let (_, seed3) = b.emit_prim(ob3, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, j03) = b.emit_const(ob3, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let r3 = emit_inner_push_theta(&mut b, ob3, j03, seed3, n, sp)?;
    let (ic3, in3) = emit_outer_iv_step(&mut b, ob3, op3[0], n, sp)?;
    b.set_region_results(ob3, &[ic3, in3, r3, seed3])?;
    let (_, init_s) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, out3) = b.emit_theta(fr, ob3, &[z0, out2[1], init_s], &af3, sp)?;

    // Loop 4: Gamma-wrapped inner Theta whose bound is computed INSIDE `then_br`.
    let (ob4, op4) = b.create_region(RegionKind::ThetaBody, &pspecs(&[i64_f(), a_f.clone()]))?;
    let (_, seed4) = b.emit_prim(ob4, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, j04) = b.emit_const(ob4, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, gc4) = b.emit_prim(ob4, PrimOp::Lt, &[j04, n], bool_f(), sp)?;
    let (eb4, ep4) = b.create_region(RegionKind::GammaBranch, &pspecs(from_ref(&a_f)))?;
    b.set_region_results(eb4, &[ep4[0]])?;
    let (tb4, tp4) = b.create_region(RegionKind::GammaBranch, &pspecs(from_ref(&a_f)))?;
    let (_, one_t4) = b.emit_const(tb4, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, child_bnd) = b.emit_prim(tb4, PrimOp::Sub, &[n, one_t4], i64_f(), sp)?;
    let r4 = emit_inner_push_theta(&mut b, tb4, j04, tp4[0], child_bnd, sp)?;
    b.set_region_results(tb4, &[r4])?;
    let (_, g4) = b.emit_gamma(ob4, gc4, &[seed4], &[eb4, tb4], from_ref(&a_f), sp)?;
    let (ic4, in4) = emit_outer_iv_step(&mut b, ob4, op4[0], n, sp)?;
    b.set_region_results(ob4, &[ic4, in4, g4[0]])?;
    let (_, out4) = b.emit_theta(fr, ob4, &[z0, out3[1]], &[i64_f(), a_f.clone()], sp)?;

    // Loop 5: next_vid is RegionParam (slot swap), outer-defined node, outer-defined seed, and param cond.
    let (_, ext_arr) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, ext_seed) = b.emit_prim(fr, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, f_cond) = b.emit_const(fr, ConstVal::Bool(false), bool_f(), sp)?;
    let af5 = [i64_f(), a_f.clone(), a_f.clone(), a_f.clone(), a_f.clone()];
    let (ob5, op5) = b.create_region(RegionKind::ThetaBody, &pspecs(&af5))?;
    let (_, j05) = b.emit_const(ob5, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let r5 = emit_inner_push_theta(&mut b, ob5, j05, ext_seed, n, sp)?;
    let (ib6, ip6) = b.create_region(RegionKind::ThetaBody, &pspecs(&[bool_f(), a_f.clone()]))?;
    b.set_region_results(ib6, &[ip6[0], ip6[0], ip6[1]])?;
    let (_, seed6) = b.emit_prim(ob5, PrimOp::ArrayMake, &[], a_f.clone(), sp)?;
    let (_, th6) = b.emit_theta(ob5, ib6, &[f_cond, seed6], &[bool_f(), a_f], sp)?;
    let (ic5, in5) = emit_outer_iv_step(&mut b, ob5, op5[0], n, sp)?;
    b.set_region_results(ob5, &[ic5, in5, op5[2], ext_arr, r5, th6[1]])?;
    let (_, out5) = b.emit_theta(
        fr,
        ob5,
        &[z0, out4[1], ext_arr, ext_seed, ext_arr],
        &af5,
        sp,
    )?;
    b.set_region_results(fr, &[out5[1]])?;

    let zir = b.finish();
    let rc_base = plan_module_rc(&zir)?;
    let icfg = crate::InspectConfig {
        opt_level: OptLevel::Speed,
        emit: crate::EmitKind::Clif,
        enable_proof_opts: true,
    };
    let run_with_rc = |rc: &ModuleRcPlan| -> TestRes {
        let _ = crate::inspect_module_codegen(&zir, rc, AtomTable::default(), None, icfg)?;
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

/// Emits a `Direct(f)` call wrapped in `ElseHandle(#outOfBounds -> fb)`.
fn emit_rest_call_else(
    b: &mut ModuleBuilder,
    r: RegionId,
    f: FuncId,
    args: &[ValueId],
    fb: ValueId,
    oob: zed_intern::SymId,
    sp: Span,
) -> Result<ValueId, Box<dyn Error>> {
    let unk = [EdgeFact::unknown()];
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let ro = b.emit_apply(eb, Direct(f), args, &unk, sp)?.1[0];
    b.set_region_results(eb, &[ro])?;
    let f_oob = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &pspecs(from_ref(&f_oob)))?;
    b.set_region_results(eh, &[fb])?;
    let arm = ElseArm {
        atom: oob,
        handler: eh,
    };
    Ok(b.emit_else_handle(r, eb, &[arm], None, &[], &unk, sp)?.1[0])
}

#[test]
fn ssa_lower_ext_object_and_jit_fuel_tail_theta_and_restitute_coverage() -> TestRes {
    let (mut intern, sp) = (
        Interner::new(),
        Span::new(FileId(0), BytePos(1), BytePos(24)),
    );
    let mut b = ModuleBuilder::new();
    let (a_f, unk, bi, oob) = (
        arr_f(ZirType::Int),
        [EdgeFact::unknown()],
        box_i64_f(),
        intern.intern("outOfBounds"),
    );
    let ci = |b: &mut ModuleBuilder, r, k| {
        b.emit_const(r, ConstVal::Int(Int::from(k)), box_i64_f(), sp)
            .map(|p| p.1)
    };
    let pr = |b: &mut ModuleBuilder, r, op, ins: &[ValueId], f| {
        b.emit_prim(r, op, ins, f, sp).map(|p| p.1)
    };
    let (s_ext, s_rest, s_drv) = (
        intern.intern("ext_len"),
        intern.intern("rec_rest"),
        intern.intern("f_drv"),
    );

    let (f_ext, re, ep) = b.begin_function(s_ext, &pspecs(from_ref(&a_f)), true, sp)?;
    let elen = pr(&mut b, re, PrimOp::ArrayLen, &[ep[0]], bi.clone())?;
    b.set_region_results(re, &[elen])?;

    let (f_rest, rb, rps) =
        b.begin_function(s_rest, &pspecs(&[a_f.clone(), bi.clone()]), true, sp)?;
    let c0 = ci(&mut b, rb, 0)?;
    let eq0 = pr(&mut b, rb, PrimOp::Eq, &[rps[1], c0], bool_f())?;
    let (bz, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let aset = pr(
        &mut b,
        bz,
        PrimOp::ArraySet,
        &[rps[0], rps[1], rps[1]],
        unk[0].clone(),
    )?;
    b.set_region_results(bz, &[aset])?;
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c1r = ci(&mut b, br, 1)?;
    let nm1r = pr(&mut b, br, PrimOp::Sub, &[rps[1], c1r], bi.clone())?;
    let eor = emit_rest_call_else(&mut b, br, f_rest, &[rps[0], nm1r], rps[0], oob, sp)?;
    b.set_region_results(br, &[eor])?;
    let gor = b.emit_gamma(rb, eq0, &[], &[br, bz], &unk, sp)?.1[0];
    b.set_region_results(rb, &[gor])?;

    let (f_drv, rd, dp) =
        b.begin_function(s_drv, &pspecs(&[bi.clone(), a_f.clone(), a_f]), true, sp)?;
    let ext_v = b
        .emit_apply(rd, Direct(f_ext), &[dp[2]], from_ref(&bi), sp)?
        .1[0];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &pspecs(from_ref(&bi)))?;
    let tf = b.emit_const(tb, ConstVal::Bool(false), bool_f(), sp)?.1;
    b.set_region_results(tb, &[tf, tp[0]])?;
    let th_v = b.emit_theta(rd, tb, &[ext_v], from_ref(&bi), sp)?.1[0];
    let le0 = pr(&mut b, rd, PrimOp::Le, &[dp[0], th_v], bool_f())?;
    let (b_done, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c9 = ci(&mut b, b_done, 9)?;
    let deo = emit_rest_call_else(&mut b, b_done, f_rest, &[dp[1], c9], dp[1], oob, sp)?;
    b.set_region_results(b_done, &[deo])?;
    let (b_step, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c1 = ci(&mut b, b_step, 1)?;
    let nm1 = pr(&mut b, b_step, PrimOp::Sub, &[dp[0], c1], bi)?;
    let tail_o = b
        .emit_apply(b_step, Direct(f_drv), &[nm1, dp[1], dp[2]], &unk, sp)?
        .1[0];
    b.set_region_results(b_step, &[tail_o])?;
    let dg = b.emit_gamma(rd, le0, &[], &[b_step, b_done], &unk, sp)?.1[0];
    b.set_region_results(rd, &[dg])?;

    let (atoms, zir) = (AtomTable::from_interner(&mut intern), b.finish());
    let (rc, fuel) = (
        plan_module_rc(&zir)?,
        FuelLimits::new().with_limit(f_rest, 4).with_limit(f_drv, 4),
    );
    let wz = widen_zir_for_fuel(&zir, &fuel, atoms.fuel_exhausted);
    let opt = analyze_module_opts(&wz, &rc, true);
    let isa = host_isa_pic(OptLevel::Fast)?;
    let mut obj = ObjectModule::new(ObjectBuilder::new(isa, "ef", default_libcall_names())?);
    let (rt, ad) = (
        declare_rt_symbols(&mut obj)?,
        define_atoms_rodata(&mut obj, atoms)?,
    );
    let opts = LowerOpts {
        atoms_data: Some(ad),
        names: Some(&intern),
        record_debug: true,
        fuel_limits: Some(&fuel),
        ..LowerOpts::default()
    };
    let (lm, _, _) = lower_module_inner(&wz, &rc, &opt, &mut obj, rt, atoms, opts)?;
    assert!(!lm.debug_funcs.is_empty());
    let jcfg = JitConfig {
        opt_level: OptLevel::Fast,
        atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile_with_fuel(&zir, &rc, jcfg, &fuel)?;
    let mut ctx = RtContext::new(4096);
    let arr = ctx.heap.alloc_array_owned(&[&OwnedWord::int(7)])?;
    for n in [10, 2] {
        let r = jit.call_func_owned(f_drv, &mut ctx, &[&OwnedWord::int(n), &arr, &arr])?;
        assert_eq!(r.as_ref(&ctx.heap)?.as_atom(), Some(atoms.fuel_exhausted));
        ctx.heap.release(r).map_err(|e| e.error)?;
    }
    ctx.heap.release(arr).map_err(|e| e.error)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

//! Direct ZIR & Cranelift CLIF tests for `match_plan` range expansion,
//! `@cryptosafe` switch guards, and `.rodata` constant LUT lowering
//! (`Scalar8`, `BoxedWord16`, deduplicated `Utf8Str`, and hybrid fallbacks).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, analyze_module_opts, analyze_module_switch_plans,
    dump_module_clif,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ModuleRcPlan,
    ParBoolOp, ParForkPlan, ParamSpec, PrimOp, RcOp, RegionId, RegionKind, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ValueId, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
const LUT_LOAD: &str = "load.i64 notrap aligned readonly";

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn emit_eq_branch(
    b: &mut ModuleBuilder,
    cur: RegionId,
    scrut: ValueId,
    k: i64,
    sp: Span,
) -> Result<(ValueId, RegionId, RegionId), Box<dyn Error>> {
    let (_, ck) = b.emit_const(cur, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
    let (_, eq) = b.emit_prim(
        cur,
        PrimOp::Eq,
        &[scrut, ck],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (tr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (er, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    Ok((eq, er, tr))
}

fn close_gamma_chain(
    b: &mut ModuleBuilder,
    mut pending: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    mut vals: Vec<ValueId>,
    out_facts: &[EdgeFact],
    sp: Span,
) -> Result<Vec<ValueId>, Box<dyn Error>> {
    while let Some((owner, pred, er, tr)) = pending.pop() {
        b.set_region_results(er, &vals)?;
        vals = b.emit_gamma(owner, pred, &[], &[er, tr], out_facts, sp)?.1;
    }
    Ok(vals)
}

fn build_const_int_switch(
    keys: &[i64],
    arm_vals: &[ConstVal],
    def_val: ConstVal,
    scrut_fact: EdgeFact,
    out_fact: EdgeFact,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, params) = b.begin_function(
        interner.intern("lut_fn"),
        &[ParamSpec::new(scrut_fact)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (mut cur, mut pending) = (root, Vec::with_capacity(keys.len()));
    for (&k, cv) in keys.iter().zip(arm_vals.iter()) {
        let (pred, er, tr) = emit_eq_branch(&mut b, cur, params[0], k, sp)?;
        let (_, rv) = b.emit_const(tr, cv.clone(), out_fact.clone(), sp)?;
        b.set_region_results(tr, &[rv])?;
        pending.push((cur, pred, er, tr));
        cur = er;
    }
    let (_, dv) = b.emit_const(cur, def_val, out_fact.clone(), sp)?;
    let outs = close_gamma_chain(
        &mut b,
        pending,
        vec![dv],
        std::slice::from_ref(&out_fact),
        sp,
    )?;
    b.set_region_results(root, &outs)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn dump_clif(m: &ZirModule, rc: &ModuleRcPlan) -> Result<String, Box<dyn Error>> {
    Ok(dump_module_clif(
        m,
        rc,
        AtomTable::default(),
        OptLevel::Speed,
        true,
    )?)
}

fn eval_owned(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    rt: &mut RtContext,
    arg: &OwnedWord,
) -> Result<OwnedWord, Box<dyn Error>> {
    let jit = JitModule::compile(m, rc, JitConfig::default())?;
    let fid = m.entry.ok_or("missing entry")?;
    Ok(jit.call_func_owned(fid, rt, &[arg])?)
}

#[test]
fn scalar_luts_cover_bool_atom_f32_f64_nan_and_mixed_boxed_word16() -> TestRes {
    let (mut rt, keys, sf) = (RtContext::default(), [0, 1, 2, 3], bounded_int(-100, 100));
    let (b, f32c) = (ConstVal::Bool, |v| ConstVal::F32(CanonF32::new(v)));
    let (mb, rcb) = build_const_int_switch(
        &keys,
        &[b(true), b(false), b(true), b(true)],
        b(false),
        sf.clone(),
        EdgeFact::typed(ZirType::Bool),
    )?;
    let clif_b = dump_clif(&mb, &rcb)?;
    assert!(clif_b.contains(LUT_LOAD) && !clif_b.contains("br_table"));
    for (k, want) in [(0, true), (1, false), (9, false)] {
        let out = eval_owned(&mb, &rcb, &mut rt, &OwnedWord::int(k))?;
        assert_eq!(out.as_ref(&rt.heap)?.as_bool(), Some(want));
    }
    let (mf32, rcf32) = build_const_int_switch(
        &keys,
        &[f32c(1.5), f32c(-0.0), f32c(f32::NAN), f32c(4.25)],
        f32c(0.0),
        sf,
        EdgeFact::typed(ZirType::F32),
    )?;
    let clif_f32 = dump_clif(&mf32, &rcf32)?;
    assert!(clif_f32.contains(LUT_LOAD) && !clif_f32.contains("br_table"));
    assert_eq!(
        eval_owned(&mf32, &rcf32, &mut rt, &OwnedWord::int(0))?
            .as_ref(&rt.heap)?
            .as_f64(),
        Some(1.5)
    );
    assert!(
        eval_owned(&mf32, &rcf32, &mut rt, &OwnedWord::int(2))?
            .as_ref(&rt.heap)?
            .as_f64()
            .is_some_and(f64::is_nan)
    );
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scalar_f64_lut_preserves_neg_zero_and_nan() -> TestRes {
    let mut rt = RtContext::default();
    let f = |v: f64| ConstVal::F64(CanonF64::new(v));
    let (mf64, rcf64) = build_const_int_switch(
        &[0, 1, 2, 3],
        &[f(-0.0), f(2.5), f(f64::NAN), f(9.75)],
        f(-1.0),
        bounded_int(-100, 100),
        EdgeFact::typed(ZirType::F64),
    )?;
    let clif_f64 = dump_clif(&mf64, &rcf64)?;
    assert!(clif_f64.contains(LUT_LOAD) && !clif_f64.contains("br_table"));
    let neg_zero = eval_owned(&mf64, &rcf64, &mut rt, &OwnedWord::int(0))?;
    assert_eq!(
        neg_zero.as_ref(&rt.heap)?.as_f64().map(f64::to_bits),
        Some((-0.0_f64).to_bits())
    );
    Ok(())
}

#[test]
fn mixed_boxed_word16_lut_and_non_int_scrutinee_default() -> TestRes {
    let mut rt = RtContext::default();
    let (mmix, rcmix) = build_const_int_switch(
        &[10, 11, 12, 13, 14],
        &[
            ConstVal::Int(Int::from(77)),
            ConstVal::Bool(true),
            ConstVal::Atom(SymId(42)),
            ConstVal::F32(CanonF32::new(3.5)),
            ConstVal::F64(CanonF64::new(8.25)),
        ],
        ConstVal::Unit,
        EdgeFact::unknown(),
        EdgeFact::unknown(),
    )?;
    let clif_mix = dump_clif(&mmix, &rcmix)?;
    assert!(clif_mix.matches(LUT_LOAD).count() >= 2 && !clif_mix.contains("br_table"));
    let jit_mix = JitModule::compile(&mmix, &rcmix, JitConfig::default())?;
    let fid = mmix.entry.ok_or("entry")?;
    let call = |rt: &mut RtContext, a: &OwnedWord| jit_mix.call_func_owned(fid, rt, &[a]);
    assert_eq!(
        call(&mut rt, &OwnedWord::int(10))?
            .as_ref(&rt.heap)?
            .as_int(),
        Some(77)
    );
    assert_eq!(
        call(&mut rt, &OwnedWord::int(11))?
            .as_ref(&rt.heap)?
            .as_bool(),
        Some(true)
    );
    assert_eq!(
        call(&mut rt, &OwnedWord::int(12))?
            .as_ref(&rt.heap)?
            .as_atom(),
        Some(42)
    );
    assert_eq!(
        call(&mut rt, &OwnedWord::int(13))?
            .as_ref(&rt.heap)?
            .as_f64(),
        Some(3.5)
    );
    assert_eq!(
        call(&mut rt, &OwnedWord::int(14))?
            .as_ref(&rt.heap)?
            .as_f64(),
        Some(8.25)
    );
    assert!(
        call(&mut rt, &OwnedWord::int(99))?
            .as_ref(&rt.heap)?
            .is_unit()
    );
    let non_int = rt.heap.alloc_rope_str_owned("bad")?;
    assert!(call(&mut rt, &non_int)?.as_ref(&rt.heap)?.is_unit());
    rt.heap.release(non_int)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn utf8_str_empty_and_dedup_lut_plus_const_fold_and_fallbacks() -> TestRes {
    let mut rt = RtContext::default();
    let sf = bounded_int(-10, 100);

    let emp = || ConstVal::Str(String::new());
    let (me, rce) = build_const_int_switch(
        &[0, 1, 2, 0],
        &[emp(), emp(), emp(), emp()],
        emp(),
        sf.clone(),
        EdgeFact::typed(ZirType::Str),
    )?;
    let clif_e = dump_clif(&me, &rce)?;
    assert!(clif_e.contains(LUT_LOAD) && !clif_e.contains("br_table"));
    let out_e = eval_owned(&me, &rce, &mut rt, &OwnedWord::int(1))?;
    assert_eq!(rt.heap.inspect_rope_to_string(out_e.as_ref(&rt.heap)?)?, "");
    rt.heap.release(out_e)?;

    let (r, by, st, iv) = (
        |n: i64| ConstVal::Rat(Rat::from_int(Int::from(n))),
        |v: u8| ConstVal::Bytes(vec![v]),
        |t: &str| ConstVal::Str(t.to_owned()),
        |n: i64| ConstVal::Int(Int::from(n)),
    );
    for (vals, def) in [
        (vec![by(1), by(2), by(3)], by(0)),
        (vec![r(1), r(2), r(3)], r(0)),
        (vec![st("a"), iv(2), st("c")], iv(0)),
        (vec![iv(2), st("a"), st("c")], st("d")),
    ] {
        let (mf, rcf) =
            build_const_int_switch(&[0, 1, 2], &vals, def, sf.clone(), EdgeFact::unknown())?;
        let clif_f = dump_clif(&mf, &rcf)?;
        assert!(clif_f.contains("br_table") && !clif_f.contains(LUT_LOAD));
    }

    Ok(())
}

fn build_folded_arm_switch(
    op: PrimOp,
    a: ConstVal,
    b: ConstVal,
    def: ConstVal,
    fact: EdgeFact,
) -> Result<(ZirModule, ModuleRcPlan, String), Box<dyn Error>> {
    let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
    let sp = Span::synthetic();
    let (fid, root, ps) = mb.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(bounded_int(-10, 100))],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (mut cur, mut pending) = (root, Vec::new());
    for k in 0..4_i64 {
        let (eq, er, tr) = emit_eq_branch(&mut mb, cur, ps[0], k, sp)?;
        let (_, va) = mb.emit_const(tr, a.clone(), fact.clone(), sp)?;
        let (_, vb) = mb.emit_const(tr, b.clone(), fact.clone(), sp)?;
        let (_, rv) = mb.emit_prim(tr, op, &[va, vb], fact.clone(), sp)?;
        mb.set_region_results(tr, &[rv])?;
        pending.push((cur, eq, er, tr));
        cur = er;
    }
    let (_, dv) = mb.emit_const(cur, def, fact.clone(), sp)?;
    let outs = close_gamma_chain(&mut mb, pending, vec![dv], std::slice::from_ref(&fact), sp)?;
    mb.set_region_results(root, &outs)?;
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let clif = dump_clif(&zir, &rc)?;
    Ok((zir, rc, clif))
}

#[test]
fn lut_const_fold_all_scalars_and_unit_mixed() -> TestRes {
    let (iv, f32c, f64c) = (
        |n: i64| ConstVal::Int(Int::from(n)),
        |v| ConstVal::F32(CanonF32::new(v)),
        |v| ConstVal::F64(CanonF64::new(v)),
    );
    let (m_i, rc_i, clif_i) =
        build_folded_arm_switch(PrimOp::Add, iv(3), iv(10), iv(-1), bounded_int(-10, 100))?;
    assert!(clif_i.contains(LUT_LOAD) && !clif_i.contains("br_table"));
    let mut rt = RtContext::default();
    let out = eval_owned(&m_i, &rc_i, &mut rt, &OwnedWord::int(2))?;
    assert_eq!(out.as_ref(&rt.heap)?.as_int(), Some(13));
    let (_, _, clif_b) = build_folded_arm_switch(
        PrimOp::And,
        ConstVal::Bool(true),
        ConstVal::Bool(false),
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
    )?;
    let (_, _, clif_f32) = build_folded_arm_switch(
        PrimOp::Add,
        f32c(1.5),
        f32c(2.0),
        f32c(0.0),
        EdgeFact::typed(ZirType::F32),
    )?;
    let (_, _, clif_f64) = build_folded_arm_switch(
        PrimOp::Add,
        f64c(1.5),
        f64c(2.5),
        f64c(0.0),
        EdgeFact::typed(ZirType::F64),
    )?;
    assert!(
        clif_b.contains(LUT_LOAD) && clif_f32.contains(LUT_LOAD) && clif_f64.contains("br_table")
    );
    let (m_u, rc_u) = build_const_int_switch(
        &[0, 1, 2, 3],
        &[ConstVal::Unit, iv(7), ConstVal::Unit, ConstVal::Bool(true)],
        ConstVal::Unit,
        bounded_int(-5, 10),
        EdgeFact::unknown(),
    )?;
    let clif_u = dump_clif(&m_u, &rc_u)?;
    assert!(clif_u.contains(LUT_LOAD) && !clif_u.contains("br_table"));
    Ok(())
}

fn emit_cmp(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    scrut: ValueId,
    k: i64,
    const_on_lhs: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let (_, ck) = b.emit_const(r, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
    let args = if const_on_lhs {
        [ck, scrut]
    } else {
        [scrut, ck]
    };
    Ok(
        b.emit_prim(r, op, &args, EdgeFact::typed(ZirType::Bool), sp)?
            .1,
    )
}

#[test]
fn range_predicates_all_orientations_reject_empty_wide_and_mismatched() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let sf = bounded_int(-1000, 1000);
    let bf = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(
        interner.intern("rng_ori"),
        &[ParamSpec::new(sf.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    // Arm 0: (10 <= x) && (x < 15) => 10..=14 (const on LHS for lo, Lt on RHS for hi)
    let lo0 = emit_cmp(&mut b, root, PrimOp::Le, ps[0], 10, true)?;
    let hi0 = emit_cmp(&mut b, root, PrimOp::Lt, ps[0], 15, false)?;
    let (_, p0) = b.emit_prim(root, PrimOp::And, &[hi0, lo0], bf.clone(), sp)?;
    let (t0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (e0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r0) = b.emit_const(t0, ConstVal::Int(Int::from(100)), sf.clone(), sp)?;
    b.set_region_results(t0, &[r0])?;
    // Arm 1: (x > 19) && (25 >= x) => 20..=25 (Gt on RHS, Ge with const on LHS)
    let lo1 = emit_cmp(&mut b, e0, PrimOp::Gt, ps[0], 19, false)?;
    let hi1 = emit_cmp(&mut b, e0, PrimOp::Ge, ps[0], 25, true)?;
    let (_, p1) = b.emit_prim(e0, PrimOp::And, &[lo1, hi1], bf.clone(), sp)?;
    let (t1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (e1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r1) = b.emit_const(t1, ConstVal::Int(Int::from(200)), sf.clone(), sp)?;
    b.set_region_results(t1, &[r1])?;
    // Arm 2: (29 < x) && (35 > x) => 30..=34 (Lt with const on LHS, Gt with const on LHS)
    let lo2 = emit_cmp(&mut b, e1, PrimOp::Lt, ps[0], 29, true)?;
    let hi2 = emit_cmp(&mut b, e1, PrimOp::Gt, ps[0], 35, true)?;
    let (_, p2) = b.emit_prim(e1, PrimOp::And, &[lo2, hi2], bf, sp)?;
    let (t2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (e2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r2) = b.emit_const(t2, ConstVal::Int(Int::from(300)), sf.clone(), sp)?;
    b.set_region_results(t2, &[r2])?;
    let (_, dv) = b.emit_const(e2, ConstVal::Int(Int::from(-1)), sf.clone(), sp)?;
    let outs = close_gamma_chain(
        &mut b,
        vec![(root, p0, e0, t0), (e0, p1, e1, t1), (e1, p2, e2, t2)],
        vec![dv],
        std::slice::from_ref(&sf),
        sp,
    )?;
    b.set_region_results(root, &outs)?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let plans = analyze_module_switch_plans(&m, &rc, &analyze_module_opts(&m, &rc, true));
    assert_eq!(
        (plans.len(), plans[0].arm_count, plans[0].key_count),
        (1, 3, 16)
    );
    let clif = dump_clif(&m, &rc)?;
    assert!(clif.contains(LUT_LOAD) && !clif.contains("br_table"));
    let (mut rt, jit) = (
        RtContext::default(),
        JitModule::compile(&m, &rc, JitConfig::default())?,
    );
    let checks = [
        (9, -1),
        (10, 100),
        (14, 100),
        (15, -1),
        (20, 200),
        (25, 200),
        (30, 300),
        (34, 300),
        (35, -1),
    ];
    for (k, exp) in checks {
        let out = jit.call_func_owned(fid, &mut rt, &[&OwnedWord::int(k)])?;
        assert_eq!(out.as_ref(&rt.heap)?.as_int(), Some(exp));
    }
    Ok(())
}

fn append_4arm_int_switch(
    b: &mut ModuleBuilder,
    root: RegionId,
    scrut: ValueId,
    sf: &EdgeFact,
    scale: i64,
    def_k: i64,
) -> Result<(), Box<dyn Error>> {
    let sp = Span::synthetic();
    let (mut cur, mut pend) = (root, Vec::new());
    for k in 0..4_i64 {
        let (pr, el, th) = emit_eq_branch(b, cur, scrut, k, sp)?;
        let (_, rv) = b.emit_const(th, ConstVal::Int(Int::from(k * scale + 5)), sf.clone(), sp)?;
        b.set_region_results(th, &[rv])?;
        pend.push((cur, pr, el, th));
        cur = el;
    }
    let (_, dv) = b.emit_const(cur, ConstVal::Int(Int::from(def_k)), sf.clone(), sp)?;
    let outs = close_gamma_chain(b, pend, vec![dv], std::slice::from_ref(sf), sp)?;
    b.set_region_results(root, &outs)?;
    Ok(())
}

fn emit_full_scan_par_bool(
    b: &mut ModuleBuilder,
    r: RegionId,
    sp: Span,
) -> Result<(), Box<dyn Error>> {
    let bf = EdgeFact::typed(ZirType::Bool);
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t0) = b.emit_const(pb0, ConstVal::Bool(true), bf.clone(), sp)?;
    b.set_region_results(pb0, &[t0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t1) = b.emit_const(pb1, ConstVal::Bool(true), bf.clone(), sp)?;
    b.set_region_results(pb1, &[t1])?;
    let _ = b.emit_par_bool(r, ParBoolOp::And, true, &[], &[pb0, pb1], bf, sp)?;
    Ok(())
}

#[test]
fn par_bool_full_scan_refuses_lut_while_sibling_function_gets_lut() -> TestRes {
    let (sp, sf) = (Span::synthetic(), bounded_int(-100, 100));
    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (f_cs, r_cs, p_cs) = b.begin_function(
        interner.intern("cs_fn"),
        &[ParamSpec::new(sf.clone())],
        true,
        sp,
    )?;
    b.set_entry(f_cs);
    emit_full_scan_par_bool(&mut b, r_cs, sp)?;
    append_4arm_int_switch(&mut b, r_cs, p_cs[0], &sf, 10, -1)?;
    let (_, r_pub, p_pub) = b.begin_function(
        interner.intern("pub_fn"),
        &[ParamSpec::new(sf.clone())],
        true,
        sp,
    )?;
    append_4arm_int_switch(&mut b, r_pub, p_pub[0], &sf, 1, -2)?;
    let m1 = b.finish();
    let rc1 = plan_module_rc(&m1)?;
    let opt1 = analyze_module_opts(&m1, &rc1, true);
    assert_eq!(analyze_module_switch_plans(&m1, &rc1, &opt1).len(), 1);
    let clif1 = dump_clif(&m1, &rc1)?;
    let parts: Vec<&str> = clif1.split("; zed_fn_").collect();
    assert!(parts.len() >= 3 && !parts[1].contains(LUT_LOAD) && !parts[1].contains("br_table"));
    assert!(parts[2].contains(LUT_LOAD) && !parts[2].contains("br_table"));
    Ok(())
}

#[test]
fn par_fork_and_theta_cryptosafe_plans_refuse_lut_and_br_table() -> TestRes {
    let (sp, sf) = (Span::synthetic(), bounded_int(-100, 100));
    let vals: Vec<ConstVal> = (1..=4).map(|i| ConstVal::Int(Int::from(i))).collect();
    let (mut m2, rc2) = build_const_int_switch(
        &[0, 1, 2, 3],
        &vals,
        ConstVal::Int(Int::from(0)),
        sf.clone(),
        sf.clone(),
    )?;
    let body = m2.funcs.get(m2.entry.ok_or("e")?).ok_or("f")?.body;
    m2.par_fork_plans.push(ParForkPlan {
        node: m2.regions.get(body).ok_or("r")?.nodes[0],
        branch_quanta: vec![],
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    });
    assert_eq!(
        analyze_module_switch_plans(&m2, &rc2, &analyze_module_opts(&m2, &rc2, true)).len(),
        1
    );
    m2.par_fork_plans[0].cryptosafe = true;
    assert!(
        analyze_module_switch_plans(&m2, &rc2, &analyze_module_opts(&m2, &rc2, true)).is_empty()
    );

    let (mut m3, rc3) = build_const_int_switch(
        &[0, 1, 2, 3],
        &vals,
        ConstVal::Int(Int::from(0)),
        sf.clone(),
        sf,
    )?;
    let interner = Interner::new();
    let split = ThetaKeyOnlySplit {
        enabled: false,
        key_only_slots: vec![],
        cryptosafe_padded_bound: Some(8),
    };
    m3.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(8),
        None,
        split,
        false,
        None,
        sp,
        &interner,
    ));
    assert!(
        analyze_module_switch_plans(&m3, &rc3, &analyze_module_opts(&m3, &rc3, true)).is_empty()
    );
    Ok(())
}

#[test]
fn lut_non_lut_edge_shapes_fall_back_to_br_table() -> TestRes {
    let (sp, sf) = (Span::synthetic(), bounded_int(-10, 10));
    for mode in 0..4_u8 {
        let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
        let (fid, root, ps) = mb.begin_function(
            interner.intern("e"),
            &[ParamSpec::new(sf.clone())],
            true,
            sp,
        )?;
        mb.set_entry(fid);
        let (_, oc) = mb.emit_const(root, ConstVal::Int(Int::from(5)), bounded_int(5, 5), sp)?;
        let (_, oadd) = mb.emit_prim(root, PrimOp::Add, &[ps[0], oc], sf.clone(), sp)?;
        let (mut cur, mut pending) = (root, Vec::new());
        let out_facts = match mode {
            0 => vec![sf.clone(), sf.clone()],
            3 => vec![],
            _ => vec![sf.clone()],
        };
        for k in 0..4_i64 {
            let (eq, er, tr) = emit_eq_branch(&mut mb, cur, ps[0], k, sp)?;
            let res: Vec<ValueId> = match mode {
                0 => vec![
                    mb.emit_const(tr, ConstVal::Int(Int::from(k)), sf.clone(), sp)?
                        .1,
                    mb.emit_const(tr, ConstVal::Int(Int::from(k + 1)), sf.clone(), sp)?
                        .1,
                ],
                1 if k == 0 => vec![ps[0]],
                2 if k == 0 => vec![oadd],
                3 => vec![],
                _ => vec![
                    mb.emit_const(tr, ConstVal::Int(Int::from(k)), sf.clone(), sp)?
                        .1,
                ],
            };
            mb.set_region_results(tr, &res)?;
            pending.push((cur, eq, er, tr));
            cur = er;
        }
        let d0: Vec<ValueId> = (0..out_facts.len())
            .map(|_| {
                mb.emit_const(cur, ConstVal::Int(Int::from(0)), sf.clone(), sp)
                    .map(|x| x.1)
            })
            .collect::<Result<_, _>>()?;
        let outs = close_gamma_chain(&mut mb, pending, d0, &out_facts, sp)?;
        let final_r = if mode == 3 {
            vec![
                mb.emit_const(root, ConstVal::Int(Int::from(0)), sf.clone(), sp)?
                    .1,
            ]
        } else {
            outs
        };
        mb.set_region_results(root, &final_r)?;
        let zir = mb.finish();
        let rc = plan_module_rc(&zir)?;
        let clif = dump_clif(&zir, &rc)?;
        assert!(
            clif.contains("br_table") && !clif.contains(LUT_LOAD),
            "mode={mode}"
        );
    }
    Ok(())
}

#[test]
fn lut_uniform_outer_rc_emits_and_nonuniform_or_local_rc_falls_back() -> TestRes {
    let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
    let (sp, sf, strf) = (
        Span::synthetic(),
        bounded_int(-10, 10),
        EdgeFact::typed(ZirType::Str),
    );
    let (fid, root, ps) = mb.begin_function(
        interner.intern("rc_lut"),
        &[
            ParamSpec::new(sf.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
        ],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (mut cur, mut pending, mut leaves) = (root, Vec::new(), Vec::new());
    for k in 0..4_i64 {
        let (eq, er, tr) = emit_eq_branch(&mut mb, cur, ps[0], k, sp)?;
        let _ = mb.emit_prim(tr, PrimOp::BytesLen, &[ps[1]], sf.clone(), sp)?;
        let (_, cv) = mb.emit_const(tr, ConstVal::Str(format!("v{k}")), strf.clone(), sp)?;
        mb.set_region_results(tr, &[cv])?;
        leaves.push(tr);
        pending.push((cur, eq, er, tr));
        cur = er;
    }
    let def_rid = cur;
    let _ = mb.emit_prim(cur, PrimOp::BytesLen, &[ps[1]], sf, sp)?;
    let (_, dv) = mb.emit_const(cur, ConstVal::Str("vd".to_owned()), strf.clone(), sp)?;
    let outs = close_gamma_chain(&mut mb, pending, vec![dv], std::slice::from_ref(&strf), sp)?;
    mb.set_region_results(root, &outs)?;
    let zir = mb.finish();
    let base_rc = plan_module_rc(&zir)?;

    let mut rc_uni = base_rc.clone();
    for &rid in leaves.iter().chain(std::iter::once(&def_rid)) {
        if let Some(rp) = rc_uni.regions.get_mut(rid) {
            rp.entry_ops.push(RcOp::Dup(ps[1]));
            rp.exit_ops.push(RcOp::Drop(ps[1]));
        }
    }
    assert!(dump_clif(&zir, &rc_uni)?.contains(LUT_LOAD));
    let jit = JitModule::compile(&zir, &rc_uni, JitConfig::default())?;
    let mut rt = RtContext::default();
    let b_arg = rt.heap.alloc_bytes_owned(b"outer-rc")?;
    let res = jit.call_func_owned(fid, &mut rt, &[&OwnedWord::int(2), &b_arg])?;
    assert_eq!(rt.heap.inspect_rope_to_string(res.as_ref(&rt.heap)?)?, "v2");
    rt.heap.release(res)?;
    rt.heap.release(b_arg)?;
    assert_eq!(rt.heap.live_objects(), 0);

    let (mut rc_non, mut rc_loc) = (base_rc.clone(), base_rc);
    if let Some(rp) = rc_non.regions.get_mut(leaves[0]) {
        rp.entry_ops.push(RcOp::Dup(ps[1]));
        rp.exit_ops.push(RcOp::Drop(ps[1]));
    }
    let local_res = zir.regions.get(leaves[0]).ok_or("r")?.results[0];
    if let Some(rp) = rc_loc.regions.get_mut(leaves[0]) {
        rp.exit_ops
            .extend([RcOp::Dup(local_res), RcOp::Drop(local_res)]);
    }
    assert!(dump_clif(&zir, &rc_non)?.contains("br_table"));
    assert!(dump_clif(&zir, &rc_loc)?.contains("br_table"));
    Ok(())
}

#[test]
fn range_negative_predicates_are_rejected() -> TestRes {
    let (sp, sf, bf) = (
        Span::synthetic(),
        bounded_int(-100, 100),
        EdgeFact::typed(ZirType::Bool),
    );
    for kind in 0..13_u8 {
        let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
        let (fid, root, ps) = mb.begin_function(
            interner.intern("bad"),
            &[
                ParamSpec::new(sf.clone()),
                ParamSpec::new(sf.clone()),
                ParamSpec::new(bf.clone()),
            ],
            true,
            sp,
        )?;
        mb.set_entry(fid);
        let (_, c0) = mb.emit_const(root, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
        let (_, c5) = mb.emit_const(root, ConstVal::Int(Int::from(5)), bounded_int(5, 5), sp)?;
        let (_, rhs_ok) = mb.emit_prim(root, PrimOp::Le, &[ps[0], c5], bf.clone(), sp)?;
        let lhs = match kind {
            0 => mb.emit_const(root, ConstVal::Bool(true), bf.clone(), sp)?.1,
            1 => mb.emit_prim(root, PrimOp::Not, &[ps[2]], bf.clone(), sp)?.1,
            2 => {
                mb.emit_prim(root, PrimOp::Add, &[ps[0], c0], sf.clone(), sp)?
                    .1
            }
            3 => {
                mb.emit_prim(root, PrimOp::Add, &[c0, ps[0]], sf.clone(), sp)?
                    .1
            }
            4 => {
                mb.emit_prim(root, PrimOp::Ge, &[ps[0], ps[1]], bf.clone(), sp)?
                    .1
            }
            5 => {
                mb.emit_prim(root, PrimOp::Ge, &[ps[1], c0], bf.clone(), sp)?
                    .1
            }
            7 => emit_cmp(&mut mb, root, PrimOp::Gt, ps[0], i64::MAX, false)?,
            8 => emit_cmp(&mut mb, root, PrimOp::Lt, ps[0], i64::MIN, false)?,
            9 => emit_cmp(&mut mb, root, PrimOp::Lt, ps[0], i64::MAX, true)?,
            10 => emit_cmp(&mut mb, root, PrimOp::Gt, ps[0], i64::MIN, true)?,
            11 => emit_cmp(&mut mb, root, PrimOp::Ge, ps[0], 20, false)?,
            _ => {
                mb.emit_prim(root, PrimOp::Ge, &[ps[0], c0], bf.clone(), sp)?
                    .1
            }
        };
        let rhs = match kind {
            6 => {
                mb.emit_prim(root, PrimOp::Ge, &[ps[0], c5], bf.clone(), sp)?
                    .1
            }
            11 => emit_cmp(&mut mb, root, PrimOp::Le, ps[0], 10, false)?,
            12 => emit_cmp(&mut mb, root, PrimOp::Le, ps[0], 300, false)?,
            _ => rhs_ok,
        };
        let (_, pred) = mb.emit_prim(root, PrimOp::And, &[lhs, rhs], bf.clone(), sp)?;
        let (tr, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (er, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = mb.emit_const(tr, ConstVal::Int(Int::from(1)), sf.clone(), sp)?;
        let (_, v0) = mb.emit_const(er, ConstVal::Int(Int::from(0)), sf.clone(), sp)?;
        mb.set_region_results(tr, &[v1])?;
        mb.set_region_results(er, &[v0])?;
        let (_, outs) = mb.emit_gamma(root, pred, &[], &[er, tr], std::slice::from_ref(&sf), sp)?;
        mb.set_region_results(root, &outs)?;
        let zir = mb.finish();
        let rc = plan_module_rc(&zir)?;
        assert!(
            analyze_module_switch_plans(&zir, &rc, &analyze_module_opts(&zir, &rc, true))
                .is_empty(),
            "kind={kind}"
        );
    }
    Ok(())
}

#[test]
fn range_4096_expanded_key_cap_truncates_cleanly() -> TestRes {
    let (sp, sf, bf) = (
        Span::synthetic(),
        bounded_int(-100, 100),
        EdgeFact::typed(ZirType::Bool),
    );
    let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
    let (fid, root, ps) = mb.begin_function(
        interner.intern("cap"),
        &[ParamSpec::new(bounded_int(0, 5000))],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (mut cur, mut pending) = (root, Vec::new());
    for i in 0..17_i64 {
        let ge = emit_cmp(&mut mb, cur, PrimOp::Ge, ps[0], i * 256, false)?;
        let le = emit_cmp(&mut mb, cur, PrimOp::Le, ps[0], i * 256 + 255, false)?;
        let (_, p0) = mb.emit_prim(cur, PrimOp::And, &[ge, le], bf.clone(), sp)?;
        let pred = if i == 0 {
            mb.emit_prim(cur, PrimOp::Or, &[p0, p0], bf.clone(), sp)?.1
        } else {
            p0
        };
        let (tr, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (er, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rv) = mb.emit_const(tr, ConstVal::Int(Int::from(i)), sf.clone(), sp)?;
        mb.set_region_results(tr, &[rv])?;
        pending.push((cur, pred, er, tr));
        cur = er;
    }
    let (_, dv) = mb.emit_const(cur, ConstVal::Int(Int::from(-1)), sf.clone(), sp)?;
    let outs = close_gamma_chain(&mut mb, pending, vec![dv], std::slice::from_ref(&sf), sp)?;
    mb.set_region_results(root, &outs)?;
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let plans = analyze_module_switch_plans(&zir, &rc, &analyze_module_opts(&zir, &rc, true));
    assert_eq!(plans.len(), 1);
    assert_eq!((plans[0].arm_count, plans[0].key_count), (16, 4096));
    Ok(())
}

#[test]
fn cryptosafe_nested_in_theta_and_else_handle_refuses_lut() -> TestRes {
    let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
    let (sp, sf, bf) = (
        Span::synthetic(),
        bounded_int(-10, 10),
        EdgeFact::typed(ZirType::Bool),
    );
    let (fid, root, ps) = mb.begin_function(
        interner.intern("cs"),
        &[ParamSpec::new(sf.clone())],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(sf.clone())])?;
    let (_, done) = mb.emit_const(tb, ConstVal::Bool(false), bf, sp)?;
    mb.set_region_results(tb, &[done, tps[0]])?;
    let _ = mb.emit_theta(root, tb, &[ps[0]], std::slice::from_ref(&sf), sp)?;
    let mk =
        |mb: &mut ModuleBuilder, rk, ps: &[ParamSpec], n| -> Result<RegionId, Box<dyn Error>> {
            let (r, _) = mb.create_region(rk, ps)?;
            let (_, v) = mb.emit_const(r, ConstVal::Int(Int::from(n)), sf.clone(), sp)?;
            mb.set_region_results(r, &[v])?;
            Ok(r)
        };
    let eh_p = [ParamSpec::new(EdgeFact::unknown())];
    let (eb, eh, eb2) = (
        mk(&mut mb, RegionKind::ElseBody, &[], 0)?,
        mk(&mut mb, RegionKind::ElseHandler, &eh_p, 1)?,
        mk(&mut mb, RegionKind::ElseBody, &[], 0)?,
    );
    let (ed, _) = mb.create_region(RegionKind::ElseHandler, &eh_p)?;
    emit_full_scan_par_bool(&mut mb, ed, sp)?;
    let (_, ed_v) = mb.emit_const(ed, ConstVal::Int(Int::from(2)), sf.clone(), sp)?;
    mb.set_region_results(ed, &[ed_v])?;
    let arm = ElseArm {
        atom: interner.intern("err"),
        handler: eh,
    };
    let _ = mb.emit_else_handle(
        root,
        eb,
        &[arm],
        Some(ed),
        &[],
        std::slice::from_ref(&sf),
        sp,
    )?;
    let _ = mb.emit_else_handle(root, eb2, &[], None, &[], std::slice::from_ref(&sf), sp)?;
    append_4arm_int_switch(&mut mb, root, ps[0], &sf, 10, -1)?;
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    assert!(
        analyze_module_switch_plans(&zir, &rc, &analyze_module_opts(&zir, &rc, true)).is_empty()
    );
    Ok(())
}

#[test]
fn range_rejects_unknown_boxed_and_accepts_typed_int_bigint() -> TestRes {
    let (sp, of, bf) = (
        Span::synthetic(),
        EdgeFact::unknown(),
        EdgeFact::typed(ZirType::Bool),
    );
    let build = |scrut_fact: EdgeFact| -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
        let (mut interner, mut mb) = (Interner::new(), ModuleBuilder::new());
        let (fid, root, ps) = mb.begin_function(
            interner.intern("rg"),
            &[ParamSpec::new(scrut_fact)],
            true,
            sp,
        )?;
        mb.set_entry(fid);
        let (mut cur, mut pend) = (root, Vec::new());
        for (lo, hi, out) in [(0, 3, 10), (4, 7, 20)] {
            let ge = emit_cmp(&mut mb, cur, PrimOp::Ge, ps[0], lo, false)?;
            let le = emit_cmp(&mut mb, cur, PrimOp::Le, ps[0], hi, false)?;
            let (_, pred) = mb.emit_prim(cur, PrimOp::And, &[ge, le], bf.clone(), sp)?;
            let (tr, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (er, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
            let (_, rv) = mb.emit_const(tr, ConstVal::Int(Int::from(out)), of.clone(), sp)?;
            mb.set_region_results(tr, &[rv])?;
            pend.push((cur, pred, er, tr));
            cur = er;
        }
        let (_, dv) = mb.emit_const(cur, ConstVal::Int(Int::from(-1)), of.clone(), sp)?;
        let outs = close_gamma_chain(&mut mb, pend, vec![dv], std::slice::from_ref(&of), sp)?;
        mb.set_region_results(root, &outs)?;
        let zir = mb.finish();
        let rc = plan_module_rc(&zir)?;
        Ok((zir, rc))
    };
    let (m_unk, rc_unk) = build(EdgeFact::unknown())?;
    assert!(
        analyze_module_switch_plans(&m_unk, &rc_unk, &analyze_module_opts(&m_unk, &rc_unk, true))
            .is_empty()
    );
    let clif_unk = dump_clif(&m_unk, &rc_unk)?;
    assert!(!clif_unk.contains(LUT_LOAD) && !clif_unk.contains("br_table"));
    let mut rt = RtContext::default();
    let bad = rt.heap.alloc_rope_str_owned("bad")?;
    let res = eval_owned(&m_unk, &rc_unk, &mut rt, &bad)?;
    assert_eq!(
        res.as_ref(&rt.heap)?.as_atom(),
        Some(AtomTable::default().type_mismatch)
    );
    rt.heap.release(bad)?;
    assert_eq!(rt.heap.live_objects(), 0);

    let (m_int, rc_int) = build(EdgeFact::typed(ZirType::Int))?;
    let clif_int = dump_clif(&m_int, &rc_int)?;
    assert!(clif_int.contains(LUT_LOAD) && !clif_int.contains("br_table"));
    let big = rt.heap.alloc_bigint_owned(1, &[0, 1])?;
    for (arg, exp) in [
        (&OwnedWord::int(2), 10),
        (&OwnedWord::int(5), 20),
        (&big, -1),
    ] {
        let got = eval_owned(&m_int, &rc_int, &mut rt, arg)?;
        assert_eq!(got.as_ref(&rt.heap)?.as_int(), Some(exp));
    }
    rt.heap.release(big)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

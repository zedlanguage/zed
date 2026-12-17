//! Slice C2 final-10 coverage closure suite I (`#![forbid(unsafe_code)]`):
//! targets `ssa_fast_loop_2d_{plan,inner,skew,skew_step}` and
//! `ssa_fast_loop_stack{,_escape}`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParBoolOp, ParamSpec,
    PrimOp, RegionKind, ValueId, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0_i64),
        Int::from(1_000_000_i64),
    )))
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn ps(ef: &EdgeFact) -> ParamSpec {
    ParamSpec::new(ef.clone())
}

fn cfg_speed(interner: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(interner),
    }
}

/// Builds a 2D skewed row-swapping `Theta` nest with NO external array (`ext_ptr = None`)
/// and extra carried slots (`I64`, `Bool`, `BoxedWord`, `Unit`) so `carried_is_push_elem = false`,
/// hitting every `!ext_ptr` and `unpack_slice` branch in `ssa_fast_loop_2d_skew{,_step}`.
#[test]
fn skew_2d_no_ext_and_multi_carried_slots_plus_f64_carried_push_elem() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_no_ext = it.intern("skew_no_ext");
    let s_f64_push = it.intern("skew_f64_push");

    // 1. `skew_no_ext(n: Int) -> Int`: row-swapping 2D Theta with `ext_ptr = None`
    //    and carried `(acc: I64, flg: Bool, boxw: Unknown)` where `acc` != pushed elem.
    let (r, p) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let _ = b.add_function(s_no_ext, r, true, sp())?;
    let mut init_elems = Vec::new();
    for k in 0..6_i64 {
        let (_, v) = b.emit_const(r, ConstVal::Int(Int::from(k + 1)), int_f(), sp())?;
        init_elems.push(v);
    }
    let (_, init_row) = b.emit_prim(r, PrimOp::ArrayMake, &init_elems, arr_i64_f(), sp())?;
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4_i64)), int_f(), sp())?;
    let (_, t_b) = b.emit_const(r, ConstVal::Bool(true), bool_f(), sp())?;
    let (_, unk_w) = b.emit_const(
        r,
        ConstVal::Int(Int::from(7_i64)),
        EdgeFact::unknown(),
        sp(),
    )?;

    let (ob, op) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ps(&int_f()),
            ps(&arr_i64_f()),
            ps(&int_f()),
            ps(&int_f()),
            ps(&bool_f()),
            ps(&EdgeFact::unknown()),
        ],
    )?;
    let (_, o1) = b.emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, o0) = b.emit_const(ob, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, seed) = b.emit_prim(ob, PrimOp::ArrayMake, &[op[0]], arr_i64_f(), sp())?;

    let (ib, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ps(&int_f()),
            ps(&arr_i64_f()),
            ps(&int_f()),
            ps(&bool_f()),
            ps(&EdgeFact::unknown()),
            ps(&arr_i64_f()),
            ps(&int_f()),
        ],
    )?;
    let (_, k1) = b.emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, jp1) = b.emit_prim(ib, PrimOp::Add, &[ip[0], k1], int_f(), sp())?;
    let (_, rj) = b.emit_prim(ib, PrimOp::ArrayGet, &[ip[5], ip[0]], int_f(), sp())?;
    let (_, rj1) = b.emit_prim(ib, PrimOp::ArrayGet, &[ip[5], jp1], int_f(), sp())?;
    let (_, sum) = b.emit_prim(ib, PrimOp::Add, &[rj, rj1], int_f(), sp())?;
    let (_, acc_next) = b.emit_prim(ib, PrimOp::Add, &[ip[2], k1], int_f(), sp())?;
    let (_, flg_next) = b.emit_prim(ib, PrimOp::Not, &[ip[3]], bool_f(), sp())?;
    let (_, pushed) = b.emit_prim(ib, PrimOp::ArrayPush, &[ip[1], sum], arr_i64_f(), sp())?;
    let (_, icond) = b.emit_prim(ib, PrimOp::Lt, &[jp1, ip[6]], bool_f(), sp())?;
    b.set_region_results(
        ib,
        &[icond, jp1, pushed, acc_next, flg_next, ip[4], ip[5], ip[6]],
    )?;

    let (_, iouts) = b.emit_theta(
        ob,
        ib,
        &[o0, seed, o0, op[4], op[5], op[1], op[3]],
        &[
            int_f(),
            arr_i64_f(),
            int_f(),
            bool_f(),
            EdgeFact::unknown(),
            arr_i64_f(),
            int_f(),
        ],
        sp(),
    )?;
    let (_, ip1) = b.emit_prim(ob, PrimOp::Add, &[op[0], o1], int_f(), sp())?;
    let (_, ocond) = b.emit_prim(ob, PrimOp::Lt, &[ip1, op[2]], bool_f(), sp())?;
    b.set_region_results(ob, &[ocond, ip1, iouts[1], op[2], op[3], op[4], op[5]])?;

    let (_, oouts) = b.emit_theta(
        r,
        ob,
        &[z0, init_row, p[0], c4, t_b, unk_w],
        &[
            int_f(),
            arr_i64_f(),
            int_f(),
            int_f(),
            bool_f(),
            EdgeFact::unknown(),
        ],
        sp(),
    )?;
    let (_, ans) = b.emit_prim(r, PrimOp::ArrayGet, &[oouts[1], c4], int_f(), sp())?;
    b.set_region_results(r, &[ans])?;

    // 2. `skew_f64_push(n: Int) -> F64`: FlatF64 2D skewed loop where single carried
    //    F64 slot equals the pushed element (`carried_is_push_elem = true` with `FlatF64`).
    let (rf, pf) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let _ = b.add_function(s_f64_push, rf, true, sp())?;
    let mut fe = Vec::new();
    for k in 0..6_i64 {
        let (_, v) = b.emit_const(
            rf,
            ConstVal::F64(CanonF64::new((k + 1) as f64)),
            f64_f(),
            sp(),
        )?;
        fe.push(v);
    }
    let (_, frow0) = b.emit_prim(rf, PrimOp::ArrayMake, &fe, arr_f64_f(), sp())?;
    let (_, fz0) = b.emit_const(rf, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, fc4) = b.emit_const(rf, ConstVal::Int(Int::from(4_i64)), int_f(), sp())?;
    let (_, fseed0) = b.emit_const(rf, ConstVal::F64(CanonF64::new(0.5)), f64_f(), sp())?;

    let (fob, fop) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ps(&int_f()),
            ps(&arr_f64_f()),
            ps(&int_f()),
            ps(&int_f()),
            ps(&f64_f()),
        ],
    )?;
    let (_, fo1) = b.emit_const(fob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, fo0) = b.emit_const(fob, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, fseed) = b.emit_prim(fob, PrimOp::ArrayMake, &[fop[4]], arr_f64_f(), sp())?;

    let (fib, fip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ps(&int_f()),
            ps(&arr_f64_f()),
            ps(&f64_f()),
            ps(&arr_f64_f()),
            ps(&int_f()),
        ],
    )?;
    let (_, fk1) = b.emit_const(fib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, fjp1) = b.emit_prim(fib, PrimOp::Add, &[fip[0], fk1], int_f(), sp())?;
    let (_, frj) = b.emit_prim(fib, PrimOp::ArrayGet, &[fip[3], fip[0]], f64_f(), sp())?;
    let (_, frj1) = b.emit_prim(fib, PrimOp::ArrayGet, &[fip[3], fjp1], f64_f(), sp())?;
    let (_, s1) = b.emit_prim(fib, PrimOp::Add, &[frj, frj1], f64_f(), sp())?;
    let (_, s2) = b.emit_prim(fib, PrimOp::Add, &[s1, fip[2]], f64_f(), sp())?;
    let (_, fpush) = b.emit_prim(fib, PrimOp::ArrayPush, &[fip[1], s2], arr_f64_f(), sp())?;
    let (_, ficond) = b.emit_prim(fib, PrimOp::Lt, &[fjp1, fip[4]], bool_f(), sp())?;
    b.set_region_results(fib, &[ficond, fjp1, fpush, s2, fip[3], fip[4]])?;

    let (_, fiouts) = b.emit_theta(
        fob,
        fib,
        &[fo0, fseed, fop[4], fop[1], fop[3]],
        &[int_f(), arr_f64_f(), f64_f(), arr_f64_f(), int_f()],
        sp(),
    )?;
    let (_, fip1) = b.emit_prim(fob, PrimOp::Add, &[fop[0], fo1], int_f(), sp())?;
    let (_, focond) = b.emit_prim(fob, PrimOp::Lt, &[fip1, fop[2]], bool_f(), sp())?;
    b.set_region_results(fob, &[focond, fip1, fiouts[1], fop[2], fop[3], fop[4]])?;

    let (_, foouts) = b.emit_theta(
        rf,
        fob,
        &[fz0, frow0, pf[0], fc4, fseed0],
        &[int_f(), arr_f64_f(), int_f(), int_f(), f64_f()],
        sp(),
    )?;
    let (_, fans) = b.emit_prim(rf, PrimOp::ArrayGet, &[foouts[1], fc4], f64_f(), sp())?;
    b.set_region_results(rf, &[fans])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    let r1 = jit.call_by_name_owned(
        s_no_ext,
        &mut ctx,
        &[&OwnedWord::from_scalar(Word::int(3))?],
    )?;
    assert!(r1.as_raw_word().as_int().is_some());
    let r2 = jit.call_by_name_owned(
        s_f64_push,
        &mut ctx,
        &[&OwnedWord::from_scalar(Word::int(3))?],
    )?;
    assert!(r2.as_raw_word().as_f64().is_some());
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Covers `ssa_fast_loop_stack` (1D stack `FlatF64`, `inclusive: true`, fast path
/// `n <= 64` + slow fallback `n > 64`) and `ssa_fast_loop_stack_escape` (`Lambda`,
/// `Gamma`, `ElseHandle` with arms + `default_arm`, `RecordMake`->`RecordGet`
/// local vs escaping, and `ParBool` descendant regions).
#[test]
fn stack_1d_f64_inclusive_fast_slow_and_escape_analysis_regions() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_1d = it.intern("stack_1d_f64_inc");
    let s_esc = it.intern("stack_escape_paths");

    // 1. 1D stack flat-push Theta (`FlatF64`, inclusive `i <= n`), non-escaping.
    let (r1, p1) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let _ = b.add_function(s_1d, r1, true, sp())?;
    let (_, z0) = b.emit_const(r1, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, empty) = b.emit_prim(r1, PrimOp::ArrayMake, &[], arr_f64_f(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ps(&int_f()), ps(&arr_f64_f()), ps(&int_f())],
    )?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, fv) = b.emit_const(tb, ConstVal::F64(CanonF64::new(1.5)), f64_f(), sp())?;
    let (_, next_a) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], fv], arr_f64_f(), sp())?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f(), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Le, &[next_i, tp[2]], bool_f(), sp())?;
    b.set_region_results(tb, &[cond, next_i, next_a, tp[2]])?;
    let (_, touts) = b.emit_theta(
        r1,
        tb,
        &[z0, empty, p1[0]],
        &[int_f(), arr_f64_f(), int_f()],
        sp(),
    )?;
    let (_, len_v) = b.emit_prim(r1, PrimOp::ArrayLen, &[touts[1]], int_f(), sp())?;
    b.set_region_results(r1, &[len_v])?;

    // 2. Escape analysis paths: empty array flowing through RecordMake->RecordGet (local),
    //    Gamma, ElseHandle (arm + default_arm), and ParBool in the same function.
    let (r2, p2) = b.create_region(RegionKind::Function, &[ps(&bool_f())])?;
    let _ = b.add_function(s_esc, r2, true, sp())?;
    let f_a = it.intern("a");
    let (_, fk) = b.emit_const(
        r2,
        ConstVal::Atom(f_a),
        EdgeFact::typed(ZirType::Atom(Some(f_a))),
        sp(),
    )?;
    let (_, e_arr) = b.emit_prim(r2, PrimOp::ArrayMake, &[], arr_i64_f(), sp())?;
    let (_, rec) = b.emit_prim(
        r2,
        PrimOp::RecordMake,
        &[fk, e_arr],
        EdgeFact::typed(ZirType::Record(vec![(
            it.intern("a"),
            ZirType::Array(Box::new(ZirType::Int)),
        )])),
        sp(),
    )?;
    let (_, proj) = b.emit_prim(
        r2,
        PrimOp::RecordGet(it.intern("a")),
        &[rec],
        arr_i64_f(),
        sp(),
    )?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
    b.set_region_results(g1, &[gp1[0]])?;
    let (_, ga) = b.emit_gamma(r2, p2[0], &[proj], &[g0, g1], &[arr_i64_f()], sp())?;

    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&arr_i64_f())])?;
    let (_, elen) = b.emit_prim(eb, PrimOp::ArrayLen, &[ebp[0]], int_f(), sp())?;
    b.set_region_results(eb, &[elen])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(&EdgeFact::unknown()), ps(&arr_i64_f())],
    )?;
    let (_, hz) = b.emit_const(eh, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    b.set_region_results(eh, &[hz])?;
    let (ed, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(&EdgeFact::unknown()), ps(&arr_i64_f())],
    )?;
    let (_, dz) = b.emit_const(ed, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    b.set_region_results(ed, &[dz])?;
    let (_, eout) = b.emit_else_handle(
        r2,
        eb,
        &[ElseArm {
            atom: it.intern("oob"),
            handler: eh,
        }],
        Some(ed),
        &[ga[0]],
        &[int_f()],
        sp(),
    )?;

    // Also include a ParBool node so `collect_descendant_regions` visits ParBool branches.
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pt0) = b.emit_const(pb0, ConstVal::Bool(true), bool_f(), sp())?;
    b.set_region_results(pb0, &[pt0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pt1) = b.emit_const(pb1, ConstVal::Bool(true), bool_f(), sp())?;
    b.set_region_results(pb1, &[pt1])?;
    let (_, _) = b.emit_par_bool(r2, ParBoolOp::And, false, &[], &[pb0, pb1], bool_f(), sp())?;
    b.set_region_results(r2, &eout)?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    // Fast stack path: n = 5 (<= 64) -> inclusive 0..=5 -> len = 6.
    let fast = jit.call_by_name_owned(s_1d, &mut ctx, &[&OwnedWord::from_scalar(Word::int(5))?])?;
    assert_eq!(fast.as_raw_word(), Word::int(6));
    // Cold heap fallback path: n = 70 (> 64) -> inclusive 0..=70 -> len = 71.
    let slow =
        jit.call_by_name_owned(s_1d, &mut ctx, &[&OwnedWord::from_scalar(Word::int(70))?])?;
    assert_eq!(slow.as_raw_word(), Word::int(71));
    let esc = jit.call_by_name_owned(
        s_esc,
        &mut ctx,
        &[&OwnedWord::from_scalar(Word::bool(true))?],
    )?;
    assert_eq!(esc.as_raw_word(), Word::int(0));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Covers rejection branches in `ssa_fast_loop_2d_plan` (`mut_slots != 1`,
/// mixed/Bool seed, `inner_iv0 != 0`, triangular `j < i`, disallowed post-inner
/// node, and guarded inner Theta match/reject paths).
#[test]
fn fast_loop_2d_plan_rejection_and_guarded_inner_paths() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_fn = it.intern("plan_rejects");

    let (r, p) = b.create_region(RegionKind::Function, &[ps(&bool_f()), ps(&int_f())])?;
    let _ = b.add_function(s_fn, r, true, sp())?;
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, k1) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, a0) = b.emit_prim(r, PrimOp::ArrayMake, &[z0, k1], arr_i64_f(), sp())?;

    // Helper: outer Theta with triangular inner bound `j < i` (hits `inner_bound_vid == outer_iv_pvid`).
    let (ob, op) = b.create_region(
        RegionKind::ThetaBody,
        &[ps(&int_f()), ps(&arr_i64_f()), ps(&int_f()), ps(&bool_f())],
    )?;
    let (_, o0) = b.emit_const(ob, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, o1) = b.emit_const(ob, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, seed) = b.emit_prim(ob, PrimOp::ArrayMake, &[op[0]], arr_i64_f(), sp())?;
    let (ib, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[ps(&int_f()), ps(&arr_i64_f()), ps(&int_f())],
    )?;
    let (_, ik1) = b.emit_const(ib, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, ijp1) = b.emit_prim(ib, PrimOp::Add, &[ip[0], ik1], int_f(), sp())?;
    let (_, ipush) = b.emit_prim(ib, PrimOp::ArrayPush, &[ip[1], ip[0]], arr_i64_f(), sp())?;
    let (_, icond) = b.emit_prim(ib, PrimOp::Lt, &[ijp1, ip[2]], bool_f(), sp())?;
    b.set_region_results(ib, &[icond, ijp1, ipush, ip[2]])?;

    // Guarded inner Theta where `false_br` is empty and `true_br` has the single Theta.
    let (g_false, gfp) =
        b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f()), ps(&int_f())])?;
    b.set_region_results(g_false, &[gfp[0]])?;
    let (g_true, gtp) =
        b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f()), ps(&int_f())])?;
    let (_, gt0) = b.emit_const(g_true, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, gtout) = b.emit_theta(
        g_true,
        ib,
        &[gt0, gtp[0], gtp[1]],
        &[int_f(), arr_i64_f(), int_f()],
        sp(),
    )?;
    b.set_region_results(g_true, &[gtout[1]])?;
    let (_, gout) = b.emit_gamma(
        ob,
        op[3],
        &[seed, op[0]],
        &[g_false, g_true],
        &[arr_i64_f()],
        sp(),
    )?;
    let (_, oip1) = b.emit_prim(ob, PrimOp::Add, &[op[0], o1], int_f(), sp())?;
    let (_, ocond) = b.emit_prim(ob, PrimOp::Lt, &[oip1, op[2]], bool_f(), sp())?;
    b.set_region_results(ob, &[ocond, oip1, gout[0], op[2], op[3]])?;
    let (_, oouts) = b.emit_theta(
        r,
        ob,
        &[z0, a0, p[1], p[0]],
        &[int_f(), arr_i64_f(), int_f(), bool_f()],
        sp(),
    )?;
    let (_, len_v) = b.emit_prim(r, PrimOp::ArrayLen, &[oouts[1]], int_f(), sp())?;
    let _: ValueId = o0;
    b.set_region_results(r, &[len_v])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    let out = jit.call_by_name_owned(
        s_fn,
        &mut ctx,
        &[
            &OwnedWord::from_scalar(Word::bool(true))?,
            &OwnedWord::from_scalar(Word::int(2))?,
        ],
    )?;
    assert!(out.as_raw_word().as_int().is_some());
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

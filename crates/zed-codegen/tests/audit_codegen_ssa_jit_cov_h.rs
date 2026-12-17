//! Slice C2 final-10 coverage closure suite H (`#![forbid(unsafe_code)]`):
//! targets `ssa_flat_mut_unswitch`, `ssa_flat_mut_tail_bce`, and `ssa_type_test`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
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

/// Wraps `ArraySet(arr, idx, val)` in a fused `ElseHandle` (owned `arr` param,
/// consumed by `ArraySet`, zero `entry_ops`/`exit_ops`, zero `Dup`).
fn emit_else_set(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    reg: zed_zir::RegionId,
    arr: ValueId,
    idx: ValueId,
    val: ValueId,
    arr_ef: &EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let oob = it.intern("outOfBounds");
    let set_out_ef = EdgeFact::typed(ZirType::Union(vec![
        arr_ef.ty.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s) = b.emit_prim(eb, PrimOp::ArraySet, &[arr, idx, val], set_out_ef, sp())?;
    b.set_region_results(eb, &[s])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ps(&EdgeFact::unknown())])?;
    b.set_region_results(eh, &[arr])?;
    let (_, outs) = b.emit_else_handle(
        reg,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        std::slice::from_ref(arr_ef),
        sp(),
    )?;
    Ok(outs[0])
}

/// Wraps `ArrayGet(arr, idx)` in a fused `ElseHandle` capturing `arr`/`idx`
/// (zero `ElseBody` params -> zero `entry_ops`/`exit_ops` -> fuses!).
fn emit_else_get_captured(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    reg: zed_zir::RegionId,
    arr: ValueId,
    idx: ValueId,
    elem_ef: &EdgeFact,
    fallback: ConstVal,
) -> Result<ValueId, Box<dyn Error>> {
    let oob = it.intern("outOfBounds");
    let get_out_ef = EdgeFact::typed(ZirType::Union(vec![
        elem_ef.ty.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, g) = b.emit_prim(eb, PrimOp::ArrayGet, &[arr, idx], get_out_ef, sp())?;
    b.set_region_results(eb, &[g])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ps(&EdgeFact::unknown())])?;
    let (_, fb) = b.emit_const(eh, fallback, elem_ef.clone(), sp())?;
    b.set_region_results(eh, &[fb])?;
    let (_, outs) = b.emit_else_handle(
        reg,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        std::slice::from_ref(elem_ef),
        sp(),
    )?;
    Ok(outs[0])
}

/// Covers `ssa_flat_mut_unswitch` (`lower_unswitched_tail_body` with 2 hoisted
/// `invariant_ok` flat vectors `a: [i64]` & `b: [f64]` -> `inv_oks[1..]` `band`,
/// `needs_stack_guard == true` -> `emit_stack_leave_inline`, `try_unswitched_set`
/// for both `FlatI64` & `FlatF64`, and `try_unswitched_get` for both `FlatI64`
/// & `FlatF64` in `Decr` mode), executing both fast and slow paths with
/// `live_objects() == 0`.
#[test]
fn unswitched_dual_flat_vecs_else_get_and_set_fast_and_slow_paths() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_id = it.intern("id_helper");
    let s_loop = it.intern("dual_unswitch_decr");
    let s_run = it.intern("run_dual");

    let (rid, pid) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let f_id = b.add_function(s_id, rid, false, sp())?;
    let (_, iz) = b.emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, io) = b.emit_const(rid, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, ic) = b.emit_prim(rid, PrimOp::Lt, &[pid[0], iz], bool_f(), sp())?;
    let (ig0, igp0) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    b.set_region_results(ig0, &[igp0[0]])?;
    let (ig1, igp1) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    let (_, id_rec) = b.emit_apply(ig1, ApplyTarget::Direct(f_id), &[igp1[0]], &[int_f()], sp())?;
    let (_, id_p1) = b.emit_prim(ig1, PrimOp::Add, &[id_rec[0], io], int_f(), sp())?;
    b.set_region_results(ig1, &[id_p1])?;
    let (_, id_go) = b.emit_gamma(rid, ic, &[pid[0]], &[ig0, ig1], &[int_f()], sp())?;
    b.set_region_results(rid, &id_go)?;

    // Self-tail `Decr` loop over TWO mutable flat vectors `a: [i64]` and `b: [f64]`:
    // `idx != 0` -> `next = idx - 1`, `a' = a.set(next, val_i) else a`,
    // `b' = b.set(next, val_f) else b`, recurse; base -> `a[0] else 0` + `b[0] else 0.0` + `id_helper`.
    let f_ps = [
        ps(&arr_i64_f()),
        ps(&arr_f64_f()),
        ps(&int_f()),
        ps(&int_f()),
        ps(&f64_f()),
    ];
    let (r, p) = b.create_region(RegionKind::Function, &f_ps)?;
    let fid = b.add_function(s_loop, r, true, sp())?;
    let (_, zero) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, one) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, lp_a) = b.emit_load_param(r, 0, arr_i64_f(), sp())?;
    let (_, lp_b) = b.emit_load_param(r, 1, arr_f64_f(), sp())?;
    let (_, lp_idx) = b.emit_load_param(r, 2, int_f(), sp())?;
    let (_, cond) = b.emit_prim(r, PrimOp::Ne, &[lp_idx, zero], bool_f(), sp())?;

    let ret_ef = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Array(Box::new(ZirType::F64)),
        ZirType::Int,
    ]));

    // Base branch (`idx == 0`): fused `ElseHandle` `ArrayGet` on `a[0]` and `b[0]` + `id_helper`,
    // then return owned `(a, b, a0_v)` so `a` and `b` stay Owned (zero `Dup` in `g1`).
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let a0_v = emit_else_get_captured(
        &mut b,
        &mut it,
        g0,
        gp0[0],
        zero,
        &int_f(),
        ConstVal::Int(Int::from(0_i64)),
    )?;
    let _b0_v = emit_else_get_captured(
        &mut b,
        &mut it,
        g0,
        gp0[1],
        zero,
        &f64_f(),
        ConstVal::F64(CanonF64::new(0.0)),
    )?;
    // Unproven index (`gp0[3]`) -> exercises `try_unswitched_get` returning `None` (line 247).
    let _unproven_g = emit_else_get_captured(
        &mut b,
        &mut it,
        g0,
        gp0[0],
        gp0[3],
        &int_f(),
        ConstVal::Int(Int::from(0_i64)),
    )?;
    // Non-flat boxed `ElseSet` -> exercises `try_unswitched_set` `want_tag == None` (line 278).
    let arr_u_ef = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)));
    let (_, ut) = b.emit_const(g0, ConstVal::Unit, EdgeFact::unknown(), sp())?;
    let (_, ba) = b.emit_prim(g0, PrimOp::ArrayMake, &[ut], arr_u_ef.clone(), sp())?;
    let b_set = emit_else_set(&mut b, &mut it, g0, ba, zero, ut, &arr_u_ef)?;
    let (_, blen) = b.emit_prim(g0, PrimOp::ArrayLen, &[b_set], int_f(), sp())?;
    let (_, z_adj) = b.emit_prim(g0, PrimOp::Sub, &[blen, one], int_f(), sp())?;
    let (_, a0_adj) = b.emit_prim(g0, PrimOp::Add, &[a0_v, z_adj], int_f(), sp())?;
    let (_, id_out) = b.emit_apply(g0, ApplyTarget::Direct(f_id), &[a0_adj], &[int_f()], sp())?;
    let (_, ret_tup) = b.emit_prim(
        g0,
        PrimOp::TupleMake,
        &[gp0[0], gp0[1], id_out[0]],
        ret_ef.clone(),
        sp(),
    )?;
    b.set_region_results(g0, &[ret_tup])?;

    // Recursive branch (`idx != 0`): fused `ElseHandle` `ArraySet` on BOTH `a` and `b`.
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let (_, next_i) = b.emit_prim(g1, PrimOp::Sub, &[gp1[2], one], int_f(), sp())?;
    let a_set = emit_else_set(&mut b, &mut it, g1, gp1[0], next_i, gp1[3], &arr_i64_f())?;
    let b_set = emit_else_set(&mut b, &mut it, g1, gp1[1], next_i, gp1[4], &arr_f64_f())?;
    let (_, rec) = b.emit_apply(
        g1,
        ApplyTarget::Direct(fid),
        &[a_set, b_set, next_i, gp1[3], gp1[4]],
        std::slice::from_ref(&ret_ef),
        sp(),
    )?;
    b.set_region_results(g1, &rec)?;

    let (_, g_out) = b.emit_gamma(
        r,
        cond,
        &[lp_a, lp_b, lp_idx, p[3], p[4]],
        &[g0, g1],
        std::slice::from_ref(&ret_ef),
        sp(),
    )?;
    b.set_region_results(r, &g_out)?;

    // Driver `run_dual(start_idx: Int) -> Int` allocating flat arrays of len 4.
    let (dr, dp) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let _ = b.add_function(s_run, dr, true, sp())?;
    let mut ivs = Vec::new();
    let mut fvs = Vec::new();
    for k in 0..4_i64 {
        ivs.push(
            b.emit_const(dr, ConstVal::Int(Int::from(k + 1)), int_f(), sp())?
                .1,
        );
        fvs.push(
            b.emit_const(
                dr,
                ConstVal::F64(CanonF64::new((k + 1) as f64)),
                f64_f(),
                sp(),
            )?
            .1,
        );
    }
    let (_, a0) = b.emit_prim(dr, PrimOp::ArrayMake, &ivs, arr_i64_f(), sp())?;
    let (_, b0) = b.emit_prim(dr, PrimOp::ArrayMake, &fvs, arr_f64_f(), sp())?;
    let (_, vi) = b.emit_const(dr, ConstVal::Int(Int::from(42_i64)), int_f(), sp())?;
    let (_, vf) = b.emit_const(dr, ConstVal::F64(CanonF64::new(3.5)), f64_f(), sp())?;
    let (_, res) = b.emit_apply(
        dr,
        ApplyTarget::Direct(fid),
        &[a0, b0, dp[0], vi, vf],
        std::slice::from_ref(&ret_ef),
        sp(),
    )?;
    let (_, ans) = b.emit_prim(dr, PrimOp::TupleGet(2), &[res[0]], int_f(), sp())?;
    b.set_region_results(dr, &[ans])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);

    // Fast path: start_idx = 3 < len(4) -> writes 42 to a[2], a[1], a[0] -> returns 42.
    let fast =
        jit.call_by_name_owned(s_run, &mut ctx, &[&OwnedWord::from_scalar(Word::int(3))?])?;
    assert_eq!(fast.as_raw_word(), Word::int(42));
    assert_eq!(ctx.heap.live_objects(), 0);

    // Cold slow fallback path: start_idx = 5 >= len(4) -> OOB handler returns `arr` -> writes 42 at idx<=3 -> returns 42.
    let slow =
        jit.call_by_name_owned(s_run, &mut ctx, &[&OwnedWord::from_scalar(Word::int(5))?])?;
    assert_eq!(slow.as_raw_word(), Word::int(42));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Covers `ssa_flat_mut_tail_bce` (`Add` with slack `s >= c`, `insert_slack`
/// `.and_modify`, `best` candidate replacement, `Shl`/`Shr`/`Mul`/`Div`).
#[test]
fn tail_bce_covers_slack_add_and_multi_candidate_selection() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let nn = int_f();

    let (r1, p1) = b.create_region(RegionKind::Function, &[ps(&arr_i64_f()), ps(&nn)])?;
    let f1 = b.add_function(it.intern("decr_slack"), r1, true, sp())?;
    let (_, z1) = b.emit_const(r1, ConstVal::Int(Int::from(0_i64)), nn.clone(), sp())?;
    let (_, gt0) = b.emit_prim(r1, PrimOp::Gt, &[p1[1], z1], bool_f(), sp())?;
    let (d0, dp0) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f()), ps(&nn)])?;
    b.set_region_results(d0, &[dp0[0]])?;
    let (d1, dp1) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f()), ps(&nn)])?;
    let (_, c0) = b.emit_const(d1, ConstVal::Int(Int::from(0_i64)), nn.clone(), sp())?;
    let (_, c1) = b.emit_const(d1, ConstVal::Int(Int::from(1_i64)), nn.clone(), sp())?;
    let (_, c2) = b.emit_const(d1, ConstVal::Int(Int::from(2_i64)), nn.clone(), sp())?;
    let (_, sub1) = b.emit_prim(d1, PrimOp::Sub, &[dp1[1], c1], nn.clone(), sp())?;
    let (_, sub2) = b.emit_prim(d1, PrimOp::Sub, &[sub1, c1], nn.clone(), sp())?;
    let (_, add1) = b.emit_prim(d1, PrimOp::Add, &[sub2, c1], nn.clone(), sp())?;
    let (_, shr1) = b.emit_prim(d1, PrimOp::Shr, &[sub1, c1], nn.clone(), sp())?;
    let (_, _div2) = b.emit_prim(d1, PrimOp::Div, &[sub1, c2], nn.clone(), sp())?;
    let (_, g0v) = b.emit_prim(d1, PrimOp::ArrayGet, &[dp1[0], c0], int_f(), sp())?;
    let (_, s0) = b.emit_prim(
        d1,
        PrimOp::ArraySet,
        &[dp1[0], add1, g0v],
        arr_i64_f(),
        sp(),
    )?;
    let (_, s1) = b.emit_prim(d1, PrimOp::ArraySet, &[s0, shr1, g0v], arr_i64_f(), sp())?;
    let (_, rec1) = b.emit_apply(
        d1,
        ApplyTarget::Direct(f1),
        &[s1, shr1],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(d1, &rec1)?;
    let (_, out1) = b.emit_gamma(r1, gt0, &[p1[0], p1[1]], &[d0, d1], &[arr_i64_f()], sp())?;
    b.set_region_results(r1, &out1)?;

    let m_ps = [ps(&arr_i64_f()), ps(&nn), ps(&nn), ps(&nn)];
    let (r2, p2) = b.create_region(RegionKind::Function, &m_ps)?;
    let f2 = b.add_function(it.intern("multi_cand_bce"), r2, true, sp())?;
    let (_, k1) = b.emit_const(r2, ConstVal::Int(Int::from(1_i64)), nn.clone(), sp())?;
    let (_, k2) = b.emit_const(r2, ConstVal::Int(Int::from(2_i64)), nn.clone(), sp())?;
    let (_, _shl) = b.emit_prim(r2, PrimOp::Shl, &[p2[2], k1], nn.clone(), sp())?;
    let (_, _mul) = b.emit_prim(r2, PrimOp::Mul, &[p2[2], k2], nn.clone(), sp())?;
    let (_, jp1) = b.emit_prim(r2, PrimOp::Add, &[p2[2], k1], nn.clone(), sp())?;
    let (_, jp2) = b.emit_prim(r2, PrimOp::Add, &[p2[2], k2], nn.clone(), sp())?;
    let (_, lt_i) = b.emit_prim(r2, PrimOp::Lt, &[p2[1], p2[3]], bool_f(), sp())?;
    let (_, lt_j1) = b.emit_prim(r2, PrimOp::Lt, &[jp1, p2[3]], bool_f(), sp())?;
    let (_, lt_j2) = b.emit_prim(r2, PrimOp::Lt, &[jp2, p2[3]], bool_f(), sp())?;
    let (_, c_a) = b.emit_prim(r2, PrimOp::And, &[lt_i, lt_j1], bool_f(), sp())?;
    let (_, c_all) = b.emit_prim(r2, PrimOp::And, &[c_a, lt_j2], bool_f(), sp())?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &m_ps)?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &m_ps)?;
    let (_, c1_b) = b.emit_const(b1, ConstVal::Int(Int::from(1_i64)), nn.clone(), sp())?;
    let (_, ni) = b.emit_prim(b1, PrimOp::Add, &[bp1[1], c1_b], nn.clone(), sp())?;
    let (_, nj) = b.emit_prim(b1, PrimOp::Add, &[bp1[2], c1_b], nn, sp())?;
    let (_, gi) = b.emit_prim(b1, PrimOp::ArrayGet, &[bp1[0], bp1[1]], int_f(), sp())?;
    let (_, gj1) = b.emit_prim(b1, PrimOp::ArrayGet, &[bp1[0], bp1[2]], int_f(), sp())?;
    let (_, gj2) = b.emit_prim(b1, PrimOp::ArrayGet, &[bp1[0], nj], int_f(), sp())?;
    let (_, sum) = b.emit_prim(b1, PrimOp::Add, &[gi, gj1], int_f(), sp())?;
    let (_, sum2) = b.emit_prim(b1, PrimOp::Add, &[sum, gj2], int_f(), sp())?;
    let (_, sv) = b.emit_prim(
        b1,
        PrimOp::ArraySet,
        &[bp1[0], bp1[2], sum2],
        arr_i64_f(),
        sp(),
    )?;
    let (_, rec2) = b.emit_apply(
        b1,
        ApplyTarget::Direct(f2),
        &[sv, ni, nj, bp1[3]],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(b1, &rec2)?;
    let (_, out2) = b.emit_gamma(
        r2,
        c_all,
        &[p2[0], p2[1], p2[2], p2[3]],
        &[b0, b1],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(r2, &out2)?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let _jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    Ok(())
}

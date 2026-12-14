//! Unit tests for `ssa_theta_fast_loop`, `ssa_min_reassoc`, `ssa_o15b_push`,
//! and `ssa_flat_push` (`0` `unsafe`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, Purity, RegionId, RegionKind, ValueId, ZirType, apply_alias_facts,
    plan_module_rc, validate_module,
};

use crate::{AtomTable, JitConfig, JitModule, OptLevel};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn iv_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_i() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_arr_b() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn jit_run(
    mb: ModuleBuilder,
    it: &mut Interner,
    fid: FuncId,
    args: &[OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let mut zir = mb.finish();
    validate_module(&zir)?;
    let rc = plan_module_rc(&zir)?;
    apply_alias_facts(&mut zir, &rc);
    let atoms = AtomTable::from_interner(it);
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt = RtContext::default();
    let arg_refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(fid, &mut rt, &arg_refs)?;
    let v = out
        .as_ref(&rt.heap)?
        .as_int()
        .ok_or("expected int return")?;
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), 0, "RC leak");
    Ok(v)
}

#[expect(
    clippy::too_many_arguments,
    reason = "Test helper emits a 2-branch min Gamma with explicit comparator and branch values"
)]
fn emit_min_g(
    b: &mut ModuleBuilder,
    reg: RegionId,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
    t_val: ValueId,
    f_val: ValueId,
    fwd_params: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, cond) = b.emit_prim(reg, op, &[lhs, rhs], f_bool(), sp())?;
    let (fr, tr, fwd) = if fwd_params {
        let (fr, fp) = b.create_region(
            RegionKind::GammaBranch,
            &[p(iv_f(0, 1000)), p(iv_f(0, 1000))],
        )?;
        let (tr, tp) = b.create_region(
            RegionKind::GammaBranch,
            &[p(iv_f(0, 1000)), p(iv_f(0, 1000))],
        )?;
        b.set_region_results(fr, &[fp[0]])?;
        b.set_region_results(tr, &[tp[1]])?;
        (fr, tr, vec![f_val, t_val])
    } else {
        let (fr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(fr, &[f_val])?;
        b.set_region_results(tr, &[t_val])?;
        (fr, tr, vec![])
    };
    let (_, out) = b.emit_gamma(reg, cond, &fwd, &[fr, tr], &[iv_f(0, 1000)], sp())?;
    Ok(out[0])
}

#[test]
fn unswitched_fast_theta_i64_and_f64_seeded_push_hoisted_get_and_min_reassoc() -> Res {
    let mut it = Interner::new();
    let a_oob = it.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let (entry, pv) = b.create_region(RegionKind::Function, &[p(iv_f(0, 32)), p(iv_f(0, 32))])?;
    let fid = b.add_function(it.intern("fast_dp"), entry, false, sp())?;
    let n = pv[0];
    let start = pv[1];
    let (_, c0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), iv_f(0, 0), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), iv_f(1, 1), sp())?;
    let (_, c2) = b.emit_const(entry, ConstVal::Int(Int::from(2)), iv_f(2, 2), sp())?;
    let (_, cf0) = b.emit_const(entry, ConstVal::F64(CanonF64::new(0.5)), f_f64(), sp())?;
    let (_, cf1) = b.emit_const(entry, ConstVal::F64(CanonF64::new(1.5)), f_f64(), sp())?;
    let (_, ctrue) = b.emit_const(entry, ConstVal::Bool(true), f_bool(), sp())?;

    // 1. Build seeded i64 array `[0]` + push `0..=n` (inclusive `<=`, FlatI64 inline seed store)
    let (_, seed_i) = b.emit_prim(entry, PrimOp::ArrayMake, &[c0], f_arr_i(), sp())?;
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 64)), p(f_arr_i())])?;
    let (_, arr1_next) = b.emit_prim(tb1, PrimOp::ArrayPush, &[tp1[1], tp1[0]], f_arr_i(), sp())?;
    let (_, j1_next) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], iv_f(0, 65), sp())?;
    let (_, cond1) = b.emit_prim(tb1, PrimOp::Le, &[j1_next, n], f_bool(), sp())?;
    b.set_region_results(tb1, &[cond1, j1_next, arr1_next])?;
    let (_, th1) = b.emit_theta(entry, tb1, &[c0, seed_i], &[iv_f(0, 65), f_arr_i()], sp())?;

    // 2. Build seeded f64 array `[0.5]` + push `1.5` for `j < n` (FlatF64 inline seed store + fast push)
    let (_, seed_f) = b.emit_prim(entry, PrimOp::ArrayMake, &[cf0], f_arr_f(), sp())?;
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 64)), p(f_arr_f())])?;
    let (_, arr2_next) = b.emit_prim(tb2, PrimOp::ArrayPush, &[tp2[1], cf1], f_arr_f(), sp())?;
    let (_, j2_next) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], iv_f(0, 65), sp())?;
    let (_, cond2) = b.emit_prim(tb2, PrimOp::Lt, &[j2_next, n], f_bool(), sp())?;
    b.set_region_results(tb2, &[cond2, j2_next, arr2_next])?;
    let (_, th2) = b.emit_theta(entry, tb2, &[c0, seed_f], &[iv_f(0, 65), f_arr_f()], sp())?;

    // 3. Build seeded bool array `[true]` + push `true` (boxed fallback in try_emit_inline_flat_seed_stores)
    let (_, seed_b) = b.emit_prim(entry, PrimOp::ArrayMake, &[ctrue], f_arr_b(), sp())?;
    let (tb3, tp3) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 64)), p(f_arr_b())])?;
    let (_, arr3_next) = b.emit_prim(tb3, PrimOp::ArrayPush, &[tp3[1], ctrue], f_arr_b(), sp())?;
    let (_, j3_next) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], c1], iv_f(0, 65), sp())?;
    let (_, cond3) = b.emit_prim(tb3, PrimOp::Lt, &[j3_next, n], f_bool(), sp())?;
    b.set_region_results(tb3, &[cond3, j3_next, arr3_next])?;
    let (_, _th3) = b.emit_theta(entry, tb3, &[c0, seed_b], &[iv_f(0, 65), f_arr_b()], sp())?;

    // 4. Inner DP loop reading `th1[1]` at `j` and `1 + j` inside ElseHandle (with arm + default)
    //    AND computing reassociated `min(min(up, left) + 1, min(diag, c2) + 1)` (Lt + Gt + commuted Add)
    //    AND pushing into empty `ArrayMake([])`!
    let (_, empty_i) = b.emit_prim(entry, PrimOp::ArrayMake, &[], f_arr_i(), sp())?;
    let (tb4, tp4) = b.create_region(
        RegionKind::ThetaBody,
        &[p(iv_f(0, 64)), p(iv_f(0, 1000)), p(f_arr_i())],
    )?;
    let (eh_b, ebp) = b.create_region(RegionKind::ElseBody, &[p(f_arr_i()), p(iv_f(0, 64))])?;
    let mut fall_i = iv_f(0, 1000);
    fall_i.purity = Purity::Impure;
    let (_, got0) = b.emit_prim(
        eh_b,
        PrimOp::ArrayGet,
        &[ebp[0], ebp[1]],
        fall_i.clone(),
        sp(),
    )?;
    b.set_region_results(eh_b, &[got0])?;
    let h_ps = [p(EdgeFact::unknown()), p(f_arr_i()), p(iv_f(0, 64))];
    let (eh_a, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(eh_a, &[c0])?;
    let (eh_d, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(eh_d, &[c1])?;
    let (_, diag_o) = b.emit_else_handle(
        tb4,
        eh_b,
        &[ElseArm {
            atom: a_oob,
            handler: eh_a,
        }],
        Some(eh_d),
        &[th1[1], tp4[0]],
        &[iv_f(0, 1000)],
        sp(),
    )?;
    // Read `th1[1]` at `1 + j` (commuted Add) and `th2[1]` at `j` (FlatF64 hoisted read).
    let (_, j_p1) = b.emit_prim(tb4, PrimOp::Add, &[c1, tp4[0]], iv_f(0, 65), sp())?;
    let (_, up) = b.emit_prim(tb4, PrimOp::ArrayGet, &[th1[1], j_p1], iv_f(0, 1000), sp())?;
    let (_, _fval) = b.emit_prim(tb4, PrimOp::ArrayGet, &[th2[1], tp4[0]], f_f64(), sp())?;

    // Reassociated min #1: min(min(up, left) + 1, diag + 1) using Lt + fwd_params=true
    let m_inner = emit_min_g(&mut b, tb4, PrimOp::Lt, up, tp4[1], up, tp4[1], true)?;
    let (_, m_p1) = b.emit_prim(tb4, PrimOp::Add, &[m_inner, c1], iv_f(0, 1000), sp())?;
    let (_, d_p1) = b.emit_prim(tb4, PrimOp::Add, &[diag_o[0], c1], iv_f(0, 1000), sp())?;
    let m_outer1 = emit_min_g(&mut b, tb4, PrimOp::Gt, d_p1, m_p1, m_p1, d_p1, false)?;

    // Reassociated min #2: min(1 + min(left, c2), m_outer1) (commuted Add: `c1 + min(...)`)
    let m_inner2 = emit_min_g(&mut b, tb4, PrimOp::Le, tp4[1], c2, tp4[1], c2, false)?;
    let (_, c1_plus_m) = b.emit_prim(tb4, PrimOp::Add, &[c1, m_inner2], iv_f(0, 1000), sp())?;
    let m_outer2 = emit_min_g(
        &mut b,
        tb4,
        PrimOp::Ge,
        c1_plus_m,
        m_outer1,
        m_outer1,
        c1_plus_m,
        false,
    )?;

    // Non-reassociated 2-term min & all-indep 3-term min (rejection paths in ssa_min_reassoc)
    let _m_two = emit_min_g(&mut b, tb4, PrimOp::Lt, up, c2, up, c2, false)?;
    let m_indep_ab = emit_min_g(&mut b, tb4, PrimOp::Lt, up, diag_o[0], up, diag_o[0], false)?;
    let _m_indep_3 = emit_min_g(
        &mut b,
        tb4,
        PrimOp::Lt,
        m_indep_ab,
        c2,
        m_indep_ab,
        c2,
        false,
    )?;

    let (_, out_arr_next) =
        b.emit_prim(tb4, PrimOp::ArrayPush, &[tp4[2], m_outer2], f_arr_i(), sp())?;
    let (_, j4_next) = b.emit_prim(tb4, PrimOp::Add, &[tp4[0], c1], iv_f(0, 65), sp())?;
    let (_, cond4) = b.emit_prim(tb4, PrimOp::Lt, &[j4_next, n], f_bool(), sp())?;
    b.set_region_results(tb4, &[cond4, j4_next, m_outer2, out_arr_next])?;
    let (_, th4) = b.emit_theta(
        entry,
        tb4,
        &[start, c2, empty_i],
        &[iv_f(0, 65), iv_f(0, 1000), f_arr_i()],
        sp(),
    )?;
    let (_, out_len) = b.emit_prim(entry, PrimOp::ArrayLen, &[th4[2]], iv_f(0, 100), sp())?;
    let (_, res) = b.emit_prim(entry, PrimOp::Add, &[th4[1], out_len], iv_f(0, 2000), sp())?;
    b.set_region_results(entry, &[res])?;

    // Fast path: start = 0, n = 5
    let r_fast = jit_run(b, &mut it, fid, &[OwnedWord::int(5), OwnedWord::int(0)])?;
    assert!(r_fast > 0, "got {r_fast}");
    Ok(())
}

#[test]
fn fast_theta_disqualified_non_iv_index_and_general_loop_fast_push_len() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    // Helper callee to force `Apply` inside a loop so `analyze_fast_loop` rejects unswitching
    // while `ssa_o15b_push` STILL installs a `FastPushGuard` -> exercises `try_fast_push_len`!
    let (h_r, h_p) = b.create_region(RegionKind::Function, &[p(iv_f(0, 100))])?;
    let h_fn = b.add_function(it.intern("id_i64"), h_r, false, sp())?;
    b.set_region_results(h_r, &[h_p[0]])?;

    let (entry, pv) = b.create_region(RegionKind::Function, &[p(iv_f(0, 16))])?;
    let fid = b.add_function(it.intern("fallback_cases"), entry, false, sp())?;
    let n = pv[0];
    let (_, c0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), iv_f(0, 0), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), iv_f(1, 1), sp())?;
    let (_, c2) = b.emit_const(entry, ConstVal::Int(Int::from(2)), iv_f(2, 2), sp())?;
    let (_, c20) = b.emit_const(entry, ConstVal::Int(Int::from(20)), iv_f(20, 20), sp())?;

    let (_, seed_a) = b.emit_prim(entry, PrimOp::ArrayMake, &[c0, c1, c2], f_arr_i(), sp())?;

    // Loop A: has `Apply` + `ArrayPush` -> `FastPushGuard` active in general loop (`try_fast_push_len`)!
    let (_, empty_a) = b.emit_prim(entry, PrimOp::ArrayMake, &[], f_arr_i(), sp())?;
    let (tba, tpa) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 32)), p(f_arr_i())])?;
    let (_, called_v) = b.emit_apply(
        tba,
        ApplyTarget::Direct(h_fn),
        &[tpa[0]],
        &[iv_f(0, 32)],
        sp(),
    )?;
    let called = called_v[0];
    let (_, a_next) = b.emit_prim(tba, PrimOp::ArrayPush, &[tpa[1], called], f_arr_i(), sp())?;
    let (_, ja_next) = b.emit_prim(tba, PrimOp::Add, &[tpa[0], c1], iv_f(0, 33), sp())?;
    let (_, ca) = b.emit_prim(tba, PrimOp::Lt, &[ja_next, n], f_bool(), sp())?;
    b.set_region_results(tba, &[ca, ja_next, a_next])?;
    let (_, tha) = b.emit_theta(entry, tba, &[c0, empty_a], &[iv_f(0, 33), f_arr_i()], sp())?;

    // Loop B: hoisted ArrayGet with `j + 20` (> MAX_CONST_IDX_OFFSET) and `j * 2` (disqualified!)
    let (tbb, tpb) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 32)), p(iv_f(0, 1000))])?;
    let (_, j_p20) = b.emit_prim(tbb, PrimOp::Add, &[tpb[0], c20], iv_f(0, 64), sp())?;
    let (_, _g_bad1) = b.emit_prim(tbb, PrimOp::ArrayGet, &[seed_a, j_p20], iv_f(0, 1000), sp())?;
    let (_, j_mul2) = b.emit_prim(tbb, PrimOp::Mul, &[tpb[0], c2], iv_f(0, 64), sp())?;
    let (_, g_bad2) = b.emit_prim(
        tbb,
        PrimOp::ArrayGet,
        &[tha[1], j_mul2],
        iv_f(0, 1000),
        sp(),
    )?;
    let (_, acc_next) = b.emit_prim(tbb, PrimOp::Add, &[tpb[1], g_bad2], iv_f(0, 2000), sp())?;
    let (_, jb_next) = b.emit_prim(tbb, PrimOp::Add, &[tpb[0], c1], iv_f(0, 33), sp())?;
    let (_, cb) = b.emit_prim(tbb, PrimOp::Lt, &[jb_next, c1], f_bool(), sp())?;
    b.set_region_results(tbb, &[cb, jb_next, acc_next])?;
    let (_, thb) = b.emit_theta(entry, tbb, &[c0, c0], &[iv_f(0, 33), iv_f(0, 2000)], sp())?;

    // Outer `min` Gamma (theta_depth == 0 -> early return in try_emit_reassoc_min_gamma)
    let m_out = emit_min_g(&mut b, entry, PrimOp::Lt, thb[1], n, thb[1], n, false)?;
    b.set_region_results(entry, &[m_out])?;

    let v = jit_run(b, &mut it, fid, &[OwnedWord::int(4)])?;
    assert_eq!(v, 0);
    Ok(())
}

#[test]
fn fast_theta_min_reassoc_and_flat_set_edge_paths() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (entry, pv) = b.create_region(
        RegionKind::Function,
        &[p(iv_f(0, 8)), p(f_bool()), p(EdgeFact::unknown())],
    )?;
    let fid = b.add_function(it.intern("edges"), entry, false, sp())?;
    let n = pv[0];
    let flag = pv[1];
    let unk_idx = pv[2];
    let (_, c0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), iv_f(0, 0), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), iv_f(1, 1), sp())?;
    let (_, c2) = b.emit_const(entry, ConstVal::Int(Int::from(2)), iv_f(2, 2), sp())?;
    let (_, cf0) = b.emit_const(entry, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, ctrue) = b.emit_const(entry, ConstVal::Bool(true), f_bool(), sp())?;

    // Exercise `extract_fused_elem` in `ssa_flat_push.rs` via ElseHandle-fused `ArraySet`
    // for I64, F64, and Word (Bool).
    let a_oob = it.intern("outOfBounds");
    let (_, ai) = b.emit_prim(entry, PrimOp::ArrayMake, &[c0, c1, c2, c2], f_arr_i(), sp())?;
    let (_, af) = b.emit_prim(entry, PrimOp::ArrayMake, &[cf0, cf0], f_arr_f(), sp())?;
    let (_, ab) = b.emit_prim(entry, PrimOp::ArrayMake, &[ctrue, ctrue], f_arr_b(), sp())?;
    let (_, fb_arr) = b.emit_prim(entry, PrimOp::ArrayMake, &[], f_arr_i(), sp())?;
    let mut emit_else_set = |arr: ValueId,
                             val: ValueId,
                             arr_f: EdgeFact,
                             val_f: EdgeFact|
     -> Result<ValueId, Box<dyn Error>> {
        let (eb, ebp) = b.create_region(
            RegionKind::ElseBody,
            &[p(arr_f.clone()), p(iv_f(0, 8)), p(val_f.clone())],
        )?;
        let mut imp = arr_f.clone();
        imp.purity = Purity::Impure;
        let (_, sv) = b.emit_prim(eb, PrimOp::ArraySet, &[ebp[0], ebp[1], ebp[2]], imp, sp())?;
        b.set_region_results(eb, &[sv])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                p(EdgeFact::unknown()),
                p(arr_f.clone()),
                p(iv_f(0, 8)),
                p(val_f),
            ],
        )?;
        b.set_region_results(eh, &[fb_arr])?;
        let (_, outs) = b.emit_else_handle(
            entry,
            eb,
            &[ElseArm {
                atom: a_oob,
                handler: eh,
            }],
            None,
            &[arr, c0, val],
            &[arr_f],
            sp(),
        )?;
        Ok(outs[0])
    };
    let ai2 = emit_else_set(ai, c1, f_arr_i(), iv_f(1, 1))?;
    let _af2 = emit_else_set(af, cf0, f_arr_f(), f_f64())?;
    let _ab2 = emit_else_set(ab, unk_idx, f_arr_b(), EdgeFact::unknown())?;

    // Loop 1: inclusive `<=` reading `ai2` at BOTH `j` and `j + 1` (hits `.and_modify` + `inclusive` +1)
    // + `min(up, c1) + left` (carried pending_add) + nested Gamma with forwarded `j` (`resolve_alias` + `theta_rid != ThetaBody`)
    // + non-min Gammas (param sel, Not sel, non-empty branch) + >6-term min chain.
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 8)), p(iv_f(0, 500))])?;
    let (_, g0) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ai2, tp1[0]], iv_f(0, 500), sp())?;
    let (_, jp1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], iv_f(0, 9), sp())?;
    let (_, g1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ai2, jp1], iv_f(0, 500), sp())?;

    // `min(g0, c1) + tp1[1]` combined in outer min with `g1` -> exercises carried `pending_add`!
    let m_base = emit_min_g(&mut b, tb1, PrimOp::Lt, g0, c1, g0, c1, false)?;
    let (_, m_plus_carried) =
        b.emit_prim(tb1, PrimOp::Add, &[m_base, tp1[1]], iv_f(0, 500), sp())?;
    let m_carried_off = emit_min_g(
        &mut b,
        tb1,
        PrimOp::Lt,
        m_plus_carried,
        g1,
        m_plus_carried,
        g1,
        false,
    )?;

    // Nested Gamma forwarding `tp1[0]` -> exercises `resolve_alias` and `theta_rid != ThetaBody`!
    let (gn_f, gn_fp) = b.create_region(RegionKind::GammaBranch, &[p(iv_f(0, 8))])?;
    let (_, gn_r0) = b.emit_prim(gn_f, PrimOp::ArrayGet, &[ai2, gn_fp[0]], iv_f(0, 500), sp())?;
    let m_in_g = emit_min_g(&mut b, gn_f, PrimOp::Lt, gn_r0, c2, gn_r0, c2, false)?;
    b.set_region_results(gn_f, &[m_in_g])?;
    let (gn_t, gn_tp) = b.create_region(RegionKind::GammaBranch, &[p(iv_f(0, 8))])?;
    let (_, gn_r1) = b.emit_prim(gn_t, PrimOp::Add, &[gn_tp[0], c1], iv_f(0, 500), sp())?;
    b.set_region_results(gn_t, &[gn_r1])?;
    let (_, _g_nest) = b.emit_gamma(tb1, flag, &[tp1[0]], &[gn_f, gn_t], &[iv_f(0, 500)], sp())?;

    // Non-min Gamma with `Not(flag)` selector + param `flag` selector
    let (_, nflag) = b.emit_prim(tb1, PrimOp::Not, &[flag], f_bool(), sp())?;
    let (gnf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gnf, &[c0])?;
    let (gnt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gnt, &[c1])?;
    let (_, _g_not) = b.emit_gamma(tb1, nflag, &[], &[gnf, gnt], &[iv_f(0, 500)], sp())?;
    let (gpf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gpf, &[c0])?;
    let (gpt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gpt, &[c1])?;
    let (_, _g_par) = b.emit_gamma(tb1, flag, &[], &[gpf, gpt], &[iv_f(0, 500)], sp())?;

    // 7-term min chain (> MAX_MIN_TERMS=6) -> hits `out.len() >= MAX_MIN_TERMS`
    let mut mc = emit_min_g(&mut b, tb1, PrimOp::Lt, g0, tp1[1], g0, tp1[1], false)?;
    for _ in 0..6 {
        mc = emit_min_g(&mut b, tb1, PrimOp::Lt, mc, g1, mc, g1, false)?;
    }
    // `Add(tp1[1], c1)` inside a min Gamma hits `is_min_gamma_val` RegionParam false return!
    let (_, p_plus_1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[1], c1], iv_f(0, 500), sp())?;
    let _m_add_param = emit_min_g(&mut b, tb1, PrimOp::Lt, p_plus_1, g1, p_plus_1, g1, false)?;
    let (_, next_acc) = b.emit_prim(tb1, PrimOp::Add, &[m_carried_off, mc], iv_f(0, 500), sp())?;
    let (_, cond1) = b.emit_prim(tb1, PrimOp::Le, &[jp1, c1], f_bool(), sp())?;
    b.set_region_results(tb1, &[cond1, jp1, next_acc])?;
    let (_, th1) = b.emit_theta(entry, tb1, &[c0, c1], &[iv_f(0, 9), iv_f(0, 500)], sp())?;

    // Loop 2: exercises `match_iv_plus_const` & `const_small_offset` rejection arms + boxed idx_v
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 8)), p(iv_f(0, 500))])?;
    let (_, _g_param_idx) = b.emit_prim(tb2, PrimOp::ArrayGet, &[ai2, n], iv_f(0, 500), sp())?;
    let (_, _g_unk_idx) =
        b.emit_prim(tb2, PrimOp::ArrayGet, &[ai2, unk_idx], iv_f(0, 500), sp())?;
    let (_, c1_p_c2) = b.emit_prim(tb2, PrimOp::Add, &[c1, c2], iv_f(0, 10), sp())?;
    let (_, _g_no_iv) = b.emit_prim(tb2, PrimOp::ArrayGet, &[ai2, c1_p_c2], iv_f(0, 500), sp())?;
    let (_, iv_p_n) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], n], iv_f(0, 20), sp())?;
    let (_, _g_iv_param) =
        b.emit_prim(tb2, PrimOp::ArrayGet, &[ai2, iv_p_n], iv_f(0, 500), sp())?;
    let (_, iv_p_expr) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1_p_c2], iv_f(0, 20), sp())?;
    let (_, _g_iv_expr) =
        b.emit_prim(tb2, PrimOp::ArrayGet, &[ai2, iv_p_expr], iv_f(0, 500), sp())?;
    let (_, j2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], iv_f(0, 9), sp())?;
    let (_, cond2) = b.emit_prim(tb2, PrimOp::Lt, &[j2, c1], f_bool(), sp())?;
    b.set_region_results(tb2, &[cond2, j2, tp2[1]])?;
    let (_, th2) = b.emit_theta(entry, tb2, &[c0, th1[1]], &[iv_f(0, 9), iv_f(0, 500)], sp())?;

    // Loop 3: > 64 nodes -> hits `node_count > MAX_FAST_LOOP_NODES`
    let (tb3, tp3) = b.create_region(RegionKind::ThetaBody, &[p(iv_f(0, 8)), p(iv_f(0, 500))])?;
    let mut cur = tp3[1];
    for _ in 0..66 {
        cur = b
            .emit_prim(tb3, PrimOp::Add, &[cur, c0], iv_f(0, 500), sp())?
            .1;
    }
    let (_, j3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], c1], iv_f(0, 9), sp())?;
    let (_, cond3) = b.emit_prim(tb3, PrimOp::Lt, &[j3, c1], f_bool(), sp())?;
    b.set_region_results(tb3, &[cond3, j3, cur])?;
    let (_, th3) = b.emit_theta(entry, tb3, &[c0, th2[1]], &[iv_f(0, 9), iv_f(0, 500)], sp())?;

    b.set_region_results(entry, &[th3[1]])?;
    let out = jit_run(
        b,
        &mut it,
        fid,
        &[OwnedWord::int(0), OwnedWord::bool(false), OwnedWord::int(0)],
    )?;
    assert!(out >= 0);
    Ok(())
}

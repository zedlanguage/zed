//! End-to-end soundness, CLIF-elision, and poisoned-heap `rc == 1` oracle tests
//! for UMP-1B (`zed_codegen::ssa_ump_elide`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif, dump_module_clif_with_share_roots,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ShareRoots, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn map_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn rec_arr_int_f(fx: zed_intern::SymId, fy: zed_intern::SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![
        (fx, ZirType::Array(Box::new(ZirType::Int))),
        (fy, ZirType::Int),
    ]))
}

fn run_jit_poison(
    m: &ZirModule,
) -> Result<(Word, zed_codegen::ssa_lower::UmpElisionStats), Box<dyn Error>> {
    let rc = plan_module_rc(m)?;
    let jit = JitModule::compile(m, &rc, JitConfig::default())?;
    let stats = jit.ump_stats();
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut ctx)?;
    let raw = out.as_raw_word();
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "poisoned-heap rc==1 oracle tripped!"
    );
    assert_eq!(ctx.heap.live_objects(), 0, "heap object leak detected!");
    Ok((raw, stats))
}

#[test]
fn elides_cow_dismantle_unique_and_shared_drops_with_zero_poison_trips() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let fx = it.intern("x");
    let fy = it.intern("y");

    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);
    let (_, k0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, k1) = mb.emit_const(mr, ConstVal::Int(Int::from(10)), i64_f(), sp)?;
    let (_, k2) = mb.emit_const(mr, ConstVal::Int(Int::from(25)), i64_f(), sp)?;
    let (_, kf1) = mb.emit_const(mr, ConstVal::F64(zed_num::CanonF64::new(1.5)), f64_f(), sp)?;
    let (_, kf2) = mb.emit_const(mr, ConstVal::F64(zed_num::CanonF64::new(2.5)), f64_f(), sp)?;
    let (_, kx) = mb.emit_const(
        mr,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        mr,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;

    // 1. Unique FlatI64 ArrayPush + ArraySet + Unique Drop
    let (_, a0) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1], arr_i64_f(), sp)?;
    let (_, a1) = mb.emit_prim(mr, PrimOp::ArrayPush, &[a0, k2], arr_i64_f(), sp)?;
    let (_, a2) = mb.emit_prim(mr, PrimOp::ArraySet, &[a1, k0, k2], arr_i64_f(), sp)?;
    let (_, alen) = mb.emit_prim(mr, PrimOp::ArrayLen, &[a2], i64_f(), sp)?;

    // 2. Unique FlatF64 ArrayPush + ArraySet + Unique Drop
    let (_, fa0) = mb.emit_prim(mr, PrimOp::ArrayMake, &[kf1], arr_f64_f(), sp)?;
    let (_, fa1) = mb.emit_prim(mr, PrimOp::ArrayPush, &[fa0, kf2], arr_f64_f(), sp)?;
    let (_, fa2) = mb.emit_prim(mr, PrimOp::ArraySet, &[fa1, k0, kf2], arr_f64_f(), sp)?;
    let (_, falen) = mb.emit_prim(mr, PrimOp::ArrayLen, &[fa2], i64_f(), sp)?;

    // 3. Unique MapMake + MapSet + MapLen + Unique Drop
    let (_, mp0) = mb.emit_prim(mr, PrimOp::MapMake, &[k1, k2], map_i64_f(), sp)?;
    let (_, mp1) = mb.emit_prim(mr, PrimOp::MapSet, &[mp0, k2, k1], map_i64_f(), sp)?;
    let (_, mplen) = mb.emit_prim(mr, PrimOp::MapLen, &[mp1], i64_f(), sp)?;

    // 4. Unique RecordMake (with heap field!) + RecordWith + RecordGet (DismantleTake elision!)
    let (_, rf_arr0) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1], arr_i64_f(), sp)?;
    let (_, rf_arr1) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1, k2, k2], arr_i64_f(), sp)?;
    let (_, r0) = mb.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, rf_arr0, ky, k2],
        rec_arr_int_f(fx, fy),
        sp,
    )?;
    let (_, r1) = mb.emit_prim(
        mr,
        PrimOp::RecordWith(fx),
        &[r0, rf_arr1],
        rec_arr_int_f(fx, fy),
        sp,
    )?;
    let (_, rx_arr) = mb.emit_prim(mr, PrimOp::RecordGet(fx), &[r1], arr_i64_f(), sp)?;
    let (_, rx) = mb.emit_prim(mr, PrimOp::ArrayLen, &[rx_arr], i64_f(), sp)?;

    // 5. Unique array after reading length + extra Dup/Dup/Drop/Drop pair exercised in sub-check below
    let (_, sh) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k1, k2], arr_i64_f(), sp)?;
    let (_, sh_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[sh], i64_f(), sp)?;

    let (_, s1) = mb.emit_prim(mr, PrimOp::Add, &[alen, falen], i64_f(), sp)?;
    let (_, s2) = mb.emit_prim(mr, PrimOp::Add, &[s1, mplen], i64_f(), sp)?;
    let (_, s3) = mb.emit_prim(mr, PrimOp::Add, &[s2, rx], i64_f(), sp)?;
    let (_, tot) = mb.emit_prim(mr, PrimOp::Add, &[s3, sh_len], i64_f(), sp)?;
    mb.set_region_results(mr, &[tot])?;

    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let clif_ump = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let mut m_no_ump = m.clone();
    m_no_ump.cryptosafe_funcs.push(mf);
    let rc_no_ump = plan_module_rc(&m_no_ump)?;
    let clif_no_ump = dump_module_clif(
        &m_no_ump,
        &rc_no_ump,
        AtomTable::default(),
        OptLevel::Speed,
        true,
    )?;
    let bxor_ump = clif_ump.matches("bxor").count();
    let bxor_no_ump = clif_no_ump.matches("bxor").count();
    assert!(
        bxor_ump < bxor_no_ump,
        "expected UMP CoW elision to remove bxor rc==1 checks (ump={bxor_ump}, no_ump={bxor_no_ump})"
    );
    let (raw, stats) = run_jit_poison(&m)?;
    // alen(2) + falen(2) + mplen(2) + rx(3) + sh_len(2) = 11
    assert_eq!(raw.as_int(), Some(11));
    assert!(
        stats.cow_checks_elided >= 5,
        "expected >=5 CoW checks elided, got {stats:?}"
    );
    assert!(
        stats.dismantle_checks_elided >= 1,
        "expected >=1 DismantleTake check elided, got {stats:?}"
    );
    assert!(
        stats.unique_drops_elided >= 2,
        "expected >=2 unique drops elided, got {stats:?}"
    );

    // 6. Branchless KnownShared drop (exact_rc >= 2): Dup, Dup, Drop, Drop on fresh non-escaped array
    let mut mb2 = ModuleBuilder::new();
    let (mf2, mr2, _) = mb2.begin_function(f_main, &[], true, sp)?;
    mb2.set_entry(mf2);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_b_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let (_, k2a) = mb2.emit_const(mr2, ConstVal::Bool(true), bool_f, sp)?;
    let (n_mk, a_sd) = mb2.emit_prim(mr2, PrimOp::ArrayMake, &[k2a], arr_b_f, sp)?;
    let (_, l_sd) = mb2.emit_prim(mr2, PrimOp::ArrayLen, &[a_sd], i64_f(), sp)?;
    mb2.set_region_results(mr2, &[l_sd])?;
    let m2 = mb2.finish();
    let mut rc2 = plan_module_rc(&m2)?;
    if let Some(nops) = rc2.node_ops.get_mut(n_mk) {
        nops.post.insert(0, zed_zir::RcOp::Dup(a_sd));
        nops.post.insert(1, zed_zir::RcOp::Dup(a_sd));
        nops.post.insert(2, zed_zir::RcOp::Drop(a_sd));
        nops.post.insert(3, zed_zir::RcOp::Drop(a_sd));
    }
    let clif2 = dump_module_clif(&m2, &rc2, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        clif2.contains("select"),
        "expected branchless KnownShared decrement select in CLIF:\n{clif2}"
    );
    let jit2 = JitModule::compile(&m2, &rc2, JitConfig::default())?;
    let mut ctx2 = RtContext::new(256);
    ctx2.heap.set_assert_unique_poison(true);
    let out2 = jit2.call_entry_owned(&mut ctx2)?;
    assert_eq!(out2.as_raw_word().as_int(), Some(1));
    ctx2.heap.release(out2)?;
    assert_eq!(ctx2.heap.unique_poison_trips(), 0);
    assert_eq!(ctx2.heap.live_objects(), 0);
    assert!(
        jit2.ump_stats().shared_drops_elided >= 2,
        "expected >=2 KnownShared branchless drops elided, got {:?}",
        jit2.ump_stats()
    );
    assert!(jit2.ump_stats().unique_drops_elided >= 1);
    Ok(())
}

#[test]
fn blocks_elision_on_cryptosafe_atomic_and_stack_excluded_values() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let fx = it.intern("x");
    let fy = it.intern("y");

    // 1. @cryptosafe isolation: ZERO UMP elisions!
    let mut mb_ct = ModuleBuilder::new();
    let (mf_ct, mr_ct, _) = mb_ct.begin_function(f_main, &[], true, sp)?;
    mb_ct.set_entry(mf_ct);
    let (_, k0) = mb_ct.emit_const(mr_ct, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, k7) = mb_ct.emit_const(mr_ct, ConstVal::Int(Int::from(7)), i64_f(), sp)?;
    let (_, a0) = mb_ct.emit_prim(mr_ct, PrimOp::ArrayMake, &[k7], arr_i64_f(), sp)?;
    let (_, a1) = mb_ct.emit_prim(mr_ct, PrimOp::ArraySet, &[a0, k0, k7], arr_i64_f(), sp)?;
    let (_, l) = mb_ct.emit_prim(mr_ct, PrimOp::ArrayLen, &[a1], i64_f(), sp)?;
    mb_ct.set_region_results(mr_ct, &[l])?;
    let mut m_ct = mb_ct.finish();
    m_ct.cryptosafe_funcs.push(mf_ct);
    let (raw_ct, stats_ct) = run_jit_poison(&m_ct)?;
    assert_eq!(raw_ct.as_int(), Some(1));
    assert_eq!(stats_ct.cow_checks_elided, 0);
    assert_eq!(stats_ct.unique_drops_elided, 0);
    assert_eq!(stats_ct.shared_drops_elided, 0);

    // 2. Atomic ShareRoots isolation: ZERO elisions on atomic array!
    let mut m_at = m_ct.clone();
    m_at.cryptosafe_funcs.clear();
    let mut roots = ShareRoots::new();
    roots.shared_values.insert(a0);
    roots.shared_values.insert(a1);
    let rc_at = plan_module_rc(&m_at)?;
    let clif_at = dump_module_clif_with_share_roots(
        &m_at,
        &rc_at,
        AtomTable::default(),
        OptLevel::Speed,
        true,
        &roots,
    )?;
    assert!(
        clif_at.matches("bxor").count() > 0,
        "atomic array ArraySet must retain runtime CoW bxor guard"
    );
    let jit_at = JitModule::compile_with_share_roots(&m_at, &rc_at, JitConfig::default(), &roots)?;
    assert_eq!(jit_at.ump_stats().cow_checks_elided, 0);
    assert_eq!(jit_at.ump_stats().unique_drops_elided, 0);
    assert_eq!(jit_at.ump_stats().shared_drops_elided, 0);

    // 3. Stack-excluded FrameCallable + empty ArrayMake([]) through Gamma, Theta, ElseHandle, LoadParam
    let mut mb_st = ModuleBuilder::new();
    let oob = it.intern("out_of_bounds");
    let (mf_st, mr_st, _) = mb_st.begin_function(f_main, &[], true, sp)?;
    mb_st.set_entry(mf_st);
    let (_, c_true) = mb_st.emit_const(
        mr_st,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, c0) = mb_st.emit_const(mr_st, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, c9) = mb_st.emit_const(mr_st, ConstVal::Int(Int::from(9)), i64_f(), sp)?;
    let (_, empty_arr) = mb_st.emit_prim(mr_st, PrimOp::ArrayMake, &[], arr_i64_f(), sp)?;

    // Gamma forwarding stack empty array (Bool false=0 -> branch 0, true=1 -> branch 1)
    let (g_then, _) = mb_st.create_region(RegionKind::GammaBranch, &[])?;
    mb_st.set_region_results(g_then, &[empty_arr])?;
    let (g_else, _) = mb_st.create_region(RegionKind::GammaBranch, &[])?;
    let (_, heap_arr) = mb_st.emit_prim(g_else, PrimOp::ArrayMake, &[c9], arr_i64_f(), sp)?;
    mb_st.set_region_results(g_else, &[heap_arr])?;
    let (_, g_out) = mb_st.emit_gamma(mr_st, c_true, &[], &[g_else, g_then], &[arr_i64_f()], sp)?;

    // ElseHandle forwarding array + Fused ElseHandle(ArraySet)
    let (eb, _) = mb_st.create_region(RegionKind::ElseBody, &[])?;
    mb_st.set_region_results(eb, &[g_out[0]])?;
    let (eh, _) = mb_st.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, fb_arr) = mb_st.emit_prim(eh, PrimOp::ArrayMake, &[c9], arr_i64_f(), sp)?;
    mb_st.set_region_results(eh, &[fb_arr])?;
    let (ed, _) = mb_st.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, df_arr) = mb_st.emit_prim(ed, PrimOp::ArrayMake, &[c9], arr_i64_f(), sp)?;
    mb_st.set_region_results(ed, &[df_arr])?;
    let (_, e_out) = mb_st.emit_else_handle(
        mr_st,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[arr_i64_f()],
        sp,
    )?;

    // Theta forwarding stack-derived array across 1 iteration
    let (tb, tps) = mb_st.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(arr_i64_f()), ParamSpec::new(i64_f())],
    )?;
    let (_, t_false) = mb_st.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, t_load) = mb_st.emit_load_param(tb, 0, arr_i64_f(), sp)?;
    mb_st.set_region_results(tb, &[t_false, t_load, tps[1]])?;
    let (_, th_out) = mb_st.emit_theta(mr_st, tb, &[e_out[0], c0], &[arr_i64_f(), i64_f()], sp)?;
    let (_, th_len) = mb_st.emit_prim(mr_st, PrimOp::ArrayLen, &[th_out[0]], i64_f(), sp)?;

    // Fused ElseHandle(ArraySet) on a Unique array moved into ElseBody (exercises ssa_flat_else.rs UMP hook!)
    let set_union_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(oob)),
    ]));
    let (_, u_arr) = mb_st.emit_prim(mr_st, PrimOp::ArrayMake, &[c9], arr_i64_f(), sp)?;
    let (eb2, _) = mb_st.create_region(RegionKind::ElseBody, &[])?;
    let (_, set_u) = mb_st.emit_prim(eb2, PrimOp::ArraySet, &[u_arr, c0, c9], set_union_f, sp)?;
    mb_st.set_region_results(eb2, &[set_u])?;
    let (eh2, _) = mb_st.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, fb2) = mb_st.emit_prim(eh2, PrimOp::ArrayMake, &[c0], arr_i64_f(), sp)?;
    mb_st.set_region_results(eh2, &[fb2])?;
    let (_, e2_out) = mb_st.emit_else_handle(
        mr_st,
        eb2,
        &[ElseArm {
            atom: oob,
            handler: eh2,
        }],
        None,
        &[],
        &[arr_i64_f()],
        sp,
    )?;
    let (_, e2_len) = mb_st.emit_prim(mr_st, PrimOp::ArrayLen, &[e2_out[0]], i64_f(), sp)?;

    // Non-escaping FrameCallable lambda + RecordGet dismantle
    let (lam_reg, lps) = mb_st.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_f())])?;
    let (_, lc9) = mb_st.emit_const(lam_reg, ConstVal::Int(Int::from(9)), i64_f(), sp)?;
    let (_, lp_inc) = mb_st.emit_prim(lam_reg, PrimOp::Add, &[lps[0], lc9], i64_f(), sp)?;
    mb_st.set_region_results(lam_reg, &[lp_inc])?;
    let (_, clo) = mb_st.emit_lambda(
        mr_st,
        lam_reg,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp,
    )?;
    let (_, clo_res) =
        mb_st.emit_apply(mr_st, ApplyTarget::Indirect, &[clo, c0], &[i64_f()], sp)?;

    let (_, kxs) = mb_st.emit_const(
        mr_st,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, kys) = mb_st.emit_const(
        mr_st,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let (_, r0) = mb_st.emit_prim(
        mr_st,
        PrimOp::RecordMake,
        &[kxs, c9, kys, c0],
        EdgeFact::typed(ZirType::Record(vec![
            (fx, ZirType::Int),
            (fy, ZirType::Int),
        ])),
        sp,
    )?;
    let (_, rx) = mb_st.emit_prim(mr_st, PrimOp::RecordGet(fx), &[r0], i64_f(), sp)?;

    let (_, s1) = mb_st.emit_prim(mr_st, PrimOp::Add, &[th_len, e2_len], i64_f(), sp)?;
    let (_, s2) = mb_st.emit_prim(mr_st, PrimOp::Add, &[s1, clo_res[0]], i64_f(), sp)?;
    let (_, tot) = mb_st.emit_prim(mr_st, PrimOp::Add, &[s2, rx], i64_f(), sp)?;
    mb_st.set_region_results(mr_st, &[tot])?;

    let m_st = mb_st.finish();
    let (raw_st, stats_st) = run_jit_poison(&m_st)?;
    // th_len(0) + e2_len(1) + clo_res(9) + rx(9) = 19
    assert_eq!(raw_st.as_int(), Some(19));
    assert!(
        stats_st.cow_checks_elided >= 1,
        "expected fused ElseHandle ArraySet CoW check elided, got {stats_st:?}"
    );
    Ok(())
}

#[test]
fn boxed_word_array_set_and_dynamic_fallback_preserve_semantics() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    // Dynamic exported parameter array + unknown value (tests boxed Word non-elided + elided paths!)
    let (mf, mr, mps) = mb.begin_function(
        f_main,
        &[
            ParamSpec::new(arr_i64_f()),
            ParamSpec::new(EdgeFact::unknown()),
        ],
        true,
        sp,
    )?;
    mb.set_entry(mf);
    let (_, k0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, k5) = mb.emit_const(mr, ConstVal::Int(Int::from(5)), i64_f(), sp)?;
    let (_, kt) = mb.emit_const(mr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    // 1. Dynamic array via LoadParam + boxed unknown value -> NOT elided
    let (_, lp0) = mb.emit_load_param(mr, 0, arr_i64_f(), sp)?;
    let (_, d1) = mb.emit_prim(mr, PrimOp::ArraySet, &[lp0, k0, mps[1]], arr_i64_f(), sp)?;
    let (_, dl) = mb.emit_prim(mr, PrimOp::ArrayLen, &[d1], i64_f(), sp)?;
    // 2. Fresh Unique array routed through Gamma -> exercises Gamma arm of may_originate_on_stack
    let (gf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, af) = mb.emit_prim(gf, PrimOp::ArrayMake, &[k5], arr_i64_f(), sp)?;
    mb.set_region_results(gf, &[af])?;
    let (gt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, at) = mb.emit_prim(gt, PrimOp::ArrayMake, &[k5], arr_i64_f(), sp)?;
    mb.set_region_results(gt, &[at])?;
    let (_, gm) = mb.emit_gamma(mr, kt, &[], &[gf, gt], &[arr_i64_f()], sp)?;
    let (_, u1) = mb.emit_prim(mr, PrimOp::ArraySet, &[gm[0], k0, mps[1]], arr_i64_f(), sp)?;
    let (_, ul) = mb.emit_prim(mr, PrimOp::ArrayLen, &[u1], i64_f(), sp)?;
    let (_, sum) = mb.emit_prim(mr, PrimOp::Add, &[dl, ul], i64_f(), sp)?;
    mb.set_region_results(mr, &[sum])?;

    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let mut ctx = RtContext::new(256);
    ctx.heap.set_assert_unique_poison(true);
    let el3 = zed_rt::OwnedWord::int(3);
    let in_arr = ctx.heap.alloc_array_owned(&[&el3])?;
    let in_val = zed_rt::OwnedWord::int(42);
    let out = jit.call_func_owned(mf, &mut ctx, &[&in_arr, &in_val])?;
    assert_eq!(out.as_raw_word().as_int(), Some(2));
    ctx.heap.release(out)?;
    ctx.heap.release(in_arr)?;
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    assert!(jit.ump_stats().cow_checks_elided >= 1);
    Ok(())
}

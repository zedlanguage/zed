//! Targeted branch-coverage tests for `rc_outcomes`, `rc_outcomes_atoms`,
//! `rc_outcomes_row`, and `rc_outcomes_map` (§2.4.1 outcome analysis).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ModuleOutcomes, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn outcomes_fixpoint_cap_and_missing_summary_fallback() -> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("err");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(err_a))]));

    // 1. 10-function acyclic chain (h0 -> h1 -> ... -> h9) propagating #err across
    //    > MAX_SCC_FIXPOINT_ITERS (8) rounds -> triggers `rc_outcomes_atoms.rs` cap.
    let mut b_chain = ModuleBuilder::new();
    let mut chain_fids = Vec::new();
    let mut chain_regs = Vec::new();
    let mut chain_ps = Vec::new();
    for i in 0..10usize {
        let (fid, rid, ps) = b_chain.begin_function(
            interner.intern(&format!("chain_{i}")),
            &[ParamSpec::new(map_f.clone())],
            false,
            sp,
        )?;
        chain_fids.push(fid);
        chain_regs.push(rid);
        chain_ps.push(ps);
    }
    let (_, ce) = b_chain.emit_const(chain_regs[9], ConstVal::Atom(err_a), err_f.clone(), sp)?;
    b_chain.set_region_results(chain_regs[9], &[ce])?;
    for i in 0..9usize {
        let (_, call_o) = b_chain.emit_apply(
            chain_regs[i],
            ApplyTarget::Direct(chain_fids[i + 1]),
            &[chain_ps[i][0]],
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b_chain.set_region_results(chain_regs[i], &[call_o[0]])?;
    }
    let m_chain = b_chain.finish();
    let plan_chain = plan_module_rc(&m_chain)?;
    verify_rc_balance(&m_chain, &plan_chain)?;
    // Also exercise `ModuleOutcomes::default().node_possible_atoms` on a Direct Apply (None branch).
    let first_nid = m_chain.regions.get(chain_regs[0]).unwrap().nodes[0];
    assert!(plan_chain.restituted_call(first_nid).is_none());
    let (empty_atoms, unk) = ModuleOutcomes::default().node_possible_atoms(&m_chain, first_nid);
    assert!(empty_atoms.is_empty() && unk);

    // 2. 10-function cyclic recursive SCC (g0 -> g1 -> ... -> g9 -> g0):
    //    g9 spends `m` before returning `#err`; g0..g8 call g_{i+1} in one Gamma arm
    //    and return `#err` in the other arm (so all `possible_atoms` converge to {#err}
    //    in 1 round, while `untouched_by_tag` takes 10 rounds > MAX_SCC_FIXPOINT_ITERS = 8!).
    let mut b_cyc = ModuleBuilder::new();
    let mut fids = Vec::new();
    let mut regs = Vec::new();
    let mut ps_all = Vec::new();
    for i in 0..10usize {
        let (fid, rid, ps) = b_cyc.begin_function(
            interner.intern(&format!("cyc_{i}")),
            &[
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        fids.push(fid);
        regs.push(rid);
        ps_all.push(ps);
    }
    for i in 0..10usize {
        let next_fid: FuncId = fids[(i + 1) % 10];
        let rid = regs[i];
        let ps = &ps_all[i];
        let (b0, _) = b_cyc.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c0) = b_cyc.emit_const(b0, ConstVal::Atom(err_a), err_f.clone(), sp)?;
        if i == 9 {
            // Spend `ps[0]` before returning `#err`!
            let (_, _sp) = b_cyc.emit_prim(
                b0,
                PrimOp::MapSet,
                &[ps[0], ps[1], ps[1]],
                map_f.clone(),
                sp,
            )?;
        }
        b_cyc.set_region_results(b0, &[c0])?;
        let (b1, _) = b_cyc.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call_o) = b_cyc.emit_apply(
            b1,
            ApplyTarget::Direct(next_fid),
            &[ps[0], ps[1], ps[2]],
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b_cyc.set_region_results(b1, &[call_o[0]])?;
        let (b2, _) = b_cyc.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ms) = b_cyc.emit_prim(
            b2,
            PrimOp::MapSet,
            &[ps[0], ps[1], ps[1]],
            map_f.clone(),
            sp,
        )?;
        b_cyc.set_region_results(b2, &[ms])?;
        let (_, g_flat) = b_cyc.emit_gamma(
            rid,
            ps[1],
            &[],
            &[b0, b1, b2],
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b_cyc.set_region_results(rid, &[g_flat[0]])?;
    }
    let m_cyc = b_cyc.finish();
    let plan_cyc = plan_module_rc(&m_cyc)?;
    verify_rc_balance(&m_cyc, &plan_cyc)?;
    // After hitting MAX_SCC_FIXPOINT_ITERS, conservative fallback clears untouched_by_tag.
    assert!(
        !plan_cyc
            .outcomes()
            .func_summary(fids[0])
            .unwrap()
            .is_param_untouched(0, err_a)
    );
    Ok(())
}

#[test]
fn outcomes_row_all_closures_and_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let map_nf_f = EdgeFact::typed(ZirType::Union(vec![map_t.clone(), ZirType::Atom(Some(nf))]));
    let two_err_f = EdgeFact::typed(ZirType::Union(vec![
        map_t,
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();

    // Helper A: 2-owned-param callee returning `#nf` untouched on both params.
    let (fid_two_p, r_tp, p_tp) = b.begin_function(
        interner.intern("two_owned_nf"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (btp0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cnf_tp) = b.emit_const(btp0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(btp0, &[cnf_tp])?;
    let (btp1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m_tp0) = b.emit_prim(
        btp1,
        PrimOp::MapSet,
        &[p_tp[0], p_tp[2], p_tp[2]],
        map_f.clone(),
        sp,
    )?;
    let (_, _m_tp1) = b.emit_prim(
        btp1,
        PrimOp::MapSet,
        &[p_tp[1], p_tp[2], p_tp[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(btp1, &[m_tp0])?;
    let (_, g_tp) = b.emit_gamma(
        r_tp,
        p_tp[3],
        &[],
        &[btp0, btp1],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(r_tp, &[g_tp[0]])?;

    // Helper B: callee returning `#nf` untouched, `#bad` SPENT (for join_else_present line 445).
    let (fid_nf_ok_bad_spent, r_ns, p_ns) = b.begin_function(
        interner.intern("nf_ok_bad_spent"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bns0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf_ns) = b.emit_const(bns0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(bns0, &[c_nf_ns])?;
    let (bns1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _ms_ns) = b.emit_prim(
        bns1,
        PrimOp::MapSet,
        &[p_ns[0], p_ns[1], p_ns[1]],
        map_f.clone(),
        sp,
    )?;
    let (_, c_bad_ns) = b.emit_const(bns1, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(bns1, &[c_bad_ns])?;
    let (_, g_ns) = b.emit_gamma(
        r_ns,
        p_ns[2],
        &[],
        &[bns0, bns1],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r_ns, &[g_ns[0]])?;

    // Helper C: callee returning `#nf` untouched AND `#bad` untouched (for join_else_present lines 453/461).
    let (fid_both_ok, r_bo, p_bo) = b.begin_function(
        interner.intern("both_ok"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bbo0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf_bo) = b.emit_const(bbo0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(bbo0, &[c_nf_bo])?;
    let (bbo1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_bad_bo) = b.emit_const(bbo1, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(bbo1, &[c_bad_bo])?;
    let (bbo2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ms_bo) = b.emit_prim(
        bbo2,
        PrimOp::MapSet,
        &[p_bo[0], p_bo[1], p_bo[1]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(bbo2, &[ms_bo])?;
    let (_, g_bo) = b.emit_gamma(
        r_bo,
        p_bo[2],
        &[],
        &[bbo0, bbo1, bbo2],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r_bo, &[g_bo[0]])?;

    // 1. Function exercising ALL missed `enter_param_region`, `non_result_node_spends`,
    //    `eval_result_node_row`, `push_gamma_row_steps`, `push_else_row_steps`, `join_gamma_present`!
    //    Branch 0 emits a local `#nf` so `region_atoms[r1].atoms = {#nf}` is NON-EMPTY!
    let (_, r1, p1) = b.begin_function(
        interner.intern("row_full_sweep"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, outer_nf) = b.emit_const(r1, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    let (_, outer_int) = b.emit_const(r1, ConstVal::Int(Int::from(7)), bounded(7, 7), sp)?;

    let mut brs = Vec::new();
    // b0: local `#nf` -> ensures region_atoms[r1] contains `#nf`!
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l_nf) = b.emit_const(b0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b0, &[l_nf])?;
    brs.push(b0);

    // b1: returns outer atom const (`def.region != rid`, `is_outer_atom == true` -> closure #1)!
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b1, &[outer_nf])?;
    brs.push(b1);

    // b2: returns outer non-atom const (`def.region != rid`, `is_outer_atom == false` -> lines 117-120)!
    let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2, &[outer_int])?;
    brs.push(b2);

    // b3: non-result `LoadParam { index: 0 }` spending forwarded param `bp3[0]` (lines 144-149 + closure #2)!
    let (b3, bp3) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, _lp3) = b.emit_load_param(b3, 0, map_f.clone(), sp)?;
    let (_, c3) = b.emit_const(b3, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b3, &[c3])?;
    let _ = bp3;
    // Wrap b3 inside an inner Gamma that forwards `p1[0]` so `bp3[0]` is tracked!
    let (b3_wrap, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (b3_alt, bp3a) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, ms3a) = b.emit_prim(
        b3_alt,
        PrimOp::MapSet,
        &[bp3a[0], p1[2], p1[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(b3_alt, &[ms3a])?;
    let (_, g3) = b.emit_gamma(
        b3_wrap,
        p1[3],
        &[p1[0]],
        &[b3, b3_alt],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(b3_wrap, &[g3[0]])?;
    brs.push(b3_wrap);

    // b4: non-result `ElseHandle` with `body` NOT mentioning `p1[0]`, `arm` NOT mentioning `p1[0]`,
    //     and `default_arm` mentioning `p1[0]` -> hits lines 165-173 + closures #3 and #4!
    let (b4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb4, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, k4) = b.emit_const(eb4, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    b.set_region_results(eb4, &[k4])?;
    let (ha4, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, k4h) = b.emit_const(ha4, ConstVal::Int(Int::from(2)), bounded(2, 2), sp)?;
    b.set_region_results(ha4, &[k4h])?;
    let (def4, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f.clone())])?;
    let (_, _len4) = b.emit_prim(
        def4,
        PrimOp::MapContains,
        &[p1[0], p1[2]],
        bool_f.clone(),
        sp,
    )?;
    let (_, k4d) = b.emit_const(def4, ConstVal::Int(Int::from(3)), bounded(3, 3), sp)?;
    b.set_region_results(def4, &[k4d])?;
    let (_, _eh4) = b.emit_else_handle(
        b4,
        eb4,
        &[ElseArm {
            atom: nf,
            handler: ha4,
        }],
        Some(def4),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, c4) = b.emit_const(b4, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b4, &[c4])?;
    brs.push(b4);

    // b5: local `Const(Int)` (line 206)!
    let (b5, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ci5) = b.emit_const(b5, ConstVal::Int(Int::from(5)), bounded(5, 5), sp)?;
    b.set_region_results(b5, &[ci5])?;
    brs.push(b5);

    // b6: `Theta` result (line 243)!
    let (b6, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (th6, tp6) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, fls6) = b.emit_const(th6, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th6, &[fls6, tp6[0]])?;
    let (_, th6_o) = b.emit_theta(b6, th6, &[p1[0]], std::slice::from_ref(&map_f), sp)?;
    b.set_region_results(b6, &[th6_o[0]])?;
    brs.push(b6);

    // b7: Direct Apply passing `p1[0]` TWICE (`fid_two_p(p1[0], p1[0], ...)`, line 287)!
    let (b7, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap7) = b.emit_apply(
        b7,
        ApplyTarget::Direct(fid_two_p),
        &[p1[0], p1[0], p1[2], p1[3]],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(b7, &[ap7[0]])?;
    brs.push(b7);

    // b8: Direct Apply returning `#nf` where `p1[0]` is NOT passed (`fid_two_p(p1[1], p1[1], ...)`, line 293)!
    let (b8, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap8) = b.emit_apply(
        b8,
        ApplyTarget::Direct(fid_two_p),
        &[p1[1], p1[1], p1[2], p1[3]],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(b8, &[ap8[0]])?;
    brs.push(b8);

    // b9: 2-output inner Gamma whose output 0 is returned (enters 2-result branches -> line 92)!
    let (b9, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (b9a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c9a) = b.emit_const(b9a, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b9a, &[c9a, p1[2]])?;
    let (b9b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c9b) = b.emit_const(b9b, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b9b, &[c9b, p1[2]])?;
    let (_, g9) = b.emit_gamma(
        b9,
        p1[3],
        &[],
        &[b9a, b9b],
        &[nf_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(b9, &[g9[0]])?;
    brs.push(b9);

    // b10: duplicate forwarded Gamma `&[p1[0], p1[0]]` (line 318)!
    let (b10, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (b10a, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, c10a) = b.emit_const(b10a, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b10a, &[c10a])?;
    let (b10b, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, c10b) = b.emit_const(b10b, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b10b, &[c10b])?;
    let (_, g10) = b.emit_gamma(
        b10,
        p1[3],
        &[p1[0], p1[0]],
        &[b10a, b10b],
        std::slice::from_ref(&nf_f),
        sp,
    )?;
    b.set_region_results(b10, &[g10[0]])?;
    brs.push(b10);

    // b11: duplicate forwarded ElseHandle `&[p1[0], p1[0]]` (line 351)!
    let (b11, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb11, _) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, c11b) = b.emit_const(eb11, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(eb11, &[c11b])?;
    let (ha11, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(nf_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(map_f.clone()),
        ],
    )?;
    let (_, c11h) = b.emit_const(ha11, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(ha11, &[c11h])?;
    let (_, eh11) = b.emit_else_handle(
        b11,
        eb11,
        &[ElseArm {
            atom: nf,
            handler: ha11,
        }],
        None,
        &[p1[0], p1[0]],
        std::slice::from_ref(&nf_f),
        sp,
    )?;
    b.set_region_results(b11, &[eh11[0]])?;
    brs.push(b11);

    // b12: branch spending `p1[0]` and returning `#nf` -> `join_gamma_present` line 402!
    let (b12, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _ms12) = b.emit_prim(
        b12,
        PrimOp::MapSet,
        &[p1[0], p1[2], p1[2]],
        map_f.clone(),
        sp,
    )?;
    let (_, c12) = b.emit_const(b12, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b12, &[c12])?;
    brs.push(b12);

    let (_, g_all) = b.emit_gamma(r1, p1[2], &[], &brs, std::slice::from_ref(&two_err_f), sp)?;
    b.set_region_results(r1, &[g_all[0]])?;

    // 2. Clean function with SOLE node `ArraySet(arr, idx, arr)` -> hits `owned_hits == 2` (line 271)!
    let (_, r_dup_as, p_da) = b.begin_function(
        interner.intern("dup_array_set_sole"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, as_d) = b.emit_prim(
        r_dup_as,
        PrimOp::ArraySet,
        &[p_da[0], p_da[1], p_da[0]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(r_dup_as, &[as_d])?;

    // 3. Unknown-typed owned param passed as Gamma selector -> hits `inputs.first() == Some(&vid)` (line 311)!
    let (_, r_sel, p_sel) = b.begin_function(
        interner.intern("owned_gamma_selector"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (bsel0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cs0) = b.emit_const(bsel0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(bsel0, &[cs0])?;
    let (bsel1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bsel1, &[p_sel[0]])?;
    let (_, g_sel_in) = b.emit_gamma(
        r_sel,
        p_sel[0],
        &[],
        &[bsel0, bsel1],
        std::slice::from_ref(&unk_f),
        sp,
    )?;
    b.set_region_results(r_sel, &[g_sel_in[0]])?;

    // 4. Three `join_else_present` disagreement functions (lines 445, 453, 461)!
    // 4a. body spends `m` on uncaught `#bad`, arm `#nf` leaves `m` untouched and returns `#bad` -> line 445!
    let (_, re1, pe1) = b.begin_function(
        interner.intern("join_else_body_disagree"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_e1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ce1) = b.emit_apply(
        eb_e1,
        ApplyTarget::Direct(fid_nf_ok_bad_spent),
        &[pe1[0], pe1[1], pe1[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb_e1, &[ce1[0]])?;
    let (ha_e1, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, cb_e1) = b.emit_const(ha_e1, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(ha_e1, &[cb_e1])?;
    let (_, eh_e1) = b.emit_else_handle(
        re1,
        eb_e1,
        &[ElseArm {
            atom: nf,
            handler: ha_e1,
        }],
        None,
        &[],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(re1, &[eh_e1[0]])?;

    // 4b. body leaves `m` untouched on uncaught `#bad`, arm `#nf` spends `m` and returns `#bad` -> line 453!
    let (_, re2, pe2) = b.begin_function(
        interner.intern("join_else_arm_disagree"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_e2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ce2) = b.emit_apply(
        eb_e2,
        ApplyTarget::Direct(fid_both_ok),
        &[pe2[0], pe2[1], pe2[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb_e2, &[ce2[0]])?;
    let (ha_e2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, _ms_e2) = b.emit_prim(
        ha_e2,
        PrimOp::MapSet,
        &[pe2[0], pe2[1], pe2[1]],
        map_f.clone(),
        sp,
    )?;
    let (_, cb_e2) = b.emit_const(ha_e2, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(ha_e2, &[cb_e2])?;
    let (_, eh_e2) = b.emit_else_handle(
        re2,
        eb_e2,
        &[ElseArm {
            atom: nf,
            handler: ha_e2,
        }],
        None,
        &[],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(re2, &[eh_e2[0]])?;

    // 4c. `default_arm: Some(def)` where arm `#nf` untouched + `#bad`, `def` spends `m` + `#bad` -> line 461!
    let (_, re3, pe3) = b.begin_function(
        interner.intern("join_else_def_disagree"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_e3, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ce3) = b.emit_apply(
        eb_e3,
        ApplyTarget::Direct(fid_both_ok),
        &[pe3[0], pe3[1], pe3[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb_e3, &[ce3[0]])?;
    let (ha_e3, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, cb_e3) = b.emit_const(ha_e3, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(ha_e3, &[cb_e3])?;
    let (def_e3, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f.clone())])?;
    let (_, _ms_e3) = b.emit_prim(
        def_e3,
        PrimOp::MapSet,
        &[pe3[0], pe3[1], pe3[1]],
        map_f.clone(),
        sp,
    )?;
    let (_, cbd_e3) = b.emit_const(def_e3, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(def_e3, &[cbd_e3])?;
    let (_, eh_e3) = b.emit_else_handle(
        re3,
        eb_e3,
        &[ElseArm {
            atom: nf,
            handler: ha_e3,
        }],
        Some(def_e3),
        &[],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(re3, &[eh_e3[0]])?;

    // 5. `rc_outcomes_map.rs` RESULT-node edge cases:
    //    bad ArraySet/ArrayPop types, non-Union, 2-atom Union, Atom(None), empty Union,
    //    3-branch Gamma, RegionParam scrutinee, IsAnyAtom on 2-atom callee, and
    //    restitutable callee tracing Const(Int), AtomWrap(other), Theta, 2-result Gamma,
    //    outer non-Const, and forwarded ElseHandle with & without default_arm!
    let mut emit_prim_fn = |name: &str,
                            params: &[EdgeFact],
                            op: PrimOp,
                            ins_idx: &[usize],
                            out_f: EdgeFact|
     -> TestRes {
        let specs: Vec<ParamSpec> = params.iter().cloned().map(ParamSpec::new).collect();
        let (_, r, p) = b.begin_function(interner.intern(name), &specs, false, sp)?;
        let ins: Vec<_> = ins_idx.iter().map(|&i| p[i]).collect();
        let (_, v) = b.emit_prim(r, op, &ins, out_f, sp)?;
        b.set_region_results(r, &[v])?;
        Ok(())
    };
    emit_prim_fn(
        "bad_as_type",
        std::slice::from_ref(&int_f),
        PrimOp::ArraySet,
        &[0, 0, 0],
        arr_oob_f.clone(),
    )?;
    emit_prim_fn(
        "bad_pop_type",
        std::slice::from_ref(&int_f),
        PrimOp::ArrayPop,
        &[0],
        arr_oob_f,
    )?;
    emit_prim_fn(
        "pop_non_union",
        std::slice::from_ref(&arr_f),
        PrimOp::ArrayPop,
        &[0],
        int_f.clone(),
    )?;
    emit_prim_fn(
        "as_non_union",
        &[arr_f.clone(), int_f.clone()],
        PrimOp::ArraySet,
        &[0, 1, 1],
        int_f.clone(),
    )?;
    emit_prim_fn(
        "as_dup_same_atom",
        &[arr_f.clone(), int_f.clone()],
        PrimOp::ArraySet,
        &[0, 1, 1],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(nf)),
            ZirType::Atom(Some(nf)),
        ])),
    )?;
    emit_prim_fn(
        "as_two_atoms",
        &[arr_f.clone(), int_f.clone()],
        PrimOp::ArraySet,
        &[0, 1, 1],
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(nf)),
            ZirType::Atom(Some(bad)),
        ])),
    )?;
    emit_prim_fn(
        "as_any_atom",
        &[arr_f.clone(), int_f.clone()],
        PrimOp::ArraySet,
        &[0, 1, 1],
        EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)])),
    )?;
    let (_, r_eu, p_eu) = b.begin_function(
        interner.intern("empty_union_ret"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![])))],
        false,
        sp,
    )?;
    b.set_region_results(r_eu, &[p_eu[0]])?;

    // Guard rejections: 3-branch Gamma, RegionParam scrutinee, IsAnyAtom on 2-atom callee.
    let (_, r_gr, p_gr) = b.begin_function(
        interner.intern("gamma_guard_rejs"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(two_err_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, is_param) = b.emit_prim(r_gr, PrimOp::AtomIs(nf), &[p_gr[3]], bool_f.clone(), sp)?;
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga0, &[p_gr[1]])?;
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga1, &[p_gr[1]])?;
    let (_, _gg1) = b.emit_gamma(
        r_gr,
        is_param,
        &[],
        &[ga0, ga1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, c_2a) = b.emit_apply(
        r_gr,
        ApplyTarget::Direct(fid_both_ok),
        &[p_gr[0], p_gr[1], p_gr[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    let (_, is_any_2) = b.emit_prim(r_gr, PrimOp::IsAnyAtom, &[c_2a[0]], bool_f.clone(), sp)?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[p_gr[1]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[p_gr[1]])?;
    let (_, gg2) = b.emit_gamma(
        r_gr,
        is_any_2,
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    // Non-AtomIs/IsAnyAtom test_node (`MapContains` -> `rc_outcomes_map.rs:159`)
    // + IsAnyAtom on Indirect Apply (`unknown == true` -> `rc_outcomes_map.rs:151`).
    let (_, mc_out) = b.emit_prim(
        r_gr,
        PrimOp::MapContains,
        &[c_2a[0], p_gr[1]],
        bool_f.clone(),
        sp,
    )?;
    let (gc0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gc0, &[gg2[0]])?;
    let (gc1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gc1, &[gg2[0]])?;
    let (_, _gg3) = b.emit_gamma(
        r_gr,
        mc_out,
        &[],
        &[gc0, gc1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, ind_g) = b.emit_apply(
        r_gr,
        ApplyTarget::Indirect,
        &[p_gr[3], p_gr[1]],
        std::slice::from_ref(&unk_f),
        sp,
    )?;
    let (_, is_any_unk) = b.emit_prim(r_gr, PrimOp::IsAnyAtom, &[ind_g[0]], bool_f.clone(), sp)?;
    let (gd0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gd0, &[gg2[0]])?;
    let (gd1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gd1, &[gg2[0]])?;
    let (_, gg4) = b.emit_gamma(
        r_gr,
        is_any_unk,
        &[],
        &[gd0, gd1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_gr, &[gg4[0]])?;

    // Restitutable callee (`#nf` untouched) exercising ALL branches of `resolve_trace_result_node`
    // and `trace_callee_node` + `push_else_children` (`rc_outcomes_map.rs:270,282,310,315,358-392`)!
    let (_, r_tr, p_tr) = b.begin_function(
        interner.intern("trace_callee_all_kinds"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, outer_m_tr) = b.emit_prim(r_tr, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    let (t0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t0_nf) = b.emit_const(t0, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(t0, &[t0_nf])?;
    // t1: Const(Int) -> line 310
    let (t1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t1_i) = b.emit_const(t1, ConstVal::Int(Int::from(9)), bounded(9, 9), sp)?;
    b.set_region_results(t1, &[t1_i])?;
    // t2: AtomWrap(bad) (not in tags `{nf}`) -> line 315
    let (t2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t2_w) = b.emit_prim(t2, PrimOp::AtomWrap(bad), &[p_tr[1]], bad_f.clone(), sp)?;
    b.set_region_results(t2, &[t2_w])?;
    // t3: Theta -> line 363
    let (t3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (th_tr, tpt) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, ft) = b.emit_const(th_tr, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th_tr, &[ft, tpt[0]])?;
    let (_, tht_o) = b.emit_theta(t3, th_tr, &[p_tr[0]], std::slice::from_ref(&map_f), sp)?;
    b.set_region_results(t3, &[tht_o[0]])?;
    // t4: outer non-Const (`def.region != rid`) -> line 282
    let (t4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(t4, &[outer_m_tr])?;
    // t5: MapSet -> makes p_tr[0] Owned while keeping `#nf` proven untouched!
    let (t5, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t5_m) = b.emit_prim(
        t5,
        PrimOp::MapSet,
        &[p_tr[0], p_tr[1], p_tr[1]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(t5, &[t5_m])?;
    // t6: forwarded ElseHandle WITH default_arm -> `push_else_children` lines 378,383,389!
    let (t6, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb6, ebp6) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, c6) = b.emit_apply(
        eb6,
        ApplyTarget::Direct(fid_both_ok),
        &[ebp6[0], p_tr[1], p_tr[2]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb6, &[c6[0]])?;
    let (ha6, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(nf_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, c6h) = b.emit_const(ha6, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(ha6, &[c6h])?;
    let (def6, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(bad_f), ParamSpec::new(map_f.clone())],
    )?;
    let (_, c6d) = b.emit_const(def6, ConstVal::Atom(nf), nf_f, sp)?;
    b.set_region_results(def6, &[c6d])?;
    let (_, eh6) = b.emit_else_handle(
        t6,
        eb6,
        &[ElseArm {
            atom: nf,
            handler: ha6,
        }],
        Some(def6),
        &[p_tr[0]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(t6, &[eh6[0]])?;
    let (_, g_tr) = b.emit_gamma(
        r_tr,
        p_tr[1],
        &[],
        &[t0, t1, t2, t3, t4, t5, t6],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r_tr, &[g_tr[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        plan.outcomes()
            .func_summary(fid_two_p)
            .unwrap()
            .is_param_untouched(0, nf)
    );
    Ok(())
}

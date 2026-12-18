#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContifySccCert, ContifySccKind, compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec,
    PrimOp, RegionId, RegionKind, ZirType, alpha_hash_module,
};

use super::tail_spill_tests::build_else_handle_scc;
use crate::contify_scc::{ContifySccConfig, contify_scc_module};
use crate::contify_scc_analyze::SccPlan;
use crate::contify_scc_lower::lower_contify_sccs;

#[test]
fn lower_and_verify_error_branches_cover_tail_paths() {
    let (m, mut it) = build_else_handle_scc(false, true);
    let st = EdgeFact::typed(ZirType::State(it.intern("UnmatchedState")));
    let int_f = EdgeFact::typed(ZirType::Int);
    let base_plan = SccPlan {
        kind: ContifySccKind::StateMachine,
        members: vec![FuncId(0), FuncId(1)],
        entry_func: FuncId(0),
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0], vec![0]],
        result_facts: vec![int_f.clone()],
    };
    for bad in [
        SccPlan {
            result_facts: vec![st.clone()],
            ..base_plan.clone()
        },
        SccPlan {
            kind: ContifySccKind::DeterministicChain,
            result_facts: vec![st.clone()],
            ..base_plan.clone()
        },
        SccPlan {
            shared_slots: vec![int_f.clone(), st],
            ..base_plan.clone()
        },
    ] {
        assert!(lower_contify_sccs(&m, &[bad]).is_err());
    }

    let r0 = m.funcs.get(FuncId(0)).expect("f0").body;
    let eh_nid = m
        .regions
        .get(r0)
        .expect("r0")
        .nodes
        .last()
        .copied()
        .expect("eh");
    for mode in [0u8, 2u8] {
        let mut mb = m.clone();
        if let Some(n) = mb.nodes.get_mut(eh_nid)
            && let NodeKind::ElseHandle {
                ref mut body,
                ref mut default_arm,
                ..
            } = n.kind
        {
            if mode == 0 {
                *body = RegionId(999);
            } else {
                *default_arm = Some(RegionId(999));
            }
        }
        assert!(lower_contify_sccs(&mb, std::slice::from_ref(&base_plan)).is_err());
    }

    // DeterministicChain invalid node (L356) & non-tail clone_node_normal error (L152).
    let mut m_ch = m.clone();
    let r1 = m.funcs.get(FuncId(1)).expect("f1").body;
    m_ch.regions
        .get_mut(r1)
        .expect("r1")
        .nodes
        .push(NodeId(999));
    let ch_plan = SccPlan {
        kind: ContifySccKind::DeterministicChain,
        ..base_plan.clone()
    };
    assert!(lower_contify_sccs(&m_ch, &[ch_plan]).is_err());

    let mut m_nt = m.clone();
    m_nt.regions
        .get_mut(r0)
        .expect("r0")
        .nodes
        .insert(0, eh_nid);
    if let Some(n) = m_nt.nodes.get_mut(eh_nid)
        && let NodeKind::ElseHandle { ref mut body, .. } = n.kind
    {
        *body = RegionId(999);
    }
    assert!(lower_contify_sccs(&m_nt, std::slice::from_ref(&base_plan)).is_err());

    // Gamma with out-of-bounds branch RegionId(999) (L236 in contify_scc_lower_sm).
    let mut gm_mod = m.clone();
    if let Some(reg) = gm_mod.regions.get_mut(r1) {
        let gm_nid = *reg.nodes.last().expect("gm");
        if let Some(n) = gm_mod.nodes.get_mut(gm_nid)
            && let NodeKind::Gamma { branches } = n.kind
            && let Some(br_slice) = gm_mod.gamma_branches(branches)
            && let Some(&first_br) = br_slice.first()
        {
            // Shrink regions vec? Instead build a tiny 1-fn module with invalid Gamma branch via emit_gamma.
            let _ = first_br;
        }
    }
    let mut it2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (_, fr0, fp0) = b2
        .begin_function(it2.intern("g0"), &[ParamSpec::new(int_f.clone())], true, sp)
        .expect("g0");
    let (_, fr1, fp1) = b2
        .begin_function(
            it2.intern("g1"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )
        .expect("g1");
    let (_, z) = b2
        .emit_const(fr0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("z");
    let (_, eq) = b2
        .emit_prim(
            fr0,
            PrimOp::Eq,
            &[fp0[0], z],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("eq");
    let (br_ok, br_p) = b2
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("b");
    b2.set_region_results(br_ok, &br_p).expect("r");
    let (_, gm_out) = b2
        .emit_gamma(
            fr0,
            eq,
            &fp0,
            &[br_ok, RegionId(999)],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gm");
    b2.set_region_results(fr0, &gm_out).expect("r0");
    let (_, c0) = b2
        .emit_apply(
            fr1,
            ApplyTarget::Direct(FuncId(0)),
            &fp1,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("c0");
    b2.set_region_results(fr1, &c0).expect("r1");
    let m_bad_gm = b2.finish();
    assert!(lower_contify_sccs(&m_bad_gm, std::slice::from_ref(&base_plan)).is_err());

    // contify_scc_check: unrelated fused_func (L300) and duplicate fused_func (L297) on 2-SCC module.
    let mut it3 = Interner::new();
    let mut b3 = ModuleBuilder::new();
    let p_spec = [ParamSpec::new(int_f.clone())];
    for pair in 0..2usize {
        let f_a = FuncId((pair * 2) as u32);
        let f_b = FuncId((pair * 2 + 1) as u32);
        let (_, ra, pa) = b3
            .begin_function(it3.intern(&format!("a{pair}")), &p_spec, true, sp)
            .expect("fa");
        let (_, rb, pb) = b3
            .begin_function(it3.intern(&format!("b{pair}")), &p_spec, false, sp)
            .expect("fb");
        let (_, z) = b3
            .emit_const(ra, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
            .expect("z");
        let (_, eq) = b3
            .emit_prim(
                ra,
                PrimOp::Eq,
                &[pa[0], z],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .expect("eq");
        let (bf, bfp) = b3
            .create_region(RegionKind::GammaBranch, &p_spec)
            .expect("bf");
        let (_, cb) = b3
            .emit_apply(
                bf,
                ApplyTarget::Direct(f_b),
                &bfp,
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("cb");
        b3.set_region_results(bf, &cb).expect("r");
        let (bt, btp) = b3
            .create_region(RegionKind::GammaBranch, &p_spec)
            .expect("bt");
        b3.set_region_results(bt, &btp).expect("r");
        let (_, gm) = b3
            .emit_gamma(ra, eq, &pa, &[bf, bt], std::slice::from_ref(&int_f), sp)
            .expect("gm");
        b3.set_region_results(ra, &gm).expect("ra");
        let (_, ca) = b3
            .emit_apply(
                rb,
                ApplyTarget::Direct(f_a),
                &pb,
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("ca");
        b3.set_region_results(rb, &ca).expect("rb");
    }
    let m2 = b3.finish();
    let res2 = contify_scc_module(&m2, &it3, &ContifySccConfig::default()).expect("contify 2 sccs");
    assert_eq!(res2.cert.groups.len(), 2);
    let mk_cert = |grps: Vec<zed_verify::ContifySccGroupCert>| ContifySccCert {
        before_digest: res2.cert.before_digest,
        after_digest: res2.cert.after_digest,
        cert_digest: compute_contify_scc_cert_digest(
            res2.cert.before_digest,
            res2.cert.after_digest,
            &grps,
        ),
        groups: grps,
    };
    let mut g_unrel = res2.cert.groups.clone();
    g_unrel[0].fused_func = FuncId(2);
    assert!(verify_contify_scc_cert(&m2, &res2.module, &mk_cert(g_unrel), &it3).is_err());
    let mut g_dup = res2.cert.groups.clone();
    g_dup[1].fused_func = g_dup[0].fused_func;
    assert!(verify_contify_scc_cert(&m2, &res2.module, &mk_cert(g_dup), &it3).is_err());

    // ElseHandle with out-of-bounds arm.handler RegionId(999) (L279 in contify_scc_lower_sm).
    let mut b_eh = ModuleBuilder::new();
    let (_, er0, ep0) = b_eh
        .begin_function(it3.intern("e0"), &p_spec, true, sp)
        .expect("e0");
    let (_, er1, ep1) = b_eh
        .begin_function(it3.intern("e1"), &p_spec, false, sp)
        .expect("e1");
    let (eb, ebp) = b_eh
        .create_region(RegionKind::ElseBody, &p_spec)
        .expect("eb");
    b_eh.set_region_results(eb, &ebp).expect("ebr");
    let bad_arm = ElseArm {
        atom: it3.intern("err"),
        handler: RegionId(999),
    };
    let (_, eho) = b_eh
        .emit_else_handle(
            er0,
            eb,
            &[bad_arm],
            None,
            &ep0,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("eho");
    b_eh.set_region_results(er0, &eho).expect("er0");
    let (_, ec0) = b_eh
        .emit_apply(
            er1,
            ApplyTarget::Direct(FuncId(0)),
            &ep1,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("ec0");
    b_eh.set_region_results(er1, &ec0).expect("er1");
    let m_bad_eh = b_eh.finish();
    assert!(lower_contify_sccs(&m_bad_eh, std::slice::from_ref(&base_plan)).is_err());

    // contify_scc_check: valid after module with Theta + lingering intra-SCC Apply in fused_func (L329).
    let (m_one, mut it4) = build_else_handle_scc(false, true);
    let res_one = contify_scc_module(&m_one, &it4, &ContifySccConfig::default()).expect("c1");
    let mut b_lk = ModuleBuilder::new();
    let f0_n = m_one.funcs.get(FuncId(0)).expect("f0").name;
    let f1_n = m_one.funcs.get(FuncId(1)).expect("f1").name;
    let (_, lr0, lp0) = b_lk.begin_function(f0_n, &p_spec, true, sp).expect("l0");
    let (_, lr1, lp1) = b_lk.begin_function(f1_n, &p_spec, false, sp).expect("l1");
    let (_, lrf, lpf) = b_lk
        .begin_function(it4.intern("fused_lk"), &p_spec, false, sp)
        .expect("lf");
    let (_, c0) = b_lk
        .emit_apply(
            lr0,
            ApplyTarget::Direct(FuncId(2)),
            &lp0,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("c0");
    b_lk.set_region_results(lr0, &c0).expect("r0");
    let (_, c1) = b_lk
        .emit_apply(
            lr1,
            ApplyTarget::Direct(FuncId(2)),
            &lp1,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("c1");
    b_lk.set_region_results(lr1, &c1).expect("r1");
    let (tb, tbp) = b_lk
        .create_region(RegionKind::ThetaBody, &p_spec)
        .expect("tb");
    let (_, cont_f) = b_lk
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cf");
    let (_, leak_call) = b_lk
        .emit_apply(
            tb,
            ApplyTarget::Direct(FuncId(0)),
            &tbp,
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("lk");
    b_lk.set_region_results(tb, &[cont_f, leak_call[0]])
        .expect("tbr");
    let (_, th_out) = b_lk
        .emit_theta(lrf, tb, &lpf, std::slice::from_ref(&int_f), sp)
        .expect("th");
    b_lk.set_region_results(lrf, &th_out).expect("rf");
    let m_lk = b_lk.finish();
    let mut g_lk = res_one.cert.groups.clone();
    g_lk[0].fused_func = FuncId(2);
    let ad_lk = alpha_hash_module(&m_lk, &it4).expect("hash lk");
    let cert_lk = ContifySccCert {
        before_digest: res_one.cert.before_digest,
        after_digest: ad_lk,
        cert_digest: compute_contify_scc_cert_digest(res_one.cert.before_digest, ad_lk, &g_lk),
        groups: g_lk,
    };
    let err_lk = verify_contify_scc_cert(&m_one, &m_lk, &cert_lk, &it4)
        .expect_err("must reject lingering intra-SCC Apply");
    assert!(format!("{err_lk}").contains("intra-SCC Apply"), "{err_lk}");

    // contify_scc_check: missing SCC member in after (L307) & mutated non-SCC helper body (L464).
    let mut b_miss = ModuleBuilder::new();
    let (_, mr0, mp0) = b_miss.begin_function(f0_n, &p_spec, true, sp).expect("m0");
    b_miss.set_region_results(mr0, &mp0).expect("mr0");
    let m_miss = b_miss.finish();
    let ad_m = alpha_hash_module(&m_miss, &it4).expect("hm");
    let cert_m = ContifySccCert {
        before_digest: res_one.cert.before_digest,
        after_digest: ad_m,
        cert_digest: compute_contify_scc_cert_digest(
            res_one.cert.before_digest,
            ad_m,
            &res_one.cert.groups,
        ),
        groups: res_one.cert.groups.clone(),
    };
    assert!(verify_contify_scc_cert(&m_one, &m_miss, &cert_m, &it4).is_err());

    // Mutate non-SCC helper body alongside a real SCC group so L464 (verify_region_equiv?) triggers.
    let mut m_ns_mod = res2.module.clone();
    // Keep groups=[groups[0]] and mutate a1 (non-SCC in that cert) to trip verify_region_equiv.
    let a1_r = m_ns_mod.funcs.get(FuncId(2)).expect("f2").body;
    for &nid in &m_ns_mod.regions.get(a1_r).expect("r2").nodes.clone() {
        if let Some(n) = m_ns_mod.nodes.get_mut(nid)
            && let NodeKind::Prim(ref mut op) = n.kind
        {
            *op = PrimOp::Ne;
        }
    }
    let g_one = vec![res2.cert.groups[0].clone()];
    let ad_ns = alpha_hash_module(&m_ns_mod, &it3).expect("h_ns");
    let cert_ns = ContifySccCert {
        before_digest: res2.cert.before_digest,
        after_digest: ad_ns,
        cert_digest: compute_contify_scc_cert_digest(res2.cert.before_digest, ad_ns, &g_one),
        groups: g_one,
    };
    assert!(verify_contify_scc_cert(&m2, &m_ns_mod, &cert_ns, &it3).is_err());
}

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{ContifySccKind, Grade, verify_contify_scc_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, validate_module,
};

use crate::contify_scc::{ContifySccConfig, DEFAULT_MAX_SCC_SLOTS, contify_scc_module};
use crate::contify_scc_clone::emit_sentinel;
use crate::contify_scc_slots::{build_shared_slots, map_result_state_slots};

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn cr(
    b: &mut ModuleBuilder,
    k: RegionKind,
    s: &[ParamSpec],
) -> (zed_zir::RegionId, Vec<zed_zir::ValueId>) {
    b.create_region(k, s).expect("cr")
}

fn ci(b: &mut ModuleBuilder, r: zed_zir::RegionId, v: i64) -> zed_zir::ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(v)), int_f(), sp())
        .expect("ci")
        .1
}
fn ea(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    f: zed_zir::FuncId,
    a: &[zed_zir::ValueId],
) -> Vec<zed_zir::ValueId> {
    b.emit_apply(r, ApplyTarget::Direct(f), a, &[int_f()], sp())
        .expect("ea")
        .1
}

/// Builds a 2-member StateMachine SCC where `f0(n, a, b, c)` passes `(b, n, c, a)`
/// to `f1(p0, p1, p2, p3)` through `Gamma` + `LoadParam`, proving affinity coalescing
/// aligns pass-through parameters into identical slots.
#[test]
fn affinity_slot_coalescing_aligns_reordered_passthrough_params() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_int = int_f();
    let specs4 = vec![ParamSpec::new(f_int.clone()); 4];

    let (f0, r0, p0) = b
        .begin_function(it.intern("f0"), &specs4, true, sp())
        .expect("f0");
    let (f1, r1, p1) = b
        .begin_function(it.intern("f1"), &specs4, false, sp())
        .expect("f1");

    // f0(n, a, b, c): if n == 0 { a } else { f1(b, n - 1, c, a) }
    let (_, lp_b) = b.emit_load_param(r0, 2, f_int.clone(), sp()).expect("lp");
    let z0 = ci(&mut b, r0, 0);
    let (_, eq0) = b
        .emit_prim(r0, PrimOp::Eq, &[p0[0], z0], bool_f(), sp())
        .expect("eq0");
    let (g0_f, g0_fp) = cr(&mut b, RegionKind::GammaBranch, &specs4);
    let one0 = ci(&mut b, g0_f, 1);
    let (_, nm1) = b
        .emit_prim(g0_f, PrimOp::Sub, &[g0_fp[0], one0], f_int.clone(), sp())
        .expect("s");
    let call1 = ea(&mut b, g0_f, f1, &[g0_fp[2], nm1, g0_fp[3], g0_fp[1]]);
    b.set_region_results(g0_f, &call1).expect("r");
    let (g0_t, g0_tp) = cr(&mut b, RegionKind::GammaBranch, &specs4);
    b.set_region_results(g0_t, &[g0_tp[1]]).expect("r");
    let (_, gm0) = b
        .emit_gamma(
            r0,
            eq0,
            &[p0[0], p0[1], lp_b, p0[3]],
            &[g0_f, g0_t],
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("gm0");
    b.set_region_results(r0, &gm0).expect("r0");

    // f1(b, n, c, a): if n == 0 { c } else { f0(n - 1, a, b, c) }
    let z1 = ci(&mut b, r1, 0);
    let (_, eq1) = b
        .emit_prim(r1, PrimOp::Eq, &[p1[1], z1], bool_f(), sp())
        .expect("eq1");
    let (g1_f, g1_fp) = cr(&mut b, RegionKind::GammaBranch, &specs4);
    let one1 = ci(&mut b, g1_f, 1);
    let (_, nm2) = b
        .emit_prim(g1_f, PrimOp::Sub, &[g1_fp[1], one1], f_int.clone(), sp())
        .expect("s");
    let call0 = ea(&mut b, g1_f, f0, &[nm2, g1_fp[3], g1_fp[0], g1_fp[2]]);
    b.set_region_results(g1_f, &call0).expect("r");
    let (g1_t, g1_tp) = cr(&mut b, RegionKind::GammaBranch, &specs4);
    b.set_region_results(g1_t, &[g1_tp[2]]).expect("r");
    let (_, gm1) = b
        .emit_gamma(
            r1,
            eq1,
            &p1,
            &[g1_f, g1_t],
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("gm1");
    b.set_region_results(r1, &gm1).expect("r1");

    let m = b.finish();
    validate_module(&m).expect("valid input");
    let (slots, pslots) = build_shared_slots(&m, &[f0, f1]).expect("slots");
    assert_eq!(slots.len(), 4);
    // f0.b (idx 2) -> f1.p0 (idx 0); f0.c (idx 3) -> f1.p2 (idx 2); f0.a (idx 1) -> f1.p3 (idx 3)
    assert_eq!(pslots[0][2], pslots[1][0], "b must coalesce to same slot");
    assert_eq!(pslots[0][3], pslots[1][2], "c must coalesce to same slot");
    assert_eq!(pslots[0][1], pslots[1][3], "a must coalesce to same slot");
    assert_eq!(pslots[0][0], pslots[1][1], "n must coalesce to same slot");

    let res = contify_scc_module(&m, &it, &ContifySccConfig::default()).expect("contify");
    assert_eq!(res.stats.state_machines_fused, 1);
    let rep = verify_contify_scc_cert(&m, &res.module, &res.cert, &it).expect("verify");
    assert_eq!(rep.grade, Grade::Proved);
}

fn build_k_param_scc(n_params: usize, chain: bool) -> (ZirModule, Interner) {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_int = int_f();
    let specs = vec![ParamSpec::new(f_int.clone()); n_params];
    let (f0, r0, p0) = b
        .begin_function(it.intern("f0"), &specs, true, sp())
        .expect("f0");
    let (f1, r1, p1) = b
        .begin_function(it.intern("f1"), &specs, false, sp())
        .expect("f1");

    let z0 = ci(&mut b, r0, 0);
    let (_, eq0) = b
        .emit_prim(r0, PrimOp::Eq, &[p0[0], z0], bool_f(), sp())
        .expect("eq");
    let (g0_f, g0_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    let (_, c1) = b
        .emit_apply(
            g0_f,
            ApplyTarget::Direct(f1),
            &g0_fp,
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("c1");
    b.set_region_results(g0_f, &c1).expect("r");
    let (g0_t, g0_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    b.set_region_results(g0_t, &[g0_tp[0]]).expect("r");
    let (_, gm0) = b
        .emit_gamma(
            r0,
            eq0,
            &p0,
            &[g0_f, g0_t],
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("gm");
    b.set_region_results(r0, &gm0).expect("r0");

    if chain {
        let (_, c0) = b
            .emit_apply(
                r1,
                ApplyTarget::Direct(f0),
                &p1,
                std::slice::from_ref(&f_int),
                sp(),
            )
            .expect("c0");
        b.set_region_results(r1, &c0).expect("r1");
    } else {
        let z1 = ci(&mut b, r1, 0);
        let (_, eq1) = b
            .emit_prim(r1, PrimOp::Eq, &[p1[0], z1], bool_f(), sp())
            .expect("eq");
        let (g1_f, g1_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
        let (_, c0) = b
            .emit_apply(
                g1_f,
                ApplyTarget::Direct(f0),
                &g1_fp,
                std::slice::from_ref(&f_int),
                sp(),
            )
            .expect("c0");
        b.set_region_results(g1_f, &c0).expect("r");
        let (g1_t, g1_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
        b.set_region_results(g1_t, &[g1_tp[0]]).expect("r");
        let (_, gm1) = b
            .emit_gamma(
                r1,
                eq1,
                &p1,
                &[g1_f, g1_t],
                std::slice::from_ref(&f_int),
                sp(),
            )
            .expect("gm");
        b.set_region_results(r1, &gm1).expect("r1");
    }
    (b.finish(), it)
}

#[test]
fn slot_cap_allows_32_and_fails_closed_at_33() {
    for chain in [true, false] {
        let (m32, it32) = build_k_param_scc(DEFAULT_MAX_SCC_SLOTS, chain);
        let res32 = contify_scc_module(&m32, &it32, &ContifySccConfig::default()).expect("32");
        assert_eq!(res32.stats.sccs_contified, 1);
        assert_eq!(
            res32.cert.groups[0].kind,
            if chain {
                ContifySccKind::DeterministicChain
            } else {
                ContifySccKind::StateMachine
            }
        );
        let rep = verify_contify_scc_cert(&m32, &res32.module, &res32.cert, &it32).expect("v32");
        assert_eq!(rep.grade, Grade::Proved);

        let (m33, it33) = build_k_param_scc(DEFAULT_MAX_SCC_SLOTS + 1, chain);
        let res33 = contify_scc_module(&m33, &it33, &ContifySccConfig::default()).expect("33");
        assert_eq!(res33.stats.sccs_contified, 0, "33 slots must fail closed");
    }
}

fn build_state_thread_scc(chain: bool) -> (ZirModule, Interner) {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let io_sym = it.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io_sym));
    let f_int = int_f();
    let specs = vec![ParamSpec::new(st_f.clone()), ParamSpec::new(f_int.clone())];
    let res_f = vec![st_f.clone(), f_int.clone()];

    let (f0, r0, p0) = b
        .begin_function(it.intern("f0"), &specs, true, sp())
        .expect("f0");
    let (f1, r1, p1) = b
        .begin_function(it.intern("f1"), &specs, false, sp())
        .expect("f1");

    let z0 = ci(&mut b, r0, 0);
    let (_, eq0) = b
        .emit_prim(r0, PrimOp::Eq, &[p0[1], z0], bool_f(), sp())
        .expect("eq0");
    let (g0_f, g0_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    let one0 = ci(&mut b, g0_f, 1);
    let (_, nm1) = b
        .emit_prim(g0_f, PrimOp::Sub, &[g0_fp[1], one0], f_int.clone(), sp())
        .expect("s");
    let (_, c1) = b
        .emit_apply(
            g0_f,
            ApplyTarget::Direct(f1),
            &[g0_fp[0], nm1],
            &res_f,
            sp(),
        )
        .expect("c1");
    b.set_region_results(g0_f, &c1).expect("r");
    let (g0_t, g0_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    b.set_region_results(g0_t, &[g0_tp[0], g0_tp[1]])
        .expect("r");
    let (_, gm0) = b
        .emit_gamma(r0, eq0, &p0, &[g0_f, g0_t], &res_f, sp())
        .expect("gm0");
    b.set_region_results(r0, &gm0).expect("r0");

    if chain {
        let (_, c0) = b
            .emit_apply(r1, ApplyTarget::Direct(f0), &p1, &res_f, sp())
            .expect("c0");
        b.set_region_results(r1, &c0).expect("r1");
    } else {
        let z1 = ci(&mut b, r1, 0);
        let (_, eq1) = b
            .emit_prim(r1, PrimOp::Eq, &[p1[1], z1], bool_f(), sp())
            .expect("eq1");
        let (g1_f, g1_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
        let (_, c0) = b
            .emit_apply(g1_f, ApplyTarget::Direct(f0), &g1_fp, &res_f, sp())
            .expect("c0");
        b.set_region_results(g1_f, &c0).expect("r");
        let (g1_t, g1_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
        b.set_region_results(g1_t, &[g1_tp[0], g1_tp[1]])
            .expect("r");
        let (_, gm1) = b
            .emit_gamma(r1, eq1, &p1, &[g1_f, g1_t], &res_f, sp())
            .expect("gm1");
        b.set_region_results(r1, &gm1).expect("r1");
    }
    (b.finish(), it)
}

#[test]
fn linear_state_thread_contifies_soundly_and_rejects_partial_state() {
    for chain in [true, false] {
        let (m, it) = build_state_thread_scc(chain);
        validate_module(&m).expect("valid state input");
        let res = contify_scc_module(&m, &it, &ContifySccConfig::default()).expect("contify state");
        assert_eq!(res.stats.sccs_contified, 1);
        let rep = verify_contify_scc_cert(&m, &res.module, &res.cert, &it).expect("verify state");
        assert_eq!(rep.grade, Grade::Proved);
    }

    // Partial State(sym) slot (only f0 has State) must fail closed in build_shared_slots.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let io_sym = it.intern("io");
    let other_sym = it.intern("fs");
    let st_io = EdgeFact::typed(ZirType::State(io_sym));
    let st_fs = EdgeFact::typed(ZirType::State(other_sym));
    let (fa, ra, pa) = b
        .begin_function(
            it.intern("fa"),
            &[ParamSpec::new(st_io.clone())],
            true,
            sp(),
        )
        .expect("fa");
    b.set_region_results(ra, &[pa[0]]).expect("ra");
    let (fb, rb, pb) = b
        .begin_function(it.intern("fb"), &[ParamSpec::new(int_f())], false, sp())
        .expect("fb");
    b.set_region_results(rb, &[pb[0]]).expect("rb");
    let m_partial = b.finish();
    assert!(build_shared_slots(&m_partial, &[fa, fb]).is_none());
    assert!(map_result_state_slots(&[st_io], &[vec![0]], &[st_fs]).is_none());
}

pub(super) fn build_else_handle_scc(
    call_in_body: bool,
    with_default: bool,
) -> (ZirModule, Interner) {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_int = int_f();
    let err_sym = it.intern("err");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));
    let specs = vec![ParamSpec::new(f_int.clone())];
    let h_specs = vec![ParamSpec::new(atom_f), ParamSpec::new(f_int.clone())];

    let (f0, r0, p0) = b
        .begin_function(it.intern("f0"), &specs, true, sp())
        .expect("f0");
    let (f1, r1, p1) = b
        .begin_function(it.intern("f1"), &specs, false, sp())
        .expect("f1");

    // f0: ElseHandle { body, arm(err -> tail call f1), default_arm(optional exit) }
    let (eb, ebp) = cr(&mut b, RegionKind::ElseBody, &specs);
    if call_in_body {
        let c1 = ea(&mut b, eb, f1, &ebp);
        b.set_region_results(eb, &c1).expect("ebr");
    } else {
        b.set_region_results(eb, &[ebp[0]]).expect("ebr");
    }
    // Handler arm with nested Gamma (exercises FinishGamma with rotate_front=true).
    let (eh, ehp) = cr(&mut b, RegionKind::ElseHandler, &h_specs);
    let z_eh = ci(&mut b, eh, 0);
    let (_, eq_eh) = b
        .emit_prim(eh, PrimOp::Eq, &[ehp[1], z_eh], bool_f(), sp())
        .expect("eq_eh");
    let (eg_f, eg_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    let c1 = ea(&mut b, eg_f, f1, &eg_fp);
    b.set_region_results(eg_f, &c1).expect("egf");
    let (eg_t, eg_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    b.set_region_results(eg_t, &[eg_tp[0]]).expect("egt");
    let (_, gm_eh) = b
        .emit_gamma(
            eh,
            eq_eh,
            &[ehp[1]],
            &[eg_f, eg_t],
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("gm_eh");
    b.set_region_results(eh, &gm_eh).expect("ehr");
    let def_arm = if with_default {
        // Default arm with nested ElseHandle (exercises FinishElseHandle with rotate_front=true).
        let (ed, edp) = cr(&mut b, RegionKind::ElseHandler, &h_specs);
        let (nb, nbp) = cr(&mut b, RegionKind::ElseBody, &specs);
        b.set_region_results(nb, &[nbp[0]]).expect("nbr");
        let (nh, nhp) = cr(&mut b, RegionKind::ElseHandler, &h_specs);
        b.set_region_results(nh, &[nhp[1]]).expect("nhr");
        let narm = ElseArm {
            atom: err_sym,
            handler: nh,
        };
        let (_, neh) = b
            .emit_else_handle(
                ed,
                nb,
                &[narm],
                None,
                &[edp[1]],
                std::slice::from_ref(&f_int),
                sp(),
            )
            .expect("neh");
        b.set_region_results(ed, &neh).expect("edr");
        Some(ed)
    } else {
        None
    };
    let arm = ElseArm {
        atom: err_sym,
        handler: eh,
    };
    let (_, eh_out) = b
        .emit_else_handle(
            r0,
            eb,
            &[arm],
            def_arm,
            &p0,
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("eh");
    b.set_region_results(r0, &eh_out).expect("r0");

    // f1: tail calls f0 (so f0 <-> f1 is a valid SCC when !call_in_body).
    let z1 = ci(&mut b, r1, 0);
    let (_, eq1) = b
        .emit_prim(r1, PrimOp::Eq, &[p1[0], z1], bool_f(), sp())
        .expect("eq1");
    let (g1_f, g1_fp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    let c0 = ea(&mut b, g1_f, f0, &g1_fp);
    b.set_region_results(g1_f, &c0).expect("r");
    let (g1_t, g1_tp) = cr(&mut b, RegionKind::GammaBranch, &specs);
    b.set_region_results(g1_t, &[g1_tp[0]]).expect("r");
    let (_, gm1) = b
        .emit_gamma(
            r1,
            eq1,
            &p1,
            &[g1_f, g1_t],
            std::slice::from_ref(&f_int),
            sp(),
        )
        .expect("gm1");
    b.set_region_results(r1, &gm1).expect("r1");

    emit_sentinel(
        &mut b,
        r1,
        &EdgeFact::typed(ZirType::Atom(Some(err_sym))),
        sp(),
    )
    .expect("at");
    (b.finish(), it)
}

#[test]
fn tail_else_handle_contifies_handlers_and_rejects_body_intra_call() {
    for with_default in [true, false] {
        let (m, it) = build_else_handle_scc(false, with_default);
        validate_module(&m).expect("valid else_handle input");
        let res = contify_scc_module(&m, &it, &ContifySccConfig::default()).expect("contify eh");
        assert_eq!(res.stats.sccs_contified, 1);
        let rep = verify_contify_scc_cert(&m, &res.module, &res.cert, &it).expect("verify eh");
        assert_eq!(rep.grade, Grade::Proved);
    }

    // Intra-SCC call inside ElseHandle.body MUST fail closed (handler frame active).
    let (m_bad, it_bad) = build_else_handle_scc(true, true);
    validate_module(&m_bad).expect("valid bad input");
    let res_bad =
        contify_scc_module(&m_bad, &it_bad, &ContifySccConfig::default()).expect("fail closed");
    assert_eq!(res_bad.stats.sccs_contified, 0);
}

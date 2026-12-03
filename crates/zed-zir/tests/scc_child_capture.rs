#![forbid(unsafe_code)]
//! Regression tests for tied-SCC dead-call fingerprinting, child-region lexical
//! captures, self-loop twin soundness (`C_3^+` / `K_3^+`), live-slot separation,
//! dead-control regions, and consumer-cone equivalence.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ValueKeyPath, ZirError, ZirModule, ZirType, alpha_hash_func, alpha_hash_module,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
type IntFnTriples = (Vec<FuncId>, Vec<RegionId>, Vec<ValueId>);
type MultiFnTriples = (Vec<FuncId>, Vec<RegionId>, Vec<Vec<ValueId>>);

const PERMS_3: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

fn mk_fns(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    perm: &[usize],
    with_bool: bool,
) -> Result<MultiFnTriples, ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let k = perm.len();
    let (mut fids, mut rids, mut ps) = (vec![FuncId(0); k], vec![RegionId(0); k], vec![vec![]; k]);
    for &logical in perm {
        let specs = if with_bool {
            vec![
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ]
        } else {
            vec![ParamSpec::new(int_f.clone())]
        };
        let (rid, p) = b.create_region(RegionKind::Function, &specs)?;
        fids[logical] = b.add_function(
            interner.intern(&format!("{prefix}_{logical}")),
            rid,
            true,
            sp,
        )?;
        rids[logical] = rid;
        ps[logical] = p;
    }
    Ok((fids, rids, ps))
}

fn mk_int_fns(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    perm: &[usize],
) -> Result<IntFnTriples, ZirError> {
    let (fids, rids, ps) = mk_fns(b, interner, prefix, perm, false)?;
    Ok((fids, rids, ps.into_iter().map(|v| v[0]).collect()))
}

#[derive(Clone, Copy)]
enum CaptureMode {
    DirectGamma,
    MultiHopGamma,
    ParamKeyPath,
}

fn build_child_capture_scc(
    interner: &mut Interner,
    perm: &[usize],
    rev_order: bool,
    mode: CaptureMode,
) -> Result<(ZirModule, Vec<FuncId>), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_fns(&mut b, interner, "cap", perm, true)?;
    b.set_entry(fids[0]);

    // Hub (0): dead calls to A (1) and B (2), where only A's result is captured
    // by a dead consumer inside `Gamma` branch 0 (breaking A/B symmetry).
    let (r0, x0, cond0) = (rids[0], ps[0][0], ps[0][1]);
    let (ca, cb) = if rev_order {
        let (_, vb) = b.emit_apply(r0, ApplyTarget::Direct(fids[2]), &[x0, cond0], one_int, sp)?;
        let (_, va) = b.emit_apply(r0, ApplyTarget::Direct(fids[1]), &[x0, cond0], one_int, sp)?;
        (va[0], vb[0])
    } else {
        let (_, va) = b.emit_apply(r0, ApplyTarget::Direct(fids[1]), &[x0, cond0], one_int, sp)?;
        let (_, vb) = b.emit_apply(r0, ApplyTarget::Direct(fids[2]), &[x0, cond0], one_int, sp)?;
        (va[0], vb[0])
    };
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let cap_target = match mode {
        CaptureMode::MultiHopGamma => {
            let (_, hop) = b.emit_prim(r0, PrimOp::Add, &[ca, c1], int_f.clone(), sp)?;
            hop
        }
        CaptureMode::DirectGamma | CaptureMode::ParamKeyPath => ca,
    };

    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    match mode {
        CaptureMode::DirectGamma | CaptureMode::MultiHopGamma => {
            let _ = b.emit_prim(br0, PrimOp::Add, &[cap_target, bp0[0]], int_f.clone(), sp)?;
        }
        CaptureMode::ParamKeyPath => {
            b.attach_keypath(ValueKeyPath::derived(
                bp0[0],
                cap_target,
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::DynamicKey(cap_target)]),
                OriginDescriptor::synthetic(),
            ))?;
        }
    }
    b.set_region_results(br0, &[bp0[0]])?;

    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let _ = b.emit_prim(br1, PrimOp::Add, &[cb, cb], int_f.clone(), sp)?;
    b.set_region_results(br1, &[bp1[0]])?;

    let (_, g_out) = b.emit_gamma(r0, cond0, &[x0], &[br0, br1], one_int, sp)?;
    b.set_region_results(r0, &[g_out[0]])?;

    // Leaves (1, 2): symmetric dead back-edges to hub (0).
    for leaf in [1usize, 2usize] {
        let (rl, xl, cl) = (rids[leaf], ps[leaf][0], ps[leaf][1]);
        let _ = b.emit_apply(rl, ApplyTarget::Direct(fids[0]), &[xl, cl], one_int, sp)?;
        b.set_region_results(rl, &[xl])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fids))
}

#[test]
fn dead_peer_child_region_capture_splits_orbits_and_stays_alpha_invariant() -> TestRes {
    for mode in [
        CaptureMode::DirectGamma,
        CaptureMode::MultiHopGamma,
        CaptureMode::ParamKeyPath,
    ] {
        let mut i0 = Interner::new();
        let (m0, f0) = build_child_capture_scc(&mut i0, &[0, 1, 2], false, mode)?;
        let h_mod = alpha_hash_module(&m0, &i0)?;
        let h_a = alpha_hash_func(&m0, f0[1], &i0)?;
        let h_b = alpha_hash_func(&m0, f0[2], &i0)?;
        assert_ne!(
            h_a, h_b,
            "asymmetric child-region dead capture must place A and B in distinct orbits"
        );
        for perm in PERMS_3 {
            for rev in [false, true] {
                let mut ip = Interner::new();
                let (mp, fp) = build_child_capture_scc(&mut ip, &perm, rev, mode)?;
                assert_eq!(alpha_hash_module(&mp, &ip)?, h_mod);
                assert_eq!(alpha_hash_func(&mp, fp[1], &ip)?, h_a);
                assert_eq!(alpha_hash_func(&mp, fp[2], &ip)?, h_b);
            }
        }
    }
    Ok(())
}

fn build_c3_or_k3_with_self_loops(
    interner: &mut Interner,
    perm: &[usize],
    complete: bool,
    rev_order: bool,
) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_int_fns(&mut b, interner, "loop3", perm)?;
    b.set_entry(fids[0]);
    for i in 0..3 {
        let mut targets = vec![fids[i], fids[(i + 1) % 3]];
        if complete {
            targets.push(fids[(i + 2) % 3]);
        }
        if rev_order {
            targets.reverse();
        }
        for target in targets {
            let _ = b.emit_apply(rids[i], ApplyTarget::Direct(target), &[ps[i]], one_int, sp)?;
        }
        b.set_region_results(rids[i], &[ps[i]])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn self_loop_three_cycle_and_complete_clique_all_six_permutations() -> TestRes {
    let mut i_c3 = Interner::new();
    let mut i_k3 = Interner::new();
    let m_c3 = build_c3_or_k3_with_self_loops(&mut i_c3, &[0, 1, 2], false, false)?;
    let m_k3 = build_c3_or_k3_with_self_loops(&mut i_k3, &[0, 1, 2], true, false)?;
    let d_c3 = alpha_hash_module(&m_c3, &i_c3)?;
    let d_k3 = alpha_hash_module(&m_k3, &i_k3)?;
    assert_ne!(d_c3, d_k3, "C_3^+ and K_3^+ must produce distinct digests");
    for perm in PERMS_3 {
        for rev in [false, true] {
            let mut ia = Interner::new();
            let mut ib = Interner::new();
            let ma = build_c3_or_k3_with_self_loops(&mut ia, &perm, false, rev)?;
            let mb = build_c3_or_k3_with_self_loops(&mut ib, &perm, true, rev)?;
            assert_eq!(alpha_hash_module(&ma, &ia)?, d_c3);
            assert_eq!(alpha_hash_module(&mb, &ib)?, d_k3);
        }
    }
    Ok(())
}

fn build_two_identical_live_gammas_scc(
    interner: &mut Interner,
    perm: &[usize],
) -> Result<(ZirModule, Vec<FuncId>), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_fns(&mut b, interner, "gam2", perm, true)?;
    b.set_entry(fids[0]);
    let (r0, x0, cond0) = (rids[0], ps[0][0], ps[0][1]);

    // Two structurally identical LIVE Gammas under `Sub(G1, G2)`: G1.br0 dead-calls A,
    // G2.br0 dead-calls B. Distinct live slots on G1 vs G2 keep A and B distinct.
    let mut g_outs = [ValueId(0); 2];
    for (gi, callee) in [fids[1], fids[2]].into_iter().enumerate() {
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let _ = b.emit_apply(br0, ApplyTarget::Direct(callee), &[x0, cond0], one_int, sp)?;
        b.set_region_results(br0, &[x0])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br1, &[x0])?;
        let (_, go) = b.emit_gamma(r0, cond0, &[], &[br0, br1], one_int, sp)?;
        g_outs[gi] = go[0];
    }
    let (_, diff) = b.emit_prim(r0, PrimOp::Sub, &[g_outs[0], g_outs[1]], int_f.clone(), sp)?;
    b.set_region_results(r0, &[diff])?;
    for leaf in [1usize, 2usize] {
        let (rl, xl, cl) = (rids[leaf], ps[leaf][0], ps[leaf][1]);
        let _ = b.emit_apply(rl, ApplyTarget::Direct(fids[0]), &[xl, cl], one_int, sp)?;
        b.set_region_results(rl, &[xl])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fids))
}

fn build_coupled_live_input_dead_calls(
    interner: &mut Interner,
    perm: &[usize],
) -> Result<(ZirModule, Vec<FuncId>), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_int_fns(&mut b, interner, "cpl", perm)?;
    b.set_entry(fids[0]);
    // Hub (0): live `Sub(f1(x), f2(x))` plus dead `f3(live_f1)` and `f4(live_f2)`.
    let (_, l1) = b.emit_apply(rids[0], ApplyTarget::Direct(fids[1]), &[ps[0]], one_int, sp)?;
    let (_, l2) = b.emit_apply(rids[0], ApplyTarget::Direct(fids[2]), &[ps[0]], one_int, sp)?;
    let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[3]), &[l1[0]], one_int, sp)?;
    let _ = b.emit_apply(rids[0], ApplyTarget::Direct(fids[4]), &[l2[0]], one_int, sp)?;
    let (_, diff) = b.emit_prim(rids[0], PrimOp::Sub, &[l1[0], l2[0]], int_f.clone(), sp)?;
    b.set_region_results(rids[0], &[diff])?;
    for leaf in 1..5 {
        let _ = b.emit_apply(
            rids[leaf],
            ApplyTarget::Direct(fids[0]),
            &[ps[leaf]],
            one_int,
            sp,
        )?;
        b.set_region_results(rids[leaf], &[ps[leaf]])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fids))
}

#[test]
fn live_slot_separation_for_identical_gammas_and_coupled_live_inputs() -> TestRes {
    let mut i0 = Interner::new();
    let (m0, f0) = build_two_identical_live_gammas_scc(&mut i0, &[0, 1, 2])?;
    let d0 = alpha_hash_module(&m0, &i0)?;
    assert_ne!(
        alpha_hash_func(&m0, f0[1], &i0)?,
        alpha_hash_func(&m0, f0[2], &i0)?,
        "dead calls in distinct live Gamma slots must not share an orbit"
    );
    for perm in PERMS_3 {
        let mut ip = Interner::new();
        let (mp, _) = build_two_identical_live_gammas_scc(&mut ip, &perm)?;
        assert_eq!(alpha_hash_module(&mp, &ip)?, d0);
    }

    let mut ic0 = Interner::new();
    let (mc0, fc0) = build_coupled_live_input_dead_calls(&mut ic0, &[0, 1, 2, 3, 4])?;
    let dc0 = alpha_hash_module(&mc0, &ic0)?;
    assert_ne!(
        alpha_hash_func(&mc0, fc0[3], &ic0)?,
        alpha_hash_func(&mc0, fc0[4], &ic0)?,
        "dead calls taking distinct live peer outputs must not be merged as twins"
    );
    for perm in [[4, 2, 0, 3, 1], [1, 4, 3, 0, 2], [2, 1, 4, 3, 0]] {
        let mut icp = Interner::new();
        let (mcp, _) = build_coupled_live_input_dead_calls(&mut icp, &perm)?;
        assert_eq!(alpha_hash_module(&mcp, &icp)?, dc0);
    }
    Ok(())
}

fn build_dead_controls_and_mixed_consumers(
    interner: &mut Interner,
    perm: &[usize],
    swap_else_arms: bool,
) -> Result<(ZirModule, Vec<FuncId>), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_f);
    let atom_a = interner.intern("eA");
    let atom_b = interner.intern("eB");
    let mut b = ModuleBuilder::new();
    let (fids, rids, ps) = mk_fns(&mut b, interner, "dc", perm, true)?;
    b.set_entry(fids[0]);
    let (r0, x0, cond0) = (rids[0], ps[0][0], ps[0][1]);

    // 1. Dead calls combined via non-disjoint `Sub(A, B)`, chained `B(A(x))`, and pure output keypath.
    let (_, ca) = b.emit_apply(r0, ApplyTarget::Direct(fids[1]), &[x0, cond0], one_int, sp)?;
    let (_, cb) = b.emit_apply(r0, ApplyTarget::Direct(fids[2]), &[x0, cond0], one_int, sp)?;
    let (_, mix) = b.emit_prim(r0, PrimOp::Sub, &[ca[0], cb[0]], int_f.clone(), sp)?;
    let _ = b.emit_prim(r0, PrimOp::Add, &[mix, ca[0]], int_f.clone(), sp)?;
    let _ = b.emit_apply(
        r0,
        ApplyTarget::Direct(fids[2]),
        &[ca[0], cond0],
        one_int,
        sp,
    )?;
    let (_, kp_node) = b.emit_prim(r0, PrimOp::Add, &[x0, x0], int_f.clone(), sp)?;
    b.attach_keypath(ValueKeyPath::derived(
        kp_node,
        ca[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(cb[0])]),
        OriginDescriptor::synthetic(),
    ))?;

    // 2. Dead Theta + dead Lambda + dead ElseHandle (body, 2 arms, default) with dead peer calls.
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, tc) = b.emit_apply(
        tb,
        ApplyTarget::Direct(fids[1]),
        &[tp[0], cond0],
        one_int,
        sp,
    )?;
    b.set_region_results(tb, &[cf, tc[0]])?;
    let _ = b.emit_theta(r0, tb, &[x0], one_int, sp)?;

    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(bool_f)],
    )?;
    let (_, lc) = b.emit_apply(
        lb,
        ApplyTarget::Direct(fids[2]),
        &[lp[0], lp[1]],
        one_int,
        sp,
    )?;
    b.set_region_results(lb, &[lc[0]])?;
    let _ = b.emit_lambda(r0, lb, 1, 1, &[cond0], EdgeFact::unknown(), sp)?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ebc) = b.emit_apply(eb, ApplyTarget::Direct(fids[1]), &[x0, cond0], one_int, sp)?;
    b.set_region_results(eb, &[ebc[0]])?;
    let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))];
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
    let (_, hac) = b.emit_apply(ha, ApplyTarget::Direct(fids[1]), &[x0, cond0], one_int, sp)?;
    b.set_region_results(ha, &[hac[0]])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
    let (_, hbc) = b.emit_apply(hb, ApplyTarget::Direct(fids[2]), &[x0, cond0], one_int, sp)?;
    b.set_region_results(hb, &[hbc[0]])?;
    let (hd, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
    let (_, hdc) = b.emit_apply(hd, ApplyTarget::Direct(fids[2]), &[x0, cond0], one_int, sp)?;
    b.set_region_results(hd, &[hdc[0]])?;
    let arms = if swap_else_arms {
        [
            ElseArm {
                atom: atom_b,
                handler: hb,
            },
            ElseArm {
                atom: atom_a,
                handler: ha,
            },
        ]
    } else {
        [
            ElseArm {
                atom: atom_a,
                handler: ha,
            },
            ElseArm {
                atom: atom_b,
                handler: hb,
            },
        ]
    };
    let _ = b.emit_else_handle(r0, eb, &arms, Some(hd), &[], one_int, sp)?;
    b.set_region_results(r0, &[x0])?;

    for leaf in [1usize, 2usize] {
        let (rl, xl, cl) = (rids[leaf], ps[leaf][0], ps[leaf][1]);
        let _ = b.emit_apply(rl, ApplyTarget::Direct(fids[0]), &[xl, cl], one_int, sp)?;
        b.set_region_results(rl, &[xl])?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fids))
}

#[test]
fn dead_control_regions_else_arms_and_mixed_consumers_are_alpha_invariant() -> TestRes {
    let mut i0 = Interner::new();
    let (m0, f0) = build_dead_controls_and_mixed_consumers(&mut i0, &[0, 1, 2], false)?;
    let d0 = alpha_hash_module(&m0, &i0)?;
    assert_ne!(
        alpha_hash_func(&m0, f0[1], &i0)?,
        alpha_hash_func(&m0, f0[2], &i0)?
    );
    for perm in PERMS_3 {
        for swap_arms in [false, true] {
            let mut ip = Interner::new();
            let (mp, _) = build_dead_controls_and_mixed_consumers(&mut ip, &perm, swap_arms)?;
            assert_eq!(alpha_hash_module(&mp, &ip)?, d0);
        }
    }
    Ok(())
}

#[test]
fn dead_identical_consumer_cone_collapses_and_distinguishes_constants() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let build = |perm: &[usize],
                 c_vals: [i64; 3]|
     -> Result<(ZirModule, Interner, Vec<FuncId>), ZirError> {
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_int_fns(&mut b, &mut interner, "cone", perm)?;
        b.set_entry(fids[0]);
        for (idx, leaf) in [1usize, 2, 3].into_iter().enumerate() {
            let (_, call) = b.emit_apply(
                rids[0],
                ApplyTarget::Direct(fids[leaf]),
                &[ps[0]],
                one_int,
                sp,
            )?;
            let (_, k) = b.emit_const(
                rids[0],
                ConstVal::Int(Int::from(c_vals[idx])),
                int_f.clone(),
                sp,
            )?;
            let _ = b.emit_prim(rids[0], PrimOp::Add, &[call[0], k], int_f.clone(), sp)?;
            let _ = b.emit_apply(
                rids[leaf],
                ApplyTarget::Direct(fids[0]),
                &[ps[leaf]],
                one_int,
                sp,
            )?;
            b.set_region_results(rids[leaf], &[ps[leaf]])?;
        }
        b.set_region_results(rids[0], &[ps[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner, fids))
    };

    let (m_eq1, i_eq1, f_eq1) = build(&[0, 1, 2, 3], [1, 1, 1])?;
    let (m_eq2, i_eq2, _) = build(&[3, 1, 0, 2], [1, 1, 1])?;
    let (m_diff, i_diff, f_diff) = build(&[0, 1, 2, 3], [1, 2, 3])?;
    let d_eq = alpha_hash_module(&m_eq1, &i_eq1)?;
    assert_eq!(d_eq, alpha_hash_module(&m_eq2, &i_eq2)?);
    assert_eq!(
        alpha_hash_func(&m_eq1, f_eq1[1], &i_eq1)?,
        alpha_hash_func(&m_eq1, f_eq1[2], &i_eq1)?
    );
    assert_ne!(d_eq, alpha_hash_module(&m_diff, &i_diff)?);
    assert_ne!(
        alpha_hash_func(&m_diff, f_diff[1], &i_diff)?,
        alpha_hash_func(&m_diff, f_diff[2], &i_diff)?
    );
    Ok(())
}

#[test]
fn wide_gamma_and_wide_else_handle_tied_scc_cursor_stays_alpha_invariant() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);
    let build = |perm: &[usize],
                 is_else: bool,
                 rev_arms: bool|
     -> Result<(ZirModule, Interner, Vec<FuncId>), ZirError> {
        let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
        let (fids, rids, ps) = mk_fns(&mut b, &mut interner, "wide", perm, true)?;
        b.set_entry(fids[0]);
        for i in 0..3 {
            let (r, x, cond) = (rids[i], ps[i][0], ps[i][1]);
            for peer in [(i + 1) % 3, (i + 2) % 3] {
                let _ =
                    b.emit_apply(r, ApplyTarget::Direct(fids[peer]), &[x, cond], one_int, sp)?;
            }
            if is_else {
                let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                b.set_region_results(eb, &[x])?;
                let ap = [ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))];
                let mut arms = Vec::with_capacity(24);
                for a in 0..24usize {
                    let idx = if rev_arms { 23 - a } else { a };
                    let atom = interner.intern(&format!("arm_{idx:02}"));
                    let (hr, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
                    let (_, kv) =
                        b.emit_const(hr, ConstVal::Int(Int::from(idx as i64)), int_f.clone(), sp)?;
                    b.set_region_results(hr, &[kv])?;
                    arms.push(ElseArm { atom, handler: hr });
                }
                let (def_r, _) = b.create_region(RegionKind::ElseHandler, &ap)?;
                b.set_region_results(def_r, &[x])?;
                let (_, out) = b.emit_else_handle(r, eb, &arms, Some(def_r), &[], one_int, sp)?;
                b.set_region_results(r, &[out[0]])?;
            } else {
                let mut brs = Vec::with_capacity(24);
                for idx in 0..24i64 {
                    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                    let (_, kv) =
                        b.emit_const(br, ConstVal::Int(Int::from(idx)), int_f.clone(), sp)?;
                    b.set_region_results(br, &[kv])?;
                    brs.push(br);
                }
                let (_, out) = b.emit_gamma(r, cond, &[], &brs, one_int, sp)?;
                b.set_region_results(r, &[out[0]])?;
            }
        }
        let m = b.finish();
        validate_module(&m)?;
        Ok((m, interner, fids))
    };

    for is_else in [false, true] {
        let (m0, i0, f0) = build(&[0, 1, 2], is_else, false)?;
        let d0 = alpha_hash_module(&m0, &i0)?;
        let df0 = alpha_hash_func(&m0, f0[0], &i0)?;
        assert_eq!(df0, alpha_hash_func(&m0, f0[1], &i0)?);
        assert_eq!(df0, alpha_hash_func(&m0, f0[2], &i0)?);
        for perm in PERMS_3 {
            for rev in [false, true] {
                let (mp, ip, _) = build(&perm, is_else, rev)?;
                assert_eq!(alpha_hash_module(&mp, &ip)?, d0);
            }
        }
    }
    Ok(())
}

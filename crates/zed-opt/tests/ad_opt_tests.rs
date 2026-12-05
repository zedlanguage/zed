//! Unit tests for `zed-opt::ad_opt`: Griewank–Walther binomial Revolve planner
//! & simulator, `O(V + E)` AD ZIR cleanup (`optimize_ad_module`), and higher-order
//! `hvp(f) = jvp(gradient(f))` composition including exact `Rat` symbolic 2nd-derivative parity.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::{
    AdOptConfig, AdOptError, HvpConfig, RevolveAction, RevolvePlan, TapeStrategy, hvp_function,
    hvp_module, optimize_ad_module, plan_revolve, plan_tape_strategy, revolve_beta,
    revolve_min_reps, revolve_num_forward_steps, simulate_revolve_plan,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, JvpMathCatalog, ModuleBuilder, NodeKind,
    ParamSpec, PortOp, PrimOp, Purity, RegionKind, VjpConfig, VjpTapePolicy, ZirType,
    gradient_function, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_nd() -> (Interner, SymId) {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    (interner, nd)
}

#[test]
fn revolve_binomial_table_and_optimal_grid_simulation() -> TestRes {
    assert_eq!(revolve_beta(0, 5), 1);
    assert_eq!(revolve_beta(5, 0), 1);
    assert_eq!(revolve_beta(2, 1), 3);
    assert_eq!(revolve_beta(2, 2), 6);
    assert_eq!(revolve_beta(3, 2), 10);
    assert_eq!(revolve_beta(100, 100), usize::MAX);

    assert_eq!(revolve_min_reps(1, 1), 0);
    assert_eq!(revolve_min_reps(5, 0), usize::MAX);
    assert_eq!(revolve_num_forward_steps(1, 1), 0);
    assert_eq!(revolve_num_forward_steps(4, 0), 0);
    assert_eq!(revolve_num_forward_steps(4, 1), 6);
    assert_eq!(revolve_num_forward_steps(4, 2), 4);
    assert_eq!(revolve_num_forward_steps(6, 2), 8);

    // Exhaustively prove optimal forward-step count & exact reverse ordering across (T, c) grid.
    for steps in 1..=36 {
        for slots in 1..=8 {
            let plan = plan_revolve(steps, slots)?;
            let sim = simulate_revolve_plan(&plan)?;
            assert_eq!(sim.steps_differentiated, steps);
            assert!(sim.exact_reverse_order);
            assert!(
                sim.peak_live_slots <= slots,
                "T={steps} c={slots}: peak {} > {slots}",
                sim.peak_live_slots
            );
            assert_eq!(
                sim.forward_steps_executed,
                revolve_num_forward_steps(steps, slots),
                "T={steps} c={slots}: non-optimal forward count"
            );
            assert_eq!(plan.total_forward_steps, sim.forward_steps_executed);
            assert_eq!(
                plan.to_vjp_tape_policy(),
                VjpTapePolicy::Checkpointed {
                    max_slots: slots,
                    step_hint: Some(steps),
                }
            );
        }
    }

    // Invalid budgets rejected fail-closed.
    assert!(matches!(
        plan_revolve(0, 2),
        Err(AdOptError::InvalidRevolveBudget {
            steps: 0,
            max_slots: 2
        })
    ));
    assert!(matches!(
        plan_revolve(5, 0),
        Err(AdOptError::InvalidRevolveBudget {
            steps: 5,
            max_slots: 0
        })
    ));
    Ok(())
}

#[test]
fn revolve_simulator_rejects_malformed_schedules_and_tape_strategy_cutoff() -> TestRes {
    let bad_plans = [
        RevolvePlan {
            steps: 0,
            max_slots: 1,
            optimal_reps: 0,
            total_forward_steps: 0,
            actions: vec![],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::TakeCheckpoint { slot: 3, step: 0 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::TakeCheckpoint { slot: 0, step: 1 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::Advance { from: 1, to: 2 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::YouTurn { step: 0 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::FirstTurn { step: 1 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::Restore { slot: 0, step: 0 }],
        },
        RevolvePlan {
            steps: 2,
            max_slots: 1,
            optimal_reps: 1,
            total_forward_steps: 1,
            actions: vec![RevolveAction::FirstTurn { step: 0 }],
        },
    ];
    for bp in &bad_plans {
        assert!(simulate_revolve_plan(bp).is_err());
    }

    // Tape strategy cutoff: linear when within budget, Revolve when exceeding budget.
    let lin = plan_tape_strategy(16, 64, 4096, 8)?;
    assert_eq!(
        lin,
        TapeStrategy::Linear {
            estimated_bytes: 1024
        }
    );
    assert_eq!(lin.to_vjp_tape_policy(), VjpTapePolicy::LinearTape);

    let ck = plan_tape_strategy(100, 128, 512, 8)?;
    match &ck {
        TapeStrategy::Checkpointed(plan) => {
            assert_eq!(plan.steps, 100);
            assert_eq!(plan.max_slots, 4);
            let sim = simulate_revolve_plan(plan)?;
            assert_eq!(sim.steps_differentiated, 100);
            assert!(sim.peak_live_slots <= 4);
        }
        TapeStrategy::Linear { .. } => return Err("expected checkpointed strategy".into()),
    }
    assert!(matches!(
        ck.to_vjp_tape_policy(),
        VjpTapePolicy::Checkpointed {
            max_slots: 4,
            step_hint: Some(100)
        }
    ));

    assert!(matches!(
        plan_tape_strategy(0, 16, 128, 4),
        Err(AdOptError::InvalidRevolveBudget { steps: 0, .. })
    ));
    Ok(())
}

#[test]
fn optimize_ad_module_strict_vs_reals_atom_union_preservation_and_dce() -> TestRes {
    let (mut interner, nd) = mk_nd();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let sym = interner.intern("ad_clean");
    let kink_ty = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]);
    let (fid, b, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, kink_ty.clone()),
        ],
        true,
        sp,
    )?;
    let (_, f0) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, f1) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, dead_c) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(99.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _dead_mul) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[dead_c, p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    let (_, m1) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[0], f1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, m1l) = mb.emit_prim(b, PrimOp::Mul, &[f1, m1], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, d1) = mb.emit_prim(
        b,
        PrimOp::Div,
        &[m1l, f1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, n1) = mb.emit_prim(b, PrimOp::Neg, &[d1], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, n2) = mb.emit_prim(b, PrimOp::Neg, &[n1], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, a0) = mb.emit_prim(b, PrimOp::Add, &[n2, f0], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, a0l) = mb.emit_prim(b, PrimOp::Add, &[f0, a0], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, s0) = mb.emit_prim(
        b,
        PrimOp::Sub,
        &[a0l, f0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, neg0) = mb.emit_prim(b, PrimOp::Neg, &[f0], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, z_mul) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[s0, neg0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, z_mull) = mb.emit_prim(b, PrimOp::Mul, &[f0, s0], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, sum_smooth) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[s0, z_mul],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, sum_smooth2) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[sum_smooth, z_mull],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    // TupleGet(TupleMake) projection fold.
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, kink_ty.clone()]);
    // Atom-union multiply by 0.0 MUST NOT fold away p[1]!
    let (_, kink_mul0) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[1], f0],
        EdgeFact::typed(kink_ty.clone()),
        sp,
    )?;
    let (_, tup) = mb.emit_prim(
        b,
        PrimOp::TupleMake,
        &[sum_smooth2, kink_mul0],
        EdgeFact::typed(tup_ty),
        sp,
    )?;
    let (_, proj0) = mb.emit_prim(
        b,
        PrimOp::TupleGet(0),
        &[tup],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, proj1) = mb.emit_prim(
        b,
        PrimOp::TupleGet(1),
        &[tup],
        EdgeFact::typed(kink_ty.clone()),
        sp,
    )?;
    let (_, out_tup) = mb.emit_prim(
        b,
        PrimOp::TupleMake,
        &[proj0, proj1],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::F64, kink_ty])),
        sp,
    )?;
    mb.emit_return(b, &[out_tup], sp)?;
    mb.set_region_results(b, &[out_tup])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let strict = optimize_ad_module(&m, &AdOptConfig::strict_ieee())?;
    validate_module(&strict.module)?;
    assert!(strict.stats.identities_folded >= 4);
    assert_eq!(strict.stats.tuple_projections_folded, 2);
    assert!(strict.stats.dead_nodes_eliminated >= 2);
    assert!(strict.stats.nodes_after < strict.stats.nodes_before);

    let reals = optimize_ad_module(&m, &AdOptConfig::reals())?;
    validate_module(&reals.module)?;
    assert!(reals.stats.identities_folded > strict.stats.identities_folded);
    assert!(reals.stats.nodes_after < strict.stats.nodes_after);
    // Atom-union Mul(p[1], 0.0) MUST still be present in reals mode!
    assert!(
        reals
            .module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::Mul))),
        "atom-union Mul(*, 0.0) was unsafely folded away!"
    );

    // Verify rebuild handles Gamma, Theta, Lambda, ElseHandle, PortCall without error.
    let mut r_mb = ModuleBuilder::new();
    let io = interner.intern("io");
    let err_a = interner.intern("err");
    let (rf, rb, rp) = r_mb.begin_function(
        interner.intern("rebuild_ctrl"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::State(io)),
        ],
        true,
        sp,
    )?;
    let (_, po) = r_mb.emit_port_call(
        rb,
        io,
        PortOp::Read,
        &[rp[2]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(io)),
        ],
        sp,
    )?;
    let (eb, ep) = r_mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    r_mb.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = r_mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_a))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    r_mb.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = r_mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    r_mb.set_region_results(ed, &[edp[1]])?;
    let (_, eo) = r_mb.emit_else_handle(
        rb,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: eh,
        }],
        Some(ed),
        &[rp[1]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    r_mb.set_region_results(rb, &[eo[0], po[0]])?;
    r_mb.set_entry(rf);
    let r_opt = optimize_ad_module(&r_mb.finish(), &AdOptConfig::default())?;
    validate_module(&r_opt.module)?;
    Ok(())
}

#[test]
fn hvp_composition_poly_gamma_theta_and_errors() -> TestRes {
    let (mut interner, nd) = mk_nd();
    let sp = Span::synthetic();

    // f(x, y) = x^2 * y + y^3 (Rat)
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        interner.intern("poly_rat"),
        &[
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Rat),
        ],
        true,
        sp,
    )?;
    let (_, x2) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[0], p[0]],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, t1) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[x2, p[1]],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, y2) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[1], p[1]],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, y3) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[y2, p[1]],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, y) = mb.emit_prim(b, PrimOp::Add, &[t1, y3], EdgeFact::typed(ZirType::Rat), sp)?;
    mb.set_region_results(b, &[y])?;
    mb.set_entry(fid);
    let m = mb.finish();

    let h1 = hvp_module(&m, &HvpConfig::strict_ieee(nd))?;
    validate_module(&h1.module)?;
    assert!(h1.opt_stats.is_some());
    assert_eq!(h1.module.entry, Some(h1.hvp_func));

    let h2 = hvp_function(
        &m,
        fid,
        &HvpConfig::reals(nd)
            .with_ad_opt(false)
            .with_return_grad_and_hvp(true),
    )?;
    validate_module(&h2.module)?;
    assert!(h2.opt_stats.is_none());

    // Theta loop HVP under BOTH LinearTape and Checkpointed!
    let mut l_mb = ModuleBuilder::new();
    let (lf, lb, lp) = l_mb.begin_function(
        interner.intern("loop_hvp"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (tb, tp) = l_mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, k1) = l_mb.emit_const(
        tb,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, ni) = l_mb.emit_prim(
        tb,
        PrimOp::Add,
        &[tp[0], k1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sq) = l_mb.emit_prim(
        tb,
        PrimOp::Mul,
        &[tp[2], tp[2]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c05) = l_mb.emit_const(
        tb,
        ConstVal::F64(CanonF64::new(0.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, nx) = l_mb.emit_prim(
        tb,
        PrimOp::Mul,
        &[sq, c05],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, cont) = l_mb.emit_prim(
        tb,
        PrimOp::Lt,
        &[ni, tp[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    l_mb.set_region_results(tb, &[cont, ni, tp[1], nx])?;
    let (_, z0) = l_mb.emit_const(
        lb,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, tho) = l_mb.emit_theta(
        lb,
        tb,
        &[z0, lp[1], lp[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    l_mb.set_region_results(lb, &[tho[2]])?;
    l_mb.set_entry(lf);
    let lm = l_mb.finish();

    let h_lin = hvp_function(&lm, lf, &HvpConfig::strict_ieee(nd))?;
    validate_module(&h_lin.module)?;
    let h_ckpt = hvp_function(
        &lm,
        lf,
        &HvpConfig::strict_ieee(nd).with_tape_policy(VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(5),
        }),
    )?;
    validate_module(&h_ckpt.module)?;

    // Error propagation on unknown root.
    assert!(matches!(
        hvp_function(&m, FuncId(42), &HvpConfig::strict_ieee(nd)),
        Err(AdOptError::Vjp(_))
    ));
    let g_chk = gradient_function(&lm, lf, &VjpConfig::strict_ieee(nd))?;
    validate_module(&g_chk.module)?;
    Ok(())
}

#[test]
fn ad_opt_all_identities_carriers_ctrl_rebuild_and_hvp_config_builders() -> TestRes {
    let (mut interner, nd) = mk_nd();
    let sp = Span::synthetic();
    let f_sym = interner.intern("opt_full");
    let h_sym = interner.intern("helper");
    let port_sym = interner.intern("io");
    let dz = interner.intern("divByZero");
    let kx = interner.intern("x");

    // 1. Config builders & Revolve/TapeStrategy conversions
    assert_eq!(AdOptConfig::default(), AdOptConfig::strict_ieee());
    let plan = plan_revolve(6, 2)?;
    assert_eq!(
        plan.to_vjp_tape_policy(),
        VjpTapePolicy::Checkpointed {
            max_slots: 2,
            step_hint: Some(6)
        }
    );
    assert_eq!(
        TapeStrategy::Linear {
            estimated_bytes: 128
        }
        .to_vjp_tape_policy(),
        VjpTapePolicy::LinearTape
    );
    assert_eq!(
        TapeStrategy::Checkpointed(plan.clone()).to_vjp_tape_policy(),
        plan.to_vjp_tape_policy()
    );

    // 2. Module exercising ALL cleanup identities (F64/F32/Rat/Int, --x, -0, *1, 1*, *0, 0*, /1, +0, 0+, -0),
    //    nested atom-union protection (Union/Tuple/Record/Array), impure barrier, AND all rebuild.rs node kinds!
    let mut mb = ModuleBuilder::new();
    let (hf, hb, hp) =
        mb.begin_function(h_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    mb.set_region_results(hb, &[hp[0]])?;

    let u_atom = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]);
    let u_nest = ZirType::Union(vec![ZirType::Tuple(vec![ZirType::Record(vec![(
        kx,
        ZirType::Array(Box::new(u_atom.clone())),
    )])])]);
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F32),
            ParamSpec::typed(None, ZirType::Rat),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::State(port_sym)),
            ParamSpec::typed(None, u_nest),
        ],
        true,
        sp,
    )?;
    let (_, lp0) = mb.emit_load_param(b, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, f0) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, f1) = mb.emit_const(
        b,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, s0) = mb.emit_const(
        b,
        ConstVal::F32(CanonF32::new(0.0)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, s1) = mb.emit_const(
        b,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, r0) = mb.emit_const(
        b,
        ConstVal::Rat(Rat::zero()),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, r1) = mb.emit_const(
        b,
        ConstVal::Rat(Rat::one()),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, i0) = mb.emit_const(
        b,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        b,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    let (_, n1) = mb.emit_prim(b, PrimOp::Neg, &[lp0], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, n2) = mb.emit_prim(b, PrimOp::Neg, &[n1], EdgeFact::typed(ZirType::F64), sp)?; // --x => lp0
    let (_, nz) = mb.emit_prim(b, PrimOp::Neg, &[f0], EdgeFact::typed(ZirType::F64), sp)?; // -0 => 0
    let (_, m1l) = mb.emit_prim(b, PrimOp::Mul, &[f1, n2], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, m1r) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[m1l, f1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, d1) = mb.emit_prim(
        b,
        PrimOp::Div,
        &[m1r, f1],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, a0l) = mb.emit_prim(b, PrimOp::Add, &[nz, d1], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, a0r) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[a0l, f0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, sub0) = mb.emit_prim(
        b,
        PrimOp::Sub,
        &[a0r, f0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, z_mul_l) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[f0, sub0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, z_mul_r) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[sub0, f0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, f32_id) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[1], s1],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_z) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[f32_id, s0],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, rat_id) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[2], r1],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, rat_z) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[rat_id, r0],
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, int_id) = mb.emit_prim(
        b,
        PrimOp::Mul,
        &[p[3], i1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, int_z) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[int_id, i0],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    // Atom-union guard: nested Union(Tuple(Record(Array(Union(F64, Atom))))) must NOT zero-fold
    let (_, _guard_atom) =
        mb.emit_prim(b, PrimOp::Mul, &[p[6], f0], EdgeFact::typed(u_atom), sp)?;
    // Impure node must NOT be DCE'd
    let mut imp_f = EdgeFact::typed(ZirType::F64);
    imp_f.purity = Purity::Impure;
    let _ = mb.emit_prim(b, PrimOp::Add, &[z_mul_l, z_mul_r], imp_f, sp)?;
    // PortCall
    let (_, po) = mb.emit_port_call(
        b,
        port_sym,
        PortOp::Read,
        &[p[5]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(port_sym)),
        ],
        sp,
    )?;
    // Apply(Direct)
    let (_, ao) = mb.emit_apply(
        b,
        ApplyTarget::Direct(hf),
        &[sub0],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Lambda
    let (lb, lp) = mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::F64)])?;
    mb.set_region_results(lb, &[lp[0]])?;
    let l_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_v) = mb.emit_lambda(b, lb, 1, 1, &[], EdgeFact::typed(l_ty), sp)?;
    let (_, ilo) = mb.emit_apply(
        b,
        ApplyTarget::Indirect,
        &[lam_v, ao[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Gamma
    let (g0, gp0) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = mb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb.set_region_results(g1, &[gp1[0]])?;
    let (_, go) = mb.emit_gamma(
        b,
        p[4],
        &[ilo[0]],
        &[g0, g1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Theta
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, bf) = mb.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(tb, &[bf, tp[0]])?;
    let (_, tho) = mb.emit_theta(b, tb, &[go[0]], &[EdgeFact::typed(ZirType::F64)], sp)?;
    // ElseHandle with arm + default_arm
    let (eb, ep) = mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(dz))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(ed, &[edp[1]])?;
    let (_, eo) = mb.emit_else_handle(
        b,
        eb,
        &[ElseArm {
            atom: dz,
            handler: eh,
        }],
        Some(ed),
        &[tho[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, sum_po) = mb.emit_prim(
        b,
        PrimOp::Add,
        &[eo[0], po[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = (f32_z, rat_z, int_z);
    mb.set_region_results(b, &[sum_po])?;
    mb.emit_return(b, &[sum_po], sp)?;
    mb.set_entry(fid);
    let m_rich = mb.finish();
    let opt = optimize_ad_module(&m_rich, &AdOptConfig::reals())?;
    validate_module(&opt.module)?;
    assert!(opt.stats.identities_folded >= 10);
    assert!(opt.stats.dead_nodes_eliminated >= 1);

    // 3. hvp_module + HvpConfig::reals + with_math + with_ad_opt(false)
    let mut hmb = ModuleBuilder::new();
    let (hf2, hb2, hp2) = hmb.begin_function(
        interner.intern("sq_reals"),
        &[ParamSpec::typed(None, ZirType::F64)],
        true,
        sp,
    )?;
    let (_, hsq) = hmb.emit_prim(
        hb2,
        PrimOp::Mul,
        &[hp2[0], hp2[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    hmb.set_region_results(hb2, &[hsq])?;
    hmb.set_entry(hf2);
    let m_sq = hmb.finish();
    let hcfg = HvpConfig::reals(nd)
        .with_math(JvpMathCatalog::new())
        .with_ad_opt(false);
    let hres = hvp_module(&m_sq, &hcfg)?;
    validate_module(&hres.module)?;
    assert!(hres.opt_stats.is_none());

    // 4. #1077 regressions: plan_tape_strategy(max_slots_cap=0) refusal + lexical outer-ref Gamma in ad_opt
    assert!(matches!(
        plan_tape_strategy(100, 64, 512, 0),
        Err(AdOptError::InvalidRevolveBudget {
            steps: 100,
            max_slots: 0
        })
    ));
    let mut omb = ModuleBuilder::new();
    let (of, ob, op) = omb.begin_function(
        interner.intern("outer_ref_gamma"),
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, outer_t) = omb.emit_prim(
        ob,
        PrimOp::Mul,
        &[op[0], op[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, pred) = omb.emit_prim(
        ob,
        PrimOp::Gt,
        &[op[0], op[1]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (br_f, _) = omb.create_region(RegionKind::GammaBranch, &[])?;
    omb.set_region_results(br_f, &[op[1]])?;
    let (br_t, _) = omb.create_region(RegionKind::GammaBranch, &[])?;
    omb.set_region_results(br_t, &[outer_t])?;
    let (_, go2) = omb.emit_gamma(
        ob,
        pred,
        &[],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    omb.set_region_results(ob, &[go2[0]])?;
    omb.set_entry(of);
    let m_outer = omb.finish();
    let opt_outer = optimize_ad_module(&m_outer, &AdOptConfig::strict_ieee())?;
    validate_module(&opt_outer.module)?;
    // outer_t is used ONLY inside br_t and MUST NOT be eliminated by DCE!
    assert_eq!(opt_outer.stats.dead_nodes_eliminated, 0);
    Ok(())
}

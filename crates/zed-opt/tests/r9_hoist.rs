//! Comprehensive unit, soundness, and JIT-execution parity tests for
//! `zed_opt::hoist` (`R9-01c/reactive-engine`):
//! - Hoisting `InitOnce` and `LoopInvariant(d)` pure subgraphs out of single and
//!   nested (depth-2 -> depth-1 and depth-2 -> depth-0) `Theta` loops while
//!   remapping invariant `Theta` parameters (`results[k + 1] == params[k]`).
//! - Structural verification (`validate_module` + `plan_module_rc` + `verify_rc_balance`)
//!   AND live Cranelift `JitModule` bit-exact equivalence between unhoisted and hoisted ZIR!
//! - Exhaustive fail-closed refusals for EVERY `HoistRefusalReason` + `lazy_guarded` retention.
//! - Deterministic `hoist_digest` and invalid input error handling.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{
    HoistDirective, HoistError, HoistKind, HoistPlan, HoistRefusalReason, hoist_invariant_subgraphs,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, IdSpan, ModuleBuilder, Node, NodeId, NodeKind, ParBoolOp,
    ParamSpec, PortOp, PrimOp, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn fact_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fact_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// Builds `sum_loop(n, k)`: loops `n` times adding `(k * k + 7)` to `acc`, where
/// `sq = k * k` and `step = sq + 7` are invariant inside the `Theta` body.
type SingleThetaFixture = (ZirModule, NodeId, NodeId, NodeId, NodeId);

fn build_single_theta_module() -> Result<SingleThetaFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("sum_loop");
    let (fid, body, f_params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let (_, v_zero) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;

    // Theta params: [i (varying), acc (varying), k (invariant)]
    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, c1) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(1)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, c0) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (n_c7, v_c7) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(7)),
        fact_int(),
        Span::synthetic(),
    )?;
    // Invariant subgraph: sq = k * k; step = sq + 7
    let (n_sq, v_sq) = b.emit_prim(
        tbody,
        PrimOp::Mul,
        &[tp[2], tp[2]],
        fact_int(),
        Span::synthetic(),
    )?;
    let (n_step, v_step) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[v_sq, v_c7],
        fact_int(),
        Span::synthetic(),
    )?;
    // Loop-varying accumulator and counter
    let (_, v_acc_next) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[tp[1], v_step],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_i_next) = b.emit_prim(
        tbody,
        PrimOp::Sub,
        &[tp[0], c1],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_cond) = b.emit_prim(
        tbody,
        PrimOp::Gt,
        &[v_i_next, c0],
        fact_bool(),
        Span::synthetic(),
    )?;
    // Theta results: [cond, i_next, acc_next, k (invariant!)]
    b.set_region_results(tbody, &[v_cond, v_i_next, v_acc_next, tp[2]])?;

    let (n_theta, t_outs) = b.emit_theta(
        body,
        tbody,
        &[f_params[0], v_zero, f_params[1]],
        &[fact_int(), fact_int(), fact_int()],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[t_outs[1]], Span::synthetic())?;
    b.set_region_results(body, &[t_outs[1]])?;
    Ok((b.finish(), n_theta, n_c7, n_sq, n_step))
}

fn eval_jit_i64(module: &ZirModule, a: i64, b_arg: i64) -> Result<i64, Box<dyn Error>> {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    let jit = JitModule::compile(module, &rc_plan, JitConfig::default())?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let fid = module.entry.ok_or("missing entry")?;
    let wa = OwnedWord::int(a);
    let wb = OwnedWord::int(b_arg);
    let res = jit.call_func_owned(fid, &mut ctx, &[&wa, &wb])?;
    let out = res.as_int().ok_or("expected int result")?;
    ctx.heap.release(res).map_err(|e| format!("{e:?}"))?;
    ctx.heap.release(wa).map_err(|e| format!("{e:?}"))?;
    ctx.heap.release(wb).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT leak detected");
    Ok(out)
}

#[test]
fn single_theta_hoist_preserves_rc_and_jit_bit_exact_semantics() -> TestRes {
    let (module, n_theta, n_c7, n_sq, n_step) = build_single_theta_module()?;
    let func_body = module
        .funcs
        .get(module.entry.ok_or("missing entry")?)
        .ok_or("missing func")?
        .body;

    let plan = HoistPlan {
        directives: vec![
            HoistDirective {
                node: n_c7,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_sq,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_step,
                kind: HoistKind::InitOnce,
            },
        ],
        ..HoistPlan::default()
    };

    let outcome = hoist_invariant_subgraphs(&module, &plan)?;
    let outcome2 = hoist_invariant_subgraphs(&module, &plan)?;
    assert_eq!(outcome.report.hoist_digest, outcome2.report.hoist_digest);
    assert_eq!(outcome.report.hoisted_init_once, 3);
    assert_eq!(outcome.report.hoisted_loop_invariant, 0);
    assert_eq!(outcome.report.refused_unsafe_count, 0);
    assert_eq!(outcome.report.witnesses.len(), 3);

    // Verify all 3 hoisted nodes now reside in func_body strictly before n_theta!
    let body_nodes = &outcome
        .module
        .regions
        .get(func_body)
        .ok_or("missing func_body")?
        .nodes;
    let theta_pos = body_nodes
        .iter()
        .position(|&n| n == n_theta)
        .ok_or("missing theta")?;
    for &hoisted in &[n_c7, n_sq, n_step] {
        let pos = body_nodes
            .iter()
            .position(|&n| n == hoisted)
            .ok_or("hoisted node missing from outer region")?;
        assert!(pos < theta_pos, "hoisted node must precede anchor Theta");
        assert_eq!(
            outcome.module.nodes.get(hoisted).map(|n| n.region),
            Some(func_body)
        );
    }

    // Live Cranelift JIT bit-exact equivalence across multiple inputs!
    for &(n_iter, k_val) in &[(1, 3), (5, 4), (10, -6)] {
        let before = eval_jit_i64(&module, n_iter, k_val)?;
        let after = eval_jit_i64(&outcome.module, n_iter, k_val)?;
        assert_eq!(before, after);
        assert_eq!(after, n_iter * (k_val * k_val + 7));
    }
    Ok(())
}

#[test]
fn nested_theta_depth2_hoist_to_depth1_and_depth0_matches_jit() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("nested_loop");
    let (fid, body, fp) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let (_, v_zero) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;

    // Outer Theta (depth 1): [outer_i (varies), acc (varies), k (invariant)]
    let (outer_r, op) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, oc1) = b.emit_const(
        outer_r,
        ConstVal::Int(Int::from(1)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, oc0) = b.emit_const(
        outer_r,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, inner_cnt) = b.emit_const(
        outer_r,
        ConstVal::Int(Int::from(3)),
        fact_int(),
        Span::synthetic(),
    )?;

    // Inner Theta (depth 2): [inner_j (varies), inner_acc (varies), outer_i (inv in inner!), k (inv in both!)]
    let (inner_r, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, ic1) = b.emit_const(
        inner_r,
        ConstVal::Int(Int::from(1)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, ic0) = b.emit_const(
        inner_r,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;
    // Hoist to depth 0 (InitOnce): k * k
    let (n_d0, v_d0) = b.emit_prim(
        inner_r,
        PrimOp::Mul,
        &[ip[3], ip[3]],
        fact_int(),
        Span::synthetic(),
    )?;
    // Hoist to depth 1 (LoopInvariant(1)): outer_i + outer_i, plus depth-0 param fp[1] directly
    // (exercises multi-hop region_dominates parent walk from outer_r -> body!).
    let (n_d1, v_d1) = b.emit_prim(
        inner_r,
        PrimOp::Add,
        &[ip[2], fp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    // Combined step
    let (_, v_step) = b.emit_prim(
        inner_r,
        PrimOp::Add,
        &[v_d0, v_d1],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_iacc_n) = b.emit_prim(
        inner_r,
        PrimOp::Add,
        &[ip[1], v_step],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_j_n) = b.emit_prim(
        inner_r,
        PrimOp::Sub,
        &[ip[0], ic1],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_icond) = b.emit_prim(
        inner_r,
        PrimOp::Gt,
        &[v_j_n, ic0],
        fact_bool(),
        Span::synthetic(),
    )?;
    b.set_region_results(inner_r, &[v_icond, v_j_n, v_iacc_n, ip[2], ip[3]])?;

    let (_, i_outs) = b.emit_theta(
        outer_r,
        inner_r,
        &[inner_cnt, op[1], op[0], op[2]],
        &[fact_int(), fact_int(), fact_int(), fact_int()],
        Span::synthetic(),
    )?;
    let (_, v_oi_n) = b.emit_prim(
        outer_r,
        PrimOp::Sub,
        &[op[0], oc1],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_ocond) = b.emit_prim(
        outer_r,
        PrimOp::Gt,
        &[v_oi_n, oc0],
        fact_bool(),
        Span::synthetic(),
    )?;
    b.set_region_results(outer_r, &[v_ocond, v_oi_n, i_outs[1], op[2]])?;

    let (_, o_outs) = b.emit_theta(
        body,
        outer_r,
        &[fp[0], v_zero, fp[1]],
        &[fact_int(), fact_int(), fact_int()],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[o_outs[1]], Span::synthetic())?;
    b.set_region_results(body, &[o_outs[1]])?;
    let module = b.finish();

    let plan = HoistPlan {
        directives: vec![
            HoistDirective {
                node: n_d0,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_d1,
                kind: HoistKind::LoopInvariant {
                    target_depth: 1,
                    lazy_guarded: false,
                },
            },
        ],
        ..HoistPlan::default()
    };

    let outcome = hoist_invariant_subgraphs(&module, &plan)?;
    assert_eq!(outcome.report.hoisted_init_once, 1);
    assert_eq!(outcome.report.hoisted_loop_invariant, 1);
    assert_eq!(outcome.report.refused_unsafe_count, 0);
    assert_eq!(outcome.module.nodes.get(n_d0).map(|n| n.region), Some(body));
    assert_eq!(
        outcome.module.nodes.get(n_d1).map(|n| n.region),
        Some(outer_r)
    );

    let before = eval_jit_i64(&module, 4, 5)?;
    let after = eval_jit_i64(&outcome.module, 4, 5)?;
    assert_eq!(before, after);
    Ok(())
}

#[test]
fn exhaustive_fail_closed_refusals_and_trap_safe_lazy_guard() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("refusals");
    let port_sym = interner.intern("io");
    let arm_sym = interner.intern("err");
    let (_, body, fp) = b.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::State(port_sym)),
        ],
        true,
        Span::synthetic(),
    )?;
    let (n_outside, _) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1)),
        fact_int(),
        Span::synthetic(),
    )?;

    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::State(port_sym)),
        ],
    )?;
    let (_, c1) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(1)),
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, c0) = b.emit_const(
        tbody,
        ConstVal::Int(Int::from(0)),
        fact_int(),
        Span::synthetic(),
    )?;
    // 1. TargetDepthNotShallower & DuplicateDirective candidate (valid invariant Add)
    let (n_inv, v_inv) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[tp[1], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    // 2. Impure PortCall
    let (n_port, port_outs) = b.emit_port_call(
        tbody,
        port_sym,
        PortOp::Read,
        &[tp[2]],
        &[fact_int(), EdgeFact::typed(ZirType::State(port_sym))],
        Span::synthetic(),
    )?;
    // 3. Secret node
    let (n_secret, _) = b.emit_prim(
        tbody,
        PrimOp::Mul,
        &[tp[1], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    // 4. Fallible Div (0-trip refused vs lazy_guarded vs proved/discharged)
    let (n_div_refuse, _) = b.emit_prim(
        tbody,
        PrimOp::Div,
        &[tp[1], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    let (n_div_lazy, _) = b.emit_prim(
        tbody,
        PrimOp::Mod,
        &[tp[1], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    let (n_div_discharged, _) = b.emit_prim(
        tbody,
        PrimOp::Div,
        &[tp[1], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    // 5. Loop-variant dependency (depends on varying tp[0])
    let (n_variant, _) = b.emit_prim(
        tbody,
        PrimOp::Add,
        &[tp[0], tp[1]],
        fact_int(),
        Span::synthetic(),
    )?;
    // 6. UnsupportedNodeKind (LoadParam)
    let (n_loadp, _) = b.emit_load_param(tbody, 1, fact_int(), Span::synthetic())?;
    // 7. Conditional Gamma branch inside loop -> ConditionalRegion
    let (gb1, gp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (n_in_gamma, v_ig) =
        b.emit_prim(gb1, PrimOp::Neg, &[gp1[0]], fact_int(), Span::synthetic())?;
    b.set_region_results(gb1, &[v_ig])?;
    let (gb2, gp2) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(gb2, &[gp2[0]])?;
    let (_, v_gpred) = b.emit_prim(
        tbody,
        PrimOp::Gt,
        &[tp[1], c0],
        fact_bool(),
        Span::synthetic(),
    )?;
    let (_, _) = b.emit_gamma(
        tbody,
        v_gpred,
        &[tp[1]],
        &[gb1, gb2],
        &[fact_int()],
        Span::synthetic(),
    )?;
    // 8. Lambda inside loop (non-ThetaBody boundary!) -> ConditionalRegion refusal via find_hoist_target
    let (lbody, lp) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
    let (n_in_lam, v_il) = b.emit_const(
        lbody,
        ConstVal::Int(Int::from(2)),
        fact_int(),
        Span::synthetic(),
    )?;
    let _ = lp;
    b.set_region_results(lbody, &[v_il])?;
    let (_, _) = b.emit_lambda(
        tbody,
        lbody,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        Span::synthetic(),
    )?;
    // 9. ElseHandle inside loop (covers push_children ElseHandle)
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    b.set_region_results(ed, &[edp[1]])?;
    let (_, _) = b.emit_else_handle(
        tbody,
        eb,
        &[ElseArm {
            atom: arm_sym,
            handler: eh,
        }],
        Some(ed),
        &[tp[1]],
        &[fact_int()],
        Span::synthetic(),
    )?;

    let (_, v_inext) = b.emit_prim(
        tbody,
        PrimOp::Sub,
        &[tp[0], c1],
        fact_int(),
        Span::synthetic(),
    )?;
    let (_, v_cond) = b.emit_prim(
        tbody,
        PrimOp::Gt,
        &[v_inext, c0],
        fact_bool(),
        Span::synthetic(),
    )?;
    let _ = v_inv;
    b.set_region_results(tbody, &[v_cond, v_inext, tp[1], port_outs[1]])?;

    let (n_theta, t_outs) = b.emit_theta(
        body,
        tbody,
        &[fp[0], fp[1], fp[2]],
        &[
            fact_int(),
            fact_int(),
            EdgeFact::typed(ZirType::State(port_sym)),
        ],
        Span::synthetic(),
    )?;
    b.emit_return(body, &[t_outs[0]], Span::synthetic())?;
    b.set_region_results(body, &[t_outs[0]])?;
    let module = b.finish();

    let mut plan = HoistPlan {
        directives: vec![
            HoistDirective {
                node: NodeId(99_999),
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_outside,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_inv,
                kind: HoistKind::LoopInvariant {
                    target_depth: 1,
                    lazy_guarded: false,
                },
            },
            HoistDirective {
                node: n_inv,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_port,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_secret,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_div_refuse,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_div_lazy,
                kind: HoistKind::LoopInvariant {
                    target_depth: 0,
                    lazy_guarded: true,
                },
            },
            HoistDirective {
                node: n_div_discharged,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_variant,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_loadp,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_in_gamma,
                kind: HoistKind::InitOnce,
            },
            HoistDirective {
                node: n_in_lam,
                kind: HoistKind::InitOnce,
            },
        ],
        ..HoistPlan::default()
    };
    plan.secret_nodes.insert(n_secret);
    plan.discharged_fallible_nodes.insert(n_div_discharged);

    let outcome = hoist_invariant_subgraphs(&module, &plan)?;
    assert_eq!(outcome.report.hoisted_init_once, 1); // n_div_discharged hoisted!
    assert_eq!(outcome.report.lazy_guarded_nodes, vec![n_div_lazy]);

    let has_reason = |nid: NodeId, reason: HoistRefusalReason| -> bool {
        outcome
            .report
            .refusals
            .iter()
            .any(|r| r.node == nid && r.reason == reason)
    };
    assert!(has_reason(
        NodeId(99_999),
        HoistRefusalReason::NodeOutOfBounds
    ));
    assert!(has_reason(n_outside, HoistRefusalReason::NotInLoop));
    assert!(has_reason(
        n_inv,
        HoistRefusalReason::TargetDepthNotShallower
    ));
    assert!(has_reason(n_inv, HoistRefusalReason::DuplicateDirective));
    assert!(has_reason(n_port, HoistRefusalReason::ImpureNode));
    assert!(has_reason(n_secret, HoistRefusalReason::SecretOrCryptosafe));
    assert!(has_reason(
        n_div_refuse,
        HoistRefusalReason::FallibleInZeroTripLoop
    ));
    assert!(has_reason(
        n_variant,
        HoistRefusalReason::LoopVariantDependency
    ));
    assert!(has_reason(n_loadp, HoistRefusalReason::UnsupportedNodeKind));
    assert!(has_reason(
        n_in_gamma,
        HoistRefusalReason::ConditionalRegion
    ));
    assert!(has_reason(n_in_lam, HoistRefusalReason::ConditionalRegion));

    // Now prove non-zero-trip on n_theta -> n_div_refuse hoists safely!
    let mut plan_proved = HoistPlan {
        directives: vec![HoistDirective {
            node: n_div_refuse,
            kind: HoistKind::LoopInvariant {
                target_depth: 0,
                lazy_guarded: false,
            },
        }],
        ..HoistPlan::default()
    };
    plan_proved.known_non_zero_trip_loops.insert(n_theta);
    let out_proved = hoist_invariant_subgraphs(&module, &plan_proved)?;
    assert_eq!(out_proved.report.hoisted_loop_invariant, 1);
    assert_eq!(out_proved.report.refused_unsafe_count, 0);

    // Invalid input module fails closed
    let mut corrupt = module.clone();
    corrupt.entry = Some(zed_zir::FuncId(999));
    assert!(matches!(
        hoist_invariant_subgraphs(&corrupt, &HoistPlan::default()),
        Err(HoistError::InvalidInputModule(_))
    ));

    // ParBool(full_scan=true) inside Theta refuses with SecretOrCryptosafe!
    let mut pb = ModuleBuilder::new();
    let (_, pb_body, pfp) = pb.begin_function(
        f_sym,
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        Span::synthetic(),
    )?;
    let (ptb, ptp) = pb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (pbr, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (n_pbr_c, v_pbr_c) =
        pb.emit_const(pbr, ConstVal::Bool(true), fact_bool(), Span::synthetic())?;
    pb.set_region_results(pbr, &[v_pbr_c])?;
    let (pbr2, _) = pb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, v_pbr_c2) =
        pb.emit_const(pbr2, ConstVal::Bool(false), fact_bool(), Span::synthetic())?;
    pb.set_region_results(pbr2, &[v_pbr_c2])?;
    let mut m_pb = pb.finish();
    let rs = m_pb.region_pool.len() as u32;
    m_pb.region_pool.push(pbr);
    m_pb.region_pool.push(pbr2);
    let pb_out = ValueId(m_pb.values.len() as u32);
    let pb_nid = NodeId(m_pb.nodes.len() as u32);
    let os = m_pb.value_pool.len() as u32;
    m_pb.value_pool.push(pb_out);
    m_pb.values.try_push(ValueDef {
        region: ptb,
        origin: ValueOrigin::NodeOutput {
            node: pb_nid,
            index: 0,
        },
        name: None,
    })?;
    m_pb.edge_facts.push(fact_bool());
    m_pb.nodes.try_push(Node {
        region: ptb,
        kind: NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: true,
            branches: IdSpan::new(rs, 2),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(os, 1),
    })?;
    m_pb.node_spans.push(Span::synthetic());
    let ptb_reg = m_pb.regions.get_mut(ptb).ok_or("missing ptb")?;
    ptb_reg.nodes.push(pb_nid);
    ptb_reg.results = vec![pb_out, ptp[0]];
    // Add Theta in pb_body
    let th_out = ValueId(m_pb.values.len() as u32);
    let th_nid = NodeId(m_pb.nodes.len() as u32);
    let th_in = m_pb.value_pool.len() as u32;
    m_pb.value_pool.push(pfp[0]);
    let th_os = m_pb.value_pool.len() as u32;
    m_pb.value_pool.push(th_out);
    m_pb.values.try_push(ValueDef {
        region: pb_body,
        origin: ValueOrigin::NodeOutput {
            node: th_nid,
            index: 0,
        },
        name: None,
    })?;
    m_pb.edge_facts.push(fact_int());
    m_pb.nodes.try_push(Node {
        region: pb_body,
        kind: NodeKind::Theta { body: ptb },
        inputs: IdSpan::new(th_in, 1),
        outputs: IdSpan::new(th_os, 1),
    })?;
    m_pb.node_spans.push(Span::synthetic());
    let pb_reg = m_pb.regions.get_mut(pb_body).ok_or("missing pb_body")?;
    pb_reg.nodes.push(th_nid);
    pb_reg.results = vec![th_out];
    let pb_out_res = hoist_invariant_subgraphs(
        &m_pb,
        &HoistPlan {
            directives: vec![HoistDirective {
                node: n_pbr_c,
                kind: HoistKind::InitOnce,
            }],
            ..HoistPlan::default()
        },
    )?;
    assert_eq!(
        pb_out_res.report.refusals,
        vec![zed_opt::hoist::HoistRefusal {
            node: n_pbr_c,
            reason: HoistRefusalReason::SecretOrCryptosafe,
        }]
    );
    Ok(())
}

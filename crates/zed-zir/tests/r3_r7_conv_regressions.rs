//! Ring-R3 Round-7 `#1077` regressions for `zed-zir`:
//! - `R7-U1` (`rc_reuse.rs::fill_if_unknown`): a verified `Range` value
//!   forwarded through a `Gamma` or layout-invariant `Theta` into a param whose
//!   own `EdgeFact` admits an atom (`Unknown`, `Union([Range, Atom])`) receives
//!   no planner layout, so the planner never emits a `TryReuse` that the
//!   independent verifier (`rc_verify/indep_layout.rs`) rejects;
//! - `R7-U2` (`rc_verify/indep_layout.rs::indep_value_may_be_atom`): an
//!   `AtomWrap` input with a forged `Int` fact still withholds the `Range`
//!   layout of the `RangeMake` it feeds (single-revert test of the `AtomWrap`
//!   producer arm).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::rc_verify::verify_rc_balance_with_assumptions;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RcOp, RcPlanError, RegionKind,
    ReuseLayout, ZirType, analyze_liveness, infer_value_layouts, plan_reuse_loop, validate_module,
    verify_rc_balance, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_rng() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_tup() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

/// Plans and verifies `r_in = RangeMake(0, n)` (or `TupleMake(0, n)` when
/// `tuple`) forwarded into a `Gamma` branch param (`theta == false`) or a
/// `Theta` body param (`theta == true`) with fact `param_fact`; the child region
/// reads the param and allocates a fresh value of the same shape. Returns
/// whether the planner paired the param as a `TryReuse` source.
fn forwarded_is_reused(
    param_fact: &EdgeFact,
    theta: bool,
    tuple: bool,
) -> Result<bool, Box<dyn Error>> {
    let (make, read, src_fact, src_layout) = if tuple {
        (
            PrimOp::TupleMake,
            PrimOp::TupleGet(0),
            f_tup(),
            ReuseLayout::Tuple(2),
        )
    } else {
        (
            PrimOp::RangeMake { inclusive: false },
            PrimOp::RangeLen,
            f_rng(),
            ReuseLayout::Range,
        )
    };
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("fwd_range"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    let (_, z0) = mb.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, r_in) = mb.emit_prim(rid, make, &[z0, ps[1]], src_fact.clone(), sp())?;
    let kind = if theta {
        RegionKind::ThetaBody
    } else {
        RegionKind::GammaBranch
    };
    let (child, cp) = mb.create_region(kind, &[ParamSpec::new(param_fact.clone())])?;
    let (_, rl) = mb.emit_prim(child, read, &[cp[0]], f_int(), sp())?;
    let (_, c0) = mb.emit_const(child, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (n_t, r_t) = mb.emit_prim(child, make, &[c0, rl], src_fact.clone(), sp())?;
    if theta {
        let (_, stop) = mb.emit_const(
            child,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        mb.set_region_results(child, &[stop, r_t])?;
        let (_, to) = mb.emit_theta(rid, child, &[r_in], &[src_fact], sp())?;
        mb.set_region_results(rid, &[to[0]])?;
    } else {
        mb.set_region_results(child, &[r_t])?;
        let (other, op) = mb.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(param_fact.clone())],
        )?;
        mb.set_region_results(other, &[op[0]])?;
        let (_, go) = mb.emit_gamma(rid, ps[0], &[r_in], &[child, other], &[f_unk()], sp())?;
        mb.set_region_results(rid, &[go[0]])?;
    }
    let m = mb.finish();
    validate_module(&m)?;
    let liv = analyze_liveness(&m)?;
    let layouts = infer_value_layouts(&m, &liv);
    assert_eq!(
        layouts.get(r_in).copied().flatten(),
        Some(src_layout),
        "the forwarded value itself has a verified layout"
    );
    // The planner's own plan must pass the independent verifier.
    let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    verify_rc_balance(&m, &rc_plan)?;
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
    let paired = rc_plan.node(n_t).is_some_and(|n| {
        n.pre.contains(&RcOp::TryReuse {
            from: cp[0],
            target_node: n_t,
        })
    });
    assert_eq!(
        layouts.get(cp[0]).copied().flatten().is_some(),
        paired,
        "a param is paired exactly when the planner gave it a layout"
    );
    Ok(paired)
}

#[test]
fn r7_u1_range_forwarded_into_atom_admitting_param_plans_and_verifies() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let f_rng_or_atom = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Atom(Some(tag)),
    ]));
    for theta in [false, true] {
        // Control: a plain `Range(Int)` param keeps the layout and is reused.
        assert!(
            forwarded_is_reused(&f_rng(), theta, false)?,
            "theta={theta}: plain Range param must stay a reuse source"
        );
        // Atom-admitting params: no layout, no `TryReuse`, and the plan verifies.
        for fact in [f_unk(), f_rng_or_atom.clone()] {
            assert!(
                !forwarded_is_reused(&fact, theta, false)?,
                "theta={theta}: atom-admitting param must not be a Range reuse source"
            );
        }
        // Control: only `Range` is withheld; a tuple forwarded into an `Unknown`
        // param keeps its layout and stays a reuse source.
        assert!(
            forwarded_is_reused(&f_unk(), theta, true)?,
            "theta={theta}: a tuple forwarded into an Unknown param must stay a reuse source"
        );
    }
    Ok(())
}

#[test]
fn r7_u2_indep_layout_rejects_atom_wrap_input_with_forged_int_fact() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("indep_atom_wrap_forged"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    // The forged `Int` fact hides the atom from every type-based check, so only
    // the `AtomWrap` producer arm of `indep_value_may_be_atom` can see it.
    let (_, a) = mb.emit_prim(rid, PrimOp::AtomWrap(tag), &[ps[0]], f_int(), sp())?;
    let (_, r_bad) = mb.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[a, ps[1]],
        f_rng(),
        sp(),
    )?;
    let (_, rl) = mb.emit_prim(rid, PrimOp::RangeLen, &[r_bad], f_int(), sp())?;
    let (_, c0) = mb.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = mb.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (n_t, r_t) = mb.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        f_rng(),
        sp(),
    )?;
    let (_, out) = mb.emit_prim(rid, PrimOp::TupleMake, &[rl, r_t], f_unk(), sp())?;
    mb.set_region_results(rid, &[out])?;
    let m = mb.finish();
    validate_module(&m)?;
    let (_, mut rc_plan) = plan_reuse_loop(&m, &interner)?;
    let liv = analyze_liveness(&m)?;
    let mut forged_lays = infer_value_layouts(&m, &liv);
    assert_eq!(
        forged_lays.get(r_bad).copied().flatten(),
        None,
        "planner withholds the Range layout of an AtomWrap-fed RangeMake"
    );
    // Control: the planner's own plan (no reuse of `r_bad`) verifies.
    verify_rc_balance(&m, &rc_plan)?;
    // Forge `Drop(r_bad)` into `TryReuse { from: r_bad, target_node: n_t }`.
    for (_, nops) in rc_plan.node_ops.iter_mut() {
        nops.post.retain(|op| *op != RcOp::Drop(r_bad));
    }
    if let Some(nops) = rc_plan.node_ops.get_mut(n_t) {
        nops.pre.push(RcOp::TryReuse {
            from: r_bad,
            target_node: n_t,
        });
    }
    forged_lays.insert(r_bad, Some(ReuseLayout::Range));
    assert!(
        matches!(
            verify_rc_balance_with_assumptions(&m, &rc_plan, &liv, &forged_lays),
            Err(RcPlanError::InvalidReuse { .. })
        ),
        "independent verifier must reject a Range reuse of an AtomWrap-fed RangeMake"
    );
    Ok(())
}

//! Ring-R3 Round-6 convergence (`R3-R6-CONV`) `#1077` regressions for `zed-zir`:
//! - `R6-U2` Probe 3A (`rc_reuse.rs::direct_value_layout` / `prim_meta.rs::range_fact_layout`):
//!   `RangeMake`, `RangeMakeOpen`, and `RangeSlice` with an atom input and plain
//!   `Range(Int)` output fact receive `None` layout and are never paired as a
//!   `Range` reuse source, while non-constructor `Range(Int)` values (region
//!   params and `Gamma` results) retain `ReuseLayout::Range`;
//! - `R6-U2` Probe 3B (`rc_verify/indep_layout.rs`): independent verifier rejects
//!   forged `RcOp::TryReuse` and forged `assumed_layouts = Some(ReuseLayout::Range)`
//!   on atom-input `RangeMake*`/`RangeSlice` (across `Union([Range, Atom])`,
//!   `Unknown`, and forged plain `Range(Int)` output facts) as well as atom-admitting
//!   target `EdgeFact`s;
//! - `R6-U3` (`Z2n`, `Z3n`, `Z6n`): single-revert regressions for numeric-only
//!   `PrimOp::Add` in `reuse_loop_pair_wire`, `Const(Atom)` in `value_may_be_atom`,
//!   and `value_may_be_atom` in `mark_atom_passthrough_reads`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::rc_verify::verify_rc_balance_with_assumptions;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RcOp, RcPlanError, RegionKind,
    ReuseDispatchKind, ReuseLayout, ZirType, alloc_layout, analyze_liveness, infer_value_layouts,
    plan_reuse_loop, validate_module, verify_rc_balance, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_rng() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_pair() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}

#[test]
fn r6_u2_atom_input_range_with_plain_range_fact_is_not_a_reuse_source() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");

    // 1. `RangeMake`, `RangeMakeOpen`, and `RangeSlice` with atom input and forged
    //    plain `Range(Int)` output fact must NOT receive `ReuseLayout::Range`.
    for kind in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("range_plain_fact"),
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_rng()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, a) = b.emit_prim(rid, PrimOp::AtomWrap(tag), &[ps[0]], f_unk(), sp())?;
        let (rn, r) = match kind {
            0 => b.emit_prim(
                rid,
                PrimOp::RangeMake { inclusive: false },
                &[a, ps[1]],
                f_rng(),
                sp(),
            )?,
            1 => b.emit_prim(rid, PrimOp::RangeMakeOpen, &[a], f_rng(), sp())?,
            _ => b.emit_prim(rid, PrimOp::RangeSlice, &[ps[2], a, ps[1]], f_rng(), sp())?,
        };
        let (_, len) = b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int(), sp())?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, r2) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, ps[1]],
            f_rng(),
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[len, r2], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        validate_module(&m)?;
        assert_eq!(alloc_layout(&m, rn), None);
        let liv = analyze_liveness(&m)?;
        let layouts = infer_value_layouts(&m, &liv);
        assert_eq!(
            layouts.get(r).copied().flatten(),
            None,
            "kind {kind}: direct_value_layout must not fall through to Range"
        );
        // Region param `ps[2]` keeps `ReuseLayout::Range` via `range_fact_layout`.
        assert_eq!(
            layouts.get(ps[2]).copied().flatten(),
            Some(ReuseLayout::Range)
        );
        let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
        verify_rc_balance(&m, &rc_plan)?;
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
        assert!(
            plan.reuse_sites.iter().all(|s| s.from != r),
            "kind {kind}: atom-input range must never be paired as a reuse source"
        );
    }

    // 2. Positive control: a non-Range-ctor `NodeOutput` (`Gamma` returning `Range(Int)`)
    //    still receives `Some(ReuseLayout::Range)` from `range_fact_layout`.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("range_gamma_out"),
            &[
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_rng()),
                ParamSpec::new(f_rng()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (b0, p0) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_rng()), ParamSpec::new(f_rng())],
        )?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, p1) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_rng()), ParamSpec::new(f_rng())],
        )?;
        b.set_region_results(b1, &[p1[1]])?;
        let (_, g_outs) = b.emit_gamma(rid, ps[0], &[ps[1], ps[2]], &[b0, b1], &[f_rng()], sp())?;
        b.set_region_results(rid, &[g_outs[0]])?;
        let m = b.finish();
        let liv = analyze_liveness(&m)?;
        let layouts = infer_value_layouts(&m, &liv);
        assert_eq!(
            layouts.get(g_outs[0]).copied().flatten(),
            Some(ReuseLayout::Range)
        );
    }
    Ok(())
}

#[test]
fn r6_u2_indep_layout_rejects_forged_atom_range_reuse_assumptions() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let f_rng_or_atom = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Atom(Some(tag)),
    ]));

    // Build a clean baseline module whose `plan_reuse_loop` produces a valid
    // `TryReuse { from: r0, target_node: n_r1 }` for `RangeMake`.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("indep_range_forged"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, r0) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, ps[1]],
        f_rng(),
        sp(),
    )?;
    let (_, rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r0], f_int(), sp())?;
    let (n_r1, r1) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        f_rng(),
        sp(),
    )?;
    let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[rl, r1], f_unk(), sp())?;
    b.set_region_results(rid, &[out])?;
    let clean_m = b.finish();
    let (_, clean_rc) = plan_reuse_loop(&clean_m, &interner)?;
    let clean_liv = analyze_liveness(&clean_m)?;
    let clean_lays = infer_value_layouts(&clean_m, &clean_liv);
    assert!(clean_rc.node(n_r1).is_some_and(|n| {
        n.pre.contains(&RcOp::TryReuse {
            from: r0,
            target_node: n_r1,
        })
    }));
    // Positive control: clean RangeMake passes `verify_rc_balance_with_assumptions`.
    verify_rc_balance_with_assumptions(&clean_m, &clean_rc, &clean_liv, &clean_lays)?;

    // 1. Mutate source `r0`'s EdgeFact to `Union([Range, Atom])` or `Unknown` and pass forged
    //    `assumed_layouts[r0] = Some(Range)`: independent verifier MUST reject!
    for bad_src_fact in [f_rng_or_atom.clone(), f_unk()] {
        let mut m = clean_m.clone();
        if let Some(ef) = m.edge_facts.get_mut(r0.0 as usize) {
            *ef = bad_src_fact;
        }
        let liv = analyze_liveness(&m)?;
        let mut forged_lays = infer_value_layouts(&m, &liv);
        forged_lays.insert(r0, Some(ReuseLayout::Range));
        assert!(matches!(
            verify_rc_balance(&m, &clean_rc),
            Err(RcPlanError::InvalidReuse { .. })
        ));
        assert!(
            matches!(
                verify_rc_balance_with_assumptions(&m, &clean_rc, &liv, &forged_lays),
                Err(RcPlanError::InvalidReuse { .. })
            ),
            "independent verifier must reject forged Range assumption on atom-admitting source"
        );
    }

    // 2. Mutate target `r1`'s EdgeFact to `Union([Range, Atom])`: independent verifier MUST reject!
    {
        let mut m = clean_m.clone();
        if let Some(ef) = m.edge_facts.get_mut(r1.0 as usize) {
            *ef = f_rng_or_atom.clone();
        }
        let liv = analyze_liveness(&m)?;
        let mut forged_lays = infer_value_layouts(&m, &liv);
        forged_lays.insert(r0, Some(ReuseLayout::Range));
        assert!(
            matches!(
                verify_rc_balance_with_assumptions(&m, &clean_rc, &liv, &forged_lays),
                Err(RcPlanError::InvalidReuse { .. })
            ),
            "independent verifier must reject TryReuse targeting atom-admitting RangeMake"
        );
    }

    // 3. Direct atom-input `RangeMake(AtomWrap(#e), p1)` and `RangeMake(Const(Atom(#e)), p1)`
    //    with forged plain `Range(Int)` output fact + forged `TryReuse` + forged `assumed_layouts`:
    //    independent verifier MUST reject both!
    for use_const_atom in [false, true] {
        let mut mb = ModuleBuilder::new();
        let (fid, rid, ps) = mb.begin_function(
            interner.intern("indep_atom_in_range"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        mb.set_entry(fid);
        let (_, a) = if use_const_atom {
            mb.emit_const(rid, ConstVal::Atom(tag), f_int(), sp())?
        } else {
            mb.emit_prim(rid, PrimOp::AtomWrap(tag), &[ps[0]], f_unk(), sp())?
        };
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
        let (_, mut rc_plan) = plan_reuse_loop(&m, &interner)?;
        // Forge converting Drop(r_bad) into TryReuse { from: r_bad, target_node: n_t }.
        for (_, nops) in rc_plan.node_ops.iter_mut() {
            nops.post.retain(|op| *op != RcOp::Drop(r_bad));
        }
        if let Some(nops) = rc_plan.node_ops.get_mut(n_t) {
            nops.pre.push(RcOp::TryReuse {
                from: r_bad,
                target_node: n_t,
            });
        }
        let liv = analyze_liveness(&m)?;
        let mut forged_lays = infer_value_layouts(&m, &liv);
        forged_lays.insert(r_bad, Some(ReuseLayout::Range));
        assert!(
            matches!(
                verify_rc_balance_with_assumptions(&m, &rc_plan, &liv, &forged_lays),
                Err(RcPlanError::InvalidReuse { .. })
            ),
            "use_const_atom={use_const_atom}: independent verifier must reject atom-input RangeMake"
        );
    }

    // 4. `Gamma` forwarded `Range(Int)` into a branch param widened to `Union([Range, Atom])`:
    //    exercises `edge_fact_allows_layout` independently of `indep_alloc_layout`.
    {
        let mut mb = ModuleBuilder::new();
        let (fid, rid, ps) = mb.begin_function(
            interner.intern("indep_gamma_range_union"),
            &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        mb.set_entry(fid);
        let (_, z0) = mb.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, r_in) = mb.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[z0, ps[1]],
            f_rng(),
            sp(),
        )?;
        let (b0, p0) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_rng())])?;
        let (_, rl) = mb.emit_prim(b0, PrimOp::RangeLen, &[p0[0]], f_int(), sp())?;
        let (_, c0) = mb.emit_const(b0, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = mb.emit_const(b0, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (n_t, r_t) = mb.emit_prim(
            b0,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng(),
            sp(),
        )?;
        let (_, out0) = mb.emit_prim(b0, PrimOp::TupleMake, &[rl, r_t], f_unk(), sp())?;
        mb.set_region_results(b0, &[out0])?;
        let (b1, p1) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_rng())])?;
        let (_, out1) = mb.emit_prim(b1, PrimOp::TupleMake, &[p1[0], p1[0]], f_unk(), sp())?;
        mb.set_region_results(b1, &[out1])?;
        let (_, go) = mb.emit_gamma(rid, ps[0], &[r_in], &[b0, b1], &[f_unk()], sp())?;
        mb.set_region_results(rid, &[go[0]])?;
        let mut m = mb.finish();
        let (_, rc_plan) = plan_reuse_loop(&m, &interner)?;
        // Baseline: `p0[0]` is validly paired with `n_t` via TryReuse before widening.
        assert!(rc_plan.node(n_t).is_some_and(|n| {
            n.pre.contains(&RcOp::TryReuse {
                from: p0[0],
                target_node: n_t,
            })
        }));
        let clean_liv = analyze_liveness(&m)?;
        let mut forged_lays = infer_value_layouts(&m, &clean_liv);
        verify_rc_balance_with_assumptions(&m, &rc_plan, &clean_liv, &forged_lays)?;
        // Widen `p0[0]` to `Union([Range, Atom])`: `edge_fact_allows_layout` MUST block it!
        if let Some(ef) = m.edge_facts.get_mut(p0[0].0 as usize) {
            *ef = f_rng_or_atom;
        }
        forged_lays.insert(p0[0], Some(ReuseLayout::Range));
        let liv = analyze_liveness(&m)?;
        assert!(
            matches!(
                verify_rc_balance_with_assumptions(&m, &rc_plan, &liv, &forged_lays),
                Err(RcPlanError::InvalidReuse { .. })
            ),
            "independent verifier must reject Range reuse on Gamma param widened to Union([Range, Atom])"
        );
    }
    Ok(())
}

/// Plans `t0 = TupleMake(p0, p1); s = op(t0, 1); TupleMake(s, p0)` and returns
/// the dispatch kind of the reuse site whose source is `t0`.
fn pair_reuse_dispatch(op: PrimOp, t0_fact: EdgeFact) -> Result<ReuseDispatchKind, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("pair_read"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, t0) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], t0_fact, sp())?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, s) = b.emit_prim(r, op, &[t0, c1], f_unk(), sp())?;
    let (_, t1) = b.emit_prim(r, PrimOp::TupleMake, &[s, ps[0]], f_unk(), sp())?;
    b.set_region_results(r, &[t1])?;
    let m = b.finish();
    let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
    let site = plan
        .reuse_sites
        .iter()
        .find(|s| s.from == t0)
        .ok_or("no reuse site whose source is t0")?;
    Ok(site.dispatch)
}

#[test]
fn r6_u3_add_with_non_numeric_operand_blocks_static_in_place_reuse() -> TestRes {
    // Control: `Sub` is a non-retaining read of a non-atom tuple.
    assert_eq!(
        pair_reuse_dispatch(PrimOp::Sub, f_pair())?,
        ReuseDispatchKind::StaticUnconditionalInPlace
    );
    // `Add` is a non-retaining read only when every operand is numeric.
    assert_eq!(
        pair_reuse_dispatch(PrimOp::Add, f_pair())?,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    Ok(())
}

#[test]
fn r6_u3_atom_admitting_operand_of_read_blocks_static_in_place_reuse() -> TestRes {
    // Same module as the `Sub` control above, but the operand's fact admits an
    // atom (`Unknown`) while its layout is `Tuple(2)`, not `AtomPayload`.
    assert_eq!(
        pair_reuse_dispatch(PrimOp::Sub, f_unk())?,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    Ok(())
}

#[test]
fn r6_u3_const_atom_with_forged_int_fact_withholds_range_layout() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("const_atom_range"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, ca) = b.emit_const(r, ConstVal::Atom(tag), f_int(), sp())?;
    let (rn, rv) = b.emit_prim(
        r,
        PrimOp::RangeMake { inclusive: false },
        &[ca, ps[0]],
        f_rng(),
        sp(),
    )?;
    b.set_region_results(r, &[rv])?;
    let m = b.finish();
    assert_eq!(
        alloc_layout(&m, rn),
        None,
        "`RangeMake(Const(Atom), _)` returns the atom, never a `Range` cell"
    );
    let liv = analyze_liveness(&m)?;
    assert_eq!(
        infer_value_layouts(&m, &liv).get(rv).copied().flatten(),
        None
    );
    Ok(())
}

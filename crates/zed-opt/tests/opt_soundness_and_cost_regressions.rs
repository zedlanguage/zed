//! Regression tests for `zed-opt` soundness and extraction cost ordering:
//! - `iv_mod_sr` refuses `PrimOp::Mod(base + j, u)` when `base` has a fallible
//!   `Int | Atom` union carrier (even if its integer domain is non-negative),
//!   preventing unsound unboxed `i64` typing or overwriting `#otherErr` with
//!   `#divByZero`, while still strength-reducing exact `Int` bases.
//! - `rec_fuse_analyze_effects::compute_func_impure_mask` marks helper functions
//!   containing `ParBool`, `ParFork`, or `DagSchedule` (and their callers) impure,
//!   blocking fusion across intervening parallel helper calls.
//! - `DefaultCostModel` ranks `Add == Sub == Shl == Shr == BitAnd < Mul < Div == Mod < Pow`
//!   so strength-reduced shifts/masks/adds/multiplies beat `Mul`/`Div`/`Mod`/`Pow`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    CostModel, DefaultCostModel, EAcOp, EBinOp, EGraph, ENode, ExtractConfig, ExtractedNode,
    MergeReason, RecFuseConfig, extract_acyclic, extract_dag_aware, optimize_rec_fuse,
    strength_reduce_unit_stride_mods,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagScheduleEmitSpec, DomainSummary, EdgeFact, ForkMode,
    FuncId, IntInterval, JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp,
    RegionKind, WorkQuantum, ZirModule, ZirType, validate_module,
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

fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_iv_mod_with_base_fact(
    base_fact: EdgeFact,
    u_fact: EdgeFact,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let dz = interner.intern("divByZero");
    let other = interner.intern("otherErr");
    let res_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(dz)),
        ZirType::Atom(Some(other)),
    ]));
    let mut b = ModuleBuilder::new();
    let specs = [
        ParamSpec::new(base_fact),
        ParamSpec::new(dom_iv(1, 32)),
        ParamSpec::new(u_fact.clone()),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("mod_base"), &specs, true, sp())?;
    b.set_entry(fid);

    let pfacts = [dom_iv(0, 32), res_f.clone(), u_fact];
    let tspecs: Vec<ParamSpec> = pfacts.iter().cloned().map(ParamSpec::new).collect();
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, jp) = b.emit_load_param(tb, 0, dom_iv(0, 32), sp())?;
    let (_, sum_bj) = b.emit_prim(tb, PrimOp::Add, &[pv[0], jp], res_f.clone(), sp())?;
    let (_, rem) = b.emit_prim(tb, PrimOp::Mod, &[sum_bj, tp[2]], res_f.clone(), sp())?;
    let (_, acc_next) = b.emit_prim(tb, PrimOp::Add, &[tp[1], rem], res_f.clone(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), dom_iv(1, 1), sp())?;
    let (_, j_next) = b.emit_prim(tb, PrimOp::Add, &[jp, c1], dom_iv(1, 33), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[j_next, pv[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, j_next, acc_next, tp[2]])?;

    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::zero()), dom_iv(0, 0), sp())?;
    let (_, th_outs) = b.emit_theta(root, tb, &[z0, z0, pv[2]], &pfacts, sp())?;
    b.set_region_results(root, &[th_outs[1]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn iv_mod_sr_rejects_fallible_union_base_and_reduces_exact_int_base() -> TestRes {
    let mut interner = Interner::new();
    let err_sym = interner.intern("otherErr");
    let fallible_nonneg_base = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(err_sym)),
    ]))
    .with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(50),
    )));

    for u_fact in [dom_iv(1, 16), f_int()] {
        let mut fallible_mod =
            build_iv_mod_with_base_fact(fallible_nonneg_base.clone(), u_fact.clone())?;
        assert_eq!(strength_reduce_unit_stride_mods(&mut fallible_mod)?, 0);
        validate_module(&fallible_mod)?;

        let mut exact_mod = build_iv_mod_with_base_fact(dom_iv(0, 50), u_fact)?;
        assert_eq!(strength_reduce_unit_stride_mods(&mut exact_mod)?, 1);
        validate_module(&exact_mod)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum HelperKind {
    Pure,
    ParBool,
    ParFork,
    DagSchedule,
}

fn add_map_and_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    hfid: FuncId,
) -> Result<(FuncId, FuncId), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let (mfid, mrid, mps) = b.begin_function(
        interner.intern("map_p"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, is_n) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, hv) = b.emit_apply(br_r, ApplyTarget::Direct(hfid), &[], &[f_int()], sp())?;
    let (_, mhd) = b.emit_prim(br_r, PrimOp::Add, &[hd, hv[0]], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(mfid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mhd, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, mg) = b.emit_gamma(mrid, is_n, &[mps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(mrid, &[mg[0]])?;

    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (sfid, srid, sps) = b.begin_function(interner.intern("sum_c"), &specs, false, sp())?;
    let (_, sis_n) = b.emit_prim(srid, PrimOp::AtomIs(nil), &[sps[0]], f_bool(), sp())?;
    let (sr, srp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, shd) = b.emit_prim(sr, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
    let (_, stl) = b.emit_prim(sr, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(sr, PrimOp::Add, &[srp[1], shd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        sr,
        ApplyTarget::Direct(sfid),
        &[stl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(sr, &[tail[0]])?;
    let (sb, sbp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(sb, &[sbp[1]])?;
    let (_, sg) = b.emit_gamma(srid, sis_n, &sps, &[sr, sb], &[f_int()], sp())?;
    b.set_region_results(srid, &[sg[0]])?;
    Ok((mfid, sfid))
}

fn add_intervening_helper(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    kind: HelperKind,
) -> Result<FuncId, Box<dyn Error>> {
    let (leaf_fid, lrid, _) = b.begin_function(interner.intern("leaf_h"), &[], false, sp())?;
    match kind {
        HelperKind::Pure => {
            let (_, v) = b.emit_const(lrid, ConstVal::Int(Int::one()), f_int(), sp())?;
            b.set_region_results(lrid, &[v])?;
        }
        HelperKind::ParBool => {
            let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
            let (_, t0) = b.emit_const(b0, ConstVal::Bool(true), f_bool(), sp())?;
            b.set_region_results(b0, &[t0])?;
            let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
            let (_, t1) = b.emit_const(b1, ConstVal::Bool(true), f_bool(), sp())?;
            b.set_region_results(b1, &[t1])?;
            let (_, pb) =
                b.emit_par_bool(lrid, ParBoolOp::And, false, &[], &[b0, b1], f_bool(), sp())?;
            let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, c1) = b.emit_const(gt, ConstVal::Int(Int::one()), f_int(), sp())?;
            b.set_region_results(gt, &[c1])?;
            let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, c0) = b.emit_const(gf, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.set_region_results(gf, &[c0])?;
            let (_, g) = b.emit_gamma(lrid, pb, &[], &[gf, gt], &[f_int()], sp())?;
            b.set_region_results(lrid, &[g[0]])?;
        }
        HelperKind::ParFork => {
            let (b0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
            let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::one()), f_int(), sp())?;
            b.set_region_results(b0, &[c1])?;
            let (b1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
            let (_, c2) = b.emit_const(b1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            b.set_region_results(b1, &[c2])?;
            let (_, pf) = b.emit_par_fork(
                lrid,
                ParForkEmitSpec {
                    join_mode: JoinMode::All,
                    fork_mode: ForkMode::Inline,
                    spec_arm_mask: 0,
                    guard: None,
                    forwarded_inputs: &[],
                    branches: &[b0, b1],
                    branch_quanta: vec![WorkQuantum::constant(1, 1, 0); 2],
                    out_facts: &[f_int(), f_int()],
                    spec_mem_headroom_pct: 0,
                    cryptosafe: false,
                },
                sp(),
            )?;
            let (_, s) = b.emit_prim(lrid, PrimOp::Add, &[pf[0], pf[1]], f_int(), sp())?;
            b.set_region_results(lrid, &[s])?;
        }
        HelperKind::DagSchedule => {
            let (ch0, _) = b.create_region(RegionKind::DagChunk, &[])?;
            let (_, c1) = b.emit_const(ch0, ConstVal::Int(Int::one()), f_int(), sp())?;
            b.set_region_results(ch0, &[c1])?;
            let (ch1, _) = b.create_region(RegionKind::DagChunk, &[])?;
            let (_, c2) = b.emit_const(ch1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            b.set_region_results(ch1, &[c2])?;
            let (_, dg) = b.emit_dag_schedule(
                lrid,
                DagScheduleEmitSpec {
                    fork_mode: ForkMode::Inline,
                    guard: None,
                    outer_inputs: &[],
                    chunks: vec![
                        DagChunkMeta {
                            region: ch0,
                            quantum: WorkQuantum::constant(1, 1, 0),
                            heft_rank: 1,
                            lpt_rank: 1,
                            heft_lane: 0,
                            input_sources: Vec::new(),
                            result_count: 1,
                        },
                        DagChunkMeta {
                            region: ch1,
                            quantum: WorkQuantum::constant(1, 1, 0),
                            heft_rank: 1,
                            lpt_rank: 1,
                            heft_lane: 0,
                            input_sources: Vec::new(),
                            result_count: 1,
                        },
                    ],
                    edges: Vec::new(),
                    output_sources: vec![(0, 0), (1, 0)],
                    out_facts: &[f_int(), f_int()],
                },
                sp(),
            )?;
            let (_, s) = b.emit_prim(lrid, PrimOp::Add, &[dg[0], dg[1]], f_int(), sp())?;
            b.set_region_results(lrid, &[s])?;
        }
    }
    // Wrap `leaf_fid` in an outer caller to verify transitive `rev_callers` propagation too.
    let (wrap_fid, wrid, _) = b.begin_function(interner.intern("wrap_h"), &[], false, sp())?;
    let (_, wout) = b.emit_apply(wrid, ApplyTarget::Direct(leaf_fid), &[], &[f_int()], sp())?;
    b.set_region_results(wrid, &[wout[0]])?;
    Ok(wrap_fid)
}

#[test]
fn rec_fuse_marks_par_bool_par_fork_and_dag_schedule_helpers_impure() -> TestRes {
    for (kind, expected_fusions) in [
        (HelperKind::Pure, 1usize),
        (HelperKind::ParBool, 0),
        (HelperKind::ParFork, 0),
        (HelperKind::DagSchedule, 0),
    ] {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let hfid = add_intervening_helper(&mut b, &mut interner, kind)?;
        let (mfid, sfid) = add_map_and_sum(&mut b, &mut interner, hfid)?;
        let (efid, erid, eps) = b.begin_function(
            interner.intern("entry"),
            &[ParamSpec::new(f_unk())],
            true,
            sp(),
        )?;
        b.set_entry(efid);
        let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, mapped) =
            b.emit_apply(erid, ApplyTarget::Direct(mfid), &[eps[0]], &[f_unk()], sp())?;
        let (_, summed) = b.emit_apply(
            erid,
            ApplyTarget::Direct(sfid),
            &[mapped[0], z],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(erid, &[summed[0]])?;
        let module = b.finish();
        validate_module(&module)?;
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.steps_applied, expected_fusions);
    }
    Ok(())
}

#[test]
fn egraph_default_cost_model_prefers_strength_reduced_ops_over_mul_div_mod_pow() -> TestRes {
    let m = DefaultCostModel::default();
    let cfg = ExtractConfig::default();

    let add2 = ENode::AcMulti(EAcOp::Add, vec![zed_opt::EClassId(0), zed_opt::EClassId(1)]);
    let bitand2 = ENode::AcMulti(
        EAcOp::BitAnd,
        vec![zed_opt::EClassId(0), zed_opt::EClassId(1)],
    );
    let sub2 = ENode::Binary(EBinOp::Sub, zed_opt::EClassId(0), zed_opt::EClassId(1));
    let shl2 = ENode::Binary(EBinOp::Shl, zed_opt::EClassId(0), zed_opt::EClassId(1));
    let shr2 = ENode::Binary(EBinOp::Shr, zed_opt::EClassId(0), zed_opt::EClassId(1));
    let mul2 = ENode::AcMulti(EAcOp::Mul, vec![zed_opt::EClassId(0), zed_opt::EClassId(1)]);
    let div2 = ENode::Binary(EBinOp::Div, zed_opt::EClassId(0), zed_opt::EClassId(1));
    let mod2 = ENode::Binary(EBinOp::Mod, zed_opt::EClassId(0), zed_opt::EClassId(1));
    let pow2 = ENode::Binary(EBinOp::Pow, zed_opt::EClassId(0), zed_opt::EClassId(1));

    assert_eq!(m.op_cost(&add2), m.op_cost(&sub2));
    assert_eq!(m.op_cost(&add2), m.op_cost(&shl2));
    assert_eq!(m.op_cost(&add2), m.op_cost(&shr2));
    assert_eq!(m.op_cost(&add2), m.op_cost(&bitand2));
    assert!(m.op_cost(&add2) < m.op_cost(&mul2));
    assert!(m.op_cost(&mul2) < m.op_cost(&div2));
    assert_eq!(m.op_cost(&div2), m.op_cost(&mod2));
    assert!(m.op_cost(&div2) < m.op_cost(&pow2));

    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let c1 = eg.add(ENode::ConstInt(Int::one()))?;
    let c2 = eg.add(ENode::ConstInt(Int::from(2)))?;
    let c7 = eg.add(ENode::ConstInt(Int::from(7)))?;
    let c8 = eg.add(ENode::ConstInt(Int::from(8)))?;

    // 1. `x / 2` vs `x >> 1` -> extracts `Shr`.
    let n_div = eg.add(ENode::Binary(EBinOp::Div, x, c2))?;
    let n_shr = eg.add(ENode::Binary(EBinOp::Shr, x, c1))?;
    let _ = eg.union(n_div, n_shr, MergeReason::Congruence)?;

    // 2. `x mod 8` vs `x & 7` -> extracts `BitAnd`.
    let n_mod = eg.add(ENode::Binary(EBinOp::Mod, x, c8))?;
    let n_and = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, c7]))?;
    let _ = eg.union(n_mod, n_and, MergeReason::Congruence)?;

    // 3. `x * 2` vs `x << 1` -> extracts `Shl`.
    let n_mul2 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, c2]))?;
    let n_shl1 = eg.add(ENode::Binary(EBinOp::Shl, x, c1))?;
    let _ = eg.union(n_mul2, n_shl1, MergeReason::Congruence)?;

    // 4. `x ^ 2` vs `x * x` -> extracts `Mul(x, x)` in both tree and DAG extraction.
    let n_pow2 = eg.add(ENode::Binary(EBinOp::Pow, x, c2))?;
    let n_sq = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, x]))?;
    let _ = eg.union(n_pow2, n_sq, MergeReason::Congruence)?;
    eg.rebuild()?;

    let ex_div = extract_acyclic(&eg, n_div, &m, cfg)?;
    assert!(matches!(
        ex_div.nodes[ex_div.root.0 as usize],
        ExtractedNode::Binary(EBinOp::Shr, _, _)
    ));

    let ex_mod = extract_acyclic(&eg, n_mod, &m, cfg)?;
    assert!(matches!(
        ex_mod.nodes[ex_mod.root.0 as usize],
        ExtractedNode::AcMulti(EAcOp::BitAnd, _)
    ));

    let ex_mul = extract_acyclic(&eg, n_mul2, &m, cfg)?;
    assert!(matches!(
        ex_mul.nodes[ex_mul.root.0 as usize],
        ExtractedNode::Binary(EBinOp::Shl, _, _)
    ));

    for ex_pow in [
        extract_acyclic(&eg, n_pow2, &m, cfg)?,
        extract_dag_aware(&eg, n_pow2, &m, cfg)?,
    ] {
        assert!(matches!(
            ex_pow.nodes[ex_pow.root.0 as usize],
            ExtractedNode::AcMulti(EAcOp::Mul, _)
        ));
    }
    Ok(())
}

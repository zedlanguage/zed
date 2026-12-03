//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `domain_fact`,
//! `domain_fact_problems`, `incremental_extract`, and `law_replay/purity_cache`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, Congruence, ConstId, ConstVal, DomainSummary, EdgeFact, ElseArm,
    EmptyLevelPolicy, FuncId, IntInterval, KeyPath, KeyStep, LineageTransform, ModuleBuilder,
    NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert,
};

use crate::cert::{DomainFactKind, LinearWitness, RewriteStep, StepJustification};
use crate::cert_replay::CombinedReplayError;
use crate::domain_fact::{sound_int_bounds, verify_domain_fact_step};
use crate::domain_fact_problems::{bounds_check_problem, derived_arith_bounds};
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};

use super::btree_seq::RegionNodeTree;
use super::incremental_extract::extract_single_func_module;
use super::index::ReplayIndex;
use super::purity_cache::ReplayPurityCache;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn cov_extract_rich_func_direct_call_and_purity_cache_resize() -> Res {
    let mut interner = Interner::new();
    let f0 = interner.intern("rich");
    let f1 = interner.intern("callee");
    let err_sym = interner.intern("boom");
    let fld = interner.intern("k");
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);

    let mut b = ModuleBuilder::new();
    let (fid0, r0, p0) = b.begin_function(
        f0,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid0);
    let mut reg_ef = f_int();
    reg_ef.alias = AliasClass::Region(r0);
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::one()), reg_ef, sp())?;
    let (c1_dup_n, c1_dup) = b.emit_const(r0, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (_, id_lam) = b.emit_lambda(
        r0,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[fls, tp[0]])?;
    let (_, th_v) = b.emit_theta(r0, tb, &[c1], &[f_int()], sp())?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    // Reindex referencing outer `id_lam` inside GammaBranch -> exercises for_each_outer_lambda_body in refresh_func!
    let (_, re_v) = b.emit_prim(gb1, PrimOp::Reindex, &[gp1[0], id_lam], f_int(), sp())?;
    b.set_region_results(gb1, &[re_v])?;
    let (_, gm_v) = b.emit_gamma(r0, p0[0], &[th_v[0]], &[gb0, gb1], &[f_int()], sp())?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (ha, hp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(ha, &[hp[0]])?;
    let (da, dp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(da, &[dp[0]])?;
    let (eh_n, eh_v) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: ha,
        }],
        Some(da),
        &[gm_v[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[eh_v[0], c1_dup], f_int(), sp())?;
    b.set_region_results(r0, &[sum])?;

    let (fid1, r1, p1) = b.begin_function(
        f1,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, call_v) = b.emit_apply(
        r1,
        ApplyTarget::Direct(fid0),
        &[p1[0], p1[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r1, &[call_v[0]])?;

    let mut m = b.finish();
    // Point c1_dup_n to ConstId(0) so `const_map.get(&old_c)` hits `Some(&mapped)`!
    if let Some(n) = m.nodes.get_mut(c1_dup_n) {
        n.kind = NodeKind::Const(ConstId(0));
    }
    m.remaps.push(NodeRemapInfo {
        node: eh_n,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.keypaths.push(ValueKeyPath {
        value: sum,
        source: Some(p0[1]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(fld), KeyStep::DynamicKey(c1)]),
        origin: OriginDescriptor::new(None, sp()),
    });
    // KeyPaths with unmapped source & DynamicKey cover copy_keypath early-return guards.
    m.keypaths.push(ValueKeyPath {
        value: c1,
        source: Some(ValueId(999)),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        origin: OriginDescriptor::new(None, sp()),
    });
    m.keypaths.push(ValueKeyPath {
        value: c1_dup,
        source: None,
        transform: LineageTransform::Root,
        keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(ValueId(999))]),
        origin: OriginDescriptor::new(None, sp()),
    });

    let idx = ReplayIndex::build(&m);
    let rids: Vec<RegionId> = (0..m.regions.len()).map(|i| RegionId(i as u32)).collect();
    let tree = RegionNodeTree::build(&m, &rids);
    let mini = extract_single_func_module(&m, &idx, &tree, fid0).ok_or("extract fid0")?;
    assert_eq!(mini.funcs.len(), 1);
    assert_eq!(mini.remaps.len(), 1);
    assert_eq!(mini.keypaths.len(), 1);
    assert!(extract_single_func_module(&m, &idx, &tree, fid1).is_none());
    assert!(extract_single_func_module(&m, &idx, &tree, FuncId(99)).is_none());

    let mut pc = ReplayPurityCache::empty();
    let mut m2 = m.clone();
    if let Some(f) = m2.edge_facts.get_mut(sum.0 as usize) {
        f.purity = Purity::Impure;
    }
    let idx2 = ReplayIndex::build(&m2);
    pc.refresh_func(&m2, &idx2, r0);
    pc.update_node_purity(r0, NodeId(0), false);
    pc.update_node_purity(r0, NodeId(0), true);
    pc.update_node_purity(RegionId(99), NodeId(999), false);
    Ok(())
}

#[test]
fn cov_domain_fact_and_problems_all_error_and_bound_paths() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("df_all");
    let mut b = ModuleBuilder::new();
    let mut bot_f = f_int();
    bot_f.domain = Some(DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    });
    let mut inv_f = f_int();
    inv_f.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(5), Int::from(1))),
        ..DomainSummary::default()
    });
    let mut zero_iv = f_int();
    zero_iv.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-1), Int::from(1))),
        ..DomainSummary::default()
    });
    let mut in_rng_iv = f_int();
    in_rng_iv.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0), Int::from(2))),
        ..DomainSummary::default()
    });
    let mut half_open = f_int();
    half_open.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::one()),
            hi: None,
        }),
        ..DomainSummary::default()
    });
    let mut cg_ok = f_int();
    cg_ok.domain = Some(DomainSummary {
        congruence: Some(Congruence {
            rem: Int::zero(),
            modulus: Int::from(2),
        }),
        ..DomainSummary::default()
    });
    let mut cg_bad = f_int();
    cg_bad.domain = Some(DomainSummary {
        congruence: Some(Congruence {
            rem: Int::from(-1),
            modulus: Int::from(2),
        }),
        ..DomainSummary::default()
    });
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(bot_f),
            ParamSpec::new(inv_f),
            ParamSpec::new(zero_iv),
            ParamSpec::new(in_rng_iv),
            ParamSpec::new(half_open),
            ParamSpec::new(f_bool()),
            ParamSpec::new(cg_ok),
            ParamSpec::new(cg_bad),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, cbig) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(i64::MAX).mul(&Int::from(2))),
        f_int(),
        sp(),
    )?;
    let (_, cb) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, arr3) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c2, c5], f_arr_int(), sp())?;
    let (_, arr3_len) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr3], f_int(), sp())?;
    let (_, par_len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (add_const, add_v) = b.emit_prim(rid, PrimOp::Add, &[c5, c2], f_int(), sp())?;
    let (_, rng_big) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[cbig, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_big2) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, cbig],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rg_big1, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_big, c0], f_int(), sp())?;
    let (rg_big2, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_big2, c0], f_int(), sp())?;
    let (_, rng_dyn) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[add_v, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_bool) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[cb, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_e) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c0],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (ag_lit_c0, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr3, c0], f_int(), sp())?;
    let (ag_ok_iv, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr3, ps[4]], f_int(), sp())?;
    let (ag_bad_coll, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[add_v, c0], f_int(), sp())?;
    let (rg_dyn, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_dyn, c0], f_int(), sp())?;
    let (rg_bool, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_bool, c0], f_int(), sp())?;
    let (rg_oob, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_e, c0], f_int(), sp())?;
    let (rg_bot, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_e, ps[1]], f_int(), sp())?;
    let (rg_inv, _) = b.emit_prim(rid, PrimOp::RangeGet, &[rng_e, ps[2]], f_int(), sp())?;
    let (sl_unb, _) = b.emit_prim(
        rid,
        PrimOp::ArraySlice,
        &[arr3, ps[0], c2],
        f_arr_int(),
        sp(),
    )?;
    let (sl_bad_coll, _) =
        b.emit_prim(rid, PrimOp::ArraySlice, &[ps[0], c0, c2], f_arr_int(), sp())?;
    let (sl_ok_bad_w, _) =
        b.emit_prim(rid, PrimOp::ArraySlice, &[arr3, c0, c2], f_arr_int(), sp())?;
    let (div_zero_iv, _) = b.emit_prim(rid, PrimOp::Div, &[c5, ps[3]], f_int(), sp())?;
    let (div_cg, _) = b.emit_prim(rid, PrimOp::Div, &[c5, c2], f_int(), sp())?;
    let (mod_zero, _) = b.emit_prim(rid, PrimOp::Mod, &[c5, c0], f_int(), sp())?;
    let (mod_bool_c, _) = b.emit_prim(rid, PrimOp::Mod, &[cb, c2], f_int(), sp())?;
    let (mod_bool_p, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[6], c2], f_int(), sp())?;
    let (mod_bot_p, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[1], c2], f_int(), sp())?;
    let (mod_bad_cg, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[8], c2], f_int(), sp())?;
    let (add_cg_op, _) = b.emit_prim(rid, PrimOp::Add, &[ps[7], c2], f_int(), sp())?;
    let (bit_lit, _) = b.emit_prim(rid, PrimOp::BitAnd, &[c5, c0], f_int(), sp())?;
    let (bad_cg_rhs, _) = b.emit_prim(rid, PrimOp::Mod, &[c5, ps[0]], f_int(), sp())?;
    let (ag_no_in, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr3, c0], f_int(), sp())?;
    let (ag_one_in, _) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr3, c0], f_int(), sp())?;
    let (sl_short, _) = b.emit_prim(rid, PrimOp::ArraySlice, &[arr3, c0, c2], f_arr_int(), sp())?;
    let (div_short, _) = b.emit_prim(rid, PrimOp::Div, &[c5, c2], f_int(), sp())?;
    let (mod_short, _) = b.emit_prim(rid, PrimOp::Mod, &[c5, c2], f_int(), sp())?;
    b.set_region_results(rid, &[arr3_len])?;
    let mut m = b.finish();
    for (nid, len) in [
        (ag_no_in, 0u32),
        (ag_one_in, 1),
        (sl_short, 2),
        (div_short, 1),
        (mod_short, 1),
    ] {
        if let Some(n) = m.nodes.get_mut(nid) {
            n.inputs.len = len;
        }
    }

    let entail = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::zero(),
            }],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::zero(),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    };
    let mut bad_cert_w = LinearWitness {
        problem: bounds_check_problem(&Int::zero(), &Int::zero(), &Int::from(3)),
        cert: FarkasCert { steps: Vec::new() },
    };
    bad_cert_w.cert.steps.clear();
    let step_same = |matched: Vec<u32>| RewriteStep {
        before: Digest::ZERO,
        after: Digest::ZERO,
        matched,
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::BoundsCheck,
            witness: entail.clone(),
        },
    };
    assert!(matches!(
        verify_domain_fact_step(
            &m,
            &step_same(vec![rg_oob.0, ag_ok_iv.0]),
            DomainFactKind::BoundsCheck,
            &entail,
            0
        ),
        Err(CombinedReplayError::InvalidDomainFactMatched { .. })
    ));
    assert!(
        verify_domain_fact_step(
            &m,
            &step_same(vec![ag_lit_c0.0]),
            DomainFactKind::BoundsCheck,
            &bad_cert_w,
            0,
        )
        .is_err()
    );
    for (nid, kind) in [
        (ag_lit_c0, DomainFactKind::BoundsCheck),
        (ag_ok_iv, DomainFactKind::BoundsCheck),
        (ag_bad_coll, DomainFactKind::BoundsCheck),
        (rg_big1, DomainFactKind::BoundsCheck),
        (rg_big2, DomainFactKind::BoundsCheck),
        (rg_dyn, DomainFactKind::BoundsCheck),
        (rg_bool, DomainFactKind::BoundsCheck),
        (rg_oob, DomainFactKind::BoundsCheck),
        (rg_bot, DomainFactKind::BoundsCheck),
        (rg_inv, DomainFactKind::BoundsCheck),
        (sl_unb, DomainFactKind::BoundsCheck),
        (sl_bad_coll, DomainFactKind::BoundsCheck),
        (sl_ok_bad_w, DomainFactKind::BoundsCheck),
        (ag_no_in, DomainFactKind::BoundsCheck),
        (ag_one_in, DomainFactKind::BoundsCheck),
        (sl_short, DomainFactKind::BoundsCheck),
        (add_const, DomainFactKind::BoundsCheck),
        (div_short, DomainFactKind::DivByZeroCheck),
        (div_zero_iv, DomainFactKind::OverflowCheck),
        (add_const, DomainFactKind::OverflowCheck),
        (rg_oob, DomainFactKind::OverflowCheck),
        (add_cg_op, DomainFactKind::CongruenceElision),
        (bad_cg_rhs, DomainFactKind::CongruenceElision),
        (mod_zero, DomainFactKind::CongruenceElision),
        (mod_bool_c, DomainFactKind::CongruenceElision),
        (mod_bool_p, DomainFactKind::CongruenceElision),
        (mod_bot_p, DomainFactKind::CongruenceElision),
        (mod_bad_cg, DomainFactKind::CongruenceElision),
        (div_cg, DomainFactKind::CongruenceElision),
        (mod_short, DomainFactKind::CongruenceElision),
        (bit_lit, DomainFactKind::CongruenceElision),
    ] {
        assert!(verify_domain_fact_step(&m, &step_same(vec![nid.0]), kind, &entail, 0).is_err());
    }
    assert!(sound_int_bounds(&m, ValueId(9999)).is_none());
    assert!(sound_int_bounds(&m, par_len).is_none());
    assert!(sound_int_bounds(&m, cb).is_none());
    assert_eq!(
        sound_int_bounds(&m, arr3_len),
        Some((Some(Int::from(3)), Some(Int::from(3))))
    );
    assert!(sound_int_bounds(&m, add_v).is_none());
    assert!(sound_int_bounds(&m, ps[6]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[c5]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[ps[0], c0]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[c0, ps[0]]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Div, &[c5, ps[3]]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Eq, &[c5, c0]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[ps[5], c0]).is_none());
    assert!(derived_arith_bounds(&m, PrimOp::Add, &[c0, ps[5]]).is_none());
    Ok(())
}

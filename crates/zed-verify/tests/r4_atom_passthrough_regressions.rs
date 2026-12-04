#![forbid(unsafe_code)]
//! `#1077` regressions for user-atom pass-through on allowlisted reads (`R4C-B1`)
//! and `SeqOrderedValues` uniqueness exclusion (`R4C-B2`).
//!
//! The runtime shims of most `prim_is_non_retaining_read` ops (`Add`, `ArrayLen`,
//! `ArraySet` key slot, ...) return a user failure atom input itself with a
//! retained reference. An `AtomPayload`-layout value read by such an op therefore
//! must not be certified `StaticUnconditionalInPlace`, and forging
//! `StaticUnconditionalInPlace` must be rejected by `verify_reuse_loop_plan`.
//! The atom-inspection ops (`AtomTag`, `AtomIs`, `IsAnyAtom`, `AtomPayload`)
//! never return their input and keep static reuse. `SeqOrderedValues` returns a
//! `PamSeq` input itself, so its result must not be classified `AliasClass::Unique`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    AliasClass, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ReuseDispatchKind, ReuseLoopError,
    ZirType, plan_reuse_loop, verify_reuse_loop_plan,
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

/// Builds `a = AtomWrap(e)(p0); n = op(a, extra..); c = AtomWrap(f)(p1); (n, c)`
/// and verifies both `plan_reuse_loop` and forged-plan rejection in `verify_reuse_loop_plan`.
fn check_atom_reuse_dispatch(op: PrimOp, extra_ints: usize, expect_static: bool) -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let tag2 = interner.intern("f");
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("atom_passthrough"),
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, a) = b.emit_prim(r, PrimOp::AtomWrap(tag), &[ps[0]], f_unk(), sp())?;
    let mut ins = vec![a];
    ins.extend(ps.iter().skip(1).take(extra_ints).copied());
    let (_, n) = b.emit_prim(r, op, &ins, f_unk(), sp())?;
    let (_, c) = b.emit_prim(r, PrimOp::AtomWrap(tag2), &[ps[1]], f_unk(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[n, c], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m = b.finish();
    let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    let mut found = 0usize;
    for site in &mut plan.reuse_sites {
        if site.from == a {
            found += 1;
            let want = if expect_static {
                ReuseDispatchKind::StaticUnconditionalInPlace
            } else {
                ReuseDispatchKind::DynamicCheckRcOne
            };
            assert_eq!(site.dispatch, want, "{op:?}: unexpected dispatch");
            if !expect_static {
                site.dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
            }
        }
    }
    assert!(found > 0, "{op:?}: expected a reuse site from the atom");
    if !expect_static {
        assert!(
            matches!(
                verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
                Err(ReuseLoopError::ForgedUniqueReuse { .. })
            ),
            "{op:?}: verifier must reject forged StaticUnconditionalInPlace"
        );
    }
    Ok(())
}

#[test]
fn add_on_user_atom_demotes_static_reuse() -> TestRes {
    check_atom_reuse_dispatch(PrimOp::Add, 1, false)
}

#[test]
fn array_len_on_user_atom_demotes_static_reuse() -> TestRes {
    check_atom_reuse_dispatch(PrimOp::ArrayLen, 0, false)
}

#[test]
fn atom_tag_on_user_atom_keeps_static_reuse() -> TestRes {
    check_atom_reuse_dispatch(PrimOp::AtomTag, 0, true)
}

#[test]
fn seq_ordered_values_result_is_never_classified_unique() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("ordered_values_not_unique"),
        &[ParamSpec::new(f_unk())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, s) = b.emit_prim(r, PrimOp::SeqOrderedValues, &[ps[0]], f_unk(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], s], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m = b.finish();
    let (_, rc_plan) = plan_reuse_loop(&m, &interner)?;
    assert_ne!(rc_plan.alias(s), AliasClass::Unique);
    Ok(())
}

#[test]
fn tcb_unique_alias_rejects_atom_passthrough_and_allows_atom_tag() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let f_atom_u = EdgeFact {
        alias: AliasClass::Unique,
        ..EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(tag))]))
    };

    for (op, extra, expect_conflict) in [
        (PrimOp::Add, true, true),
        (PrimOp::ArrayLen, false, true),
        (PrimOp::AtomTag, false, false),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("tcb_atom_unique"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, a) = b.emit_prim(r, PrimOp::AtomWrap(tag), &[ps[0]], f_atom_u.clone(), sp())?;
        let ins = if extra { vec![a, ps[1]] } else { vec![a] };
        let (_, rd) = b.emit_prim(r, op, &ins, f_unk(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[rd, a], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let m = b.finish();
        let conflicts = zed_verify::find_multi_use_unique_values(&m);
        if expect_conflict {
            assert_eq!(conflicts, vec![a], "{op:?}: must reject Unique atom read");
        } else {
            assert!(conflicts.is_empty(), "{op:?}: AtomTag does not retain atom");
        }
    }

    // Union/Unknown parameter (non-AtomWrap origin) also triggers atom-passthrough guard.
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("tcb_union_param_unique"),
        &[ParamSpec::new(f_atom_u), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, rd) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], f_unk(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[rd, ps[0]], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m = b.finish();
    assert_eq!(zed_verify::find_multi_use_unique_values(&m), vec![ps[0]]);
    Ok(())
}

#[test]
fn r4_const_key_law9_neg_law14_inclusive_and_keystep_cov() -> TestRes {
    use zed_num::{CanonF32, CanonF64, Int, Rat};
    use zed_verify::{
        AlgebraLawId, LawReplayContext, LawReplayError, PortCommutePolicy, RewriteStep,
        StepJustification, replay_law_step,
    };
    use zed_zir::{
        ConstVal, KeyPath, KeyStep, LineageTransform, OriginDescriptor, PortOp, RegionKind,
        ValueKeyPath, alpha_hash_module,
    };

    let mut interner = Interner::new();
    let ctx = LawReplayContext::strict()
        .with_port_policy(interner.intern("p_kp"), PortCommutePolicy::Keypath);
    let atom_sym = interner.intern("k_atom");
    let port_sym = interner.intern("p_kp");
    let fn_ck = interner.intern("ck");
    let fn_l9 = interner.intern("l9_neg");
    let fn_c2 = interner.intern("c2_kp");
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_arr_int = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let run_step = |law: AlgebraLawId,
                    mut matched: Vec<u32>,
                    m: &zed_zir::ZirModule|
     -> Result<Result<zed_verify::Grade, LawReplayError>, Box<dyn Error>> {
        matched.sort_unstable();
        matched.dedup();
        let h = alpha_hash_module(m, &interner)?;
        let step = RewriteStep {
            before: h,
            after: h,
            matched,
            justification: StepJustification::Law { law, side: None },
        };
        Ok(replay_law_step(m, m, &step, &interner, &ctx))
    };

    // 1. Law 24 ConstKey::hash over all 9 ConstVal variants (`verify/group_b1.rs:487-495`).
    {
        let mut b = ModuleBuilder::new();
        let (f, r, _) = b.begin_function(fn_ck, &[], true, sp())?;
        b.set_entry(f);
        let (_, v0) = b.emit_const(r, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let mut pairs = Vec::new();
        for (cv, ef) in [
            (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
            (ConstVal::Bool(true), f_bool.clone()),
            (ConstVal::Int(Int::from(7)), f_int()),
            (ConstVal::Rat(Rat::zero()), EdgeFact::typed(ZirType::Rat)),
            (
                ConstVal::F64(CanonF64::new(1.5)),
                EdgeFact::typed(ZirType::F64),
            ),
            (
                ConstVal::F32(CanonF32::new(2.5)),
                EdgeFact::typed(ZirType::F32),
            ),
            (
                ConstVal::Str("hi".to_string()),
                EdgeFact::typed(ZirType::Str),
            ),
            (ConstVal::Bytes(vec![1, 2]), EdgeFact::typed(ZirType::Bytes)),
            (
                ConstVal::Atom(atom_sym),
                EdgeFact::typed(ZirType::Atom(Some(atom_sym))),
            ),
        ] {
            let (_, kv) = b.emit_const(r, cv, ef, sp())?;
            pairs.push(kv);
            pairs.push(v0);
        }
        let m_ty = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Unknown),
            Box::new(ZirType::Int),
        ));
        let (_, mv) = b.emit_prim(r, PrimOp::MapMake, &pairs, m_ty, sp())?;
        let (gn, gv) = b.emit_prim(r, PrimOp::MapGet, &[mv, pairs[0]], f_int(), sp())?;
        b.set_region_results(r, &[gv])?;
        let m = b.finish();
        assert_eq!(
            run_step(AlgebraLawId::LookupThroughFam, vec![gn.0], &m)?,
            Err(LawReplayError::ReplayHashMismatch {
                step: 0,
                law: AlgebraLawId::LookupThroughFam,
            })
        );
    }

    // 2. Law 9 negative Gamma+Theta shapes (`verify/group_b1.rs:285-391` + `monoid.rs:135-137`).
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_arr_str = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let f_arr_bool = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    for case in 0..14u8 {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            fn_l9,
            &[
                ParamSpec::new(f_arr_int.clone()),
                ParamSpec::new(f_bool.clone()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_str.clone()),
                ParamSpec::new(f_arr_bool.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (_, c0) = b.emit_const(r, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s0) = b.emit_const(r, ConstVal::Str(String::new()), f_str.clone(), sp())?;
        let (_, bf) = b.emit_const(r, ConstVal::Bool(false), f_bool.clone(), sp())?;
        let (_, u) = b.emit_prim(
            r,
            PrimOp::ArrayConcat,
            &[ps[0], ps[0]],
            f_arr_int.clone(),
            sp(),
        )?;
        let (_, lu) = b.emit_prim(r, PrimOp::ArrayLen, &[u], f_int(), sp())?;
        let (_, cond) = b.emit_prim(r, PrimOp::Lt, &[c0, lu], f_bool.clone(), sp())?;
        let (_, us) = b.emit_prim(
            r,
            PrimOp::ArrayConcat,
            &[ps[3], ps[3]],
            f_arr_str.clone(),
            sp(),
        )?;
        let (_, lus) = b.emit_prim(r, PrimOp::ArrayLen, &[us], f_int(), sp())?;
        let (_, cond_s) = b.emit_prim(r, PrimOp::Lt, &[c0, lus], f_bool.clone(), sp())?;
        let (_, ub) = b.emit_prim(
            r,
            PrimOp::ArrayConcat,
            &[ps[4], ps[4]],
            f_arr_bool.clone(),
            sp(),
        )?;
        let (_, lub) = b.emit_prim(r, PrimOp::ArrayLen, &[ub], f_int(), sp())?;
        let (_, cond_b) = b.emit_prim(r, PrimOp::Lt, &[c0, lub], f_bool.clone(), sp())?;
        let (arr_f, elem_f) = match case {
            12 => (f_arr_str.clone(), f_str.clone()),
            13 => (f_arr_bool.clone(), f_bool.clone()),
            _ => (f_arr_int.clone(), f_int()),
        };
        let bp = match case {
            0 => vec![ParamSpec::new(f_int())],
            8 => vec![ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            _ => vec![ParamSpec::new(arr_f), ParamSpec::new(elem_f.clone())],
        };
        let (be, pe) = b.create_region(RegionKind::GammaBranch, &bp)?;
        b.set_region_results(be, &[pe[pe.len() - 1]])?;
        let (bl, pl) = b.create_region(RegionKind::GammaBranch, &bp)?;
        let (gn, gv) = if case == 0 {
            b.set_region_results(bl, &[pl[0]])?;
            b.emit_gamma(r, ps[1], &[c0], &[be, bl], &[f_int()], sp())?
        } else if case == 7 || case == 8 || case == 9 {
            b.set_region_results(bl, &[pl[1]])?;
            let out_f = if case == 7 { f_unk() } else { f_int() };
            let src_v = if case == 8 { ps[2] } else { u };
            if case == 9 {
                let (b3, p3) = b.create_region(RegionKind::GammaBranch, &bp)?;
                b.set_region_results(b3, &[p3[1]])?;
                b.emit_gamma(r, ps[2], &[u, c0], &[be, bl, b3], &[out_f], sp())?
            } else {
                b.emit_gamma(r, cond, &[src_v, c0], &[be, bl], &[out_f], sp())?
            }
        } else if case == 3 {
            b.set_region_results(bl, &[pl[1]])?;
            b.emit_gamma(r, cond, &[u, c0], &[be, bl], &[f_int()], sp())?
        } else if case == 4 || case == 10 {
            let (_, ll) = if case == 10 {
                b.emit_prim(bl, PrimOp::Add, &[pl[1], pl[1]], f_int(), sp())?
            } else {
                b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?
            };
            let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, bad) = b.emit_prim(bl, PrimOp::Add, &[ll, l0], f_int(), sp())?;
            b.set_region_results(bl, &[bad])?;
            b.emit_gamma(r, cond, &[u, c0], &[be, bl], &[f_int()], sp())?
        } else {
            let (_, ll) = b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
            let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(elem_f.clone())],
            )?;
            let (_, el) = if case == 11 {
                b.emit_prim(tb, PrimOp::Add, &[tp[0], tp[1]], elem_f.clone(), sp())?
            } else {
                b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], elem_f.clone(), sp())?
            };
            let op = match case {
                5 => PrimOp::Sub,
                13 => PrimOp::BitAnd,
                _ => PrimOp::Add,
            };
            let (_, ac) = b.emit_prim(tb, op, &[tp[1], el], elem_f.clone(), sp())?;
            let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
            if case == 6 {
                b.set_region_results(tb, &[ps[1], i1, ac])?;
            } else {
                let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool.clone(), sp())?;
                b.set_region_results(tb, &[tc, i1, ac])?;
            }
            let (_, to) = b.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), elem_f.clone()], sp())?;
            b.set_region_results(bl, &[to[1]])?;
            let (gc, gs, gz) = match case {
                1 => (cond, ps[0], c0),
                2 => (ps[1], u, c0),
                12 => (cond_s, us, s0),
                13 => (cond_b, ub, bf),
                _ => (cond, u, c0),
            };
            b.emit_gamma(r, gc, &[gs, gz], &[be, bl], &[elem_f], sp())?
        };
        b.set_region_results(r, &[gv[0]])?;
        let m = b.finish();
        let res = run_step(AlgebraLawId::FoldDisjointUnion, vec![gn.0], &m)?;
        assert!(
            matches!(res, Err(ref e) if !matches!(e, LawReplayError::ReplayHashMismatch { .. })),
            "case {case}: expected refusal, got {res:?}"
        );
    }

    // 3. Law 14 inclusive + guard refusals (`group_c2.rs:126-132`), Law 15 refusals (`211-212`),
    //    + Port KeyStep::{ConstKey, Rank} (`monoid.rs:476-477`).
    {
        let mut b = ModuleBuilder::new();
        let st_f = EdgeFact::typed(ZirType::State(port_sym));
        let (f, r, ps) = b.begin_function(
            fn_c2,
            &[
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_int.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, fl16) = b.emit_const(r, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (rng_n, rng_i) = b.emit_prim(
            r,
            PrimOp::RangeMake { inclusive: true },
            &[c1, c3],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (rng_dyn_n, rng_dyn) = b.emit_prim(
            r,
            PrimOp::RangeMake { inclusive: false },
            &[ps[1], c3],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (rng_emp_n, rng_emp) = b.emit_prim(
            r,
            PrimOp::RangeMake { inclusive: false },
            &[c3, c1],
            EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
            sp(),
        )?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, lr_res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[lr_res])?;
        let (_, add_l) = b.emit_lambda(
            r,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (s14, v14) = b.emit_prim(
            r,
            PrimOp::PrefixScan,
            &[rng_i, fl16, add_l, c1],
            f_arr_int.clone(),
            sp(),
        )?;
        let (s14_dyn, v14_d) = b.emit_prim(
            r,
            PrimOp::PrefixScan,
            &[rng_dyn, fl16, add_l, c1],
            f_arr_int.clone(),
            sp(),
        )?;
        let (s14_emp, v14_e) = b.emit_prim(
            r,
            PrimOp::PrefixScan,
            &[rng_emp, fl16, add_l, c1],
            f_arr_int.clone(),
            sp(),
        )?;
        let (len_p_n, len_p) = b.emit_prim(r, PrimOp::ArrayLen, &[ps[2]], f_int(), sp())?;
        let (_, a_lit) = b.emit_prim(r, PrimOp::ArrayMake, &[c1], f_arr_int, sp())?;
        let (len_a_n, len_a) = b.emit_prim(r, PrimOp::ArrayLen, &[a_lit], f_int(), sp())?;
        let (p1, po1) = b.emit_port_call(
            r,
            port_sym,
            PortOp::Push,
            &[ps[0], c3],
            std::slice::from_ref(&st_f),
            sp(),
        )?;
        let (p2, po2) =
            b.emit_port_call(r, port_sym, PortOp::Push, &[po1[0], c1], &[st_f], sp())?;
        b.set_region_results(r, &[v14, v14_d, v14_e, len_p, len_a, po2[0]])?;
        let mut m = b.finish();
        assert_eq!(
            run_step(AlgebraLawId::GenUnfoldingPeel, vec![rng_n.0, s14.0], &m)?,
            Err(LawReplayError::MissingLinearWitness {
                step: 0,
                law: AlgebraLawId::GenUnfoldingPeel,
            })
        );
        for (law, ids) in [
            (AlgebraLawId::GenUnfoldingPeel, vec![rng_dyn_n.0, s14_dyn.0]),
            (AlgebraLawId::GenUnfoldingPeel, vec![rng_emp_n.0, s14_emp.0]),
            (AlgebraLawId::GenKeyOnlySplit, vec![len_p_n.0]),
            (AlgebraLawId::GenKeyOnlySplit, vec![len_a_n.0]),
        ] {
            assert!(matches!(
                run_step(law, ids, &m)?,
                Err(LawReplayError::SideConditionFailed { .. })
            ));
        }
        for (ks1, ks2) in [
            (
                KeyStep::ConstKey(ConstVal::Int(Int::from(2))),
                KeyStep::ConstKey(ConstVal::Int(Int::from(1))),
            ),
            (KeyStep::Rank(1), KeyStep::Rank(0)),
        ] {
            m.keypaths.clear();
            m.keypaths.push(ValueKeyPath {
                value: c3,
                source: Some(ps[1]),
                transform: LineageTransform::Preserve,
                keypath: KeyPath::from_steps(vec![ks1]),
                origin: OriginDescriptor::new(None, sp()),
            });
            m.keypaths.push(ValueKeyPath {
                value: c1,
                source: Some(ps[1]),
                transform: LineageTransform::Preserve,
                keypath: KeyPath::from_steps(vec![ks2]),
                origin: OriginDescriptor::new(None, sp()),
            });
            assert_eq!(
                run_step(AlgebraLawId::PortCommutationBarrier, vec![p1.0, p2.0], &m)?,
                Err(LawReplayError::ReplayHashMismatch {
                    step: 0,
                    law: AlgebraLawId::PortCommutationBarrier,
                })
            );
        }
    }
    Ok(())
}

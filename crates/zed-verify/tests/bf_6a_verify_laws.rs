//! Non-vacuous `zed-verify` law-replay regression tests (`R3-13`, `R3-12`,
//! `R3-14`, `R3-18`). Every negative test uses a distinct, honest-shape `after`
//! module (`before_hash != after_hash`) and asserts
//! `Err(LawReplayError::SideConditionFailed { law, .. })`, paired with a
//! positive control asserting `Ok(...)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, LawReplayError, RewriteStep, StepJustification, VerifyCert,
    replay_law_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirRemapOp, ZirType,
    alpha_hash_module,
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
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_int_or_atom() -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]))
}

fn single_law_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    mut matched: Vec<u32>,
    law: AlgebraLawId,
) -> Result<VerifyCert, Box<dyn Error>> {
    matched.sort_unstable();
    let hb = alpha_hash_module(before, interner)?;
    let ha = alpha_hash_module(after, interner)?;
    assert_ne!(
        hb, ha,
        "forged negative test must use distinct before/after modules"
    );
    Ok(VerifyCert {
        initial: hb,
        final_addr: ha,
        steps: vec![RewriteStep {
            before: hb,
            after: ha,
            matched,
            justification: StepJustification::Law { law, side: None },
        }],
    })
}

fn assert_side_cond_failed(
    res: Result<zed_verify::Grade, LawReplayError>,
    expected_law: AlgebraLawId,
) {
    assert!(
        matches!(
            res,
            Err(LawReplayError::SideConditionFailed { law, .. }) if law == expected_law
        ),
        "expected SideConditionFailed({expected_law:?}), got {res:?}"
    );
}

fn emit_const_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    param_ty: ZirType,
    ret: ConstVal,
    ret_fact: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(param_ty.clone()))],
    )?;
    let (_, cv) = b.emit_const(lr, ret, ret_fact.clone(), sp())?;
    b.set_region_results(lr, &[cv])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![param_ty],
            results: vec![ret_fact.ty],
        }),
        sp(),
    )?
    .1)
}

fn emit_add_lambda(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, s) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[s])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?
    .1)
}

#[test]
fn r3_13_verify_law24_map_get_lambda_atom_key_rejected() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law24_lam");
    let err = interner.intern("myErr");
    let ctx = LawReplayContext::strict();

    for mode in 0u8..3 {
        let params: Vec<ParamSpec> = if mode == 1 {
            vec![ParamSpec::new(f_int_or_atom())]
        } else {
            vec![]
        };
        let p_ty = if mode == 2 {
            ZirType::Int
        } else {
            ZirType::Unknown
        };
        let out_fact = if mode == 2 { f_int() } else { f_int_or_atom() };

        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &params, true, sp())?;
        bb.set_entry(bf);
        let b_lam = emit_const_lambda(
            &mut bb,
            br,
            p_ty.clone(),
            ConstVal::Int(Int::from(42)),
            f_int(),
        )?;
        let b_key = match mode {
            0 => bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => bps[0],
            _ => {
                bb.emit_const(br, ConstVal::Int(Int::from(7)), f_int(), sp())?
                    .1
            }
        };
        let (mg_nid, b_mg) =
            bb.emit_prim(br, PrimOp::MapGet, &[b_lam, b_key], out_fact.clone(), sp())?;
        bb.set_region_results(br, &[b_mg])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &params, true, sp())?;
        ab.set_entry(af);
        let a_lam = emit_const_lambda(&mut ab, ar, p_ty, ConstVal::Int(Int::from(42)), f_int())?;
        let a_key = match mode {
            0 => ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => aps[0],
            _ => {
                ab.emit_const(ar, ConstVal::Int(Int::from(7)), f_int(), sp())?
                    .1
            }
        };
        let (_, a_app) = ab.emit_apply(
            ar,
            zed_zir::ApplyTarget::Indirect,
            &[a_lam, a_key],
            &[out_fact],
            sp(),
        )?;
        ab.set_region_results(ar, &[a_app[0]])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![mg_nid.0],
            AlgebraLawId::LookupThroughFam,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if mode == 2 {
            assert!(res.is_ok(), "pure Int key control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::LookupThroughFam);
        }
    }
    Ok(())
}

#[test]
fn r3_12_verify_law7_empty_fold_forged_atom_init_and_step_fn_rejected() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law7_atoms");
    let err = interner.intern("myErr");
    let ctx = LawReplayContext::strict();

    // Cases:
    // 0: PrefixScan([], flags=8, Unit, #myErr) -> [] (atom init, coll out)
    // 1: PrefixScan([], flags=8, #myErr, Unit) -> [] (atom step_fn, coll out)
    // 2: PrefixScan([], flags=16, #myErr, 0) -> 0 (atom step_fn, scalar out)
    // 3: PrefixScan([], flags=16, add_lam, #myErr) -> #myErr (atom init, scalar out)
    // 4: Positive control: PrefixScan([], flags=16, add_lam, 0) -> [] (collection out)
    for case_idx in 0u8..5 {
        let coll_out = case_idx <= 1 || case_idx == 4;
        let flags = if case_idx <= 1 { 8i64 } else { 16i64 };
        let out_fact = match case_idx {
            0 | 1 | 4 => f_arr_int(),
            3 => f_atom(err),
            _ => f_int(),
        };

        let mut bb = ModuleBuilder::new();
        let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
        bb.set_entry(bf);
        let (_, empty) = bb.emit_prim(br, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = bb.emit_const(br, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let step_v = match case_idx {
            0 => bb.emit_const(br, ConstVal::Unit, f_unit(), sp())?.1,
            1 | 2 => bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1,
            _ => emit_add_lambda(&mut bb, br)?,
        };
        let init_v = match case_idx {
            0 | 3 => bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => bb.emit_const(br, ConstVal::Unit, f_unit(), sp())?.1,
            _ => {
                bb.emit_const(br, ConstVal::Int(Int::zero()), f_int(), sp())?
                    .1
            }
        };
        let (ps_nid, ps_out) = bb.emit_prim(
            br,
            PrimOp::PrefixScan,
            &[empty, fl, step_v, init_v],
            out_fact.clone(),
            sp(),
        )?;
        bb.set_region_results(br, &[ps_out])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
        ab.set_entry(af);
        let (_, a_empty) = ab.emit_prim(ar, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let _ = ab.emit_const(ar, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let _ = match case_idx {
            0 => ab.emit_const(ar, ConstVal::Unit, f_unit(), sp())?.1,
            1 | 2 => ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1,
            _ => emit_add_lambda(&mut ab, ar)?,
        };
        let a_init = match case_idx {
            0 | 3 => ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => ab.emit_const(ar, ConstVal::Unit, f_unit(), sp())?.1,
            _ => {
                ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?
                    .1
            }
        };
        let a_res = if coll_out {
            let (_, repl_arr) = ab.emit_prim(ar, PrimOp::ArrayMake, &[], out_fact, sp())?;
            let _ = a_empty;
            repl_arr
        } else {
            a_init
        };
        ab.set_region_results(ar, &[a_res])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![ps_nid.0],
            AlgebraLawId::EmptyFold,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if case_idx == 4 {
            assert!(res.is_ok(), "pure EmptyFold control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::EmptyFold);
        }
    }
    Ok(())
}

#[test]
fn r3_14_verify_law4_discard_identity_and_law20_array_rejected_with_distinct_after() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law4_20");
    let ctx = LawReplayContext::strict();

    // Law 4: distinct before = Discard(src, λ_.true), after = src (NOT before == after!).
    for (in_fact, out_fact, expect_ok) in [
        (f_arr_int(), f_arr_int(), false),
        (f_arr_int(), f_map_int(), false),
        (f_map_int(), f_map_int(), true),
    ] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &[ParamSpec::new(in_fact.clone())], true, sp())?;
        bb.set_entry(bf);
        let p_true = emit_const_lambda(&mut bb, br, ZirType::Int, ConstVal::Bool(true), f_bool())?;
        let (d_nid, d_val) =
            bb.emit_prim(br, PrimOp::Discard, &[bps[0], p_true], out_fact, sp())?;
        bb.set_region_results(br, &[d_val])?;
        let mut before = bb.finish();
        before.remaps.push(NodeRemapInfo {
            node: d_nid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        ab.set_entry(af);
        let _ = emit_const_lambda(&mut ab, ar, ZirType::Int, ConstVal::Bool(true), f_bool())?;
        ab.set_region_results(ar, &[aps[0]])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![d_nid.0],
            AlgebraLawId::DiscardIdentityFusion,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "Map->Map Law 4 control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::DiscardIdentityFusion);
        }
    }

    // Law 20: forged Array output rejected with SideConditionFailed; Map output accepted.
    for (out_fact, expect_ok) in [(f_arr_int(), false), (f_map_int(), true)] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
        bb.set_entry(bf);
        let (_, c1) = bb.emit_const(br, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = bb.emit_const(br, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (arr_n, arr) = bb.emit_prim(br, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (lr, lp) = bb.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = bb.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = bb.emit_prim(lr, PrimOp::Gt, &[lp[0], z], f_bool(), sp())?;
        bb.set_region_results(lr, &[gt])?;
        let (_, pred) = bb.emit_lambda(
            br,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (d_n, d_val) =
            bb.emit_prim(br, PrimOp::Discard, &[arr, pred], out_fact.clone(), sp())?;
        bb.set_region_results(br, &[d_val])?;
        let mut before = bb.finish();
        before.remaps.push(NodeRemapInfo {
            node: d_n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });

        let mut ab = ModuleBuilder::new();
        let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
        ab.set_entry(af);
        let (_, ac1) = ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ac2) = ab.emit_const(ar, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (alr, alp) = ab.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, az) = ab.emit_const(alr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, agt) = ab.emit_prim(alr, PrimOp::Gt, &[alp[0], az], f_bool(), sp())?;
        ab.set_region_results(alr, &[agt])?;
        let _ = ab.emit_lambda(
            ar,
            alr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (_, k0) = ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, k1) = ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, mm) = ab.emit_prim(ar, PrimOp::MapMake, &[k0, ac1, k1, ac2], out_fact, sp())?;
        ab.set_region_results(ar, &[mm])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![arr_n.0, d_n.0],
            AlgebraLawId::DiscardFamFusion,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "Map Law 20 control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::DiscardFamFusion);
        }
    }
    Ok(())
}

#[test]
fn r3_18_verify_law18_and_law19_forged_atom_certs_rejected() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("v_law18_19");
    let err = interner.intern("myErr");
    let nf = interner.intern("notFound");
    let mut ctx = LawReplayContext::strict();
    ctx.not_found_atom = Some(nf);

    // (a) Law 18: mode 0 = atom lhs, mode 1 = atom sel, mode 2 = positive control (Bool sel, Int 5).
    for mode in 0u8..3 {
        let params: Vec<ParamSpec> = if mode == 1 {
            vec![]
        } else {
            vec![ParamSpec::new(f_bool())]
        };
        let mut bb = ModuleBuilder::new();
        let (bf, br, bps) = bb.begin_function(f, &params, true, sp())?;
        bb.set_entry(bf);
        let b_sel = if mode == 1 {
            bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            bps[0]
        };
        let (bb0, _) = bb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, bv1) = bb.emit_const(bb0, ConstVal::Int(Int::one()), f_int(), sp())?;
        bb.set_region_results(bb0, &[bv1])?;
        let (bb1, _) = bb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, bv2) = bb.emit_const(bb1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        bb.set_region_results(bb1, &[bv2])?;
        let (g_nid, bg) = bb.emit_gamma(br, b_sel, &[], &[bb0, bb1], &[f_int()], sp())?;
        let b_lhs = if mode == 0 {
            bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            bb.emit_const(br, ConstVal::Int(Int::from(5)), f_int(), sp())?
                .1
        };
        let (add_nid, b_sum) = bb.emit_prim(br, PrimOp::Add, &[b_lhs, bg[0]], f_int(), sp())?;
        bb.set_region_results(br, &[b_sum])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, aps) = ab.begin_function(f, &params, true, sp())?;
        ab.set_entry(af);
        let a_sel = if mode == 1 {
            ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            aps[0]
        };
        let a_lhs = if mode == 0 {
            ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            ab.emit_const(ar, ConstVal::Int(Int::from(5)), f_int(), sp())?
                .1
        };
        let (ab0, _) = ab.create_region(RegionKind::GammaBranch, &[])?;
        let (_, av1) = ab.emit_const(ab0, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, as1) = ab.emit_prim(ab0, PrimOp::Add, &[a_lhs, av1], f_int(), sp())?;
        ab.set_region_results(ab0, &[as1])?;
        let (ab1, _) = ab.create_region(RegionKind::GammaBranch, &[])?;
        let (_, av2) = ab.emit_const(ab1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, as2) = ab.emit_prim(ab1, PrimOp::Add, &[a_lhs, av2], f_int(), sp())?;
        ab.set_region_results(ab1, &[as2])?;
        let (_, ag) = ab.emit_gamma(ar, a_sel, &[], &[ab0, ab1], &[f_int()], sp())?;
        ab.set_region_results(ar, &[ag[0]])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![g_nid.0, add_nid.0],
            AlgebraLawId::ConditionalCommuting,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if mode == 2 {
            assert!(res.is_ok(), "pure Law 18 control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::ConditionalCommuting);
        }
    }

    // (b1) Law 19 singleton {(#myErr): 42}[#myErr] -> 42 rejected; {(1): 42}[1] -> 42 accepted.
    for (atom_k, expect_ok) in [(true, false), (false, true)] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
        bb.set_entry(bf);
        let bk = if atom_k {
            bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            bb.emit_const(br, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, bv42) = bb.emit_const(br, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, bmm) = bb.emit_prim(br, PrimOp::MapMake, &[bk, bv42], f_map_int(), sp())?;
        let (mg_n, bmg) = bb.emit_prim(br, PrimOp::MapGet, &[bmm, bk], f_int_or_atom(), sp())?;
        bb.set_region_results(br, &[bmg])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
        ab.set_entry(af);
        let ak = if atom_k {
            ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, av42) = ab.emit_const(ar, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let _ = ab.emit_prim(ar, PrimOp::MapMake, &[ak, av42], f_map_int(), sp())?;
        ab.set_region_results(ar, &[av42])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![mg_n.0],
            AlgebraLawId::EmptySingletonFam,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(
                res.is_ok(),
                "pure singleton MapGet control must pass: {res:?}"
            );
        } else {
            assert_side_cond_failed(res, AlgebraLawId::EmptySingletonFam);
        }
    }

    // (b2) Law 19 ArrayLen(ArrayMake([#myErr])) -> 1 rejected; ArrayLen(ArrayMake([1])) -> 1 accepted.
    for (atom_e, expect_ok) in [(true, false), (false, true)] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
        bb.set_entry(bf);
        let be = if atom_e {
            bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            bb.emit_const(br, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, barr) = bb.emit_prim(br, PrimOp::ArrayMake, &[be], f_arr_int(), sp())?;
        let (len_n, blen) = bb.emit_prim(br, PrimOp::ArrayLen, &[barr], f_int(), sp())?;
        bb.set_region_results(br, &[blen])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
        ab.set_entry(af);
        let ae = if atom_e {
            ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let _ = ab.emit_prim(ar, PrimOp::ArrayMake, &[ae], f_arr_int(), sp())?;
        let (_, a1) = ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?;
        ab.set_region_results(ar, &[a1])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![len_n.0],
            AlgebraLawId::EmptySingletonFam,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "pure ArrayLen control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::EmptySingletonFam);
        }
    }

    // (b3) Law 19 MapMake()[#myErr] -> #notFound rejected; MapMake()[1] -> #notFound accepted.
    for (atom_k, expect_ok) in [(true, false), (false, true)] {
        let mut bb = ModuleBuilder::new();
        let (bf, br, _) = bb.begin_function(f, &[], true, sp())?;
        bb.set_entry(bf);
        let (_, bmm) = bb.emit_prim(br, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let bk = if atom_k {
            bb.emit_const(br, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            bb.emit_const(br, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (mg_n, bmg) = bb.emit_prim(br, PrimOp::MapGet, &[bmm, bk], f_atom(nf), sp())?;
        bb.set_region_results(br, &[bmg])?;
        let before = bb.finish();

        let mut ab = ModuleBuilder::new();
        let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
        ab.set_entry(af);
        let _ = ab.emit_prim(ar, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let _ = if atom_k {
            ab.emit_const(ar, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            ab.emit_const(ar, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, anf) = ab.emit_const(ar, ConstVal::Atom(nf), f_atom(nf), sp())?;
        ab.set_region_results(ar, &[anf])?;
        let after = ab.finish();

        let cert = single_law_cert(
            &before,
            &after,
            &interner,
            vec![mg_n.0],
            AlgebraLawId::EmptySingletonFam,
        )?;
        let res = replay_law_cert(&before, &after, &cert, &interner, &ctx);
        if expect_ok {
            assert!(res.is_ok(), "pure empty MapGet control must pass: {res:?}");
        } else {
            assert_side_cond_failed(res, AlgebraLawId::EmptySingletonFam);
        }
    }
    Ok(())
}

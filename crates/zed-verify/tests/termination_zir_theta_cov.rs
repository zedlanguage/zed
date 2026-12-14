//! Targeted coverage and soundness tests for `zed_verify::termination_zir_theta`:
//! `PrimOp::ArrayMake` generation-state loops, `ArrayGet`/`ArraySet` guard exits,
//! `PrimOp::And`/`Not` boolean predicates, outer loop-invariant `FiniteFor` bounds,
//! `F64` non-int loop state, `ConstantHalving` / unknown `Div` order comparisons,
//! commuted `FixEq` (`Eq`/`Ne`), 3-branch/reordered `Gamma`s, and `MAX_THETA_PATHS`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    build_guarded_halving_witness, build_guarded_linear_decrease_witness,
    verify_termination_cert_against_zir,
};
use zed_verify::{
    FixHeightWitness, Grade, LoopWitnessKind, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn loop_cert(name: &str, params: u32, lw: LoopWitnessKind) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 77,
        members: vec![TerminationMemberSpec {
            name: name.to_owned(),
            param_count: params,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop { loops: vec![lw] },
        claim_preallocated: false,
        claimed_static_bytes: None,
    })
}

fn ci(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(
        r,
        ConstVal::Int(Int::from(n)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?
    .1)
}

fn assert_mismatch(c: &TerminationCert, m: &ZirModule, int: &Interner) {
    assert!(zed_zir::validate_module(m).is_ok());
    assert!(zed_verify::verify_termination_cert(c).is_ok());
    assert!(matches!(
        verify_termination_cert_against_zir(c, m, int),
        Err(TerminationVerifyError::ZirBindingMismatch { .. })
    ));
}

#[test]
fn theta_array_make_generation_loop_and_array_get_set_guard_edges() -> TestRes {
    let sp = Span::synthetic();
    let (int_f, bool_f, any_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );
    let mut int = Interner::new();
    let mut b = ModuleBuilder::new();
    let ap = [ParamSpec::new(any_f.clone())];
    let (_, bd, p) = b.begin_function(int.intern("arr_make_loop"), &ap, true, sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ap)?;

    let (i0, i1, i5, neg1) = (
        ci(&mut b, tb, 0)?,
        ci(&mut b, tb, 1)?,
        ci(&mut b, tb, 5)?,
        ci(&mut b, tb, -1)?,
    );
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[0], i0], int_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[0], i0], int_f.clone(), sp)?;
    let (_, y) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[0], i1], int_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[0], neg1], int_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArraySet, &[tp[0], neg1, i1], any_f.clone(), sp)?;
    let (_, a_tmp) = b.emit_prim(tb, PrimOp::ArraySet, &[tp[0], i0, i1], any_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArraySet, &[a_tmp, i1, i0], any_f.clone(), sp)?;

    let (_, gt0) = b.emit_prim(tb, PrimOp::Gt, &[x, i0], bool_f, sp)?;
    let (_, xm1) = b.emit_prim(tb, PrimOp::Sub, &[x, i1], int_f.clone(), sp)?;
    let (_, fresh) = b.emit_prim(tb, PrimOp::ArrayMake, &[xm1, y], any_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[fresh, i5], int_f, sp)?;
    let _ = b.emit_prim(tb, PrimOp::ArraySet, &[fresh, i0, xm1], any_f.clone(), sp)?;
    b.set_region_results(tb, &[gt0, fresh])?;

    let (_, to) = b.emit_theta(bd, tb, &p, from_ref(&any_f), sp)?;
    b.set_region_results(bd, &[to[0]])?;

    let w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let lw = LoopWitnessKind::NumericVariant {
        initialized: true,
        not_shadowed: true,
        floor_bound: Int::zero(),
        witness: Box::new(w),
    };
    let rep =
        verify_termination_cert_against_zir(&loop_cert("arr_make_loop", 1, lw), &b.finish(), &int)?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(())
}

#[test]
fn theta_and_not_preds_outer_invariant_bound_and_f64_non_int() -> TestRes {
    let sp = Span::synthetic();
    let (int_f, f64_f, bool_f, unit_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Unit),
    );
    let mut int = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_ps = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(f64_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let (_, bd, p) = b.begin_function(int.intern("and_outer_for"), &f_ps, true, sp)?;
    let t_ps = [ParamSpec::new(int_f.clone()), ParamSpec::new(f64_f.clone())];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;

    let _ = b.emit_const(tb, ConstVal::Unit, unit_f, sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let ez = ci(&mut b, eb, 0)?;
    b.set_region_results(eb, &[ez])?;
    let _ = b.emit_else_handle(tb, eb, &[], None, &[], from_ref(&int_f), sp)?;
    let (_, lp_i) = b.emit_load_param(tb, 0, int_f.clone(), sp)?;
    let c1 = ci(&mut b, tb, 1)?;
    let (_, loc_mul) = b.emit_prim(tb, PrimOp::Mul, &[lp_i, c1], int_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::Le, &[loc_mul, p[2]], bool_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[lp_i, c1], int_f.clone(), sp)?;
    let (_, next_acc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[1]], f64_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::Lt, &[next_acc, tp[1]], bool_f.clone(), sp)?;

    let (_, ge_n) = b.emit_prim(tb, PrimOp::Ge, &[next_i, p[2]], bool_f.clone(), sp)?;
    let (_, lt_n) = b.emit_prim(tb, PrimOp::Not, &[ge_n], bool_f.clone(), sp)?;
    let (_, not_fl) = b.emit_prim(tb, PrimOp::Not, &[p[3]], bool_f.clone(), sp)?;
    let _ = b.emit_prim(tb, PrimOp::And, &[p[3], lt_n], bool_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::And, &[lt_n, not_fl], bool_f, sp)?;
    b.set_region_results(tb, &[cont, next_i, next_acc])?;

    let t_outs = [int_f, f64_f];
    let (_, to) = b.emit_theta(bd, tb, &[p[0], p[1]], &t_outs, sp)?;
    b.set_region_results(bd, &[to[0]])?;

    let lw = LoopWitnessKind::FiniteFor {
        domain_is_finite: true,
    };
    let rep =
        verify_termination_cert_against_zir(&loop_cert("and_outer_for", 4, lw), &b.finish(), &int)?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(())
}

#[test]
fn theta_halving_div_unknown_order_cmp_and_commuted_fix_eq() -> TestRes {
    let sp = Span::synthetic();
    let (int_f, bool_f, any_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::unknown(),
    );
    let mut int = Interner::new();

    // 1. Halving Theta (`half = n div 2`, unknown `Lt(half, 10)`, grounded `Gt(half, 0)`).
    let mut bh = ModuleBuilder::new();
    let ip = [ParamSpec::new(int_f.clone())];
    let (_, hbd, hp) = bh.begin_function(int.intern("theta_halve"), &ip, true, sp)?;
    let (htb, htp) = bh.create_region(RegionKind::ThetaBody, &ip)?;
    let (c0, c2, c10) = (
        ci(&mut bh, htb, 0)?,
        ci(&mut bh, htb, 2)?,
        ci(&mut bh, htb, 10)?,
    );
    let (_, half) = bh.emit_prim(htb, PrimOp::Div, &[htp[0], c2], int_f.clone(), sp)?;
    let _ = bh.emit_prim(htb, PrimOp::Lt, &[half, c10], bool_f.clone(), sp)?;
    let (_, hcont) = bh.emit_prim(htb, PrimOp::Gt, &[half, c0], bool_f.clone(), sp)?;
    bh.set_region_results(htb, &[hcont, half])?;
    let (_, hto) = bh.emit_theta(hbd, htb, &hp, from_ref(&int_f), sp)?;
    bh.set_region_results(hbd, &hto)?;
    let hw = LoopWitnessKind::NumericVariant {
        initialized: true,
        not_shadowed: true,
        floor_bound: Int::one(),
        witness: Box::new(build_guarded_halving_witness(2, &Int::one(), &Int::from(2))),
    };
    let rep_h =
        verify_termination_cert_against_zir(&loop_cert("theta_halve", 1, hw), &bh.finish(), &int)?;
    assert_eq!(rep_h.grade, Grade::Proved);

    // 2. Commuted `FixEq`: `Ne(tp[0], s1)` and `Not(Eq(tp[0], s1))` with original slot on LHS.
    for (nm, use_eq) in [("comm_fix_ne", false), ("comm_fix_eq", true)] {
        let mut bf = ModuleBuilder::new();
        let ap = [ParamSpec::new(any_f.clone())];
        let (_, fbd, fp) = bf.begin_function(int.intern(nm), &ap, true, sp)?;
        let (ftb, ftp) = bf.create_region(RegionKind::ThetaBody, &ap)?;
        let one = ci(&mut bf, ftb, 1)?;
        let (_, emp) = bf.emit_prim(ftb, PrimOp::SetMake, &[], any_f.clone(), sp)?;
        let _ = bf.emit_prim(ftb, PrimOp::SetInsert, &[emp, one], any_f.clone(), sp)?;
        let (_, s1) = bf.emit_prim(ftb, PrimOp::SetInsert, &[ftp[0], one], any_f.clone(), sp)?;
        let _ = bf.emit_prim(ftb, PrimOp::MapSet, &[s1, one, one], any_f.clone(), sp)?;
        let cont = if use_eq {
            let (_, eq) = bf.emit_prim(ftb, PrimOp::Eq, &[ftp[0], s1], bool_f.clone(), sp)?;
            bf.emit_prim(ftb, PrimOp::Not, &[eq], bool_f.clone(), sp)?.1
        } else {
            bf.emit_prim(ftb, PrimOp::Ne, &[ftp[0], s1], bool_f.clone(), sp)?
                .1
        };
        bf.set_region_results(ftb, &[cont, s1])?;
        let (_, fto) = bf.emit_theta(fbd, ftb, &fp, from_ref(&any_f), sp)?;
        bf.set_region_results(fbd, &fto)?;
        let fw = LoopWitnessKind::FiniteFix {
            height: FixHeightWitness::InvariantJoin {
                invariant_operands: 1,
            },
        };
        let rep = verify_termination_cert_against_zir(&loop_cert(nm, 1, fw), &bf.finish(), &int)?;
        assert_eq!(rep.grade, Grade::Proved);
    }
    Ok(())
}

#[test]
fn theta_three_branch_gamma_and_reordered_single_gamma_rejected() -> TestRes {
    let sp = Span::synthetic();
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut int = Interner::new();
    let dec_lw = || LoopWitnessKind::NumericVariant {
        initialized: true,
        not_shadowed: true,
        floor_bound: Int::zero(),
        witness: Box::new(build_guarded_linear_decrease_witness(
            &Int::zero(),
            &Int::one(),
            &Int::one(),
        )),
    };

    // 1. 3-branch Gamma as direct ThetaBody result (`is_binary == false`) drops binary guard.
    let mut b3 = ModuleBuilder::new();
    let ip = [ParamSpec::new(int_f.clone())];
    let (_, bd3, p3) = b3.begin_function(int.intern("theta_g3"), &ip, true, sp)?;
    let (tb3, tp3) = b3.create_region(RegionKind::ThetaBody, &ip)?;
    let z3 = ci(&mut b3, tb3, 0)?;
    let (_, gt3) = b3.emit_prim(tb3, PrimOp::Gt, &[tp3[0], z3], bool_f.clone(), sp)?;
    let mut brs = Vec::new();
    for _ in 0..3 {
        let (br, bp) = b3.create_region(RegionKind::GammaBranch, &ip)?;
        let one = ci(&mut b3, br, 1)?;
        let (_, dec) = b3.emit_prim(br, PrimOp::Sub, &[bp[0], one], int_f.clone(), sp)?;
        let (_, ct) = b3.emit_const(br, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b3.set_region_results(br, &[ct, dec])?;
        brs.push(br);
    }
    let g3_outs = [bool_f.clone(), int_f.clone()];
    let (_, go3) = b3.emit_gamma(tb3, gt3, &tp3, &brs, &g3_outs, sp)?;
    b3.set_region_results(tb3, &go3)?;
    let (_, to3) = b3.emit_theta(bd3, tb3, &p3, from_ref(&int_f), sp)?;
    b3.set_region_results(bd3, &to3)?;
    assert_mismatch(&loop_cert("theta_g3", 1, dec_lw()), &b3.finish(), &int);

    // 2. Single Gamma whose outputs are permuted `[go[0], go[2], go[1]]` fails `g.out_idx == k`.
    let mut br = ModuleBuilder::new();
    let ip2 = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let (_, bdr, pr) = br.begin_function(int.intern("theta_perm"), &ip2, true, sp)?;
    let (tbr, tpr) = br.create_region(RegionKind::ThetaBody, &ip2)?;
    let zr = ci(&mut br, tbr, 0)?;
    let (_, gtr) = br.emit_prim(tbr, PrimOp::Gt, &[tpr[0], zr], bool_f.clone(), sp)?;
    let mut pbrs = Vec::new();
    for cont_b in [false, true] {
        let (gbr, gbp) = br.create_region(RegionKind::GammaBranch, &ip2)?;
        let one = ci(&mut br, gbr, 1)?;
        let (_, dec) = br.emit_prim(gbr, PrimOp::Sub, &[gbp[0], one], int_f.clone(), sp)?;
        let (_, cb) = br.emit_const(gbr, ConstVal::Bool(cont_b), bool_f.clone(), sp)?;
        br.set_region_results(gbr, &[cb, dec, gbp[1]])?;
        pbrs.push(gbr);
    }
    let gr_outs = [bool_f, int_f.clone(), int_f.clone()];
    let (_, gor) = br.emit_gamma(tbr, gtr, &tpr, &pbrs, &gr_outs, sp)?;
    br.set_region_results(tbr, &[gor[0], gor[2], gor[1]])?;
    let (_, tor) = br.emit_theta(bdr, tbr, &pr, &[int_f.clone(), int_f], sp)?;
    br.set_region_results(bdr, &[tor[0]])?;
    assert_mismatch(&loop_cert("theta_perm", 2, dec_lw()), &br.finish(), &int);
    Ok(())
}

#[test]
fn theta_path_overflow_fails_closed_on_queue_and_visited_caps() -> TestRes {
    let sp = Span::synthetic();
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut int = Interner::new();
    let ff = || {
        loop_cert(
            "ovf",
            2,
            LoopWitnessKind::FiniteFor {
                domain_is_finite: true,
            },
        )
    };
    let ps = [
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let g_outs = [bool_f.clone(), int_f.clone()];

    // 1. Single 260-branch Gamma overflows `info.cont_paths.len() + work.len() >= MAX_THETA_PATHS`.
    let mut b1 = ModuleBuilder::new();
    let (_, bd1, p1) = b1.begin_function(int.intern("ovf"), &ps, true, sp)?;
    let (tb1, tp1) = b1.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let mut leaves = Vec::with_capacity(260);
    for _ in 0..260 {
        let (lf, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cf) = b1.emit_const(lf, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b1.set_region_results(lf, &[cf, tp1[0]])?;
        leaves.push(lf);
    }
    let (_, go1) = b1.emit_gamma(tb1, p1[1], &[], &leaves, &g_outs, sp)?;
    b1.set_region_results(tb1, &go1)?;
    let (_, to1) = b1.emit_theta(bd1, tb1, &[p1[0]], from_ref(&int_f), sp)?;
    b1.set_region_results(bd1, &to1)?;
    assert_mismatch(&ff(), &b1.finish(), &int);

    // 2. 17 x 16 Gamma tree with `cont = false` keeps `work.len() <= 32` & `cont_paths == 0`
    //    while exceeding `visited > MAX_THETA_PATHS` (256), still failing closed.
    let mut b2 = ModuleBuilder::new();
    let (_, bd2, p2) = b2.begin_function(int.intern("ovf"), &ps, true, sp)?;
    let (tb2, tp2) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let mut mids = Vec::with_capacity(17);
    for _ in 0..17 {
        let (mid, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
        let mut sub = Vec::with_capacity(16);
        for _ in 0..16 {
            let (lf, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
            let (_, cf) = b2.emit_const(lf, ConstVal::Bool(false), bool_f.clone(), sp)?;
            b2.set_region_results(lf, &[cf, tp2[0]])?;
            sub.push(lf);
        }
        let (_, mgo) = b2.emit_gamma(mid, p2[1], &[], &sub, &g_outs, sp)?;
        b2.set_region_results(mid, &mgo)?;
        mids.push(mid);
    }
    let (_, go2) = b2.emit_gamma(tb2, p2[1], &[], &mids, &g_outs, sp)?;
    b2.set_region_results(tb2, &go2)?;
    let (_, to2) = b2.emit_theta(bd2, tb2, &[p2[0]], from_ref(&int_f), sp)?;
    b2.set_region_results(bd2, &to2)?;
    assert_mismatch(&ff(), &b2.finish(), &int);
    Ok(())
}

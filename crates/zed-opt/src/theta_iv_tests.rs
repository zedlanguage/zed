//! Comprehensive unit tests for `theta_iv_refine` and `theta_iv_eval`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp as P, Purity, RegionId, RegionKind,
    RegionKind::{GammaBranch as GB, ThetaBody as TB},
    ValueId, ZirModule, ZirType, validate_module,
};

use crate::theta_iv_eval::{
    I64_MAX_128, I64_MIN_128, MAX_CONTIG_COLL_LEN, MAX_RUNTIME_COLL_LEN, eval_cmp_bool,
    eval_prim_interval, eval_static_bool_with, extract_asc_step, extract_desc_step,
    find_upper_bound, fits_i64, is_nonneg_shrinking, update_bound,
};
use crate::theta_iv_refine::refine_theta_iv_domains;
use crate::wave_o8_util::domain_i128_bounds_of as bd;

type Res<T = ()> = Result<T, Box<dyn Error>>;
fn bc(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Res<ValueId> {
    Ok(b.emit_const(r, ConstVal::Bool(v), fb(), sp())?.1)
}
fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i128, hi: i128) -> EdgeFact {
    fi().with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}
fn reg(b: &mut ModuleBuilder, k: RegionKind, fs: &[EdgeFact]) -> Res<(RegionId, Vec<ValueId>)> {
    let ps: Vec<_> = fs.iter().cloned().map(p).collect();
    Ok(b.create_region(k, &ps)?)
}
fn ic(b: &mut ModuleBuilder, r: RegionId, k: i64) -> Res<ValueId> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(k)), fi(), sp())?.1)
}
fn op(b: &mut ModuleBuilder, r: RegionId, o: P, ins: &[ValueId], f: EdgeFact) -> Res<ValueId> {
    Ok(b.emit_prim(r, o, ins, f, sp())?.1)
}

#[test]
fn theta_iv_eval_intervals_and_cmp_bool_exhaustive() {
    let mut b = vec![
        Some((0, 10)),
        Some((2, 5)),
        Some((-5, -2)),
        Some((-3, 4)),
        Some((I64_MIN_128, 0)),
        None,
        Some((0, 0)),
        Some((0, I64_MAX_128)),
        Some((I64_MAX_128 - 2, I64_MAX_128)),
        Some((0, 63)),
    ];
    let v = ValueId;
    assert!(fits_i64(I64_MIN_128, I64_MAX_128) && !fits_i64(5, 3));
    assert!(!fits_i64(I64_MIN_128 - 1, 0) && !fits_i64(0, I64_MAX_128 + 1));
    assert!(!update_bound(&mut b, v(5), (0, I64_MAX_128 + 1)));
    assert!(update_bound(&mut b, v(5), (0, 20)) && !update_bound(&mut b, v(5), (0, 20)));
    assert!(!update_bound(&mut b, v(5), (25, 30)) && update_bound(&mut b, v(5), (2, 15)));
    assert_eq!(b[5], Some((2, 15)));
    b[5] = None;
    let chk = |o, args: &[ValueId], exp| assert_eq!(eval_prim_interval(o, args, &b), exp);
    for o in [P::BytesLen, P::MapLen, P::SetLen] {
        chk(o, &[v(0)], Some((0, MAX_CONTIG_COLL_LEN)));
    }
    for o in [P::ArrayLen, P::StrLen, P::StrByteLen] {
        chk(o, &[v(0)], Some((0, MAX_RUNTIME_COLL_LEN)));
    }
    chk(P::RangeLen, &[v(0)], Some((0, I64_MAX_128)));
    for o in [P::BytesGet, P::StrByteAt] {
        chk(o, &[v(0), v(0)], Some((0, 255)));
    }
    for (o, a, e) in [
        (P::BitAnd, &[v(0), v(1)][..], Some((0, 5))),
        (P::BitAnd, &[v(0), v(2)], Some((0, 10))),
        (P::BitAnd, &[v(2), v(1)], Some((0, 5))),
        (P::BitAnd, &[v(2), v(3)], None),
        (P::Mod, &[v(0), v(1)], Some((0, 4))),
        (P::Mod, &[v(2), v(1)], Some((0, 4))),
        (P::Mod, &[v(0), v(0)], None),
        (P::Neg, &[v(1)], Some((-5, -2))),
        (P::Neg, &[v(4)], None),
        (P::Abs, &[v(1)], Some((2, 5))),
        (P::Abs, &[v(2)], Some((2, 5))),
        (P::Abs, &[v(3)], Some((0, 4))),
        (P::Abs, &[v(4)], None),
        (P::Add, &[v(0), v(1)], Some((2, 15))),
        (P::Add, &[v(8), v(1)], None),
        (P::Add, &[v(0), v(5)], None),
    ] {
        chk(o, a, e);
    }
    chk(P::Sub, &[v(0), v(1)], Some((-5, 8)));
    chk(P::Mul, &[v(3), v(2)], Some((-20, 15)));
    chk(P::Div, &[v(0), v(1)], Some((0, 5)));
    chk(P::Div, &[v(2), v(1)], Some((-3, -1)));
    chk(P::Shr, &[v(3), v(1)], Some((-1, 1)));
    chk(P::Shr, &[v(3), v(9)], None);
    chk(P::Shl, &[v(0), v(1)], Some((0, 320)));
    chk(P::Shl, &[v(2), v(1)], None);
    chk(P::BitOr, &[v(6), v(6)], Some((0, 0)));
    chk(P::BitXor, &[v(0), v(1)], Some((0, 15)));
    chk(P::BitOr, &[v(7), v(1)], None);
    chk(P::BitXor, &[v(2), v(1)], None);
    chk(P::Pow, &[v(0), v(1)], None);
    assert_eq!(eval_cmp_bool(P::Lt, (0, 2), (3, 5)), Some(true));
    assert_eq!(eval_cmp_bool(P::Lt, (5, 7), (2, 5)), Some(false));
    assert_eq!(eval_cmp_bool(P::Lt, (0, 5), (3, 7)), None);
    assert_eq!(eval_cmp_bool(P::Le, (0, 3), (3, 5)), Some(true));
    assert_eq!(eval_cmp_bool(P::Gt, (6, 9), (2, 5)), Some(true));
    assert_eq!(eval_cmp_bool(P::Ge, (5, 9), (2, 5)), Some(true));
    assert_eq!(eval_cmp_bool(P::Eq, (4, 4), (4, 4)), Some(true));
    assert_eq!(eval_cmp_bool(P::Eq, (0, 2), (3, 5)), Some(false));
    assert_eq!(eval_cmp_bool(P::Ne, (0, 2), (3, 5)), Some(true));
    assert_eq!(eval_cmp_bool(P::Ne, (4, 4), (4, 4)), Some(false));
    assert_eq!(eval_cmp_bool(P::Add, (1, 1), (1, 1)), None);
}

#[test]
fn theta_iv_eval_step_upper_bound_and_shrinking_matchers() -> Res {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let (_, r, ps) = b.begin_function(it.intern("m"), &[p(fi()), p(fi()), p(fb())], true, sp())?;
    let (pv, other, bparam) = (ps[0], ps[1], ps[2]);
    let (c1, c10, c0, cneg) = (
        ic(&mut b, r, 1)?,
        ic(&mut b, r, 10)?,
        ic(&mut b, r, 0)?,
        ic(&mut b, r, -1)?,
    );
    let (_, ctrue) = b.emit_const(r, ConstVal::Bool(true), fb(), sp())?;
    let (_, cfalse) = b.emit_const(r, ConstVal::Bool(false), fb(), sp())?;
    let (_, lp_pv) = b.emit_load_param(r, 0, fi(), sp())?;
    let add_lr = op(&mut b, r, P::Add, &[lp_pv, c1], fi())?;
    let add_rl = op(&mut b, r, P::Add, &[c1, pv], fi())?;
    let add_sub = op(&mut b, r, P::Sub, &[add_lr, cneg], fi())?;
    let add_no = op(&mut b, r, P::Add, &[other, other], fi())?;
    let mul_v = op(&mut b, r, P::Mul, &[pv, c1], fi())?;
    let c_lt_n = op(&mut b, r, P::Lt, &[add_lr, c10], fb())?;
    let c_le_p = op(&mut b, r, P::Le, &[pv, c10], fb())?;
    let c_gt_n = op(&mut b, r, P::Gt, &[c10, add_lr], fb())?;
    let c_ge_p = op(&mut b, r, P::Ge, &[c10, pv], fb())?;
    let c_eq = op(&mut b, r, P::Eq, &[add_lr, c10], fb())?;
    let c_not = op(&mut b, r, P::Not, &[c_eq], fb())?;
    let c_ge_brk = op(&mut b, r, P::Ge, &[add_lr, c10], fb())?;
    let c_or_brk = op(&mut b, r, P::Or, &[c_ge_brk, bparam], fb())?;
    let c_dm = op(&mut b, r, P::Not, &[c_or_brk], fb())?;
    let c_unk = op(&mut b, r, P::Lt, &[other, other], fb())?;
    let a1 = op(&mut b, r, P::And, &[c_lt_n, c_le_p], fb())?;
    let a2 = op(&mut b, r, P::And, &[a1, bparam], fb())?;
    let a3 = op(&mut b, r, P::And, &[a2, ctrue], fb())?;
    let (gf, _) = reg(&mut b, GB, &[])?;
    b.set_region_results(gf, &[cfalse])?;
    let (gt, _) = reg(&mut b, GB, &[])?;
    b.set_region_results(gt, &[c_le_p])?;
    let (_, g_and) = b.emit_gamma(r, c_lt_n, &[], &[gf, gt], &[fb()], sp())?;
    let mut deep = c_eq;
    for _ in 0..35 {
        deep = op(&mut b, r, P::And, &[deep, ctrue], fb())?;
    }
    let n_shr = op(&mut b, r, P::Shr, &[pv, c1], fi())?;
    let n_div = op(&mut b, r, P::Div, &[pv, c10], fi())?;
    let n_sub = op(&mut b, r, P::Sub, &[pv, c1], fi())?;
    let n_sub_bad = op(&mut b, r, P::Sub, &[other, c1], fi())?;
    let n_neg = op(&mut b, r, P::Neg, &[pv], fi())?;
    let g_gt = op(&mut b, r, P::Gt, &[n_sub, c0], fb())?;
    let g_ge_neg = op(&mut b, r, P::Ge, &[n_sub, cneg], fb())?;
    let g_lt = op(&mut b, r, P::Lt, &[c0, n_sub], fb())?;
    let g_le = op(&mut b, r, P::Le, &[c0, n_sub], fb())?;
    let g_eq = op(&mut b, r, P::Eq, &[n_sub, c0], fb())?;
    let s_lt = op(&mut b, r, P::Lt, &[c1, c10], fb())?;
    let s_not = op(&mut b, r, P::Not, &[s_lt], fb())?;
    let s_or = op(&mut b, r, P::Or, &[s_lt, bparam], fb())?;
    let s_and = op(&mut b, r, P::And, &[s_not, bparam], fb())?;
    b.set_region_results(r, &[add_lr])?;
    let m = b.finish();
    let mut bds = vec![None; m.values.len()];
    for (vid, val) in [(c1, 1), (c10, 10), (c0, 0), (cneg, -1)] {
        bds[vid.0 as usize] = Some((val, val));
    }
    assert_eq!(extract_asc_step(&m, pv, add_lr, &bds), Some((1, 1)));
    assert_eq!(extract_asc_step(&m, pv, add_rl, &bds), Some((1, 1)));
    assert_eq!(extract_asc_step(&m, pv, add_sub, &bds), Some((2, 2)));
    assert_eq!(extract_desc_step(&m, pv, n_sub, &bds), Some((1, 1)));
    for bad in [add_no, mul_v, pv] {
        assert_eq!(extract_asc_step(&m, pv, bad, &bds), None);
    }
    for cond_ok in [a3, c_gt_n, c_dm, g_and[0]] {
        assert_eq!(find_upper_bound(&m, cond_ok, pv, add_lr, 1, &bds), Some(9));
    }
    assert_eq!(find_upper_bound(&m, c_ge_p, pv, add_lr, 1, &bds), Some(11));
    for none_c in [c_not, c_unk, deep] {
        assert_eq!(find_upper_bound(&m, none_c, pv, add_lr, 1, &bds), None);
    }
    for (v, e) in [(ctrue, true), (s_or, true), (s_and, false)] {
        assert_eq!(
            eval_static_bool_with(&m, v, &|u| bds[u.index()], 0),
            Some(e)
        );
    }
    assert!(
        is_nonneg_shrinking(&m, pv, n_shr, None, &bds)
            && is_nonneg_shrinking(&m, pv, n_div, None, &bds)
    );
    for c in [g_gt, g_lt, g_le] {
        assert!(is_nonneg_shrinking(&m, pv, n_sub, Some(c), &bds));
    }
    for c in [g_ge_neg, g_eq, c_not, ctrue, bparam] {
        assert!(!is_nonneg_shrinking(&m, pv, n_sub, Some(c), &bds));
    }
    for nv in [n_sub_bad, n_neg, c1, pv, mul_v] {
        assert!(!is_nonneg_shrinking(&m, pv, nv, Some(g_gt), &bds));
    }
    Ok(())
}

#[test]
fn theta_iv_refine_gamma_guard_narrowing_else_handle_and_crypto() -> Res {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(9));
    assert!(refine_theta_iv_domains(&mut bad).is_err());
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let atom_err = it.intern("err");
    let fset = fi().with_domain(DomainSummary {
        finite_set: Some(vec![Int::from(4)]),
        ..Default::default()
    });
    let half_nn = fi().with_domain(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(0)),
        hi: None,
    }));
    let f_bs = EdgeFact::typed(ZirType::Bytes);
    let ps = [
        p(fb()),
        p(fi()),
        p(fset),
        p(dom_iv(0, 8)),
        p(half_nn),
        p(f_bs.clone()),
    ];
    let (fid, root, pv) = b.begin_function(it.intern("iv_ctrl"), &ps, true, sp())?;
    b.set_entry(fid);
    let (c0, c1, c10, c50) = (
        ic(&mut b, root, 0)?,
        ic(&mut b, root, 1)?,
        ic(&mut b, root, 10)?,
        ic(&mut b, root, 50)?,
    );
    let _ = b.emit_const(root, ConstVal::Int(Int::from(3)), EdgeFact::unknown(), sp())?;
    let _ = op(
        &mut b,
        root,
        P::Add,
        &[pv[2], c0],
        dom_iv(4, 4).with_purity(Purity::Pure),
    )?;
    let (_, lp_half) = b.emit_load_param(root, 4, fi(), sp())?;
    let rlen = op(&mut b, root, P::RangeLen, &[pv[1]], fi())?;
    let g_lt50 = op(&mut b, root, P::Lt, &[lp_half, c50], fb())?;
    let (gf0, _) = reg(&mut b, GB, &[fi()])?;
    b.set_region_results(gf0, &[c0])?;
    let (gt0, gtp0) = reg(&mut b, GB, &[fi()])?;
    let n_add = op(&mut b, gt0, P::Add, &[gtp0[0], c1], fi())?;
    b.set_region_results(gt0, &[n_add])?;
    let (_, g_narrow) = b.emit_gamma(root, g_lt50, &[lp_half], &[gf0, gt0], &[fi()], sp())?;
    let s_true = op(&mut b, root, P::Lt, &[c1, c10], fb())?;
    let (sf, _) = reg(&mut b, GB, &[])?;
    b.set_region_results(sf, &[pv[1]])?;
    let (st_br, _) = reg(&mut b, GB, &[])?;
    b.set_region_results(st_br, &[c10])?;
    let (_, g_static) = b.emit_gamma(root, s_true, &[], &[sf, st_br], &[fi()], sp())?;
    let (eb, ebp) = reg(&mut b, RegionKind::ElseBody, &[f_bs.clone(), fi()])?;
    let b_u = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(atom_err)),
    ]))
    .with_purity(Purity::Impure);
    let bg = op(&mut b, eb, P::BytesGet, &[ebp[0], ebp[1]], b_u)?;
    b.set_region_results(eb, &[bg])?;
    let h_fs = [EdgeFact::unknown(), f_bs, fi()];
    let (ea, _) = reg(&mut b, RegionKind::ElseHandler, &h_fs)?;
    b.set_region_results(ea, &[c0])?;
    let (ed, _) = reg(&mut b, RegionKind::ElseHandler, &h_fs)?;
    b.set_region_results(ed, &[c1])?;
    let arms = [ElseArm {
        atom: atom_err,
        handler: ea,
    }];
    let (_, eo) = b.emit_else_handle(root, eb, &arms, Some(ed), &[pv[5], pv[3]], &[fi()], sp())?;
    let s1 = op(&mut b, root, P::Add, &[g_narrow[0], g_static[0]], fi())?;
    let sum = op(&mut b, root, P::Add, &[s1, eo[0]], fi())?;
    b.set_region_results(root, &[sum])?;
    let (cfid, croot, cpv) =
        b.begin_function(it.intern("crypto"), &[p(dom_iv(0, 5))], false, sp())?;
    b.record_cryptosafe(cfid);
    let (ctb, ctp) = reg(&mut b, TB, &[fi()])?;
    let (_, cf) = b.emit_const(ctb, ConstVal::Bool(false), fb(), sp())?;
    b.set_region_results(ctb, &[cf, ctp[0]])?;
    let (_, cto) = b.emit_theta(croot, ctb, &[cpv[0]], &[fi()], sp())?;
    b.set_region_results(croot, &[cto[0]])?;
    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 6, "got {rep:?}");
    assert!(bd(&m, rlen).is_some_and(|(_, h)| h >= 5_000_000_000));
    assert_eq!(bd(&m, g_narrow[0]), Some((0, 50)));
    assert_eq!(bd(&m, g_static[0]), Some((10, 10)));
    assert_eq!(bd(&m, eo[0]), Some((0, 255)));
    assert_eq!(refine_theta_iv_domains(&mut m)?.facts_refined, 0);
    assert!(
        m.edge_fact(ctp[0])
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    Ok(())
}

#[test]
fn theta_iv_refine_ascending_barrier_break_countdown_and_overflow() -> Res {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let ps = [
        p(fb()),
        p(fi()),
        p(dom_iv(0, I64_MAX_128 + 10)),
        p(EdgeFact::typed(ZirType::Bytes)),
    ];
    let (fid, root, pv) = b.begin_function(it.intern("iv_thetas"), &ps, true, sp())?;
    b.set_entry(fid);
    let (c0, c1, c10, c_max) = (
        ic(&mut b, root, 0)?,
        ic(&mut b, root, 1)?,
        ic(&mut b, root, 10)?,
        ic(&mut b, root, i64::MAX)?,
    );
    let ct_t = bc(&mut b, root, true)?;
    let ct_f = bc(&mut b, root, false)?;
    let blen = op(&mut b, root, P::BytesLen, &[pv[3]], fi())?;
    let t_fs = [
        fi(),
        fi(),
        fi(),
        fi(),
        dom_iv(0, I64_MAX_128 + 10),
        fi(),
        fb(),
    ];
    let (tb, tp) = reg(&mut b, TB, &t_fs)?;
    let next_i = op(&mut b, tb, P::Add, &[tp[0], c1], fi())?;
    let next_shr = op(&mut b, tb, P::Shr, &[tp[2], c1], fi())?;
    let next_ovf = op(&mut b, tb, P::Add, &[tp[3], c1], fi())?;
    let cond_lt = op(&mut b, tb, P::Lt, &[next_i, c10], fb())?;
    let cond_ovf = op(&mut b, tb, P::Le, &[next_ovf, c_max], fb())?;
    let cond_all = op(&mut b, tb, P::And, &[cond_lt, cond_ovf], fb())?;
    b.set_region_results(
        tb,
        &[
            cond_all, next_i, tp[1], next_shr, next_ovf, tp[4], tp[5], tp[6],
        ],
    )?;
    let (_, to) = b.emit_theta(
        root,
        tb,
        &[c0, c10, c10, c_max, pv[2], pv[1], pv[0]],
        &t_fs,
        sp(),
    )?;
    let (tb_brk, btp) = reg(&mut b, TB, &[fi(), fi()])?;
    let is_end = op(&mut b, tb_brk, P::Ge, &[btp[0], blen], fb())?;
    let (cont_r, crp) = reg(&mut b, GB, &[fi(), fi()])?;
    let ci_nx = op(&mut b, cont_r, P::Add, &[crp[0], c1], fi())?;
    let c_byte = op(&mut b, cont_r, P::Mod, &[crp[0], c10], fi())?;
    let cacc_nx = op(&mut b, cont_r, P::Add, &[crp[1], c_byte], fi())?;
    b.set_region_results(cont_r, &[ct_t, ci_nx, cacc_nx])?;
    let (brk_r, brp) = reg(&mut b, GB, &[fi(), fi()])?;
    b.set_region_results(brk_r, &[ct_f, brp[0], brp[1]])?;
    let (_, bg) = b.emit_gamma(
        tb_brk,
        is_end,
        &[btp[0], btp[1]],
        &[cont_r, brk_r],
        &[fb(), fi(), fi()],
        sp(),
    )?;
    b.set_region_results(tb_brk, &[bg[0], bg[1], bg[2]])?;
    let (_, to_brk) = b.emit_theta(root, tb_brk, &[c0, c0], &[fi(), fi()], sp())?;
    let (tb2, tp2) = reg(&mut b, TB, &[fi(), fi()])?;
    let ns2 = op(&mut b, tb2, P::Sub, &[tp2[0], c1], fi())?;
    let acc2 = op(&mut b, tb2, P::Add, &[tp2[1], c10], fi())?;
    let cnd2 = op(&mut b, tb2, P::Ge, &[ns2, c0], fb())?;
    b.set_region_results(tb2, &[cnd2, ns2, acc2])?;
    let (_, to2) = b.emit_theta(root, tb2, &[c10, c0], &[fi(), fi()], sp())?;
    let s1 = op(&mut b, root, P::Add, &[to[0], to_brk[1]], fi())?;
    let fin = op(&mut b, root, P::Add, &[s1, to2[1]], fi())?;
    b.set_region_results(root, &[fin])?;
    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert_eq!(rep.thetas_inspected, 3);
    assert!(rep.ivs_refined >= 6, "got {rep:?}");
    assert_eq!(bd(&m, btp[0]), Some((0, MAX_CONTIG_COLL_LEN)));
    assert!(bd(&m, to_brk[1]).is_some());
    assert_eq!(bd(&m, to2[1]), Some((0, 110)));
    Ok(())
}

#[test]
fn theta_eval_acc_and_guard_edge_coverage() -> Res {
    use crate::theta_iv_eval as eval;
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let (fid, root, _) = b.begin_function(it.intern("edges"), &[], true, sp())?;
    b.set_entry(fid);
    let (c0, c1, c2) = (
        ic(&mut b, root, 0)?,
        ic(&mut b, root, 1)?,
        ic(&mut b, root, 2)?,
    );
    let (c5, c8) = (ic(&mut b, root, 5)?, ic(&mut b, root, 8)?);
    let ct_f = bc(&mut b, root, false)?;
    let ct_t = bc(&mut b, root, true)?;
    let and_tt = op(&mut b, root, P::And, &[ct_t, ct_t], fb())?;
    let or_ff = op(&mut b, root, P::Or, &[ct_f, ct_f], fb())?;
    let fs = [fi(), fi(), fi(), fi()];
    let (tb, tp) = reg(&mut b, TB, &fs)?;
    let nx_i = op(&mut b, tb, P::Add, &[tp[0], c1], fi())?;
    let off = op(&mut b, tb, P::Sub, &[nx_i, c1], fi())?;
    let cnd = op(&mut b, tb, P::Lt, &[off, c5], fb())?;
    let a_com = op(&mut b, tb, P::Add, &[c1, tp[1]], fi())?;
    let a_sub = op(&mut b, tb, P::Sub, &[tp[2], c2], fi())?;
    let m1 = op(&mut b, tb, P::Add, &[tp[3], c2], fi())?;
    let m2 = op(&mut b, tb, P::Add, &[tp[3], c5], fi())?;
    let mlt = op(&mut b, tb, P::Lt, &[m1, m2], fb())?;
    let ((g0, gp0), (g1, gp1)) = (
        reg(&mut b, GB, &[fi(), fi()])?,
        reg(&mut b, GB, &[fi(), fi()])?,
    );
    b.set_region_results(g0, &[gp0[1]])?;
    b.set_region_results(g1, &[gp1[0]])?;
    let (_, gm) = b.emit_gamma(tb, mlt, &[m1, m2], &[g0, g1], &[fi()], sp())?;
    b.set_region_results(tb, &[cnd, nx_i, a_com, a_sub, gm[0]])?;
    let (_, to) = b.emit_theta(root, tb, &[c0, c0, c8, c0], &fs, sp())?;
    let (tb2, tp2) = reg(&mut b, TB, &[fi()])?;
    let ok2 = op(&mut b, tb2, P::Lt, &[tp2[0], c5], fb())?;
    let ((r0, p0), (r1, p1)) = (reg(&mut b, GB, &[fi()])?, reg(&mut b, GB, &[fi()])?);
    b.set_region_results(r0, &[ct_f, p0[0]])?;
    let n2 = op(&mut b, r1, P::Add, &[p1[0], c1], fi())?;
    b.set_region_results(r1, &[ct_t, n2])?;
    let (_, bg) = b.emit_gamma(tb2, ok2, &[tp2[0]], &[r0, r1], &[fb(), fi()], sp())?;
    b.set_region_results(tb2, &[bg[0], bg[1]])?;
    let (_, to2) = b.emit_theta(root, tb2, &[c8], &[fi()], sp())?;
    let (tb3, tp3) = reg(&mut b, TB, &[fi()])?;
    let n3 = op(&mut b, tb3, P::Sub, &[tp3[0], c1], fi())?;
    let off3 = op(&mut b, tb3, P::Add, &[n3, c1], fi())?;
    let c3 = op(&mut b, tb3, P::Ge, &[off3, c0], fb())?;
    b.set_region_results(tb3, &[c3, n3])?;
    let (_, to3) = b.emit_theta(root, tb3, &[c5], &[fi()], sp())?;
    let ((g3a, g3ap), (g3b, _)) = (reg(&mut b, GB, &[fi()])?, reg(&mut b, GB, &[fi()])?);
    b.set_region_results(g3a, &[g3ap[0], c0])?;
    b.set_region_results(g3b, &[ct_f, c0])?;
    let (_, g3) = b.emit_gamma(root, ct_t, &[c0], &[g3a, g3b], &[fi(), fi()], sp())?;
    let res = op(&mut b, root, P::Add, &[to[3], to2[0]], fi())?;
    let res2 = op(&mut b, root, P::Add, &[res, to3[0]], fi())?;
    b.set_region_results(root, &[res2])?;
    let mut m = b.finish();
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.ivs_refined >= 5 && bd(&m, to[3]) == Some((0, 12)));
    let nb = |_: ValueId| None;
    for (v, ex) in [
        (and_tt, Some(true)),
        (or_ff, Some(false)),
        (c0, None),
        (to3[0], None),
    ] {
        assert_eq!(eval::eval_static_bool_with(&m, v, &nb, 0), ex);
    }
    for (a, x) in [(tp3[0], n3), (g3[0], tp3[0]), (g3[0], g3[1])] {
        assert!(eval::resolve_barrier_slot(&m, a, tp3[0], x).is_none());
    }
    Ok(())
}

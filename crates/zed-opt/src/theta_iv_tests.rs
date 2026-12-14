//! Comprehensive unit tests for `theta_iv_refine` and `theta_iv_eval`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IdSpan, IntInterval, ModuleBuilder, Node,
    NodeId, NodeKind, ParBoolOp, ParamSpec, PrimOp, Purity, RegionKind, ValueId, ValueOrigin,
    ZirModule, ZirType, validate_module,
};

use crate::theta_iv_eval::{
    I64_MAX_128, I64_MIN_128, eval_prim_interval, extract_asc_step, find_upper_bound, fits_i64,
    is_nonneg_shrinking, update_bound,
};
use crate::theta_iv_refine::refine_theta_iv_domains;
use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_value_pool, rewrite_uses_in_region_tree,
    value_used_in_region_tree,
};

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
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i128, hi: i128) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

#[test]
fn theta_iv_eval_bounds_and_unary_mask_intervals() {
    let mut b: Vec<Option<(i128, i128)>> = vec![
        Some((0, 10)),
        Some((2, 5)),
        Some((-5, -2)),
        Some((-3, 4)),
        Some((I64_MIN_128, 0)),
        None,
    ];
    let v = ValueId;

    assert!(fits_i64(I64_MIN_128, I64_MAX_128));
    assert!(!fits_i64(5, 3));
    assert!(!fits_i64(I64_MIN_128 - 1, 0));
    assert!(!fits_i64(0, I64_MAX_128 + 1));

    assert!(!update_bound(&mut b, v(5), (0, I64_MAX_128 + 1)));
    assert!(update_bound(&mut b, v(5), (0, 20)));
    assert!(!update_bound(&mut b, v(5), (0, 20)));
    assert!(!update_bound(&mut b, v(5), (25, 30)));
    assert!(update_bound(&mut b, v(5), (2, 15)));
    assert_eq!(b[5], Some((2, 15)));

    for op in [
        PrimOp::ArrayLen,
        PrimOp::BytesLen,
        PrimOp::StrLen,
        PrimOp::StrByteLen,
        PrimOp::MapLen,
        PrimOp::SetLen,
        PrimOp::RangeLen,
    ] {
        assert_eq!(eval_prim_interval(op, &[v(0)], &b), Some((0, I64_MAX_128)));
    }
    assert_eq!(
        eval_prim_interval(PrimOp::BitAnd, &[v(0), v(1)], &b),
        Some((0, 5))
    );
    assert_eq!(
        eval_prim_interval(PrimOp::BitAnd, &[v(0), v(2)], &b),
        Some((0, 10))
    );
    assert_eq!(
        eval_prim_interval(PrimOp::BitAnd, &[v(2), v(1)], &b),
        Some((0, 5))
    );
    assert_eq!(eval_prim_interval(PrimOp::BitAnd, &[v(2), v(3)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::BitAnd, &[v(0)], &b), None);

    assert_eq!(
        eval_prim_interval(PrimOp::Mod, &[v(0), v(1)], &b),
        Some((0, 4))
    );
    assert_eq!(eval_prim_interval(PrimOp::Mod, &[v(0), v(0)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Mod, &[v(0)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Neg, &[v(1)], &b), Some((-5, -2)));
    assert_eq!(eval_prim_interval(PrimOp::Neg, &[v(4)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Neg, &[], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Abs, &[v(1)], &b), Some((2, 5)));
    assert_eq!(eval_prim_interval(PrimOp::Abs, &[v(2)], &b), Some((2, 5)));
    assert_eq!(eval_prim_interval(PrimOp::Abs, &[v(3)], &b), Some((0, 4)));
    assert_eq!(eval_prim_interval(PrimOp::Abs, &[v(4)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Abs, &[], &b), None);
}

#[test]
fn theta_iv_eval_binary_intervals_exhaustive() {
    let b: Vec<Option<(i128, i128)>> = vec![
        Some((0, 10)),
        Some((2, 5)),
        Some((-5, -2)),
        Some((-3, 4)),
        Some((0, 0)),
        Some((0, I64_MAX_128)),
        Some((I64_MAX_128 - 2, I64_MAX_128)),
        None,
        Some((0, 63)),
    ];
    let v = ValueId;
    assert_eq!(
        eval_prim_interval(PrimOp::Add, &[v(0), v(1)], &b),
        Some((2, 15))
    );
    assert_eq!(eval_prim_interval(PrimOp::Add, &[v(6), v(1)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Add, &[v(0), v(7)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Add, &[v(0)], &b), None);
    assert_eq!(
        eval_prim_interval(PrimOp::Sub, &[v(0), v(1)], &b),
        Some((-5, 8))
    );
    assert_eq!(
        eval_prim_interval(PrimOp::Mul, &[v(3), v(2)], &b),
        Some((-20, 15))
    );
    assert_eq!(
        eval_prim_interval(PrimOp::Div, &[v(0), v(1)], &b),
        Some((0, 5))
    );
    assert_eq!(eval_prim_interval(PrimOp::Div, &[v(2), v(1)], &b), None);
    assert_eq!(
        eval_prim_interval(PrimOp::Shr, &[v(3), v(1)], &b),
        Some((-1, 1))
    );
    assert_eq!(eval_prim_interval(PrimOp::Shr, &[v(3), v(8)], &b), None);
    assert_eq!(
        eval_prim_interval(PrimOp::Shl, &[v(0), v(1)], &b),
        Some((0, 320))
    );
    assert_eq!(eval_prim_interval(PrimOp::Shl, &[v(2), v(1)], &b), None);
    assert_eq!(
        eval_prim_interval(PrimOp::BitOr, &[v(4), v(4)], &b),
        Some((0, 0))
    );
    assert_eq!(
        eval_prim_interval(PrimOp::BitXor, &[v(0), v(1)], &b),
        Some((0, 15))
    );
    assert_eq!(eval_prim_interval(PrimOp::BitOr, &[v(5), v(1)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::BitXor, &[v(2), v(1)], &b), None);
    assert_eq!(eval_prim_interval(PrimOp::Pow, &[v(0), v(1)], &b), None);
}

#[test]
fn theta_iv_eval_step_upper_bound_and_shrinking_matchers() -> Res {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (_, r, ps) = mb.begin_function(
        it.intern("matchers"),
        &[p(f_int()), p(f_int()), p(f_bool())],
        true,
        sp(),
    )?;
    let (pv, other, bparam) = (ps[0], ps[1], ps[2]);
    let (_, c1) = mb.emit_const(r, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c10) = mb.emit_const(r, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c0) = mb.emit_const(r, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, cneg) = mb.emit_const(r, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    let (_, ctrue) = mb.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;

    let (_, add_lr) = mb.emit_prim(r, PrimOp::Add, &[pv, c1], f_int(), sp())?;
    let (_, add_rl) = mb.emit_prim(r, PrimOp::Add, &[c1, pv], f_int(), sp())?;
    let (_, add_no) = mb.emit_prim(r, PrimOp::Add, &[other, other], f_int(), sp())?;
    let (_, mul_v) = mb.emit_prim(r, PrimOp::Mul, &[pv, c1], f_int(), sp())?;

    let (_, c_lt_n) = mb.emit_prim(r, PrimOp::Lt, &[add_lr, c10], f_bool(), sp())?;
    let (_, c_le_p) = mb.emit_prim(r, PrimOp::Le, &[pv, c10], f_bool(), sp())?;
    let (_, c_gt_n) = mb.emit_prim(r, PrimOp::Gt, &[c10, add_lr], f_bool(), sp())?;
    let (_, c_ge_p) = mb.emit_prim(r, PrimOp::Ge, &[c10, pv], f_bool(), sp())?;
    let (_, c_eq) = mb.emit_prim(r, PrimOp::Eq, &[add_lr, c10], f_bool(), sp())?;
    let (_, c_not) = mb.emit_prim(r, PrimOp::Not, &[c_eq], f_bool(), sp())?;
    let (_, c_unk) = mb.emit_prim(r, PrimOp::Lt, &[other, other], f_bool(), sp())?;
    let (_, a1) = mb.emit_prim(r, PrimOp::And, &[c_lt_n, c_le_p], f_bool(), sp())?;
    let (_, a2) = mb.emit_prim(r, PrimOp::And, &[a1, bparam], f_bool(), sp())?;
    let (_, a3) = mb.emit_prim(r, PrimOp::And, &[a2, ctrue], f_bool(), sp())?;
    let mut deep = c_eq;
    for _ in 0..35 {
        deep = mb
            .emit_prim(r, PrimOp::And, &[deep, ctrue], f_bool(), sp())?
            .1;
    }

    let (_, n_shr) = mb.emit_prim(r, PrimOp::Shr, &[pv, c1], f_int(), sp())?;
    let (_, n_div) = mb.emit_prim(r, PrimOp::Div, &[pv, c10], f_int(), sp())?;
    let (_, n_sub) = mb.emit_prim(r, PrimOp::Sub, &[pv, c1], f_int(), sp())?;
    let (_, n_sub_bad) = mb.emit_prim(r, PrimOp::Sub, &[other, c1], f_int(), sp())?;
    let (_, n_neg) = mb.emit_prim(r, PrimOp::Neg, &[pv], f_int(), sp())?;
    let (_, g_gt) = mb.emit_prim(r, PrimOp::Gt, &[n_sub, c0], f_bool(), sp())?;
    let (_, g_ge_neg) = mb.emit_prim(r, PrimOp::Ge, &[n_sub, cneg], f_bool(), sp())?;
    let (_, g_lt) = mb.emit_prim(r, PrimOp::Lt, &[c0, n_sub], f_bool(), sp())?;
    let (_, g_le) = mb.emit_prim(r, PrimOp::Le, &[c0, n_sub], f_bool(), sp())?;
    let (_, g_eq) = mb.emit_prim(r, PrimOp::Eq, &[n_sub, c0], f_bool(), sp())?;
    mb.set_region_results(r, &[add_lr])?;

    let m = mb.finish();
    let mut bds = vec![None; m.values.len()];
    for (vid, val) in [(c1, 1), (c10, 10), (c0, 0), (cneg, -1)] {
        bds[vid.0 as usize] = Some((val, val));
    }
    assert_eq!(extract_asc_step(&m, pv, add_lr, &bds), Some((1, 1)));
    assert_eq!(extract_asc_step(&m, pv, add_rl, &bds), Some((1, 1)));
    for bad in [add_no, mul_v, pv] {
        assert_eq!(extract_asc_step(&m, pv, bad, &bds), None);
    }
    assert_eq!(find_upper_bound(&m, a3, pv, add_lr, 1, &bds), Some(9));
    assert_eq!(find_upper_bound(&m, c_gt_n, pv, add_lr, 1, &bds), Some(9));
    assert_eq!(find_upper_bound(&m, c_ge_p, pv, add_lr, 1, &bds), Some(11));
    for none_c in [c_not, c_unk, deep] {
        assert_eq!(find_upper_bound(&m, none_c, pv, add_lr, 1, &bds), None);
    }
    assert!(is_nonneg_shrinking(&m, pv, n_shr, None, &bds));
    assert!(is_nonneg_shrinking(&m, pv, n_div, None, &bds));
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

fn add_crypto_skip_fn(b: &mut ModuleBuilder, it: &mut Interner) -> Result<ValueId, Box<dyn Error>> {
    let (cfid, croot, cpv) =
        b.begin_function(it.intern("crypto_skip"), &[p(dom_iv(0, 5))], false, sp())?;
    b.record_cryptosafe(cfid);
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, cf) = b.emit_const(ctb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(ctb, &[cf, ctp[0]])?;
    let (_, cto) = b.emit_theta(croot, ctb, &[cpv[0]], &[f_int()], sp())?;
    b.set_region_results(croot, &[cto[0]])?;
    Ok(ctp[0])
}

#[test]
fn theta_iv_refine_gamma_else_handle_and_crypto_guard() -> Res {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(9));
    assert!(refine_theta_iv_domains(&mut bad).is_err());

    let mut it = Interner::new();
    let atom_err = it.intern("err");
    let mut b = ModuleBuilder::new();
    let mut fset_fact = f_int();
    fset_fact.domain = Some(DomainSummary {
        finite_set: Some(vec![Int::from(4)]),
        ..Default::default()
    });
    let (fid, root, pv) = b.begin_function(
        it.intern("iv_ctrl"),
        &[p(f_bool()), p(f_int()), p(fset_fact), p(dom_iv(0, 8))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let _ = b.emit_const(root, ConstVal::Int(Int::from(3)), EdgeFact::unknown(), sp())?;
    let mut tight = dom_iv(4, 4);
    tight.purity = Purity::Pure;
    let _ = b.emit_prim(root, PrimOp::Add, &[pv[2], c0], tight, sp())?;

    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
    let (_, g0_v) = b.emit_prim(g0, PrimOp::Add, &[gp0[0], c1], f_int(), sp())?;
    b.set_region_results(g0, &[g0_v, gp0[1], pv[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
    let (_, g1_v) = b.emit_prim(g1, PrimOp::Add, &[gp1[0], c10], f_int(), sp())?;
    b.set_region_results(g1, &[g1_v, c1, pv[0]])?;
    let (_, go) = b.emit_gamma(
        root,
        pv[0],
        &[pv[3], pv[1]],
        &[g0, g1],
        &[f_int(), f_int(), f_bool()],
        sp(),
    )?;

    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[p(f_int())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let h_ps = [p(EdgeFact::unknown()), p(f_int())];
    let (ea, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(ea, &[c1])?;
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(ed, &[c10])?;
    let (_, eo) = b.emit_else_handle(
        root,
        eb,
        &[ElseArm {
            atom: atom_err,
            handler: ea,
        }],
        Some(ed),
        &[pv[3]],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[go[0], eo[0]], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    let crypto_p = add_crypto_skip_fn(&mut b, &mut it)?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 5, "got {rep:?}");
    assert_eq!(refine_theta_iv_domains(&mut m)?.facts_refined, 0);
    assert!(
        m.edge_fact(crypto_p)
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    Ok(())
}

#[test]
fn theta_iv_refine_theta_ascending_shrinking_and_overflow() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let wide_fact = dom_iv(0, I64_MAX_128 + 10);
    let (fid, root, pv) = b.begin_function(
        it.intern("iv_thetas"),
        &[p(f_bool()), p(f_int()), p(wide_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, c_max) = b.emit_const(root, ConstVal::Int(Int::from(i64::MAX)), f_int(), sp())?;

    let t_facts = [
        f_int(),
        f_int(),
        f_int(),
        f_int(),
        dom_iv(0, I64_MAX_128 + 10),
        f_int(),
        f_bool(),
    ];
    let t_ps: Vec<ParamSpec> = t_facts.iter().cloned().map(p).collect();
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, next_shr) = b.emit_prim(tb, PrimOp::Shr, &[tp[2], c1], f_int(), sp())?;
    let (_, next_ovf) = b.emit_prim(tb, PrimOp::Add, &[tp[3], c1], f_int(), sp())?;
    let (_, cond_lt) = b.emit_prim(tb, PrimOp::Lt, &[next_i, c10], f_bool(), sp())?;
    let (_, cond_ovf) = b.emit_prim(tb, PrimOp::Le, &[next_ovf, c_max], f_bool(), sp())?;
    let (_, cond_all) = b.emit_prim(tb, PrimOp::And, &[cond_lt, cond_ovf], f_bool(), sp())?;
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
        &t_facts,
        sp(),
    )?;

    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[p(f_int())])?;
    let (_, ns2) = b.emit_prim(tb2, PrimOp::Sub, &[tp2[0], c1], f_int(), sp())?;
    let (_, cnd2) = b.emit_prim(tb2, PrimOp::Ge, &[ns2, c0], f_bool(), sp())?;
    b.set_region_results(tb2, &[cnd2, ns2])?;
    let (_, to2) = b.emit_theta(root, tb2, &[c10], &[f_int()], sp())?;

    let (_, fin) = b.emit_prim(root, PrimOp::Add, &[to[0], to2[0]], f_int(), sp())?;
    b.set_region_results(root, &[fin])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert_eq!(rep.thetas_inspected, 2);
    assert!(rep.ivs_refined >= 3, "got {rep:?}");
    assert!(rep.facts_refined >= 6, "got {rep:?}");
    Ok(())
}

#[test]
fn wave_o8_preorder_parbool_and_region_tree_rewrite() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        it.intern("par_tree"),
        &[p(f_int()), p(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
    b.set_region_results(g1, &[gp1[0]])?;
    let (_, go) = b.emit_gamma(root, pv[1], &[pv[0]], &[g0, g1], &[f_int()], sp())?;
    b.set_region_results(root, &go)?;
    let mut m = b.finish();

    let org = ValueOrigin::RegionParam {
        region: root,
        index: 9,
    };
    let fresh = alloc_value(&mut m, root, org, EdgeFact::default());
    let repl = alloc_value(&mut m, root, org, f_int());
    assert!(!value_used_in_region_tree(&m, root, fresh));
    assert!(value_used_in_region_tree(&m, g0, gp0[0]));
    let br_start = m.region_pool.len() as u32;
    m.region_pool.extend_from_slice(&[g0, g1]);
    let in_span = push_value_pool(&mut m, &[pv[0], fresh]);
    let n_par = m.nodes.push(Node {
        region: root,
        kind: NodeKind::ParBool {
            op: ParBoolOp::Or,
            full_scan: true,
            branches: IdSpan::new(br_start, 2),
        },
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    let n_oob = m.nodes.push(Node {
        region: root,
        kind: NodeKind::Return,
        inputs: IdSpan::new(9999, 1),
        outputs: IdSpan::EMPTY,
    });
    let reg = m.regions.get_mut(root).ok_or("root")?;
    reg.nodes.extend([n_par, n_oob, NodeId(9999)]);
    reg.results.push(fresh);
    m.cryptosafe_funcs.push(fid);
    let (pre2, cry2) = compute_region_preorder_and_crypto(&m);
    assert!(!pre2.is_empty() && cry2[g0.index()]);
    assert!(value_used_in_region_tree(&m, root, fresh));
    rewrite_uses_in_region_tree(&mut m, root, fresh, repl);
    assert!(!value_used_in_region_tree(&m, root, fresh));
    assert!(value_used_in_region_tree(&m, root, repl));
    Ok(())
}

#[test]
fn theta_iv_range_len_allows_values_above_u32_max() -> Res {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (body, ps) = mb.create_region(RegionKind::Function, &[p(f_int())])?;
    let (_, rlen) = mb.emit_prim(body, PrimOp::RangeLen, &[ps[0]], f_int(), sp())?;
    mb.set_region_results(body, &[rlen])?;
    let name = interner.intern("large_range_len");
    let fid = mb.add_function(name, body, false, sp())?;
    mb.set_entry(fid);
    let mut module = mb.finish();
    validate_module(&module)?;
    refine_theta_iv_domains(&mut module)?;
    let iv = module
        .edge_fact(rlen)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        .ok_or("expected refined interval on RangeLen")?;
    let five_billion = Int::from(5_000_000_000_i64);
    assert!(
        iv.lo.as_ref().is_none_or(|lo| lo <= &five_billion)
            && iv.hi.as_ref().is_none_or(|hi| hi >= &five_billion),
        "RangeLen interval {:?} must contain 5_000_000_000",
        iv
    );
    Ok(())
}

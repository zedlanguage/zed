//! Coverage tests for `closure_defunc` analysis, control-flow forwarding,
//! single-target `Gamma` joins, `@cryptosafe`/recursive guards, and pruning.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, IdSpan, ModuleBuilder, NodeKind, ParBoolOp, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType,
};

use super::{ClosureDefuncConfig, defunctionalize_known_closures};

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

fn f_fn() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn ps(name: Option<SymId>, fact: EdgeFact) -> ParamSpec {
    ParamSpec { name, fact }
}

fn count_indirect_and_lambdas(m: &ZirModule) -> (usize, usize) {
    let mut ind = 0usize;
    let mut lam = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        if matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect
            }
        ) {
            ind += 1;
        }
        if matches!(n.kind, NodeKind::Lambda { .. }) {
            lam += 1;
        }
    }
    (ind, lam)
}

#[test]
fn config_stats_disabled_and_uncertified_paths() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let a = it.intern("a");

    let (f_main, r_main, p_main) =
        b.begin_function(it.intern("main"), &[ps(Some(a), f_int())], true, sp())?;
    b.set_entry(f_main);
    let (r_l, p_l) = b.create_region(
        RegionKind::Lambda,
        &[ps(Some(x), f_int()), ps(Some(a), f_int())],
    )?;
    let (_, sum) = b.emit_prim(r_l, PrimOp::Add, &[p_l[0], p_l[1]], f_int(), sp())?;
    b.set_region_results(r_l, &[sum])?;
    let (_, lam) = b.emit_lambda(r_main, r_l, 1, 1, &[p_main[0]], f_fn(), sp())?;
    let (_, c1) = b.emit_const(r_main, ConstVal::Int(Int::from(7i64)), f_int(), sp())?;
    let (_, out) = b.emit_apply(r_main, ApplyTarget::Indirect, &[lam, c1], &[f_int()], sp())?;
    b.set_region_results(r_main, &[out[0]])?;

    let mut m = b.finish();
    let disabled = ClosureDefuncConfig::disabled();
    assert!(!disabled.enabled);
    assert!(ClosureDefuncConfig::default().certify);

    let res_off = defunctionalize_known_closures(&mut m, &it, &disabled)?;
    assert!(!res_off.stats.changed());
    assert_eq!(res_off.stats.total_eliminated(), 0);
    assert!(res_off.cert.is_none());

    let mut uncert = ClosureDefuncConfig::release();
    uncert.certify = false;
    let res_on = defunctionalize_known_closures(&mut m, &it, &uncert)?;
    assert!(res_on.stats.changed());
    assert!(res_on.stats.total_eliminated() >= 1);
    assert!(res_on.cert.is_none() && res_on.audit.is_none());
    assert_eq!(count_indirect_and_lambdas(&m), (0, 0));

    // Invalid ZIR (orphan region) hits InvalidZir error path in mod.rs.
    let mut bad_b = ModuleBuilder::new();
    let (bf, br, bp) =
        bad_b.begin_function(it.intern("bad"), &[ps(Some(a), f_int())], true, sp())?;
    bad_b.set_entry(bf);
    let _ = bad_b.create_region(RegionKind::GammaBranch, &[])?;
    bad_b.set_region_results(br, &[bp[0]])?;
    let mut bad_m = bad_b.finish();
    assert!(
        defunctionalize_known_closures(&mut bad_m, &it, &ClosureDefuncConfig::release()).is_err()
    );
    Ok(())
}

#[test]
fn cryptosafe_nested_regions_and_self_recursive_helper_guards() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f = it.intern("f");
    let x = it.intern("x");
    let flag = it.intern("flag");

    let (f_ch, r_ch, p_ch) = b.begin_function(
        it.intern("crypto_helper"),
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
        false,
        sp(),
    )?;
    let (_, ch_out) = b.emit_apply(
        r_ch,
        ApplyTarget::Indirect,
        &[p_ch[0], p_ch[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_ch, &[ch_out[0]])?;

    let (f_rec, r_rec, p_rec) = b.begin_function(
        it.intern("rec_helper"),
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
        false,
        sp(),
    )?;
    let (_, rec_c) = b.emit_apply(
        r_rec,
        ApplyTarget::Direct(f_rec),
        &[p_rec[0], p_rec[1]],
        &[f_int()],
        sp(),
    )?;
    let (_, rec_i) = b.emit_apply(
        r_rec,
        ApplyTarget::Indirect,
        &[p_rec[0], rec_c[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_rec, &[rec_i[0]])?;

    let (f_un, r_un, p_un) = b.begin_function(
        it.intern("unused_helper"),
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
        false,
        sp(),
    )?;
    b.set_region_results(r_un, &[p_un[1]])?;

    let (f_cr, r_cr, p_cr) = b.begin_function(
        it.intern("crypto_entry"),
        &[ps(Some(flag), f_bool()), ps(Some(x), f_int())],
        true,
        sp(),
    )?;
    b.set_entry(f_cr);
    let (r_cl, p_cl) = b.create_region(RegionKind::Lambda, &[ps(Some(x), f_int())])?;
    b.set_region_results(r_cl, &[p_cl[0]])?;
    let (_, c_lam) = b.emit_lambda(r_cr, r_cl, 1, 1, &[], f_fn(), sp())?;
    let (r_b0, p_b0) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
    )?;
    let (_, cb0) = b.emit_apply(
        r_b0,
        ApplyTarget::Direct(f_ch),
        &[p_b0[0], p_b0[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_b0, &[cb0[0]])?;
    let (r_b1, p_b1) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
    )?;
    b.set_region_results(r_b1, &[p_b1[1]])?;
    let (_, cg) = b.emit_gamma(
        r_cr,
        p_cr[0],
        &[c_lam, p_cr[1]],
        &[r_b0, r_b1],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_cr, &[cg[0]])?;

    let (_, r_m, p_m) = b.begin_function(
        it.intern("regular_caller"),
        &[ps(Some(x), f_int())],
        true,
        sp(),
    )?;
    let (r_ml, p_ml) = b.create_region(RegionKind::Lambda, &[ps(Some(x), f_int())])?;
    b.set_region_results(r_ml, &[p_ml[0]])?;
    let (_, m_lam) = b.emit_lambda(r_m, r_ml, 1, 1, &[], f_fn(), sp())?;
    let (_, ro) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_rec),
        &[m_lam, p_m[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, uo) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_un),
        &[m_lam, ro[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_m, &[uo[0]])?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(f_cr);
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert!(!res.stats.changed());
    Ok(())
}

#[test]
fn forward_into_lambda_gamma_default_single_join_and_rejects() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (a, bv, x, f, sel) = (
        it.intern("a"),
        it.intern("b"),
        it.intern("x"),
        it.intern("f"),
        it.intern("sel"),
    );

    // Factory capturing direct RegionParam 0.
    let (f_fac, r_fac, p_fac) = b.begin_function(
        it.intern("make_direct_add"),
        &[ps(Some(a), f_int())],
        false,
        sp(),
    )?;
    let (r_fl, p_fl) = b.create_region(
        RegionKind::Lambda,
        &[ps(Some(x), f_int()), ps(Some(a), f_int())],
    )?;
    let (_, fl_sum) = b.emit_prim(r_fl, PrimOp::Add, &[p_fl[0], p_fl[1]], f_int(), sp())?;
    b.set_region_results(r_fl, &[fl_sum])?;
    let (_, fl_v) = b.emit_lambda(r_fac, r_fl, 1, 1, &[p_fac[0]], f_fn(), sp())?;
    b.set_region_results(r_fac, &[fl_v])?;

    let (f_main, r_main, p_main) = b.begin_function(
        it.intern("main"),
        &[
            ps(Some(sel), f_bool()),
            ps(Some(a), f_int()),
            ps(Some(bv), f_int()),
            ps(Some(f), f_fn()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(f_main);

    // 1. Closure forwarded into an inner Lambda AND into a Gamma with default_region.
    let (r_ol, p_ol) = b.create_region(
        RegionKind::Lambda,
        &[ps(Some(x), f_int()), ps(Some(a), f_int())],
    )?;
    let (_, ol_sum) = b.emit_prim(r_ol, PrimOp::Add, &[p_ol[0], p_ol[1]], f_int(), sp())?;
    b.set_region_results(r_ol, &[ol_sum])?;
    let (_, outer_c) = b.emit_lambda(r_main, r_ol, 1, 1, &[p_main[1]], f_fn(), sp())?;

    let (r_il, p_il) = b.create_region(
        RegionKind::Lambda,
        &[ps(Some(x), f_int()), ps(Some(f), f_fn())],
    )?;
    let (_, il_c) = b.emit_apply(
        r_il,
        ApplyTarget::Indirect,
        &[p_il[1], p_il[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_il, &[il_c[0]])?;
    let (_, inner_c) = b.emit_lambda(r_main, r_il, 1, 1, &[outer_c], f_fn(), sp())?;
    let (_, r1) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[inner_c, p_main[2]],
        &[f_int()],
        sp(),
    )?;

    let (r_g0, p_g0) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
    )?;
    let (_, g0_o) = b.emit_apply(
        r_g0,
        ApplyTarget::Indirect,
        &[p_g0[0], p_g0[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_g0, &[g0_o[0]])?;
    let (r_gd, p_gd) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(f), f_fn()), ps(Some(x), f_int())],
    )?;
    let (_, gd_o) = b.emit_apply(
        r_gd,
        ApplyTarget::Indirect,
        &[p_gd[0], p_gd[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_gd, &[gd_o[0]])?;
    let (_, r2) = b.emit_gamma(
        r_main,
        p_main[0],
        &[outer_c, r1[0]],
        &[r_g0, r_gd],
        &[f_int()],
        sp(),
    )?;

    // 2. Single-target Gamma join: both branches call make_direct_add with different captures.
    let (r_sj0, p_sj0) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(a), f_int()), ps(Some(bv), f_int())],
    )?;
    let (_, sj0_c) = b.emit_apply(
        r_sj0,
        ApplyTarget::Direct(f_fac),
        &[p_sj0[0]],
        &[f_fn()],
        sp(),
    )?;
    b.set_region_results(r_sj0, &[sj0_c[0]])?;
    let (r_sj1, p_sj1) = b.create_region(
        RegionKind::GammaBranch,
        &[ps(Some(a), f_int()), ps(Some(bv), f_int())],
    )?;
    let (_, sj1_c) = b.emit_apply(
        r_sj1,
        ApplyTarget::Direct(f_fac),
        &[p_sj1[1]],
        &[f_fn()],
        sp(),
    )?;
    b.set_region_results(r_sj1, &[sj1_c[0]])?;
    let (_, sj_g) = b.emit_gamma(
        r_main,
        p_main[0],
        &[p_main[1], p_main[2]],
        &[r_sj0, r_sj1],
        &[f_fn()],
        sp(),
    )?;
    let (_, r3) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[sj_g[0], r2[0]],
        &[f_int()],
        sp(),
    )?;

    // 2b. Rejected factory (captures local const, not a function param) + ParFork child region.
    let (_, r_badf, _) = b.begin_function(it.intern("bad_factory"), &[], false, sp())?;
    let (_, bc) = b.emit_const(r_badf, ConstVal::Int(Int::from(9i64)), f_int(), sp())?;
    let (r_bfl, p_bfl) = b.create_region(
        RegionKind::Lambda,
        &[ps(Some(x), f_int()), ps(Some(a), f_int())],
    )?;
    let (_, bfs) = b.emit_prim(r_bfl, PrimOp::Add, &[p_bfl[0], p_bfl[1]], f_int(), sp())?;
    b.set_region_results(r_bfl, &[bfs])?;
    let (_, bfv) = b.emit_lambda(r_badf, r_bfl, 1, 1, &[bc], f_fn(), sp())?;
    b.set_region_results(r_badf, &[bfv])?;

    let (r_pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pbc0) = b.emit_const(r_pb0, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(r_pb0, &[pbc0])?;
    let (r_pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pbc1) = b.emit_const(r_pb1, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(r_pb1, &[pbc1])?;
    let (pf_nid, _) = b.emit_node(
        r_main,
        NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: false,
            branches: IdSpan::EMPTY,
        },
        &[],
        &[f_bool()],
        sp(),
    )?;

    // 3. Rejected Gamma join (unknown param f -> live lambda kept).
    let (r_rj0, _) = b.create_region(RegionKind::GammaBranch, &[ps(Some(f), f_fn())])?;
    let (r_rl, p_rl) = b.create_region(RegionKind::Lambda, &[ps(Some(x), f_int())])?;
    b.set_region_results(r_rl, &[p_rl[0]])?;
    let (_, rl_v) = b.emit_lambda(r_rj0, r_rl, 1, 1, &[], f_fn(), sp())?;
    b.set_region_results(r_rj0, &[rl_v])?;
    let (r_rj1, p_rj1) = b.create_region(RegionKind::GammaBranch, &[ps(Some(f), f_fn())])?;
    b.set_region_results(r_rj1, &[p_rj1[0]])?;
    let (_, rj_g) = b.emit_gamma(
        r_main,
        p_main[0],
        &[p_main[3]],
        &[r_rj0, r_rj1],
        &[f_fn()],
        sp(),
    )?;
    let (_, r4) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[rj_g[0], r3[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_main, &[r4[0], inner_c])?;

    let mut m = b.finish();
    let pf_start = m.region_pool.len() as u32;
    m.region_pool.push(r_pb0);
    m.region_pool.push(r_pb1);
    if let Some(n) = m.nodes.get_mut(pf_nid)
        && let NodeKind::ParBool { branches, .. } = &mut n.kind
    {
        *branches = IdSpan::new(pf_start, 2);
    }
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert!(res.stats.changed());
    assert!(res.stats.direct_calls_devirtualized >= 4);
    assert!(res.audit.is_some());
    assert_eq!(count_indirect_and_lambdas(&m), (2, 5));
    Ok(())
}

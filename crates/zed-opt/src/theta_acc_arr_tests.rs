//! Unit tests for `theta_acc_refine`, `theta_arr_refine`, and `theta_iv_refine`
//! inductive array/accumulator interval refinement.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    Purity, RegionId, RegionKind, ValueId, ZirType, validate_module,
};

use super::refine_theta_iv_domains;
use super::theta_acc_refine::eval_extra_prim_interval;
use super::theta_arr_refine::{ArrElemIv, collect_subregions_preorder};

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
fn f_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_unk_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )));
    f
}

#[expect(
    clippy::too_many_arguments,
    reason = "Test helper emits a 2-branch min Gamma with explicit comparator and branch values"
)]
fn emit_min_gamma(
    b: &mut ModuleBuilder,
    reg: RegionId,
    op: PrimOp,
    lhs_cmp: ValueId,
    rhs_cmp: ValueId,
    true_val: ValueId,
    false_val: ValueId,
    use_params: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, cond) = b.emit_prim(reg, op, &[lhs_cmp, rhs_cmp], f_bool(), sp())?;
    let (false_r, true_r, fwd) = if use_params {
        let (fr, fp) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
        let (tr, tp) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
        b.set_region_results(fr, &[fp[0]])?;
        b.set_region_results(tr, &[tp[1]])?;
        (fr, tr, vec![false_val, true_val])
    } else {
        let (fr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(fr, &[false_val])?;
        b.set_region_results(tr, &[true_val])?;
        (fr, tr, vec![])
    };
    let (_, outs) = b.emit_gamma(reg, cond, &fwd, &[false_r, true_r], &[f_int()], sp())?;
    Ok(outs[0])
}

#[test]
fn additive_and_sub_accumulators_refine_with_array_len_bound() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (entry, pv) = b.create_region(RegionKind::Function, &[p(f_arr())])?;
    let _ = b.add_function(it.intern("acc_test"), entry, false, sp())?;
    let (_, n) = b.emit_prim(entry, PrimOp::ArrayLen, &[pv[0]], f_int(), sp())?;
    let (_, lim) = b.emit_const(entry, ConstVal::Int(Int::from(100)), dom_iv(100, 100), sp())?;
    let n_clamped = emit_min_gamma(&mut b, entry, PrimOp::Lt, n, lim, n, lim, false)?;
    let (_, z0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp())?;
    let (_, init_sub) =
        b.emit_const(entry, ConstVal::Int(Int::from(500)), dom_iv(500, 500), sp())?;
    let (_, delta) = b.emit_const(entry, ConstVal::Int(Int::from(3)), dom_iv(3, 3), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[p(f_int()), p(f_int()), p(f_int()), p(f_int()), p(f_int())],
    )?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, next_add_l) = b.emit_prim(tb, PrimOp::Add, &[tp[1], delta], f_int(), sp())?;
    let (_, next_add_r) = b.emit_prim(tb, PrimOp::Add, &[delta, tp[2]], f_int(), sp())?;
    let (_, next_sub) = b.emit_prim(tb, PrimOp::Sub, &[tp[3], delta], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[next_i, n_clamped], f_bool(), sp())?;
    b.set_region_results(tb, &[cond, next_i, next_add_l, next_add_r, next_sub, tp[4]])?;
    let (_, th) = b.emit_theta(
        entry,
        tb,
        &[z0, z0, z0, init_sub, z0],
        &[f_int(), f_int(), f_int(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(entry, &[th[1]])?;
    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(
        rep.facts_refined >= 6,
        "expected refined accumulators: {rep:?}"
    );
    for &v in &[th[1], th[2], th[3], th[4]] {
        assert!(
            m.edge_fact(v)
                .and_then(|f| f.domain.as_ref())
                .and_then(|d| d.interval.as_ref())
                .is_some(),
            "expected interval on {v:?}"
        );
    }
    assert!(eval_extra_prim_interval(PrimOp::ArrayLen, &[], &[]).is_some());
    assert!(eval_extra_prim_interval(PrimOp::Add, &[], &[]).is_none());
    Ok(())
}

#[test]
fn inductive_array_slots_min_clamped_acc_and_record_gamma_forwarding() -> Res {
    let mut it = Interner::new();
    let f_row = it.intern("row");
    let f_val = it.intern("val");
    let a_oob = it.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let (entry, pv) = b.create_region(RegionKind::Function, &[p(dom_iv(1, 20))])?;
    let _ = b.add_function(it.intern("dp_inductive"), entry, false, sp())?;
    let n = pv[0];
    let (_, z0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp())?;
    let (_, k_row) = b.emit_const(
        entry,
        ConstVal::Atom(f_row),
        EdgeFact::typed(ZirType::Atom(Some(f_row))),
        sp(),
    )?;
    let (_, k_val) = b.emit_const(
        entry,
        ConstVal::Atom(f_val),
        EdgeFact::typed(ZirType::Atom(Some(f_val))),
        sp(),
    )?;
    let (_, empty_arr) = b.emit_prim(entry, PrimOp::ArrayMake, &[], f_unk_arr(), sp())?;
    // Build init_row via Theta with direct ArrayPush.
    let (tb0, tp0) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_arr())])?;
    let (_, r0_next) = b.emit_prim(tb0, PrimOp::ArrayPush, &[tp0[1], tp0[0]], f_arr(), sp())?;
    let (_, j0_next) = b.emit_prim(tb0, PrimOp::Add, &[tp0[0], c1], f_int(), sp())?;
    let (_, cond0) = b.emit_prim(tb0, PrimOp::Le, &[j0_next, n], f_bool(), sp())?;
    b.set_region_results(tb0, &[cond0, j0_next, r0_next])?;
    let (_, th0) = b.emit_theta(entry, tb0, &[z0, empty_arr], &[f_int(), f_arr()], sp())?;
    // Wrap in Gamma returning RecordMake(.row, ..., .val, ...) and extract via RecordGet.
    let rec_fact = EdgeFact::typed(ZirType::Record(vec![
        (f_row, ZirType::Array(Box::new(ZirType::Int))),
        (f_val, ZirType::Int),
    ]));
    let (_, g_cond) = b.emit_prim(entry, PrimOp::Lt, &[z0, n], f_bool(), sp())?;
    let (g_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rf_rec) = b.emit_prim(
        g_f,
        PrimOp::RecordMake,
        &[k_row, empty_arr, k_val, z0],
        rec_fact.clone(),
        sp(),
    )?;
    b.set_region_results(g_f, &[rf_rec])?;
    let (g_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rt_rec) = b.emit_prim(
        g_t,
        PrimOp::RecordMake,
        &[k_row, th0[1], k_val, c1],
        rec_fact.clone(),
        sp(),
    )?;
    b.set_region_results(g_t, &[rt_rec])?;
    let (_, g_rec) = b.emit_gamma(entry, g_cond, &[], &[g_f, g_t], &[rec_fact], sp())?;
    let (_, init_row) = b.emit_prim(entry, PrimOp::RecordGet(f_row), &[g_rec[0]], f_arr(), sp())?;
    let (_, init_val) = b.emit_prim(entry, PrimOp::RecordGet(f_val), &[g_rec[0]], f_int(), sp())?;

    // Outer Theta carrying inductive `row` slot updated by inner DP Theta with min-clamped `left`.
    let (tb_out, op) =
        b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_arr()), p(f_arr())])?;
    let (_, seed_v) = b.emit_prim(tb_out, PrimOp::Add, &[op[0], init_val], f_int(), sp())?;
    let (_, seed_arr) = b.emit_prim(tb_out, PrimOp::ArrayMake, &[seed_v], f_arr(), sp())?;

    let (tb_in, ip) =
        b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_int()), p(f_arr())])?;
    let (eh_body, ebp) = b.create_region(RegionKind::ElseBody, &[p(f_arr()), p(f_int())])?;
    let mut fallible_int = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(a_oob)),
    ]));
    fallible_int.purity = Purity::Impure;
    let (_, got) = b.emit_prim(
        eh_body,
        PrimOp::ArrayGet,
        &[ebp[0], ebp[1]],
        fallible_int,
        sp(),
    )?;
    b.set_region_results(eh_body, &[got])?;
    let h_ps = [p(EdgeFact::unknown()), p(f_arr()), p(f_int())];
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(eh_arm, &[z0])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &h_ps)?;
    b.set_region_results(eh_def, &[c1])?;
    let (_, diag_o) = b.emit_else_handle(
        tb_in,
        eh_body,
        &[ElseArm {
            atom: a_oob,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[op[1], ip[0]],
        &[f_int()],
        sp(),
    )?;
    let diag = diag_o[0];

    // Duplicate `Add` + reversed `Gt` min + nested `Gamma` min to exercise `same_pure_expr`.
    let (_, up1_a) = b.emit_prim(tb_in, PrimOp::Add, &[diag, c1], f_int(), sp())?;
    let (_, up1_b) = b.emit_prim(tb_in, PrimOp::Add, &[diag, c1], f_int(), sp())?;
    let (_, left1_a) = b.emit_prim(tb_in, PrimOp::Add, &[ip[1], c1], f_int(), sp())?;
    let (_, left1_b) = b.emit_prim(tb_in, PrimOp::Add, &[ip[1], c1], f_int(), sp())?;
    let m1 = emit_min_gamma(
        &mut b,
        tb_in,
        PrimOp::Lt,
        up1_a,
        left1_a,
        up1_b,
        left1_b,
        false,
    )?;
    let m1_dup = emit_min_gamma(
        &mut b,
        tb_in,
        PrimOp::Lt,
        up1_a,
        left1_a,
        up1_b,
        left1_b,
        false,
    )?;
    let v = emit_min_gamma(&mut b, tb_in, PrimOp::Gt, diag, m1_dup, m1, diag, true)?;
    let (_, iout_next) = b.emit_prim(tb_in, PrimOp::ArrayPush, &[ip[2], v], f_arr(), sp())?;
    let (_, ij_next) = b.emit_prim(tb_in, PrimOp::Add, &[ip[0], c1], f_int(), sp())?;
    let (_, icond) = b.emit_prim(tb_in, PrimOp::Lt, &[ij_next, n], f_bool(), sp())?;
    b.set_region_results(tb_in, &[icond, ij_next, v, iout_next])?;
    let (_, th_in) = b.emit_theta(
        tb_out,
        tb_in,
        &[z0, seed_v, seed_arr],
        &[f_int(), f_int(), f_arr()],
        sp(),
    )?;

    let (_, oi_next) = b.emit_prim(tb_out, PrimOp::Add, &[op[0], c1], f_int(), sp())?;
    let (_, ocond) = b.emit_prim(tb_out, PrimOp::Lt, &[oi_next, n], f_bool(), sp())?;
    b.set_region_results(tb_out, &[ocond, oi_next, th_in[2], op[2]])?;
    let (_, th_out) = b.emit_theta(
        entry,
        tb_out,
        &[z0, init_row, init_row],
        &[f_int(), f_arr(), f_arr()],
        sp(),
    )?;
    b.set_region_results(entry, &[th_out[0]])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(
        rep.facts_refined >= 10,
        "expected inductive DP refinement: {rep:?}"
    );
    assert!(
        m.edge_fact(th_in[1])
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
            .is_some(),
        "expected min-clamped left accumulator to refine"
    );

    assert!(ArrElemIv::Empty.is_nonneg());
    assert!(ArrElemIv::Bounded(0, 5).is_nonneg());
    assert!(!ArrElemIv::Bounded(-1, 5).is_nonneg());
    assert_eq!(
        ArrElemIv::Empty.join(ArrElemIv::Bounded(1, 3)),
        ArrElemIv::Bounded(1, 3)
    );
    assert_eq!(
        ArrElemIv::Bounded(1, 3).join(ArrElemIv::Empty),
        ArrElemIv::Bounded(1, 3)
    );
    assert_eq!(
        ArrElemIv::Bounded(2, 5).join(ArrElemIv::Bounded(-1, 4)),
        ArrElemIv::Bounded(-1, 5)
    );
    let mut crypto = vec![false; m.regions.len()];
    crypto[tb_in.index()] = true;
    let sub = collect_subregions_preorder(&m, entry, &crypto);
    assert!(sub.contains(&entry));
    assert!(!sub.contains(&tb_in));
    Ok(())
}

#[test]
fn edge_cases_and_gamma_array_join_coverage() -> Res {
    let mut it = Interner::new();
    let f_a = it.intern("a");
    let f_missing = it.intern("missing");
    let mut b = ModuleBuilder::new();
    let (entry, pv) = b.create_region(
        RegionKind::Function,
        &[p(dom_iv(1, 10)), p(f_int()), p(f_arr())],
    )?;
    let _ = b.add_function(it.intern("edge_cases"), entry, false, sp())?;
    let n = pv[0];
    let unb = pv[1];
    let ext_arr = pv[2];
    let (_, z0) = b.emit_const(entry, ConstVal::Int(Int::from(0)), dom_iv(0, 0), sp())?;
    let (_, c1) = b.emit_const(entry, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp())?;
    let (_, c1_dup) = b.emit_const(entry, ConstVal::Int(Int::from(1)), dom_iv(1, 1), sp())?;
    let (_, neg1) = b.emit_const(entry, ConstVal::Int(Int::from(-1)), dom_iv(-1, -1), sp())?;
    let (_, empty) = b.emit_prim(entry, PrimOp::ArrayMake, &[], f_unk_arr(), sp())?;
    let (_, one_arr) = b.emit_prim(entry, PrimOp::ArrayMake, &[c1], f_arr(), sp())?;
    let (_, unb_arr) = b.emit_prim(entry, PrimOp::ArrayMake, &[unb], f_arr(), sp())?;

    // Gamma returning Array(Int) directly to exercise join_arr_branch_outputs (both bounded & unbounded).
    let (_, gcond) = b.emit_prim(entry, PrimOp::Lt, &[z0, n], f_bool(), sp())?;
    let (ga0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga0, &[empty, ext_arr])?;
    let (ga1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ga1, &[one_arr, one_arr])?;
    let (_, ga_out) = b.emit_gamma(entry, gcond, &[], &[ga0, ga1], &[f_arr(), f_arr()], sp())?;

    // Pure Int ArrayGet on bounded & unbounded arrays, plus Bool ArrayGet (non-int).
    let (_, got_ok) = b.emit_prim(entry, PrimOp::ArrayGet, &[ga_out[0], z0], f_int(), sp())?;
    let (_, _got_unb) = b.emit_prim(entry, PrimOp::ArrayGet, &[ext_arr, z0], f_int(), sp())?;
    let (_, _got_bool) = b.emit_prim(entry, PrimOp::ArrayGet, &[unb_arr, z0], f_bool(), sp())?;

    // RecordGet missing field & non-RecordMake source.
    let (_, k_a) = b.emit_const(
        entry,
        ConstVal::Atom(f_a),
        EdgeFact::typed(ZirType::Atom(Some(f_a))),
        sp(),
    )?;
    let rec_fact = EdgeFact::typed(ZirType::Record(vec![(f_a, ZirType::Int)]));
    let (_, rec) = b.emit_prim(entry, PrimOp::RecordMake, &[k_a, c1], rec_fact, sp())?;
    let (_, _miss_i) = b.emit_prim(entry, PrimOp::RecordGet(f_missing), &[rec], f_int(), sp())?;
    let (_, _miss_a) = b.emit_prim(entry, PrimOp::RecordGet(f_missing), &[rec], f_arr(), sp())?;
    let (_, _nonrec_i) = b.emit_prim(entry, PrimOp::RecordGet(f_a), &[unb], f_int(), sp())?;
    let (_, _nonrec_a) = b.emit_prim(entry, PrimOp::RecordGet(f_a), &[ga_out[0]], f_arr(), sp())?;

    // Theta exercising:
    // - slot 1: min(c1 + tp[1], c1_dup + tp[1]) -> reversed Add + (Some, Some) + Const same_pure_expr
    // - slot 2: min(tp[2] + 1, Gamma(gcond, [tp[2], c1])) -> Gamma nonneg true
    // - slot 3: min(tp[3] + 1, Gamma(gcond, [neg1, c1])) -> Gamma nonneg false
    // - slot 4: min(c1, c1_dup) -> (None, None) + non-int-cmp Gamma + non-node next
    // - slot 5: negative init (-1) rejected by min_clamped_acc_bounds
    // - slot 6: unbounded init (`unb`) skipped in refine_theta_accumulators
    // - slot 7: array slot pushing `unb` (fails inductive nonneg check)
    let mut tps = vec![p(f_int()); 11];
    tps.extend([p(f_arr()), p(f_arr())]);
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &tps)?;
    let (_, p1_a) = b.emit_prim(tb, PrimOp::Add, &[c1, tp[1]], f_int(), sp())?;
    let (_, p1_b) = b.emit_prim(tb, PrimOp::Add, &[c1_dup, tp[1]], f_int(), sp())?;
    let m_both = emit_min_gamma(&mut b, tb, PrimOp::Le, p1_a, p1_b, p1_a, p1_b, false)?;

    let (gf2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gf2, &[tp[2]])?;
    let (gt2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gt2, &[c1])?;
    let (_, g_nonneg_ok) = b.emit_gamma(tb, gcond, &[], &[gf2, gt2], &[f_int()], sp())?;
    let (_, p2_1) = b.emit_prim(tb, PrimOp::Add, &[tp[2], c1], f_int(), sp())?;
    let m_g_ok = emit_min_gamma(
        &mut b,
        tb,
        PrimOp::Lt,
        p2_1,
        g_nonneg_ok[0],
        p2_1,
        g_nonneg_ok[0],
        false,
    )?;

    let (gf3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gf3, &[neg1])?;
    let (gt3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gt3, &[c1])?;
    let (_, g_nonneg_bad) = b.emit_gamma(tb, gcond, &[], &[gf3, gt3], &[f_int()], sp())?;
    let (_, p3_1) = b.emit_prim(tb, PrimOp::Add, &[tp[3], c1], f_int(), sp())?;
    let m_g_bad = emit_min_gamma(
        &mut b,
        tb,
        PrimOp::Lt,
        p3_1,
        g_nonneg_bad[0],
        p3_1,
        g_nonneg_bad[0],
        false,
    )?;

    let (gf4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, inner_add) = b.emit_prim(gf4, PrimOp::Add, &[tp[4], c1], f_int(), sp())?;
    b.set_region_results(gf4, &[inner_add])?;
    let (gt4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gt4, &[unb])?;
    let (_, g_with_node) = b.emit_gamma(tb, gcond, &[], &[gf4, gt4], &[f_int()], sp())?;

    let m_none = emit_min_gamma(&mut b, tb, PrimOp::Lt, c1, c1_dup, c1, c1_dup, false)?;

    let (_, not_gcond) = b.emit_prim(tb, PrimOp::Not, &[gcond], f_bool(), sp())?;
    let (gf7, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gf7, &[c1])?;
    let (gt7, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gt7, &[c1_dup])?;
    let (_, g_not_sel) = b.emit_gamma(tb, not_gcond, &[], &[gf7, gt7], &[f_int()], sp())?;

    let m_mismatch = emit_min_gamma(&mut b, tb, PrimOp::Lt, c1, p1_a, p1_a, unb, false)?;
    let (_, neg_next) = b.emit_prim(tb, PrimOp::Add, &[c1, c1_dup], f_int(), sp())?;
    let (_, bad_arr) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[11], unb], f_arr(), sp())?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[next_i, n], f_bool(), sp())?;
    b.set_region_results(
        tb,
        &[
            cond,
            next_i,
            m_both,
            m_g_ok,
            m_g_bad,
            g_with_node[0],
            m_none,
            unb,
            g_not_sel[0],
            m_mismatch,
            neg_next,
            got_ok,
            bad_arr,
            ext_arr,
        ],
    )?;
    let (_, th) = b.emit_theta(
        entry,
        tb,
        &[
            z0, z0, z0, z0, z0, z0, z0, z0, z0, neg1, unb, ga_out[0], ga_out[0],
        ],
        &[
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_int(),
            f_arr(),
            f_arr(),
        ],
        sp(),
    )?;
    b.set_region_results(entry, &[th[1]])?;

    let mut m = b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 3, "got {rep:?}");
    Ok(())
}

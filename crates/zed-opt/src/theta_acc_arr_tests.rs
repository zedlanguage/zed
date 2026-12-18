//! Unit tests for `theta_acc_refine`, `theta_arr_refine`, and `theta_iv_refine`
//! inductive array, collection-length, and accumulator interval refinement.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    Purity, RegionId, RegionKind, ValueId, ZirType, validate_module,
};

use super::refine_theta_iv_domains;
use super::theta_arr_refine::ArrElemIv;
use crate::wave_o8_util::domain_i128_bounds_of;

type Res<T = ()> = Result<T, Box<dyn Error>>;
fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fbs() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn fa() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn fua() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown)))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn dom_iv(lo: i64, hi: i64) -> EdgeFact {
    fi().with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

struct T {
    it: Interner,
    b: ModuleBuilder,
}

impl T {
    fn new() -> Self {
        Self {
            it: Interner::new(),
            b: ModuleBuilder::new(),
        }
    }
    fn fun(&mut self, name: &str, fs: &[EdgeFact]) -> Res<(RegionId, Vec<ValueId>)> {
        let (r, pv) = self.reg(RegionKind::Function, fs)?;
        let _ = self.b.add_function(self.it.intern(name), r, false, sp())?;
        Ok((r, pv))
    }
    fn reg(&mut self, k: RegionKind, fs: &[EdgeFact]) -> Res<(RegionId, Vec<ValueId>)> {
        let ps: Vec<_> = fs.iter().cloned().map(p).collect();
        Ok(self.b.create_region(k, &ps)?)
    }
    fn ic(&mut self, r: RegionId, k: i64) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(r, ConstVal::Int(Int::from(k)), dom_iv(k, k), sp())?
            .1)
    }
    fn ac(&mut self, r: RegionId, s: SymId) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(
                r,
                ConstVal::Atom(s),
                EdgeFact::typed(ZirType::Atom(Some(s))),
                sp(),
            )?
            .1)
    }
    fn op(&mut self, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> Res<ValueId> {
        Ok(self.b.emit_prim(r, op, ins, f, sp())?.1)
    }
    fn gam(
        &mut self,
        r: RegionId,
        s: ValueId,
        fwd: &[ValueId],
        brs: &[RegionId],
        fs: &[EdgeFact],
    ) -> Res<Vec<ValueId>> {
        Ok(self.b.emit_gamma(r, s, fwd, brs, fs, sp())?.1)
    }
    fn th(
        &mut self,
        r: RegionId,
        tb: RegionId,
        ins: &[ValueId],
        fs: &[EdgeFact],
    ) -> Res<Vec<ValueId>> {
        Ok(self.b.emit_theta(r, tb, ins, fs, sp())?.1)
    }
    fn ret(&mut self, r: RegionId, vs: &[ValueId]) -> Res {
        Ok(self.b.set_region_results(r, vs)?)
    }
    fn min_g(
        &mut self,
        r: RegionId,
        op: PrimOp,
        (lc, rc): (ValueId, ValueId),
        (tv, fv): (ValueId, ValueId),
        params: bool,
    ) -> Res<ValueId> {
        let cond = self.op(r, op, &[lc, rc], fb())?;
        let (fr, tr, fwd) = if params {
            let (fr, fp) = self.reg(RegionKind::GammaBranch, &[fi(), fi()])?;
            let (tr, tp) = self.reg(RegionKind::GammaBranch, &[fi(), fi()])?;
            self.ret(fr, &[fp[0]])?;
            self.ret(tr, &[tp[1]])?;
            (fr, tr, vec![fv, tv])
        } else {
            let (fr, _) = self.reg(RegionKind::GammaBranch, &[])?;
            let (tr, _) = self.reg(RegionKind::GammaBranch, &[])?;
            self.ret(fr, &[fv])?;
            self.ret(tr, &[tv])?;
            (fr, tr, vec![])
        };
        Ok(self.gam(r, cond, &fwd, &[fr, tr], &[fi()])?[0])
    }
}

#[test]
fn additive_branched_and_invariant_accumulators_refine() -> Res {
    let mut t = T::new();
    let (entry, pv) = t.fun("acc_test", &[fa(), fb()])?;
    let n = t.op(entry, PrimOp::ArrayLen, &[pv[0]], fi())?;
    let lim = t.ic(entry, 100)?;
    let n_cl = t.min_g(entry, PrimOp::Lt, (n, lim), (n, lim), false)?;
    let (z0, isub, d3, c1, mask) = (
        t.ic(entry, 0)?,
        t.ic(entry, 500)?,
        t.ic(entry, 3)?,
        t.ic(entry, 1)?,
        t.ic(entry, 65535)?,
    );
    let (tb, tp) = t.reg(
        RegionKind::ThetaBody,
        &[fi(), fi(), fi(), fi(), fi(), fi(), fi()],
    )?;
    let next_i = t.op(tb, PrimOp::Add, &[tp[0], c1], fi())?;
    let add_l = t.op(tb, PrimOp::Add, &[tp[1], d3], fi())?;
    let add_r = t.op(tb, PrimOp::Add, &[d3, tp[2]], fi())?;
    let sub_v = t.op(tb, PrimOp::Sub, &[tp[3], d3], fi())?;
    let (gf, gfp) = t.reg(RegionKind::GammaBranch, &[fi()])?;
    let gf_s = t.op(gf, PrimOp::Sub, &[gfp[0], c1], fi())?;
    t.ret(gf, &[gf_s])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[fi()])?;
    let gt_a = t.op(gt, PrimOp::Add, &[gtp[0], d3], fi())?;
    t.ret(gt, &[gt_a])?;
    let g_acc = t.gam(tb, pv[1], &[tp[4]], &[gf, gt], &[fi()])?[0];
    let h_mul = t.op(tb, PrimOp::Mul, &[tp[5], d3], fi())?;
    let h_add = t.op(tb, PrimOp::Add, &[h_mul, c1], fi())?;
    let h_msk = t.op(tb, PrimOp::BitAnd, &[h_add, mask], fi())?;
    let cond = t.op(tb, PrimOp::Lt, &[next_i, n_cl], fb())?;
    t.ret(
        tb,
        &[cond, next_i, add_l, add_r, sub_v, g_acc, h_msk, tp[6]],
    )?;
    let th = t.th(
        entry,
        tb,
        &[z0, z0, z0, isub, z0, z0, z0],
        &[fi(), fi(), fi(), fi(), fi(), fi(), fi()],
    )?;
    t.ret(entry, &[th[5]])?;
    let mut m = t.b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 10, "got {rep:?}");
    for &v in &[th[1], th[2], th[3], th[4], th[5], th[6]] {
        assert!(
            domain_i128_bounds_of(&m, v).is_some(),
            "expected interval on {v:?}"
        );
    }
    assert_eq!(domain_i128_bounds_of(&m, th[5]), Some((0, 65535)));
    Ok(())
}

#[test]
fn local_collection_lengths_tuple_projection_and_preserving_loops() -> Res {
    let mut t = T::new();
    let a_oob = t.it.intern("outOfBounds");
    let (entry, pv) = t.fun("coll_lens", &[fb()])?;
    let (z0, c1, c2, c4, c8) = (
        t.ic(entry, 0)?,
        t.ic(entry, 1)?,
        t.ic(entry, 2)?,
        t.ic(entry, 4)?,
        t.ic(entry, 8)?,
    );
    let a_lit = t.op(entry, PrimOp::ArrayMake, &[c1, c2], fa())?;
    let a_cat = t.op(entry, PrimOp::ArrayConcat, &[a_lit, a_lit], fa())?;
    let a_sl = t.op(entry, PrimOp::ArraySlice, &[a_cat, c1, c4], fa())?;
    let b_lit = t.op(entry, PrimOp::BytesMake, &[c1, c2, c4], fbs())?;
    let b_cat = t.op(entry, PrimOp::BytesConcat, &[b_lit, b_lit], fbs())?;
    let b_sl = t.op(entry, PrimOp::BytesSlice, &[b_cat, c1, c4], fbs())?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Bytes,
    ]));
    let tup = t.op(entry, PrimOp::TupleMake, &[a_sl, b_sl], tup_f)?;
    let p_arr = t.op(entry, PrimOp::TupleGet(0), &[tup], fa())?;
    let p_bs = t.op(entry, PrimOp::TupleGet(1), &[tup], fbs())?;
    let b_len = t.op(entry, PrimOp::BytesLen, &[p_bs], fi())?;
    let empty = t.op(entry, PrimOp::ArrayMake, &[], fua())?;
    let (tb_b, bp) = t.reg(RegionKind::ThetaBody, &[fi(), fa()])?;
    let b_push = t.op(tb_b, PrimOp::ArrayPush, &[bp[1], bp[0]], fa())?;
    let bi_nx = t.op(tb_b, PrimOp::Add, &[bp[0], c1], fi())?;
    let b_cnd = t.op(tb_b, PrimOp::Lt, &[bi_nx, c8], fb())?;
    t.ret(tb_b, &[b_cnd, bi_nx, b_push])?;
    let built = t.th(entry, tb_b, &[z0, empty], &[fi(), fa()])?;
    let (tb_s, spv) = t.reg(RegionKind::ThetaBody, &[fi(), fa()])?;
    let (eb, ebp) = t.reg(RegionKind::ElseBody, &[fa(), fi(), fi()])?;
    let set_v = t.op(eb, PrimOp::ArraySet, &[ebp[0], ebp[1], ebp[2]], fa())?;
    t.ret(eb, &[set_v])?;
    let h_fs = [EdgeFact::unknown(), fa(), fi(), fi()];
    let (ea, eap) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    t.ret(ea, &[eap[1]])?;
    let (ed, edp) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    t.ret(ed, &[edp[1]])?;
    let arms = [ElseArm {
        atom: a_oob,
        handler: ea,
    }];
    let (_, eh_a) = t.b.emit_else_handle(
        tb_s,
        eb,
        &arms,
        Some(ed),
        &[spv[1], spv[0], c4],
        &[fa()],
        sp(),
    )?;
    let (gf, gfp) = t.reg(RegionKind::GammaBranch, &[fa(), fa()])?;
    t.ret(gf, &[gfp[0]])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[fa(), fa()])?;
    t.ret(gt, &[gtp[1]])?;
    let g_arr = t.gam(tb_s, pv[0], &[spv[1], eh_a[0]], &[gf, gt], &[fa()])?[0];
    let si_nx = t.op(tb_s, PrimOp::Add, &[spv[0], c1], fi())?;
    let s_cnd = t.op(tb_s, PrimOp::Lt, &[si_nx, c8], fb())?;
    t.ret(tb_s, &[s_cnd, si_nx, g_arr])?;
    let upd = t.th(entry, tb_s, &[z0, built[1]], &[fi(), fa()])?;
    let p_len = t.op(entry, PrimOp::ArrayLen, &[p_arr], fi())?;
    let u_len = t.op(entry, PrimOp::ArrayLen, &[upd[1]], fi())?;
    let u_el = t.op(entry, PrimOp::ArrayGet, &[upd[1], z0], fi())?;
    let o1 = t.op(entry, PrimOp::Add, &[u_len, b_len], fi())?;
    let o2 = t.op(entry, PrimOp::Add, &[o1, p_len], fi())?;
    let o3 = t.op(entry, PrimOp::Add, &[o2, u_el], fi())?;
    t.ret(entry, &[o3])?;
    let mut m = t.b.finish();
    validate_module(&m)?;
    let _ = refine_theta_iv_domains(&mut m)?;
    assert_eq!(domain_i128_bounds_of(&m, p_len), Some((3, 3)));
    assert_eq!(domain_i128_bounds_of(&m, b_len), Some((3, 3)));
    assert_eq!(domain_i128_bounds_of(&m, u_len), Some((8, 8)));
    assert_eq!(domain_i128_bounds_of(&m, u_el), Some((0, 7)));
    Ok(())
}

#[test]
fn inductive_array_slots_min_clamped_acc_and_record_gamma_forwarding() -> Res {
    let mut t = T::new();
    let (f_row, f_val, a_oob) = (
        t.it.intern("row"),
        t.it.intern("val"),
        t.it.intern("outOfBounds"),
    );
    let (entry, pv) = t.fun("dp_inductive", &[dom_iv(1, 20)])?;
    let (n, z0, c1) = (pv[0], t.ic(entry, 0)?, t.ic(entry, 1)?);
    let (k_row, k_val) = (t.ac(entry, f_row)?, t.ac(entry, f_val)?);
    let empty_arr = t.op(entry, PrimOp::ArrayMake, &[], fua())?;
    let (tb0, tp0) = t.reg(RegionKind::ThetaBody, &[fi(), fa()])?;
    let r0_nx = t.op(tb0, PrimOp::ArrayPush, &[tp0[1], tp0[0]], fa())?;
    let j0_nx = t.op(tb0, PrimOp::Add, &[tp0[0], c1], fi())?;
    let cnd0 = t.op(tb0, PrimOp::Le, &[j0_nx, n], fb())?;
    t.ret(tb0, &[cnd0, j0_nx, r0_nx])?;
    let th0 = t.th(entry, tb0, &[z0, empty_arr], &[fi(), fa()])?;
    let rec_f = EdgeFact::typed(ZirType::Record(vec![
        (f_row, ZirType::Array(Box::new(ZirType::Int))),
        (f_val, ZirType::Int),
    ]));
    let g_cnd = t.op(entry, PrimOp::Lt, &[z0, n], fb())?;
    let (g_f, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let rf_r = t.op(
        g_f,
        PrimOp::RecordMake,
        &[k_row, empty_arr, k_val, z0],
        rec_f.clone(),
    )?;
    t.ret(g_f, &[rf_r])?;
    let (g_t, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let rt_r = t.op(
        g_t,
        PrimOp::RecordMake,
        &[k_row, th0[1], k_val, c1],
        rec_f.clone(),
    )?;
    t.ret(g_t, &[rt_r])?;
    let g_rec = t.gam(entry, g_cnd, &[], &[g_f, g_t], &[rec_f])?[0];
    let init_row = t.op(entry, PrimOp::RecordGet(f_row), &[g_rec], fa())?;
    let init_val = t.op(entry, PrimOp::RecordGet(f_val), &[g_rec], fi())?;
    let (tb_out, op) = t.reg(RegionKind::ThetaBody, &[fi(), fa(), fa()])?;
    let seed_v = t.op(tb_out, PrimOp::Add, &[op[0], init_val], fi())?;
    let seed_arr = t.op(tb_out, PrimOp::ArrayMake, &[seed_v], fa())?;
    let (tb_in, ip) = t.reg(RegionKind::ThetaBody, &[fi(), fi(), fa()])?;
    let (eh_b, ebp) = t.reg(RegionKind::ElseBody, &[fa(), fi()])?;
    let fal_i = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(a_oob)),
    ]))
    .with_purity(Purity::Impure);
    let got = t.op(eh_b, PrimOp::ArrayGet, &[ebp[0], ebp[1]], fal_i)?;
    t.ret(eh_b, &[got])?;
    let h_fs = [EdgeFact::unknown(), fa(), fi()];
    let (eh_a, _) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    t.ret(eh_a, &[z0])?;
    let (eh_d, _) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    t.ret(eh_d, &[c1])?;
    let arms = [ElseArm {
        atom: a_oob,
        handler: eh_a,
    }];
    let diag =
        t.b.emit_else_handle(
            tb_in,
            eh_b,
            &arms,
            Some(eh_d),
            &[op[1], ip[0]],
            &[fi()],
            sp(),
        )?
        .1[0];
    let up_a = t.op(tb_in, PrimOp::Add, &[diag, c1], fi())?;
    let up_b = t.op(tb_in, PrimOp::Add, &[diag, c1], fi())?;
    let lf_a = t.op(tb_in, PrimOp::Add, &[ip[1], c1], fi())?;
    let lf_b = t.op(tb_in, PrimOp::Add, &[ip[1], c1], fi())?;
    let m1 = t.min_g(tb_in, PrimOp::Lt, (up_a, lf_a), (up_b, lf_b), false)?;
    let m1_d = t.min_g(tb_in, PrimOp::Lt, (up_a, lf_a), (up_b, lf_b), false)?;
    let v = t.min_g(tb_in, PrimOp::Gt, (diag, m1_d), (m1, diag), true)?;
    let io_nx = t.op(tb_in, PrimOp::ArrayPush, &[ip[2], v], fa())?;
    let ij_nx = t.op(tb_in, PrimOp::Add, &[ip[0], c1], fi())?;
    let icnd = t.op(tb_in, PrimOp::Lt, &[ij_nx, n], fb())?;
    t.ret(tb_in, &[icnd, ij_nx, v, io_nx])?;
    let th_in = t.th(tb_out, tb_in, &[z0, seed_v, seed_arr], &[fi(), fi(), fa()])?;
    let oi_nx = t.op(tb_out, PrimOp::Add, &[op[0], c1], fi())?;
    let ocnd = t.op(tb_out, PrimOp::Lt, &[oi_nx, n], fb())?;
    t.ret(tb_out, &[ocnd, oi_nx, th_in[2], op[2]])?;
    let th_out = t.th(
        entry,
        tb_out,
        &[z0, init_row, init_row],
        &[fi(), fa(), fa()],
    )?;
    t.ret(entry, &[th_out[0]])?;
    let mut m = t.b.finish();
    validate_module(&m)?;
    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 10 && domain_i128_bounds_of(&m, th_in[1]).is_some());
    assert!(ArrElemIv::Empty.is_nonneg() && !ArrElemIv::Bounded(-1, 5).is_nonneg());
    assert_eq!(
        ArrElemIv::Empty.join(ArrElemIv::Bounded(1, 3)),
        ArrElemIv::Bounded(1, 3)
    );
    assert_eq!(
        ArrElemIv::Bounded(2, 5).join(ArrElemIv::Bounded(-1, 4)),
        ArrElemIv::Bounded(-1, 5)
    );
    Ok(())
}

#[test]
fn edge_cases_and_gamma_array_join_coverage() -> Res {
    use super::theta_acc_refine as acc;
    use RegionKind::{GammaBranch as GB, ThetaBody as TB};
    let mut t = T::new();
    let (f_a, f_mis) = (t.it.intern("a"), t.it.intern("missing"));
    let (entry, pv) = t.fun("edge_cases", &[dom_iv(1, 10), fi(), fa()])?;
    let (n, unb, ext_a) = (pv[0], pv[1], pv[2]);
    let (z0, c1, c1d, neg1) = (
        t.ic(entry, 0)?,
        t.ic(entry, 1)?,
        t.ic(entry, 1)?,
        t.ic(entry, -1)?,
    );
    let empty = t.op(entry, PrimOp::ArrayMake, &[], fua())?;
    let one_a = t.op(entry, PrimOp::ArrayMake, &[c1], fa())?;
    let unb_a = t.op(entry, PrimOp::ArrayMake, &[unb], fa())?;
    let gcond = t.op(entry, PrimOp::Lt, &[z0, n], fb())?;
    let (ga0, _) = t.reg(GB, &[])?;
    t.ret(ga0, &[empty, ext_a])?;
    let (ga1, _) = t.reg(GB, &[])?;
    t.ret(ga1, &[one_a, one_a])?;
    let ga_out = t.gam(entry, gcond, &[], &[ga0, ga1], &[fa(), fa()])?;
    let got_ok = t.op(entry, PrimOp::ArrayGet, &[ga_out[0], z0], fi())?;
    let _ = t.op(entry, PrimOp::ArrayGet, &[ext_a, z0], fi())?;
    let _ = t.op(entry, PrimOp::ArrayGet, &[unb_a, z0], fb())?;
    let k_a = t.ac(entry, f_a)?;
    let rf = EdgeFact::typed(ZirType::Record(vec![(f_a, ZirType::Int)]));
    let rec = t.op(entry, PrimOp::RecordMake, &[k_a, c1], rf)?;
    let _ = t.op(entry, PrimOp::RecordGet(f_mis), &[rec], fi())?;
    let _ = t.op(entry, PrimOp::RecordGet(f_mis), &[rec], fa())?;
    let _ = t.op(entry, PrimOp::RecordGet(f_a), &[unb], fi())?;
    let _ = t.op(entry, PrimOp::RecordGet(f_a), &[ga_out[0]], fa())?;
    let mut tfs = vec![fi(); 11];
    tfs.extend([fa(), fa()]);
    let (tb, tp) = t.reg(TB, &tfs)?;
    let p1_a = t.op(tb, PrimOp::Add, &[c1, tp[1]], fi())?;
    let p1_b = t.op(tb, PrimOp::Add, &[c1d, tp[1]], fi())?;
    let m_both = t.min_g(tb, PrimOp::Le, (p1_a, p1_b), (p1_a, p1_b), false)?;
    let ((gf2, _), (gt2, _)) = (t.reg(GB, &[])?, t.reg(GB, &[])?);
    let _ = (t.ret(gf2, &[tp[2]])?, t.ret(gt2, &[c1])?);
    let g_ok = t.gam(tb, gcond, &[], &[gf2, gt2], &[fi()])?[0];
    let p2_1 = t.op(tb, PrimOp::Add, &[tp[2], c1], fi())?;
    let m_g_ok = t.min_g(tb, PrimOp::Lt, (p2_1, g_ok), (p2_1, g_ok), false)?;
    let ((gf3, _), (gt3, _)) = (t.reg(GB, &[])?, t.reg(GB, &[])?);
    let _ = (t.ret(gf3, &[neg1])?, t.ret(gt3, &[c1])?);
    let g_bad = t.gam(tb, gcond, &[], &[gf3, gt3], &[fi()])?[0];
    let p3_1 = t.op(tb, PrimOp::Add, &[tp[3], c1], fi())?;
    let m_g_bad = t.min_g(tb, PrimOp::Lt, (p3_1, g_bad), (p3_1, g_bad), false)?;
    let ((gf4, _), (gt4, _)) = (t.reg(GB, &[])?, t.reg(GB, &[])?);
    let in_add = t.op(gf4, PrimOp::Add, &[tp[4], c1], fi())?;
    let _ = (t.ret(gf4, &[in_add])?, t.ret(gt4, &[unb])?);
    let g_node = t.gam(tb, gcond, &[], &[gf4, gt4], &[fi()])?[0];
    let m_none = t.min_g(tb, PrimOp::Lt, (c1, c1d), (c1, c1d), false)?;
    let not_g = t.op(tb, PrimOp::Not, &[gcond], fb())?;
    let ((gf7, _), (gt7, _)) = (t.reg(GB, &[])?, t.reg(GB, &[])?);
    let _ = (t.ret(gf7, &[c1])?, t.ret(gt7, &[c1d])?);
    let g_not = t.gam(tb, not_g, &[], &[gf7, gt7], &[fi()])?[0];
    let m_mis = t.min_g(tb, PrimOp::Lt, (c1, p1_a), (p1_a, unb), false)?;
    let neg_nx = t.op(tb, PrimOp::Add, &[c1, c1d], fi())?;
    let bad_a = t.op(tb, PrimOp::ArrayPush, &[tp[11], unb], fa())?;
    let next_i = t.op(tb, PrimOp::Add, &[tp[0], c1], fi())?;
    let cond = t.op(tb, PrimOp::Lt, &[next_i, n], fb())?;
    let tb_res = [
        cond, next_i, m_both, m_g_ok, m_g_bad, g_node, m_none, unb, g_not, m_mis, neg_nx, got_ok,
        bad_a, ext_a,
    ];
    t.ret(tb, &tb_res)?;
    let th_in = [
        z0, z0, z0, z0, z0, z0, z0, z0, z0, neg1, unb, ga_out[0], ga_out[0],
    ];
    let th = t.th(entry, tb, &th_in, &tfs)?;
    t.ret(entry, &[th[1]])?;
    let (tb0, tp0) = t.reg(TB, &[fi(), fi()])?;
    let sub0 = t.op(tb0, PrimOp::Sub, &[tp0[0], c1], fi())?;
    let ((gf0, _), (gt0, _)) = (t.reg(GB, &[])?, t.reg(GB, &[])?);
    let _ = (t.ret(gf0, &[sub0])?, t.ret(gt0, &[z0])?);
    let gps = t.gam(tb0, gcond, &[], &[gf0, gt0], &[fi()])?[0];
    let m_diff = t.min_g(
        tb0,
        PrimOp::Lt,
        (ga_out[0], ga_out[1]),
        (unb, tp0[1]),
        false,
    )?;
    t.ret(tb0, &[gcond, gps, m_diff])?;
    let _th0 = t.th(entry, tb0, &[z0, z0], &[fi(), fi()])?;
    let mut m = t.b.finish();
    validate_module(&m)?;
    assert!(refine_theta_iv_domains(&mut m)?.facts_refined >= 3);
    let n = m.values.len();
    let (mut bds, mut hvs, mut rf) = (vec![None; n], vec![(None, None); n], 0);
    acc::tighten_half_at(&m, gcond, &mut bds, &mut hvs, (Some(0), None));
    let f = acc::refine_theta_accumulators;
    f(
        &m,
        (RegionId(9999), None, None),
        (&[], &[]),
        &mut bds,
        &mut rf,
    );
    f(
        &m,
        (tb0, Some(gcond), Some(0)),
        (&[z0, z0], &tp0),
        &mut bds,
        &mut rf,
    );
    Ok(())
}

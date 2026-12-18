//! Unit tests for `interproc_arr_domain` and `interproc_arr_domain_eval`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind};

use super::*;
use crate::theta_iv_eval::MAX_CONTIG_COLL_LEN;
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
fn fa1() -> EdgeFact {
    EdgeFact::typed(arr1_ty())
}
fn fa2() -> EdgeFact {
    EdgeFact::typed(arr2_ty())
}
fn iv(lo: i64, hi: i64) -> EdgeFact {
    fi().with_domain(DomainSummary::from_interval(IntInterval::closed(
        lo.into(),
        hi.into(),
    )))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn arr1_ty() -> ZirType {
    ZirType::Array(Box::new(ZirType::Int))
}
fn arr2_ty() -> ZirType {
    ZirType::Array(Box::new(arr1_ty()))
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
    fn fun(
        &mut self,
        name: &str,
        fs: &[EdgeFact],
        exp: bool,
    ) -> Res<(FuncId, RegionId, Vec<ValueId>)> {
        let ps: Vec<_> = fs.iter().cloned().map(p).collect();
        Ok(self
            .b
            .begin_function(self.it.intern(name), &ps, exp, sp())?)
    }
    fn reg(&mut self, k: RegionKind, fs: &[EdgeFact]) -> Res<(RegionId, Vec<ValueId>)> {
        let ps: Vec<_> = fs.iter().cloned().map(p).collect();
        Ok(self.b.create_region(k, &ps)?)
    }
    fn ic(&mut self, r: RegionId, k: i64) -> Res<ValueId> {
        Ok(self
            .b
            .emit_const(r, ConstVal::Int(k.into()), iv(k, k), sp())?
            .1)
    }
    fn op(&mut self, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> Res<ValueId> {
        Ok(self.b.emit_prim(r, op, ins, f, sp())?.1)
    }
    fn call(&mut self, r: RegionId, f: FuncId, args: &[ValueId], out: EdgeFact) -> Res<ValueId> {
        Ok(self
            .b
            .emit_apply(r, ApplyTarget::Direct(f), args, &[out], sp())?
            .1[0])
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
}

#[test]
fn interproc_depth1_and_depth2_array_ops_refine_domains() -> Res {
    let mut t = T::new();
    let (helper_fid, hroot, hpv) = t.fun("read_mat", &[fa2(), fb()], false)?;
    let (z0, c5) = (t.ic(hroot, 0)?, t.ic(hroot, 5)?);
    let sliced2 = t.op(hroot, PrimOp::ArraySlice, &[hpv[0], z0, c5], fa2())?;
    let m_len = t.op(hroot, PrimOp::ArrayLen, &[sliced2], fi())?;
    let row_u_f = EdgeFact::typed(ZirType::Union(vec![arr1_ty(), ZirType::Atom(None)]));
    let row_u = t.op(hroot, PrimOp::ArrayGet, &[sliced2, z0], row_u_f)?;
    let (gb0, gbp0) = t.reg(RegionKind::GammaBranch, &[fa1()])?;
    let sl1 = t.op(gb0, PrimOp::ArraySlice, &[gbp0[0], z0, c5], fa1())?;
    t.ret(gb0, &[sl1])?;
    let (gb1, _) = t.reg(RegionKind::GammaBranch, &[fa1()])?;
    let empty1 = t.op(gb1, PrimOp::ArrayMake, &[], fa1())?;
    t.ret(gb1, &[empty1])?;
    let g_row = t.gam(hroot, hpv[1], &[row_u], &[gb0, gb1], &[fa1()])?[0];
    let r_len = t.op(hroot, PrimOp::ArrayLen, &[g_row], fi())?;
    let (ebody, ebp) = t.reg(RegionKind::ElseBody, &[fa1(), iv(0, 0)])?;
    let el_v = t.op(ebody, PrimOp::ArrayGet, &[ebp[0], ebp[1]], fi())?;
    t.ret(ebody, &[el_v])?;
    let h_fs = [EdgeFact::typed(ZirType::Atom(None)), fa1(), iv(0, 0)];
    let (earm, _) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    let c1 = t.ic(earm, 1)?;
    t.ret(earm, &[c1])?;
    let (edef, _) = t.reg(RegionKind::ElseHandler, &h_fs)?;
    let c2 = t.ic(edef, 2)?;
    t.ret(edef, &[c2])?;
    let arms = [ElseArm {
        atom: t.it.intern("oob"),
        handler: earm,
    }];
    let e_out =
        t.b.emit_else_handle(hroot, ebody, &arms, Some(edef), &[g_row, z0], &[fi()], sp())?
            .1[0];
    let s1 = t.op(hroot, PrimOp::Add, &[e_out, m_len], fi())?;
    let s2 = t.op(hroot, PrimOp::Add, &[s1, r_len], fi())?;
    t.ret(hroot, &[s2])?;
    let (prod_fid, proot, ppv) = t.fun("make_mat", &[fb()], false)?;
    let (c10, c20) = (t.ic(proot, 10)?, t.ic(proot, 20)?);
    let a_emp = t.op(proot, PrimOp::ArrayMake, &[], fa1())?;
    let a_psh = t.op(proot, PrimOp::ArrayPush, &[a_emp, c10], fa1())?;
    let a_lit = t.op(proot, PrimOp::ArrayMake, &[c20], fa1())?;
    let a_cat = t.op(proot, PrimOp::ArrayConcat, &[a_psh, a_lit], fa1())?;
    let a_set = t.op(proot, PrimOp::ArraySet, &[a_cat, c10, c20], fa1())?;
    let m_emp = t.op(proot, PrimOp::ArrayMake, &[], fa2())?;
    let m_lit = t.op(proot, PrimOp::ArrayMake, &[a_set], fa2())?;
    let m_psh = t.op(proot, PrimOp::ArrayPush, &[m_emp, a_set], fa2())?;
    let m_cat = t.op(proot, PrimOp::ArrayConcat, &[m_lit, m_psh], fa2())?;
    let (tbody, tbp) = t.reg(RegionKind::ThetaBody, &[fa2(), fa1(), fb()])?;
    let m_nx = t.op(tbody, PrimOp::ArrayPush, &[tbp[0], tbp[1]], fa2())?;
    t.ret(tbody, &[tbp[2], m_nx, tbp[1], tbp[2]])?;
    let t_outs = t.th(proot, tbody, &[m_cat, a_set, ppv[0]], &[fa2(), fa1(), fb()])?;
    t.ret(proot, &[t_outs[0]])?;
    let (main_fid, mroot, mpv) = t.fun("main", &[fb()], true)?;
    t.b.set_entry(main_fid);
    let mat = t.call(mroot, prod_fid, &[mpv[0]], fa2())?;
    let res = t.call(mroot, helper_fid, &[mat, mpv[0]], fi())?;
    t.ret(mroot, &[res])?;
    let mut m = t.b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(rep.changed() && rep.domains_refined >= 3);
    assert!(
        m.edge_fact(e_out)
            .and_then(|f| f.domain.as_ref())
            .is_some_and(domain_fits_i64)
    );
    assert_eq!(domain_i128_bounds_of(&m, r_len), Some((0, 2)));
    Ok(())
}

#[test]
fn interproc_closed_world_len_bytes_agg_and_theta_builder_feedback() -> Res {
    let mut t = T::new();
    let (f_arr, a_oob) = (t.it.intern("arr"), t.it.intern("oob"));
    let (build_fid, broot, _) = t.fun("build8", &[], false)?;
    let (bz0, bc1, bc8) = (t.ic(broot, 0)?, t.ic(broot, 1)?, t.ic(broot, 8)?);
    let b_emp = t.op(broot, PrimOp::ArrayMake, &[], fa1())?;
    let (btb, btp) = t.reg(RegionKind::ThetaBody, &[fi(), fa1()])?;
    let bp_arr = t.op(btb, PrimOp::ArrayPush, &[btp[1], btp[0]], fa1())?;
    let bi_nx = t.op(btb, PrimOp::Add, &[bc1, btp[0]], fi())?;
    let b_cnd = t.op(btb, PrimOp::Lt, &[bi_nx, bc8], fb())?;
    t.ret(btb, &[b_cnd, bi_nx, bp_arr])?;
    let b_th = t.th(broot, btb, &[bz0, b_emp], &[fi(), fa1()])?;
    let (stb, stp) = t.reg(RegionKind::ThetaBody, &[fi(), fa1()])?;
    let s_arr = t.op(stb, PrimOp::ArraySet, &[stp[1], stp[0], bc1], fa1())?;
    let si_nx = t.op(stb, PrimOp::Add, &[stp[0], bc1], fi())?;
    let s_cnd = t.op(stb, PrimOp::Lt, &[si_nx, bc8], fb())?;
    t.ret(stb, &[s_cnd, si_nx, s_arr])?;
    let s_th = t.th(broot, stb, &[bz0, b_th[1]], &[fi(), fa1()])?;
    t.ret(broot, &[s_th[1]])?;
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(f_arr, arr1_ty())]));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Bytes]));
    let (scan_fid, sroot, spv) = t.fun(
        "scan_helper",
        &[rec_f.clone(), tup_f.clone(), fbs(), fi()],
        false,
    )?;
    let (_, lp_rec) = t.b.emit_load_param(sroot, 0, rec_f.clone(), sp())?;
    let (_, lp_idx) = t.b.emit_load_param(sroot, 3, fi(), sp())?;
    let arr = t.op(sroot, PrimOp::RecordGet(f_arr), &[lp_rec], fa1())?;
    let tbs = t.op(sroot, PrimOp::TupleGet(0), &[spv[1]], fbs())?;
    let alen = t.op(sroot, PrimOp::ArrayLen, &[arr], fi())?;
    let tlen = t.op(sroot, PrimOp::BytesLen, &[tbs], fi())?;
    let rlen = t.op(sroot, PrimOp::BytesLen, &[spv[2]], fi())?;
    let (sz0, sc1) = (t.ic(sroot, 0)?, t.ic(sroot, 1)?);
    let gt0 = t.op(sroot, PrimOp::Gt, &[alen, sz0], fb())?;
    let (gf, _) = t.reg(RegionKind::GammaBranch, &[fi()])?;
    t.ret(gf, &[sz0])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[fi()])?;
    let (ltb, ltp) = t.reg(RegionKind::ThetaBody, &[fi(), fi()])?;
    let (eb, ebp) = t.reg(RegionKind::ElseBody, &[fbs(), fi()])?;
    let b_u = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(a_oob)),
    ]));
    let b_got = t.op(eb, PrimOp::BytesGet, &[ebp[0], ebp[1]], b_u)?;
    t.ret(eb, &[b_got])?;
    let (ea, _) = t.reg(RegionKind::ElseHandler, &[EdgeFact::unknown(), fbs(), fi()])?;
    t.ret(ea, &[sz0])?;
    let arms = [ElseArm {
        atom: a_oob,
        handler: ea,
    }];
    let byte_v =
        t.b.emit_else_handle(ltb, eb, &arms, None, &[tbs, ltp[0]], &[fi()], sp())?
            .1[0];
    let acc_nx = t.op(ltb, PrimOp::Add, &[ltp[1], byte_v], fi())?;
    let li_nx = t.op(ltb, PrimOp::Add, &[ltp[0], sc1], fi())?;
    let l_cnd = t.op(ltb, PrimOp::Lt, &[li_nx, gtp[0]], fb())?;
    t.ret(ltb, &[l_cnd, li_nx, acc_nx])?;
    let l_th = t.th(gt, ltb, &[sz0, sz0], &[fi(), fi()])?;
    t.ret(gt, &[l_th[1]])?;
    let g_scan = t.gam(sroot, gt0, &[alen], &[gf, gt], &[fi()])?[0];
    let s1 = t.op(sroot, PrimOp::Add, &[g_scan, lp_idx], fi())?;
    let s2 = t.op(sroot, PrimOp::Add, &[s1, tlen], fi())?;
    let _ = rlen;
    t.ret(sroot, &[s2])?;
    let (mfid, mroot, mpv) = t.fun("main", &[fbs()], true)?;
    t.b.set_entry(mfid);
    let built8 = t.call(mroot, build_fid, &[], fa1())?;
    let k_f = EdgeFact::typed(ZirType::Atom(Some(f_arr)));
    let (_, k_arr) = t.b.emit_const(mroot, ConstVal::Atom(f_arr), k_f, sp())?;
    let rec = t.op(mroot, PrimOp::RecordMake, &[k_arr, built8], rec_f)?;
    let (mz0, mc3, mc4) = (t.ic(mroot, 0)?, t.ic(mroot, 3)?, t.ic(mroot, 4)?);
    let b3 = t.op(mroot, PrimOp::BytesMake, &[mz0, mc3, mc4], fbs())?;
    let b6 = t.op(mroot, PrimOp::BytesConcat, &[b3, b3], fbs())?;
    let b4 = t.op(mroot, PrimOp::BytesSlice, &[b6, mz0, mc4], fbs())?;
    let tup = t.op(mroot, PrimOp::TupleMake, &[b4], tup_f)?;
    let a_sing = t.op(mroot, PrimOp::ArrayMake, &[mz0], fa1())?;
    let coarse_get = t.op(mroot, PrimOp::ArrayGet, &[a_sing, mz0], iv(0, 100))?;
    let out = t.call(mroot, scan_fid, &[rec, tup, mpv[0], mc3], fi())?;
    let fin = t.op(mroot, PrimOp::Add, &[out, coarse_get], fi())?;
    t.ret(mroot, &[fin])?;
    let mut m = t.b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(rep.changed());
    assert_eq!(domain_i128_bounds_of(&m, alen), Some((8, 8)));
    assert_eq!(domain_i128_bounds_of(&m, tlen), Some((4, 4)));
    assert_eq!(
        domain_i128_bounds_of(&m, rlen),
        Some((0, MAX_CONTIG_COLL_LEN))
    );
    assert_eq!(domain_i128_bounds_of(&m, lp_idx), Some((3, 3)));
    assert_eq!(domain_i128_bounds_of(&m, coarse_get), Some((0, 0)));
    assert_eq!(domain_i128_bounds_of(&m, l_th[1]), Some((0, 2040)));
    Ok(())
}

#[test]
fn cryptosafe_and_unbounded_and_overflow_are_not_refined() -> Res {
    let mut t = T::new();
    let (cfid, croot, cpv) = t.fun("secret", &[fb()], true)?;
    t.b.record_cryptosafe(cfid);
    let c7 = t.ic(croot, 7)?;
    let ca = t.op(croot, PrimOp::ArrayMake, &[c7], fa1())?;
    let (cg0, cgp0) = t.reg(RegionKind::GammaBranch, &[fa1()])?;
    let cg_v = t.op(cg0, PrimOp::ArrayGet, &[cgp0[0], c7], fi())?;
    t.ret(cg0, &[cg_v])?;
    let cg_out = t.gam(croot, cpv[0], &[ca], &[cg0], &[fi()])?[0];
    let (ct, ctp) = t.reg(RegionKind::ThetaBody, &[fi(), fb()])?;
    t.ret(ct, &[ctp[1], ctp[0], ctp[1]])?;
    let ct_out = t.th(croot, ct, &[cg_out, cpv[0]], &[fi(), fb()])?[0];
    let (ce, cep) = t.reg(RegionKind::ElseBody, &[fi()])?;
    t.ret(ce, &[cep[0]])?;
    let ch_fs = [EdgeFact::typed(ZirType::Atom(None)), fi()];
    let (cea, ceap) = t.reg(RegionKind::ElseHandler, &ch_fs)?;
    t.ret(cea, &[ceap[1]])?;
    let (ced, cedp) = t.reg(RegionKind::ElseHandler, &ch_fs)?;
    t.ret(ced, &[cedp[1]])?;
    let arms = [ElseArm {
        atom: t.it.intern("err"),
        handler: cea,
    }];
    let ce_out =
        t.b.emit_else_handle(croot, ce, &arms, Some(ced), &[ct_out], &[fi()], sp())?
            .1[0];
    t.ret(croot, &[ce_out])?;
    let (lfid, lroot, lpv) = t.fun("mixed_caller", &[fa1()], false)?;
    let lzero = t.ic(lroot, 0)?;
    let lget = t.op(lroot, PrimOp::ArrayGet, &[lpv[0], lzero], fi())?;
    t.ret(lroot, &[lget])?;
    let (mfid, mroot, mpv) = t.fun("main", &[fa1(), fb()], true)?;
    t.b.set_entry(mfid);
    let (_, cbig) = t.b.emit_const(
        mroot,
        ConstVal::Int(Int::from(i128::from(i64::MAX) + 10)),
        fi(),
        sp(),
    )?;
    let c0 = t.ic(mroot, 0)?;
    let a_big = t.op(mroot, PrimOp::ArrayMake, &[cbig], fa1())?;
    let g_big = t.op(mroot, PrimOp::ArrayGet, &[a_big, c0], fi())?;
    let a_ok = t.op(mroot, PrimOp::ArrayMake, &[c0], fa1())?;
    let g_already = t.op(mroot, PrimOp::ArrayGet, &[a_ok, c0], iv(0, 0))?;
    let g_impure = t.op(
        mroot,
        PrimOp::ArrayGet,
        &[a_ok, c0],
        fi().with_purity(Purity::Impure),
    )?;
    let r1 = t.call(mroot, lfid, &[a_ok], fi())?;
    let r2 = t.call(mroot, lfid, &[mpv[0]], fi())?;
    let (tb, tbp) = t.reg(RegionKind::ThetaBody, &[fa1(), fa1(), fb()])?;
    t.ret(tb, &[tbp[2], tbp[1], tbp[1], tbp[2]])?;
    let tw = t.th(mroot, tb, &[a_ok, mpv[0], mpv[1]], &[fa1(), fa1(), fb()])?[0];
    let g_widened = t.op(mroot, PrimOp::ArrayGet, &[tw, c0], fi())?;
    let sum = t.op(
        mroot,
        PrimOp::TupleMake,
        &[g_big, g_already, g_impure, r1, r2, g_widened],
        EdgeFact::typed(ZirType::Unknown),
    )?;
    t.ret(mroot, &[sum])?;
    let mut m = t.b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(!rep.changed());
    assert!(m.edge_fact(cg_v).and_then(|f| f.domain.as_ref()).is_none());
    assert!(m.edge_fact(g_big).and_then(|f| f.domain.as_ref()).is_none());
    assert!(
        m.edge_fact(g_widened)
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    Ok(())
}

#[test]
fn wave_o8_preorder_parbool_and_escape_roots_half_bounds() -> Res {
    use crate::wave_o8_util::{
        alloc_value, compute_region_preorder_and_crypto, push_value_pool,
        rewrite_uses_in_region_tree, value_used_in_region_tree,
    };
    use zed_zir::{
        IdSpan, Node, NodeId, ParBoolOp, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind,
        TierVariantEntry, ZirAdKind, ZirAdSite,
    };
    let mut t = T::new();
    let (hf, hroot, _) = t.fun("mk_tup", &[], false)?;
    let (c5, c6) = (t.ic(hroot, 5)?, t.ic(hroot, 6)?);
    let uf = EdgeFact::typed(ZirType::Unknown);
    let arr = t.op(hroot, PrimOp::ArrayMake, &[c5, c6], fa1())?;
    let tup = t.op(hroot, PrimOp::TupleMake, &[arr, c5], uf.clone())?;
    t.ret(hroot, &[tup])?;
    let half = fi().with_domain(DomainSummary::from_interval(IntInterval {
        lo: Some(0.into()),
        hi: None,
    }));
    let (mf, mroot, mp) = t.fun("main", &[half, fb()], true)?;
    t.b.set_entry(mf);
    let (z0, z9) = (t.ic(mroot, 0)?, t.ic(mroot, 9)?);
    let co = t.call(mroot, hf, &[], uf.clone())?;
    let fls = t.op(mroot, PrimOp::Lt, &[z9, z0], fb())?;
    let (g0, _) = t.reg(RegionKind::GammaBranch, std::slice::from_ref(&uf))?;
    t.ret(g0, &[co])?;
    let (g1, _) = t.reg(RegionKind::GammaBranch, std::slice::from_ref(&uf))?;
    t.ret(g1, &[co])?;
    let go = t.gam(mroot, fls, &[co], &[g0, g1], &[uf])?;
    let tg = t.op(mroot, PrimOp::TupleGet(0), &[go[0]], fa1())?;
    let _tg_bad = t.op(mroot, PrimOp::TupleGet(0), &[z0], fa1())?;
    let ag = t.op(mroot, PrimOp::ArrayGet, &[tg, z0], fi())?;
    let ((gn0, _), (gn1, _)) = (
        t.reg(RegionKind::GammaBranch, &[])?,
        t.reg(RegionKind::GammaBranch, &[])?,
    );
    t.ret(gn0, &[z0])?;
    t.ret(gn1, &[z9])?;
    let _gn = t.gam(mroot, co, &[], &[gn0, gn1], &[fi()])?;
    let (tb1, tp1) = t.reg(RegionKind::ThetaBody, &[fa1(), fi()])?;
    let ps1 = t.op(tb1, PrimOp::ArrayPush, &[tp1[0], z0], fa1())?;
    let eq1 = t.op(tb1, PrimOp::Eq, &[tp1[1], z9], fb())?;
    t.ret(tb1, &[eq1, ps1, tp1[1]])?;
    let _th1 = t.th(mroot, tb1, &[tg, z0], &[fa1(), fi()])?;
    let (tb2, tp2) = t.reg(RegionKind::ThetaBody, &[fa1(), fi(), fi()])?;
    let c1 = t.ic(tb2, 1)?;
    let ps2 = t.op(tb2, PrimOp::ArrayPush, &[tp2[0], z0], fa1())?;
    let nx2 = t.op(tb2, PrimOp::Add, &[tp2[2], c1], fi())?;
    let lt2 = t.op(tb2, PrimOp::Lt, &[nx2, z0], fb())?;
    t.ret(tb2, &[lt2, ps2, tp2[1], nx2])?;
    let _th2 = t.th(mroot, tb2, &[tg, z0, z9], &[fa1(), fi(), fi()])?;
    t.ret(mroot, &[ag])?;
    let mut m = t.b.finish();
    let n = m.values.len();
    let (mut bds, mut hvs) = (vec![None; n], vec![(None, None); n]);
    super::seed_existing_bounds(&m, &mut bds, &mut hvs);
    assert_eq!(hvs[mp[0].index()], (Some(0), None));
    for (s, e, ex) in [
        (Some((1, 2)), Some((3, 6)), (1, 5)),
        (None, Some((3, 5)), (0, 5)),
        (Some((2, 3)), None, (0, 6)),
        (None, None, (0, 8)),
    ] {
        assert_eq!(slice_len_interval((4, 8), s, e), ex);
    }
    let rep = propagate_interproc_arr_domains(&mut m);
    assert!(rep.changed() && domain_i128_bounds_of(&m, ag) == Some((5, 6)));
    m.tier_variants.push(TierVariantEntry {
        base_func: mf,
        tier_idx: 0,
        variant_func: hf,
    });
    m.ad_sites.push(ZirAdSite {
        func: hf,
        primal_func: mf,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let _ = propagate_interproc_arr_domains(&mut m);
    let (zi, pr) = (ZirType::Int, PatchDomainPrune::pruned_all());
    m.patch_plans.push(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        zi.clone(),
        zi,
        None,
        pr,
        vec![],
        None,
        sp(),
        &t.it,
    ));
    let _ = propagate_interproc_arr_domains(&mut m);
    let org = ValueOrigin::RegionParam {
        region: mroot,
        index: 9,
    };
    let fresh = alloc_value(&mut m, mroot, org, EdgeFact::default());
    let repl = alloc_value(&mut m, mroot, org, fi());
    assert!(!value_used_in_region_tree(&m, mroot, fresh) && value_used_in_region_tree(&m, g0, co));
    let br_s = m.region_pool.len() as u32;
    m.region_pool.extend_from_slice(&[g0, g1]);
    let in_sp = push_value_pool(&mut m, &[mp[0], fresh]);
    let n_par = m.nodes.push(Node {
        region: mroot,
        kind: NodeKind::ParBool {
            op: ParBoolOp::Or,
            full_scan: true,
            branches: IdSpan::new(br_s, 2),
        },
        inputs: in_sp,
        outputs: IdSpan::EMPTY,
    });
    let n_oob = m.nodes.push(Node {
        region: mroot,
        kind: NodeKind::Return,
        inputs: IdSpan::new(9999, 1),
        outputs: IdSpan::EMPTY,
    });
    let r = m.regions.get_mut(mroot).ok_or("mroot")?;
    r.nodes.extend([n_par, n_oob, NodeId(9999)]);
    r.results.push(fresh);
    m.cryptosafe_funcs.push(mf);
    let (pre2, cry2) = compute_region_preorder_and_crypto(&m);
    assert!(!pre2.is_empty() && cry2[g0.index()] && value_used_in_region_tree(&m, mroot, fresh));
    rewrite_uses_in_region_tree(&mut m, mroot, fresh, repl);
    assert!(
        !value_used_in_region_tree(&m, mroot, fresh) && value_used_in_region_tree(&m, mroot, repl)
    );
    Ok(())
}

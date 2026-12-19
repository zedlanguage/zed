//! Unit and JIT-parity tests for `analyze`, `analyze_domain`, `emit`,
//! `lower_1d`, `lower_matrix`, `lower_nd`, and `rec_dp_module` (`Wave O22A`).

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionId, RegionKind, ThetaRetentionSpec, ValueId, ZirModule, ZirType,
    plan_module_rc, validate_module,
};

use super::{RecDpConfig, rec_dp_module};

pub(super) type Res = Result<(), Box<dyn Error>>;

pub(super) fn sp() -> Span {
    Span::synthetic()
}
pub(super) fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
pub(super) fn b_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn iv_fact(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    let iv = IntInterval {
        lo: lo.map(Int::from),
        hi: hi.map(Int::from),
    };
    i_f().with_domain(DomainSummary::from_interval(iv))
}

pub(super) fn eval_jit(
    module: &ZirModule,
    interner: &Interner,
    sym: SymId,
    args: &[i64],
) -> Result<i64, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let mut it_clone = interner.clone();
    let jcfg = JitConfig {
        atoms: AtomTable::from_interner(&mut it_clone),
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(module, &rc, jcfg)?;
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(id, _)| id)
        .ok_or("missing function")?;
    let mut ctx = RtContext::new(256);
    let owned: Vec<OwnedWord> = args.iter().copied().map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let w = jit.call_func_owned(fid, &mut ctx, &refs)?;
    let out = w.as_int().ok_or("expected inline int")?;
    ctx.heap.release(w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(out)
}

pub(super) fn assert_jit_eq(
    a: &ZirModule,
    b: &ZirModule,
    it: &Interner,
    sym: SymId,
    args: &[i64],
) -> Res {
    assert_eq!(eval_jit(a, it, sym, args)?, eval_jit(b, it, sym, args)?);
    Ok(())
}

pub(super) fn emit_if(
    b: &mut ModuleBuilder,
    r: RegionId,
    cond: ValueId,
    then_fn: impl FnOnce(&mut ModuleBuilder, RegionId) -> Result<ValueId, Box<dyn Error>>,
    else_fn: impl FnOnce(&mut ModuleBuilder, RegionId) -> Result<ValueId, Box<dyn Error>>,
) -> Result<ValueId, Box<dyn Error>> {
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let vf = else_fn(b, br_f)?;
    b.set_region_results(br_f, &[vf])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let vt = then_fn(b, br_t)?;
    b.set_region_results(br_t, &[vt])?;
    Ok(b.emit_gamma(r, cond, &[], &[br_f, br_t], &[i_f()], sp())?.1[0])
}

pub(super) fn int_c(b: &mut ModuleBuilder, r: RegionId, c: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(c)), i_f(), sp())?.1)
}

pub(super) fn shift(
    b: &mut ModuleBuilder,
    r: RegionId,
    v: ValueId,
    op: PrimOp,
    c: i64,
) -> Result<ValueId, Box<dyn Error>> {
    if c == 0 {
        return Ok(v);
    }
    let cv = int_c(b, r, c)?;
    Ok(b.emit_prim(r, op, &[v, cv], i_f(), sp())?.1)
}

pub(super) fn call_self(
    b: &mut ModuleBuilder,
    r: RegionId,
    fid: FuncId,
    args: &[ValueId],
) -> Result<ValueId, Box<dyn Error>> {
    Ok(
        b.emit_apply(r, ApplyTarget::Direct(fid), args, &[i_f()], sp())?
            .1[0],
    )
}

fn build_aff3_and_fallback_matrix(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<(SymId, SymId), Box<dyn Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let aff_sym = it.intern("aff3");
    let (f_aff, r_aff, p_aff) = b.begin_function(aff_sym, &ps1, true, sp())?;
    let c2 = int_c(b, r_aff, 2)?;
    let le2 = b
        .emit_prim(r_aff, PrimOp::Le, &[p_aff[0], c2], b_f(), sp())?
        .1;
    let res_aff = emit_if(
        b,
        r_aff,
        le2,
        |_, _| Ok(p_aff[0]),
        |b, r| {
            let (n1, n2, n3) = (
                shift(b, r, p_aff[0], PrimOp::Sub, 1)?,
                shift(b, r, p_aff[0], PrimOp::Sub, 2)?,
                shift(b, r, p_aff[0], PrimOp::Sub, 3)?,
            );
            let (v1, v2, v3) = (
                call_self(b, r, f_aff, &[n1])?,
                call_self(b, r, f_aff, &[n2])?,
                call_self(b, r, f_aff, &[n3])?,
            );
            let (k2, k3, k5) = (int_c(b, r, 2)?, int_c(b, r, 3)?, int_c(b, r, 5)?);
            let t1 = b.emit_prim(r, PrimOp::Mul, &[k2, v1], i_f(), sp())?.1;
            let t3 = b.emit_prim(r, PrimOp::Mul, &[v3, k3], i_f(), sp())?.1;
            let s1 = b.emit_prim(r, PrimOp::Add, &[t1, t3], i_f(), sp())?.1;
            let s2 = b.emit_prim(r, PrimOp::Sub, &[s1, v2], i_f(), sp())?.1;
            let nv2 = b.emit_prim(r, PrimOp::Neg, &[v2], i_f(), sp())?.1;
            let s3 = b.emit_prim(r, PrimOp::Add, &[s2, nv2], i_f(), sp())?.1;
            Ok(b.emit_prim(r, PrimOp::Add, &[s3, k5], i_f(), sp())?.1)
        },
    )?;
    b.emit_return(r_aff, &[res_aff], sp())?;
    b.set_region_results(r_aff, &[res_aff])?;

    let fb_sym = it.intern("fib_fb");
    let (f_fb, r_fb, p_fb) = b.begin_function(fb_sym, &ps1, true, sp())?;
    let (cm3, c0, c1) = (int_c(b, r_fb, -3)?, int_c(b, r_fb, 0)?, int_c(b, r_fb, 1)?);
    let low_base = b
        .emit_prim(r_fb, PrimOp::Le, &[p_fb[0], cm3], b_f(), sp())?
        .1;
    let ge0 = b
        .emit_prim(r_fb, PrimOp::Ge, &[p_fb[0], c0], b_f(), sp())?
        .1;
    let le1 = b
        .emit_prim(r_fb, PrimOp::Le, &[p_fb[0], c1], b_f(), sp())?
        .1;
    let mid = b.emit_prim(r_fb, PrimOp::And, &[ge0, le1], b_f(), sp())?.1;
    let is_base = b
        .emit_prim(r_fb, PrimOp::Or, &[low_base, mid], b_f(), sp())?
        .1;
    let res_fb = emit_if(
        b,
        r_fb,
        is_base,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (a, d) = (
                shift(b, r, p_fb[0], PrimOp::Sub, 1)?,
                shift(b, r, p_fb[0], PrimOp::Sub, 2)?,
            );
            let (va, vd) = (call_self(b, r, f_fb, &[a])?, call_self(b, r, f_fb, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_fb, &[res_fb])?;
    Ok((aff_sym, fb_sym))
}

#[test]
fn matrix_homogeneous_affine_and_fallback_modes_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (aff_sym, fb_sym) = build_aff3_and_fallback_matrix(&mut b, &mut it)?;
    let before = b.finish();

    let mut disabled = before.clone();
    let off = RecDpConfig {
        enable_matrix: false,
        ..RecDpConfig::default()
    };
    let off_st = rec_dp_module(&mut disabled, &it, &off)?;
    assert_eq!((off_st.rejected_config, off_st.funcs_lowered), (2, 0));

    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!((st.matrix_lowered, st.fallback_guards), (2, 1));
    for q in [-4, -1, 0, 1, 2, 3, 7, 11] {
        assert_jit_eq(&before, &after, &it, aff_sym, &[q])?;
        assert_jit_eq(&before, &after, &it, fb_sym, &[q])?;
    }
    Ok(())
}

fn build_rolling_else_func(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<SymId, Box<dyn Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let oob = it.intern("outOfBounds");
    let nl_sym = it.intern("nl_up");
    let (f_nl, r_nl, p_nl) = b.begin_function(nl_sym, &ps1, true, sp())?;
    let pos_out = iv_fact(Some(5), Some(1_000_000));
    let (c0, c1) = (int_c(b, r_nl, 0)?, int_c(b, r_nl, 1)?);
    let eq0 = b
        .emit_prim(r_nl, PrimOp::Eq, &[p_nl[0], c0], b_f(), sp())?
        .1;
    let eq1 = b
        .emit_prim(r_nl, PrimOp::Eq, &[p_nl[0], c1], b_f(), sp())?
        .1;
    let le1 = b.emit_prim(r_nl, PrimOp::Or, &[eq0, eq1], b_f(), sp())?.1;
    let (br_f, bf_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    let (_, lp_b) = b.emit_load_param(br_f, 0, i_f(), sp())?;
    let (a, d) = (
        shift(b, br_f, lp_b, PrimOp::Sub, 1)?,
        shift(b, br_f, bf_p[0], PrimOp::Sub, 2)?,
    );
    let (va, vd) = (
        call_self(b, br_f, f_nl, &[a])?,
        call_self(b, br_f, f_nl, &[d])?,
    );
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c3 = int_c(b, eb, 3)?;
    let rem = b
        .emit_prim(eb, PrimOp::BitAnd, &[bf_p[0], c3], i_f(), sp())?
        .1;
    b.set_region_results(eb, &[rem])?;
    let unk = [ParamSpec::new(EdgeFact::unknown())];
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &unk)?;
    let hc = int_c(b, eh, 1)?;
    b.set_region_results(eh, &[hc])?;
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &unk)?;
    let dc = int_c(b, ed, 2)?;
    b.set_region_results(ed, &[dc])?;
    let (_, eh_out) = b.emit_else_handle(
        br_f,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[i_f()],
        sp(),
    )?;
    let s1 = b.emit_prim(br_f, PrimOp::Add, &[va, vd], i_f(), sp())?.1;
    let s2 = b
        .emit_prim(br_f, PrimOp::Add, &[s1, eh_out[0]], pos_out.clone(), sp())?
        .1;
    b.set_region_results(br_f, &[s2])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    let base5 = b
        .emit_const(br_t, ConstVal::Int(Int::from(5)), pos_out.clone(), sp())?
        .1;
    b.set_region_results(br_t, &[base5])?;
    let (_, g_nl) = b.emit_gamma(r_nl, le1, &[p_nl[0]], &[br_f, br_t], &[pos_out], sp())?;
    b.set_region_results(r_nl, &g_nl)?;
    Ok(nl_sym)
}

#[test]
fn rolling_1d_ascending_descending_load_param_and_else_handle_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let nl_sym = build_rolling_else_func(&mut b, &mut it)?;

    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let dn_sym = it.intern("roll_dn");
    let (f_dn, r_dn, p_dn) = b.begin_function(dn_sym, &ps1, true, sp())?;
    let neg_out = iv_fact(Some(-1_000_000), Some(-3));
    let (_, lp_root) = b.emit_load_param(r_dn, 0, i_f(), sp())?;
    let c8 = int_c(&mut b, r_dn, 8)?;
    let ge8 = b
        .emit_prim(r_dn, PrimOp::Ge, &[lp_root, c8], b_f(), sp())?
        .1;
    let (df, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let one = int_c(&mut b, df, 1)?;
    let p1 = b
        .emit_prim(df, PrimOp::Add, &[one, lp_root], i_f(), sp())?
        .1;
    let p2 = shift(&mut b, df, p_dn[0], PrimOp::Add, 2)?;
    let (u1, u2) = (
        call_self(&mut b, df, f_dn, &[p1])?,
        call_self(&mut b, df, f_dn, &[p2])?,
    );
    let dsum = b
        .emit_prim(df, PrimOp::Add, &[u1, u2], neg_out.clone(), sp())?
        .1;
    b.set_region_results(df, &[dsum])?;
    let (dt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let bm4 = b
        .emit_const(dt, ConstVal::Int(Int::from(-4)), neg_out.clone(), sp())?
        .1;
    b.set_region_results(dt, &[bm4])?;
    let (_, g_dn) = b.emit_gamma(r_dn, ge8, &[], &[df, dt], &[neg_out], sp())?;
    b.set_region_results(r_dn, &g_dn)?;

    let before = b.finish();
    let mut disabled = before.clone();
    let off = RecDpConfig {
        enable_rolling: false,
        ..RecDpConfig::default()
    };
    assert_eq!(rec_dp_module(&mut disabled, &it, &off)?.rejected_config, 2);

    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!((st.rolling_lowered, st.plans_attached), (2, 2));
    assert!(
        after
            .theta_plans
            .iter()
            .all(|p| p.gen_vars[0].retention == ThetaRetentionSpec::FixedRing(2))
    );
    for q in [0, 1, 2, 7, 10] {
        assert_jit_eq(&before, &after, &it, nl_sym, &[q])?;
        assert_jit_eq(&before, &after, &it, dn_sym, &[q])?;
    }
    Ok(())
}

pub(super) fn build_skew_2d(
    b: &mut ModuleBuilder,
    sym: SymId,
    ps: &[ParamSpec],
    (guard_op, guard_c): (PrimOp, i64),
    (op_i, op_j): (PrimOp, PrimOp),
) -> Res {
    let (fid, r0, pv) = b.begin_function(sym, ps, true, sp())?;
    let gc = int_c(b, r0, guard_c)?;
    let cond = b.emit_prim(r0, guard_op, &[pv[0], gc], b_f(), sp())?.1;
    let res = emit_if(
        b,
        r0,
        cond,
        |b, r| match pv.get(2) {
            Some(&inv) => Ok(b.emit_prim(r, PrimOp::Add, &[pv[1], inv], i_f(), sp())?.1),
            None => shift(b, r, pv[1], PrimOp::Add, 10),
        },
        |b, r| {
            let i_step = shift(b, r, pv[0], op_i, 1)?;
            let j_step = shift(b, r, pv[1], op_j, 1)?;
            let (mut a1, mut a2) = (pv.clone(), pv.clone());
            (a1[0], a2[0], a2[1]) = (i_step, i_step, j_step);
            let (c1, c2) = (call_self(b, r, fid, &a1)?, call_self(b, r, fid, &a2)?);
            Ok(b.emit_prim(r, PrimOp::Add, &[c1, c2], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r0, &[res])?;
    Ok(())
}

fn build_paths4(b: &mut ModuleBuilder, sym: SymId, ps4: &[ParamSpec]) -> Res {
    let (f_p4, r_p4, pp4) = b.begin_function(sym, ps4, true, sp())?;
    let z4 = int_c(b, r_p4, 0)?;
    let mut base4 = b.emit_prim(r_p4, PrimOp::Le, &[pp4[0], z4], b_f(), sp())?.1;
    for &pv in &pp4[1..] {
        let t = b.emit_prim(r_p4, PrimOp::Le, &[pv, z4], b_f(), sp())?.1;
        base4 = b.emit_prim(r_p4, PrimOp::Or, &[base4, t], b_f(), sp())?.1;
    }
    let r4 = emit_if(
        b,
        r_p4,
        base4,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let mut acc: Option<ValueId> = None;
            for axis in 0..4 {
                let mut args = pp4.clone();
                args[axis] = shift(b, r, pp4[axis], PrimOp::Sub, 1)?;
                let cv = call_self(b, r, f_p4, &args)?;
                acc = Some(match acc {
                    Some(prev) => b.emit_prim(r, PrimOp::Add, &[prev, cv], i_f(), sp())?.1,
                    None => cv,
                });
            }
            Ok(acc.ok_or("4d sum")?)
        },
    )?;
    b.set_region_results(r_p4, &[r4])?;
    Ok(())
}

#[test]
fn slab_2d_skewed_unanchored_descending_3d_and_4d_wavefronts_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let p_spec = |names: &[&str], it: &mut Interner| -> Vec<ParamSpec> {
        names
            .iter()
            .map(|s| ParamSpec::named(it.intern(s), i_f()))
            .collect()
    };
    let (sk_up, sk_dn, dn2, p4_sym) = (
        it.intern("skew_up"),
        it.intern("skew_dn"),
        it.intern("desc2"),
        it.intern("paths4"),
    );
    let (ps3, ps2, ps4) = (
        p_spec(&["i", "j", "k"], &mut it),
        p_spec(&["i", "j"], &mut it),
        p_spec(&["a", "b", "c", "d"], &mut it),
    );
    build_skew_2d(
        &mut b,
        sk_up,
        &ps3,
        (PrimOp::Le, 0),
        (PrimOp::Sub, PrimOp::Add),
    )?;
    build_skew_2d(
        &mut b,
        sk_dn,
        &ps2,
        (PrimOp::Le, 0),
        (PrimOp::Sub, PrimOp::Sub),
    )?;
    build_skew_2d(
        &mut b,
        dn2,
        &ps2,
        (PrimOp::Ge, 4),
        (PrimOp::Add, PrimOp::Add),
    )?;
    build_paths4(&mut b, p4_sym, &ps4)?;

    let before = b.finish();
    let mut disabled = before.clone();
    let off = RecDpConfig {
        enable_wavefront: false,
        ..RecDpConfig::default()
    };
    assert_eq!(rec_dp_module(&mut disabled, &it, &off)?.rejected_config, 4);

    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!((st.wavefront_lowered, st.plans_attached), (4, 4));
    assert!(after.theta_plans.iter().all(|p| p.wavefront.is_some()));
    assert_jit_eq(&before, &after, &it, sk_up, &[4, -2, 3])?;
    assert_jit_eq(&before, &after, &it, sk_dn, &[4, 2])?;
    assert_jit_eq(&before, &after, &it, dn2, &[1, 3])?;
    assert_jit_eq(&before, &after, &it, p4_sym, &[2, 2, 2, 2])?;
    assert_jit_eq(&before, &after, &it, p4_sym, &[0, 1000, 1000, 10])?;
    Ok(())
}

pub(super) fn finish_r2(
    b: &mut ModuleBuilder,
    r: RegionId,
    ob: RegionId,
    vs: [ValueId; 5],
) -> Result<ValueId, Box<dyn Error>> {
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps = [ParamSpec::new(af.clone()), ParamSpec::new(af.clone())];
    let (oz, ozp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    b.set_region_results(oz, &[ozp[0]])?;
    let (or, orp) = b.create_region(RegionKind::GammaBranch, &ps)?;
    let ins = [vs[2], orp[0], orp[1]];
    let fs = [i_f(), af.clone(), af.clone()];
    let oto = b.emit_theta(or, ob, &ins, &fs, sp())?.1;
    b.set_region_results(or, &[oto[1]])?;
    let op = b.emit_prim(r, PrimOp::Ge, &[vs[0], vs[2]], b_f(), sp())?.1;
    let fin = b
        .emit_gamma(r, op, &[vs[3], vs[4]], &[oz, or], &[af], sp())?
        .1;
    super::cov_a_tests::r2_pr(b, r, PrimOp::ArrayGet, &[fin[0], vs[1]])
}

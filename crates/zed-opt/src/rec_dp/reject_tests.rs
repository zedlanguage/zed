//! Fail-closed negative-control unit tests for `rec_dp` eligibility,
//! parameter domain parsing, and unanchored-axis progress checks (`Wave O22A`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, FuncId, ModuleBuilder, ParamSpec, PrimOp, Purity,
    RegionKind,
};

use super::analyze_domain::ParamDomain;
use super::lower_tests::{
    Res, assert_jit_eq, b_f, build_skew_2d, call_self, emit_if, i_f, int_c, iv_fact, shift, sp,
};
use super::{RecDpConfig, RecDpStats, rec_dp_module};

fn add_basic_reject_funcs(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<FuncId, Box<dyn Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (f_sp, r_sp, p_sp) = b.begin_function(it.intern("sp"), &ps1, false, sp())?;
    b.set_region_results(r_sp, &[p_sp[0]])?;
    let (_, r_sh, _) = b.begin_function(it.intern("sh"), &ps1, false, sp())?;
    let bt = b.emit_const(r_sh, ConstVal::Bool(true), b_f(), sp())?.1;
    b.set_region_results(r_sh, &[bt])?;
    let (_, r_im, p_im) = b.begin_function(it.intern("im"), &ps1, false, sp())?;
    let imp_f = i_f().with_purity(Purity::Impure);
    let imp = b.emit_prim(r_im, PrimOp::Neg, &[p_im[0]], imp_f, sp())?.1;
    b.set_region_results(r_im, &[imp])?;
    let (_, r_pw, p_pw) = b.begin_function(it.intern("pw"), &ps1, false, sp())?;
    let pw = b
        .emit_prim(r_pw, PrimOp::Pow, &[p_pw[0], p_pw[0]], i_f(), sp())?
        .1;
    b.set_region_results(r_pw, &[pw])?;
    let (f_nr, r_nr, p_nr) = b.begin_function(it.intern("nr"), &ps1, false, sp())?;
    let n1 = shift(b, r_nr, p_nr[0], PrimOp::Sub, 1)?;
    let c1 = call_self(b, r_nr, f_nr, &[n1])?;
    b.set_region_results(r_nr, &[c1])?;
    let (f_pa, r_pa, p_pa) = b.begin_function(it.intern("pa"), &ps1, false, sp())?;
    let two = int_c(b, r_pa, 2)?;
    let m2 = b
        .emit_prim(r_pa, PrimOp::Mul, &[p_pa[0], two], i_f(), sp())?
        .1;
    let (ca, cb) = (
        call_self(b, r_pa, f_pa, &[m2])?,
        call_self(b, r_pa, f_pa, &[m2])?,
    );
    let sp_a = b.emit_prim(r_pa, PrimOp::Add, &[ca, cb], i_f(), sp())?.1;
    b.set_region_results(r_pa, &[sp_a])?;
    let (f_dp, r_dp, p_dp) = b.begin_function(it.intern("dp"), &ps1, false, sp())?;
    let dm1 = shift(b, r_dp, p_dp[0], PrimOp::Sub, 1)?;
    let (d0, d1) = (
        call_self(b, r_dp, f_dp, &[p_dp[0]])?,
        call_self(b, r_dp, f_dp, &[dm1])?,
    );
    let s_dp = b.emit_prim(r_dp, PrimOp::Add, &[d0, d1], i_f(), sp())?.1;
    b.set_region_results(r_dp, &[s_dp])?;

    let (f_cy, r_cy, p_cy) = b.begin_function(it.intern("cy"), &ps1, false, sp())?;
    let (cm, cp) = (
        shift(b, r_cy, p_cy[0], PrimOp::Sub, 1)?,
        shift(b, r_cy, p_cy[0], PrimOp::Add, 1)?,
    );
    let (y0, y1) = (
        call_self(b, r_cy, f_cy, &[cm])?,
        call_self(b, r_cy, f_cy, &[cp])?,
    );
    let s_cy = b.emit_prim(r_cy, PrimOp::Add, &[y0, y1], i_f(), sp())?.1;
    b.set_region_results(r_cy, &[s_cy])?;
    Ok(f_sp)
}

fn add_domain_reject_funcs(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let ps2 = [
        ParamSpec::named(it.intern("i"), i_f()),
        ParamSpec::named(it.intern("j"), iv_fact(Some(0), Some(10))),
    ];
    let ps2_u = [
        ParamSpec::named(it.intern("i"), i_f()),
        ParamSpec::named(it.intern("j"), i_f()),
    ];

    // 1. Wrong-sided 1D guard `if n >= 10 -> 1 else -> f(n - 1) + f(n - 2)`.
    let (f_dm, r_dm, p_dm) = b.begin_function(it.intern("dm1"), &ps1, false, sp())?;
    let c10 = int_c(b, r_dm, 10)?;
    let ge10 = b
        .emit_prim(r_dm, PrimOp::Ge, &[p_dm[0], c10], b_f(), sp())?
        .1;
    let res_dm = emit_if(
        b,
        r_dm,
        ge10,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (a, d) = (
                shift(b, r, p_dm[0], PrimOp::Sub, 1)?,
                shift(b, r, p_dm[0], PrimOp::Sub, 2)?,
            );
            let (va, vd) = (call_self(b, r, f_dm, &[a])?, call_self(b, r, f_dm, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_dm, &[res_dm])?;

    // 2. Unanchored `j + 1` crossing `int[0..=10]`, 3. Mixed-sign axis 1, 4. Unanchored without progress.
    build_skew_2d(
        b,
        it.intern("dm2"),
        &ps2,
        (PrimOp::Le, 0),
        (PrimOp::Sub, PrimOp::Add),
    )?;
    let (f_mx, r_mx, pmx) = b.begin_function(it.intern("dm3"), &ps2_u, false, sp())?;
    let z = int_c(b, r_mx, 0)?;
    let le0 = b.emit_prim(r_mx, PrimOp::Le, &[pmx[0], z], b_f(), sp())?.1;
    let res_mx = emit_if(
        b,
        r_mx,
        le0,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let im1 = shift(b, r, pmx[0], PrimOp::Sub, 1)?;
            let (jm1, jp1) = (
                shift(b, r, pmx[1], PrimOp::Sub, 1)?,
                shift(b, r, pmx[1], PrimOp::Add, 1)?,
            );
            let (va, vd) = (
                call_self(b, r, f_mx, &[im1, jm1])?,
                call_self(b, r, f_mx, &[im1, jp1])?,
            );
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_mx, &[res_mx])?;
    Ok(())
}

fn add_param_reject_funcs(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let ps2_u = [
        ParamSpec::named(it.intern("i"), i_f()),
        ParamSpec::named(it.intern("j"), i_f()),
    ];
    let (f_np, r_np, pnp) = b.begin_function(it.intern("dm4"), &ps2_u, false, sp())?;
    let z2 = int_c(b, r_np, 0)?;
    let le_np = b.emit_prim(r_np, PrimOp::Le, &[pnp[0], z2], b_f(), sp())?.1;
    let res_np = emit_if(
        b,
        r_np,
        le_np,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let im1 = shift(b, r, pnp[0], PrimOp::Sub, 1)?;
            let jp1 = shift(b, r, pnp[1], PrimOp::Add, 1)?;
            let (va, vd) = (
                call_self(b, r, f_np, &[im1, pnp[1]])?,
                call_self(b, r, f_np, &[pnp[0], jp1])?,
            );
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_np, &[res_np])?;

    // 5. Permuted recursion parameters `f(j - 1, i)` and 6. Oversized lag `f(n - 9)`.
    let (f_pm, r_pm, ppm) = b.begin_function(it.intern("perm2"), &ps2_u, false, sp())?;
    let z3 = int_c(b, r_pm, 0)?;
    let le_pm = b.emit_prim(r_pm, PrimOp::Le, &[ppm[0], z3], b_f(), sp())?.1;
    let res_pm = emit_if(
        b,
        r_pm,
        le_pm,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let im1 = shift(b, r, ppm[0], PrimOp::Sub, 1)?;
            let jm1 = shift(b, r, ppm[1], PrimOp::Sub, 1)?;
            let (va, vd) = (
                call_self(b, r, f_pm, &[jm1, im1])?,
                call_self(b, r, f_pm, &[im1, ppm[1]])?,
            );
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_pm, &[res_pm])?;

    let (f_lg, r_lg, plg) = b.begin_function(it.intern("lag9"), &ps1, false, sp())?;
    let c9 = int_c(b, r_lg, 9)?;
    let le9 = b.emit_prim(r_lg, PrimOp::Lt, &[plg[0], c9], b_f(), sp())?.1;
    let res_lg = emit_if(
        b,
        r_lg,
        le9,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let a = shift(b, r, plg[0], PrimOp::Sub, 1)?;
            let d = shift(b, r, plg[0], PrimOp::Sub, 9)?;
            let (va, vd) = (call_self(b, r, f_lg, &[a])?, call_self(b, r, f_lg, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_lg, &[res_lg])?;
    Ok(())
}

#[test]
fn fail_closed_rejections_cover_all_stats_and_domain_guards() -> Res {
    assert_eq!(ParamDomain::of_fact(None), None);
    assert_eq!(
        ParamDomain::of_fact(Some(&i_f().with_domain(DomainSummary::bottom()))),
        None
    );
    assert!(ParamDomain::of_fact(Some(&i_f().with_domain(DomainSummary::default()))).is_some());
    assert!(ParamDomain::of_fact(Some(&iv_fact(None, None))).is_some());
    let cong = DomainSummary {
        congruence: Congruence::new(Int::from(0), Int::from(2)),
        ..DomainSummary::default()
    };
    assert_eq!(ParamDomain::of_fact(Some(&i_f().with_domain(cong))), None);

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_sp = add_basic_reject_funcs(&mut b, &mut it)?;
    add_domain_reject_funcs(&mut b, &mut it)?;
    add_param_reject_funcs(&mut b, &mut it)?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(f_sp);
    let st = rec_dp_module(&mut m, &it, &RecDpConfig::default())?;
    assert_eq!(
        st,
        RecDpStats {
            funcs_considered: 14,
            funcs_lowered: 0,
            rejected_special: 1,
            rejected_shape: 3,
            rejected_not_recursive: 1,
            rejected_params: 3,
            rejected_deps: 2,
            rejected_domain: 4,
            ..RecDpStats::default()
        }
    );
    Ok(())
}

#[test]
fn nonlinear_product_and_memoized_tag_dispatch_cleanly() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (f_nl, r_nl, p_nl) = b.begin_function(it.intern("nl_mul"), &ps1, true, sp())?;
    let c1 = int_c(&mut b, r_nl, 1)?;
    let le1 = b
        .emit_prim(r_nl, PrimOp::Le, &[p_nl[0], c1], b_f(), sp())?
        .1;
    let res = emit_if(
        &mut b,
        r_nl,
        le1,
        |b, r| int_c(b, r, 2),
        |b, r| {
            let a = shift(b, r, p_nl[0], PrimOp::Sub, 1)?;
            let d = shift(b, r, p_nl[0], PrimOp::Sub, 2)?;
            let (va, vd) = (call_self(b, r, f_nl, &[a])?, call_self(b, r, f_nl, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Mul, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r_nl, &[res])?;
    let (f_mm, r_mm, p_mm) = b.begin_function(it.intern("memo_skip"), &ps1, false, sp())?;
    b.set_region_results(r_mm, &[p_mm[0]])?;

    let mut m = b.finish();
    m.memoized_funcs.push(f_mm);
    let st = rec_dp_module(&mut m, &it, &RecDpConfig::default())?;
    assert_eq!(st.rolling_lowered, 1);
    assert_eq!(st.matrix_lowered, 0);
    assert_eq!(st.rejected_special, 1);
    Ok(())
}

fn add_rolling_fb_and_branch1_funcs(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<[SymId; 2], Box<dyn Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let roll_fb = it.intern("roll_fb");
    let (f1, r1, p1) = b.begin_function(roll_fb, &ps1, true, sp())?;
    let (cm3, c0, c1) = (int_c(b, r1, -3)?, int_c(b, r1, 0)?, int_c(b, r1, 1)?);
    let low = b.emit_prim(r1, PrimOp::Le, &[p1[0], cm3], b_f(), sp())?.1;
    let ge0 = b.emit_prim(r1, PrimOp::Ge, &[p1[0], c0], b_f(), sp())?.1;
    let le1 = b.emit_prim(r1, PrimOp::Le, &[p1[0], c1], b_f(), sp())?.1;
    let mid = b.emit_prim(r1, PrimOp::And, &[ge0, le1], b_f(), sp())?.1;
    let base1 = b.emit_prim(r1, PrimOp::Or, &[low, mid], b_f(), sp())?.1;
    let out1 = emit_if(
        b,
        r1,
        base1,
        |b, r| int_c(b, r, 2),
        |b, r| {
            let (a, d) = (
                shift(b, r, p1[0], PrimOp::Sub, 1)?,
                shift(b, r, p1[0], PrimOp::Sub, 2)?,
            );
            let (va, vd) = (call_self(b, r, f1, &[a])?, call_self(b, r, f1, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Mul, &[va, vd], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r1, &[out1])?;

    let br1_sym = it.intern("branch1_xor");
    let (f2, r2, p2) = b.begin_function(br1_sym, &ps1, true, sp())?;
    let c1b = int_c(b, r2, 1)?;
    let gt1 = b.emit_prim(r2, PrimOp::Gt, &[p2[0], c1b], b_f(), sp())?.1;
    let out2 = emit_if(
        b,
        r2,
        gt1,
        |b, r| {
            let (a, d) = (
                shift(b, r, p2[0], PrimOp::Sub, 1)?,
                shift(b, r, p2[0], PrimOp::Sub, 2)?,
            );
            let (va, vd) = (call_self(b, r, f2, &[a])?, call_self(b, r, f2, &[d])?);
            let sum = b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1;
            let one = int_c(b, r, 1)?;
            Ok(b.emit_prim(r, PrimOp::BitXor, &[sum, one], i_f(), sp())?.1)
        },
        |b, r| int_c(b, r, 1),
    )?;
    b.set_region_results(r2, &[out2])?;
    Ok([roll_fb, br1_sym])
}

fn add_int_gamma2_and_dead_rec_funcs(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<[SymId; 2], Box<dyn Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let ig2_sym = it.intern("int_gamma2");
    let (f3, r3, p3) = b.begin_function(ig2_sym, &ps1, true, sp())?;
    let c1c = int_c(b, r3, 1)?;
    let le1c = b.emit_prim(r3, PrimOp::Le, &[p3[0], c1c], b_f(), sp())?.1;
    let out3 = emit_if(
        b,
        r3,
        le1c,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let one = int_c(b, r, 1)?;
            let sel = b
                .emit_prim(r, PrimOp::BitAnd, &[p3[0], one], i_f(), sp())?
                .1;
            let mut brs = Vec::with_capacity(2);
            for k in 0..2 {
                let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (a, d) = (
                    shift(b, br, p3[0], PrimOp::Sub, 1)?,
                    shift(b, br, p3[0], PrimOp::Sub, 2)?,
                );
                let (va, vd) = (call_self(b, br, f3, &[a])?, call_self(b, br, f3, &[d])?);
                let sum = b.emit_prim(br, PrimOp::Add, &[va, vd], i_f(), sp())?.1;
                let kv = int_c(b, br, k)?;
                let res = b.emit_prim(br, PrimOp::Add, &[sum, kv], i_f(), sp())?.1;
                b.set_region_results(br, &[res])?;
                brs.push(br);
            }
            Ok(b.emit_gamma(r, sel, &[], &brs, &[i_f()], sp())?.1[0])
        },
    )?;
    b.set_region_results(r3, &[out3])?;

    let dead_sym = it.intern("dead_rec");
    let (f4, r4, p4) = b.begin_function(dead_sym, &ps1, true, sp())?;
    let (z4, five4) = (int_c(b, r4, 0)?, int_c(b, r4, 5)?);
    let lt0 = b.emit_prim(r4, PrimOp::Lt, &[p4[0], z4], b_f(), sp())?.1;
    let gt5 = b.emit_prim(r4, PrimOp::Gt, &[p4[0], five4], b_f(), sp())?.1;
    let never = b.emit_prim(r4, PrimOp::And, &[lt0, gt5], b_f(), sp())?.1;
    let out4 = emit_if(
        b,
        r4,
        never,
        |b, r| {
            let (a, d) = (
                shift(b, r, p4[0], PrimOp::Sub, 1)?,
                shift(b, r, p4[0], PrimOp::Sub, 2)?,
            );
            let (va, vd) = (call_self(b, r, f4, &[a])?, call_self(b, r, f4, &[d])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[va, vd], i_f(), sp())?.1)
        },
        |b, r| int_c(b, r, 3),
    )?;
    b.set_region_results(r4, &[out4])?;
    Ok([ig2_sym, dead_sym])
}

fn add_linear_form_fallbacks(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    for kind in 0..10 {
        let (fid, r0, p) =
            b.begin_function(it.intern(&format!("lf_fb_{kind}")), &ps1, false, sp())?;
        let c1 = int_c(b, r0, 1)?;
        let le1 = b.emit_prim(r0, PrimOp::Le, &[p[0], c1], b_f(), sp())?.1;
        let out = emit_if(
            b,
            r0,
            le1,
            |b, r| int_c(b, r, 1),
            |b, r| {
                let (s1, s2) = (
                    shift(b, r, p[0], PrimOp::Sub, 1)?,
                    shift(b, r, p[0], PrimOp::Sub, 2)?,
                );
                let (v1, v2) = (call_self(b, r, fid, &[s1])?, call_self(b, r, fid, &[s2])?);
                let sum = b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1;
                let (c2, c31, c35) = (
                    int_c(b, r, 2)?,
                    int_c(b, r, 1 << 31)?,
                    int_c(b, r, 1 << 35)?,
                );
                let p62 = b.emit_prim(r, PrimOp::Mul, &[c31, c31], i_f(), sp())?.1;
                let np62 = b.emit_prim(r, PrimOp::Neg, &[p62], i_f(), sp())?.1;
                let i64_min = b.emit_prim(r, PrimOp::Sub, &[np62, p62], i_f(), sp())?.1;
                let bad = match kind {
                    0 => b.emit_prim(r, PrimOp::Add, &[p[0], sum], i_f(), sp())?.1,
                    1 => b.emit_prim(r, PrimOp::Add, &[sum, p[0]], i_f(), sp())?.1,
                    2 => b.emit_prim(r, PrimOp::Add, &[p62, p62], i_f(), sp())?.1,
                    3 => b.emit_prim(r, PrimOp::Sub, &[p[0], sum], i_f(), sp())?.1,
                    4 => b.emit_prim(r, PrimOp::Sub, &[i64_min, c2], i_f(), sp())?.1,
                    5 => b.emit_prim(r, PrimOp::Neg, &[i64_min], i_f(), sp())?.1,
                    6 => b.emit_prim(r, PrimOp::Neg, &[p[0]], i_f(), sp())?.1,
                    7 => b.emit_prim(r, PrimOp::Mul, &[p[0], c2], i_f(), sp())?.1,
                    8 => b.emit_prim(r, PrimOp::Mul, &[c2, p[0]], i_f(), sp())?.1,
                    _ => b.emit_prim(r, PrimOp::Mul, &[c35, c35], i_f(), sp())?.1,
                };
                Ok(b.emit_prim(r, PrimOp::Add, &[bad, sum], i_f(), sp())?.1)
            },
        )?;
        b.set_region_results(r0, &[out])?;
    }
    Ok(())
}

#[test]
fn domain_fallbacks_and_branch_variants_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let [s1, s2] = add_rolling_fb_and_branch1_funcs(&mut b, &mut it)?;
    let [s3, s4] = add_int_gamma2_and_dead_rec_funcs(&mut b, &mut it)?;
    let before = b.finish();
    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!((st.rolling_lowered, st.fallback_guards), (4, 1));
    for sym in [s1, s2, s3, s4] {
        for q in [-4, -1, 0, 1, 2, 5] {
            assert_jit_eq(&before, &after, &it, sym, &[q])?;
        }
    }
    let mut bl = ModuleBuilder::new();
    add_linear_form_fallbacks(&mut bl, &mut it)?;
    let mut ml = bl.finish();
    let stl = rec_dp_module(&mut ml, &it, &RecDpConfig::default())?;
    assert_eq!((stl.rolling_lowered, stl.matrix_lowered), (10, 0));
    Ok(())
}

#[test]
fn ring2_rich_variants_parity() -> Result<(), Box<dyn Error>> {
    use super::cov_d_tests::build_r2_body as b2;
    use super::lower_tests::{assert_jit_eq, int_c, iv_fact, sp};
    use zed_zir::{ModuleBuilder, ParamSpec as P};
    assert!(
        super::emit::widen_step_fact(&iv_fact(Some(1), Some(64)))
            .domain
            .is_some()
    );
    for var in 0u8..=15 {
        let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
        let (sym, bi) = (it.intern("r2"), iv_fact(Some(0), Some(64)));
        let (_, r, p) = b.begin_function(sym, &[P::new(bi.clone()), P::new(bi)], true, sp())?;
        let vs = [p[0], p[1], int_c(&mut b, r, 0)?, int_c(&mut b, r, 1)?];
        let a = b2(&mut b, r, vs, var)?;
        b.set_region_results(r, &[a])?;
        let src = b.finish();
        let mut opt = src.clone();
        let st = super::rec_dp_module(&mut opt, &it, &super::RecDpConfig::default())?;
        assert_eq!(st.wavefront_lowered, usize::from(var < 2));
        if var < 2 {
            for xy in [[0, 4], [4, 0], [2, 5], [5, 2]] {
                assert_jit_eq(&src, &opt, &it, sym, &xy)?;
            }
        }
    }
    Ok(())
}

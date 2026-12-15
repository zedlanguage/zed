//! Focused coverage and JIT-parity tests for `analyze_domain` (refined
//! parameter intervals, `ElseHandle`-enclosed self-calls, `plan_matrix` /
//! `linear_form` fallbacks to `Rolling`, 3-way `Gamma` predicates, and
//! direct `path_conditions` unmapped-region handling).

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ValueId,
};

use super::analyze::BodyScan;
use super::analyze_domain::{ParamDomain, path_conditions};
use super::guard::{GuardArena, GuardCtx};
use super::lower_tests::{
    Res, assert_jit_eq, b_f, call_self, emit_if, i_f, int_c, iv_fact, shift, sp,
};
use super::{RecDpConfig, rec_dp_module};

#[test]
fn param_domain_finite_set_and_bigint_bounds_fail_closed() {
    let fset = DomainSummary {
        finite_set: Some(vec![Int::from(1), Int::from(3)]),
        ..DomainSummary::default()
    };
    assert_eq!(ParamDomain::of_fact(Some(&i_f().with_domain(fset))), None);

    let big = Int::from(i128::from(i64::MAX) + 5);
    let big_lo = i_f().with_domain(DomainSummary::from_interval(IntInterval {
        lo: Some(big.clone()),
        hi: None,
    }));
    let big_hi = i_f().with_domain(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(0)),
        hi: Some(big),
    }));
    assert_eq!(ParamDomain::of_fact(Some(&big_lo)), None);
    assert_eq!(ParamDomain::of_fact(Some(&big_hi)), None);
    assert!(ParamDomain::of_fact(Some(&iv_fact(Some(0), None))).is_some());
    assert!(ParamDomain::of_fact(Some(&iv_fact(None, Some(10)))).is_some());
}

fn add_refined_interval_func(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    name: &str,
    fact: EdgeFact,
    ascending: bool,
) -> Result<SymId, Box<dyn std::error::Error>> {
    let sym = it.intern(name);
    let (fid, r0, p) =
        b.begin_function(sym, &[ParamSpec::named(it.intern("n"), fact)], true, sp())?;
    let (cmp_op, thr, step_op) = if ascending {
        (PrimOp::Le, 1, PrimOp::Sub)
    } else {
        (PrimOp::Ge, 8, PrimOp::Add)
    };
    let tc = int_c(b, r0, thr)?;
    let cond = b.emit_prim(r0, cmp_op, &[p[0], tc], b_f(), sp())?.1;
    let res = emit_if(
        b,
        r0,
        cond,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (s1, s2) = (
                shift(b, r, p[0], step_op, 1)?,
                shift(b, r, p[0], step_op, 2)?,
            );
            let (v1, v2) = (call_self(b, r, fid, &[s1])?, call_self(b, r, fid, &[s2])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r0, &[res])?;
    Ok(sym)
}

#[test]
fn refined_ascending_and_descending_anchors_and_domain_rejections() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let up_ok =
        add_refined_interval_func(&mut b, &mut it, "up_ok", iv_fact(Some(0), Some(30)), true)?;
    let _ = add_refined_interval_func(&mut b, &mut it, "up_bad", iv_fact(Some(5), Some(30)), true)?;
    let dn_ok = add_refined_interval_func(
        &mut b,
        &mut it,
        "dn_ok",
        iv_fact(Some(-20), Some(10)),
        false,
    )?;
    let _ = add_refined_interval_func(
        &mut b,
        &mut it,
        "dn_bad",
        iv_fact(Some(-20), Some(5)),
        false,
    )?;
    let before = b.finish();

    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!(st.matrix_lowered, 1);
    assert_eq!(st.rolling_lowered, 1);
    assert_eq!(st.rejected_domain, 2);
    for q in [0, 1, 2, 7] {
        assert_jit_eq(&before, &after, &it, up_ok, &[q])?;
        assert_jit_eq(&before, &after, &it, dn_ok, &[q])?;
    }
    Ok(())
}

fn build_else_body_calls(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<SymId, Box<dyn std::error::Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let eh_sym = it.intern("eh_calls");
    let (f_eh, r_eh, p_eh) = b.begin_function(eh_sym, &ps1, true, sp())?;
    let c1 = int_c(b, r_eh, 1)?;
    let le1 = b
        .emit_prim(r_eh, PrimOp::Le, &[p_eh[0], c1], b_f(), sp())?
        .1;
    let res_eh = emit_if(
        b,
        r_eh,
        le1,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
            let (s1, s2) = (
                shift(b, eb, p_eh[0], PrimOp::Sub, 1)?,
                shift(b, eb, p_eh[0], PrimOp::Sub, 2)?,
            );
            let (v1, v2) = (
                call_self(b, eb, f_eh, &[s1])?,
                call_self(b, eb, f_eh, &[s2])?,
            );
            let sum = b.emit_prim(eb, PrimOp::Add, &[v1, v2], i_f(), sp())?.1;
            b.set_region_results(eb, &[sum])?;
            let (h_r, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::unknown())],
            )?;
            let hz = int_c(b, h_r, 0)?;
            b.set_region_results(h_r, &[hz])?;
            let arm = [ElseArm {
                atom: it.intern("outOfBounds"),
                handler: h_r,
            }];
            Ok(b.emit_else_handle(r, eb, &arm, None, &[], &[i_f()], sp())?
                .1[0])
        },
    )?;
    b.set_region_results(r_eh, &[res_eh])?;
    Ok(eh_sym)
}

fn build_3way_gamma_calls(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<SymId, Box<dyn std::error::Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let g3_sym = it.intern("g3_calls");
    let (f_g3, r_g3, p_g3) = b.begin_function(g3_sym, &ps1, true, sp())?;
    let c1b = int_c(b, r_g3, 1)?;
    let le1b = b
        .emit_prim(r_g3, PrimOp::Le, &[p_g3[0], c1b], b_f(), sp())?
        .1;
    let res_g3 = emit_if(
        b,
        r_g3,
        le1b,
        |b, r| int_c(b, r, 2),
        |b, r| {
            let one = int_c(b, r, 1)?;
            let sel = b
                .emit_prim(r, PrimOp::BitAnd, &[p_g3[0], one], i_f(), sp())?
                .1;
            let mut brs = Vec::with_capacity(3);
            for k in 0..3 {
                let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (s1, s2) = (
                    shift(b, br, p_g3[0], PrimOp::Sub, 1)?,
                    shift(b, br, p_g3[0], PrimOp::Sub, 2)?,
                );
                let (v1, v2) = (
                    call_self(b, br, f_g3, &[s1])?,
                    call_self(b, br, f_g3, &[s2])?,
                );
                let sum = b.emit_prim(br, PrimOp::Add, &[v1, v2], i_f(), sp())?.1;
                let kv = int_c(b, br, k)?;
                let out = b.emit_prim(br, PrimOp::Add, &[sum, kv], i_f(), sp())?.1;
                b.set_region_results(br, &[out])?;
                brs.push(br);
            }
            Ok(b.emit_gamma(r, sel, &[], &brs, &[i_f()], sp())?.1[0])
        },
    )?;
    b.set_region_results(r_g3, &[res_g3])?;
    Ok(g3_sym)
}

fn build_matrix_to_rolling_fallbacks(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<Vec<SymId>, Box<dyn std::error::Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    // 1. Lag 5 (`> MAX_MATRIX_LAG = 4`, `<= MAX_LAG = 8`).
    let lag5 = it.intern("lag5_roll");
    let (f5, r5, p5) = b.begin_function(lag5, &ps1, true, sp())?;
    let c4 = int_c(b, r5, 4)?;
    let le4 = b.emit_prim(r5, PrimOp::Le, &[p5[0], c4], b_f(), sp())?.1;
    let res5 = emit_if(
        b,
        r5,
        le4,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (s1, s5) = (
                shift(b, r, p5[0], PrimOp::Sub, 1)?,
                shift(b, r, p5[0], PrimOp::Sub, 5)?,
            );
            let (v1, v5) = (call_self(b, r, f5, &[s1])?, call_self(b, r, f5, &[s5])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[v1, v5], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(r5, &[res5])?;

    // 2. Two exact leaves (`!same_leaf`).
    let two_lf = it.intern("two_leaf");
    let (fl, rl, pl) = b.begin_function(two_lf, &ps1, true, sp())?;
    let (c1, c3) = (int_c(b, rl, 1)?, int_c(b, rl, 3)?);
    let le1 = b.emit_prim(rl, PrimOp::Le, &[pl[0], c1], b_f(), sp())?.1;
    let res_lf = emit_if(
        b,
        rl,
        le1,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let le3 = b.emit_prim(r, PrimOp::Le, &[pl[0], c3], b_f(), sp())?.1;
            emit_if(
                b,
                r,
                le3,
                |b, rt| {
                    let s1 = shift(b, rt, pl[0], PrimOp::Sub, 1)?;
                    let s2 = shift(b, rt, pl[0], PrimOp::Sub, 2)?;
                    let (v1, v2) = (call_self(b, rt, fl, &[s1])?, call_self(b, rt, fl, &[s2])?);
                    Ok(b.emit_prim(rt, PrimOp::Add, &[v1, v2], i_f(), sp())?.1)
                },
                |b, rf| {
                    let s2 = shift(b, rf, pl[0], PrimOp::Sub, 2)?;
                    call_self(b, rf, fl, &[s2])
                },
            )
        },
    )?;
    b.set_region_results(rl, &[res_lf])?;

    // 3. Punctured guard `n <= 1 || n == 5` (`forall_holds(PC, [2, +inf)) == Some(false)`).
    let punc = it.intern("punctured");
    let (fp, rp, pp) = b.begin_function(punc, &ps1, true, sp())?;
    let (p1, p5v) = (int_c(b, rp, 1)?, int_c(b, rp, 5)?);
    let g_le1 = b.emit_prim(rp, PrimOp::Le, &[pp[0], p1], b_f(), sp())?.1;
    let g_eq5 = b.emit_prim(rp, PrimOp::Eq, &[pp[0], p5v], b_f(), sp())?.1;
    let g_base = b.emit_prim(rp, PrimOp::Or, &[g_le1, g_eq5], b_f(), sp())?.1;
    let res_p = emit_if(
        b,
        rp,
        g_base,
        |b, r| int_c(b, r, 3),
        |b, r| {
            let (s1, s2) = (
                shift(b, r, pp[0], PrimOp::Sub, 1)?,
                shift(b, r, pp[0], PrimOp::Sub, 2)?,
            );
            let (v1, v2) = (call_self(b, r, fp, &[s1])?, call_self(b, r, fp, &[s2])?);
            Ok(b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(rp, &[res_p])?;

    Ok(vec![lag5, two_lf, punc])
}

fn build_deep_and_param_sub_forms(
    b: &mut ModuleBuilder,
    it: &mut Interner,
) -> Result<(SymId, SymId), Box<dyn std::error::Error>> {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    // 1. 34 nested `Neg` ops (`depth > MAX_LINEAR_DEPTH = 32`).
    let deep_sym = it.intern("deep_neg");
    let (fd, rd, pd) = b.begin_function(deep_sym, &ps1, true, sp())?;
    let c1 = int_c(b, rd, 1)?;
    let le1 = b.emit_prim(rd, PrimOp::Le, &[pd[0], c1], b_f(), sp())?.1;
    let res_d = emit_if(
        b,
        rd,
        le1,
        |b, r| int_c(b, r, 1),
        |b, r| {
            let (s1, s2) = (
                shift(b, r, pd[0], PrimOp::Sub, 1)?,
                shift(b, r, pd[0], PrimOp::Sub, 2)?,
            );
            let (v1, v2) = (call_self(b, r, fd, &[s1])?, call_self(b, r, fd, &[s2])?);
            let mut cur = b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1;
            for _ in 0..34 {
                cur = b.emit_prim(r, PrimOp::Neg, &[cur], i_f(), sp())?.1;
            }
            Ok(cur)
        },
    )?;
    b.set_region_results(rd, &[res_d])?;

    // 2. `(f(n - 1) + f(n - 2)) - n` (`RegionParam` inside `linear_form` `PrimOp::Sub`).
    let sub_sym = it.intern("sub_param");
    let (fs, rs, ps) = b.begin_function(sub_sym, &ps1, true, sp())?;
    let c1s = int_c(b, rs, 1)?;
    let le1s = b.emit_prim(rs, PrimOp::Le, &[ps[0], c1s], b_f(), sp())?.1;
    let res_s = emit_if(
        b,
        rs,
        le1s,
        |b, r| int_c(b, r, 4),
        |b, r| {
            let (s1, s2) = (
                shift(b, r, ps[0], PrimOp::Sub, 1)?,
                shift(b, r, ps[0], PrimOp::Sub, 2)?,
            );
            let (v1, v2) = (call_self(b, r, fs, &[s1])?, call_self(b, r, fs, &[s2])?);
            let sum = b.emit_prim(r, PrimOp::Add, &[v1, v2], i_f(), sp())?.1;
            Ok(b.emit_prim(r, PrimOp::Sub, &[sum, ps[0]], i_f(), sp())?.1)
        },
    )?;
    b.set_region_results(rs, &[res_s])?;
    Ok((deep_sym, sub_sym))
}

#[test]
fn else_handle_calls_and_matrix_to_rolling_fallbacks_match_jit() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let eh_sym = build_else_body_calls(&mut b, &mut it)?;
    let g3_sym = build_3way_gamma_calls(&mut b, &mut it)?;
    let mut syms = vec![eh_sym, g3_sym];
    syms.extend(build_matrix_to_rolling_fallbacks(&mut b, &mut it)?);
    let (deep_sym, sub_sym) = build_deep_and_param_sub_forms(&mut b, &mut it)?;
    syms.extend([deep_sym, sub_sym]);
    let before = b.finish();

    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!(st.matrix_lowered, 0);
    assert_eq!(st.rolling_lowered, 7);
    for sym in syms {
        for q in [-1, 0, 1, 2, 5, 8] {
            assert_jit_eq(&before, &after, &it, sym, &[q])?;
        }
    }

    // Direct `path_conditions` with an unmapped child region breaks cleanly (`exact = false`).
    let mut b2 = ModuleBuilder::new();
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (fid, body, p) = b2.begin_function(it.intern("orphan_pc"), &ps1, false, sp())?;
    let bt = b2.emit_const(body, ConstVal::Bool(true), b_f(), sp())?.1;
    let (br0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(br0, &[p[0]])?;
    let (br1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (cnid, couts) = b2.emit_apply(br1, ApplyTarget::Direct(fid), &[p[0]], &[i_f()], sp())?;
    b2.set_region_results(br1, &couts)?;
    let gouts = b2.emit_gamma(body, bt, &[], &[br0, br1], &[i_f()], sp())?.1;
    b2.set_region_results(body, &gouts)?;
    let m2 = b2.finish();
    let empty_scan = BodyScan {
        parent: DenseMap::new(),
        else_parent: DenseMap::new(),
        calls: vec![cnid],
        max_path_calls: 0,
    };
    let resolve = |v: ValueId| v;
    let ctx = GuardCtx {
        module: &m2,
        rec_params: &[p[0]],
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    let pcs = path_conditions(&ctx, &mut arena, &empty_scan, body, &[(cnid, 0)]);
    assert_eq!(pcs.len(), 1);
    assert!(!pcs[0].exact);
    Ok(())
}

#[test]
fn plan_matrix_rejects_post_processing_and_trapping_ops_on_leaf_path() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps = [ParamSpec::named(it.intern("n"), i_f())];
    let mut syms = Vec::new();
    for (name, add_post, leaf_trap, parent_trap) in [
        ("fib_post", true, false, false),
        ("fib_leaf_trap", false, true, false),
        ("fib_parent_trap", false, false, true),
    ] {
        let sym = it.intern(name);
        syms.push(sym);
        let (fid, body, p) = b.begin_function(sym, &ps, true, sp())?;
        let n = p[0];
        let c1 = b
            .emit_const(body, ConstVal::Int(Int::from(1)), i_f(), sp())?
            .1;
        let c2 = b
            .emit_const(body, ConstVal::Int(Int::from(2)), i_f(), sp())?
            .1;
        let cond = b.emit_prim(body, PrimOp::Le, &[n, c1], b_f(), sp())?.1;
        let (b_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let nm1 = b.emit_prim(b_else, PrimOp::Sub, &[n, c1], i_f(), sp())?.1;
        let nm2 = b.emit_prim(b_else, PrimOp::Sub, &[n, c2], i_f(), sp())?.1;
        let o1 = b
            .emit_apply(b_else, ApplyTarget::Direct(fid), &[nm1], &[i_f()], sp())?
            .1[0];
        let o2 = b
            .emit_apply(b_else, ApplyTarget::Direct(fid), &[nm2], &[i_f()], sp())?
            .1[0];
        let sum = b.emit_prim(b_else, PrimOp::Add, &[o1, o2], i_f(), sp())?.1;
        if leaf_trap {
            let _ = b.emit_prim(b_else, PrimOp::Div, &[n, c1], i_f(), sp())?;
        }
        b.set_region_results(b_else, &[sum])?;
        let (b_then, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b_then, &[n])?;
        let g_out = b
            .emit_gamma(body, cond, &[], &[b_else, b_then], &[i_f()], sp())?
            .1[0];
        if parent_trap {
            let _ = b.emit_prim(body, PrimOp::Div, &[n, c1], i_f(), sp())?;
        }
        let res = if add_post {
            b.emit_prim(body, PrimOp::Add, &[g_out, c1], i_f(), sp())?.1
        } else {
            g_out
        };
        b.set_region_results(body, &[res])?;
    }
    let before = b.finish();
    let mut after = before.clone();
    let st = rec_dp_module(&mut after, &it, &RecDpConfig::default())?;
    assert_eq!(st.matrix_lowered, 0);
    assert_eq!(st.rolling_lowered, 3);
    for sym in syms {
        for q in [-1, 0, 1, 2, 5, 7] {
            assert_jit_eq(&before, &after, &it, sym, &[q])?;
        }
    }
    use super::DpMode;
    use super::analyze_domain::{DomainInput, plan_domain};
    use super::guard::DimRange;
    let f0 = zed_zir::FuncId(0);
    let body0 = before.funcs.get(f0).ok_or("f0")?.body;
    let scan0 = super::analyze::scan_body(&before, f0, body0).map_err(|_| "scan0")?;
    let leaf0 = before.nodes.get(scan0.calls[0]).ok_or("c0")?.region;
    let p0 = before.regions.get(body0).ok_or("r0")?.params[0];
    let resolve = |v: ValueId| v;
    let ctx = GuardCtx {
        module: &before,
        rec_params: &[p0],
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    let calls0 = [(scan0.calls[0], 0), (scan0.calls[1], 1)];
    let pcs0 = path_conditions(&ctx, &mut arena, &scan0, body0, &calls0);
    let (deps0, doms0) = ([vec![1], vec![2]], [ParamDomain(DimRange::FULL)]);
    let mut bad_p = DenseMap::new();
    bad_p.insert(leaf0, (zed_zir::NodeId(999), 0));
    for parent in [DenseMap::new(), bad_p] {
        let sc = BodyScan {
            parent,
            else_parent: DenseMap::new(),
            calls: scan0.calls.clone(),
            max_path_calls: 0,
        };
        let inp = DomainInput {
            body: body0,
            scan: &sc,
            pcs: &pcs0,
            calls: &calls0,
            deps: &deps0,
            rec_pos: &[0],
            doms: &doms0,
        };
        assert_eq!(
            plan_domain(&ctx, &mut arena, &inp).map_err(|_| "dp")?.mode,
            DpMode::Rolling
        );
    }
    Ok(())
}

//! Targeted branch-coverage tests for `rc_dismantle`, `rc_dismantle_layout`,
//! `rc_dismantle_else`, `rc_restitute_else`, `rc_restitute_gamma`, and `rc_restitute_plan`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn restitute_else_gamma_and_plan_remaining_branches() -> TestRes {
    let mut interner = Interner::new();
    let oob = interner.intern("outOfBounds");
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let spent = interner.intern("spentErr");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let arr2_t = ZirType::Array(Box::new(arr_t.clone()));
    let arr2_f = EdgeFact::typed(arr2_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let spent_f = EdgeFact::typed(ZirType::Atom(Some(spent)));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let arr2_oob_f = EdgeFact::typed(ZirType::Union(vec![arr2_t, ZirType::Atom(Some(oob))]));
    let arr_3err_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
        ZirType::Atom(Some(spent)),
    ]));
    let arr_2err_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t,
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));

    let mut b = ModuleBuilder::new();

    // Helper callee 1: `#nf` untouched, `#bad` untouched, `#spent` SPENT.
    let (fid_3err, r3e, p3e) = b.begin_function(
        interner.intern("callee_3err"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (b30, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c3nf) = b.emit_const(b30, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b30, &[c3nf])?;
    let (b31, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c3bad) = b.emit_const(b31, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(b31, &[c3bad])?;
    let (b32, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _ap3) = b.emit_prim(b32, PrimOp::ArrayPush, &[p3e[0], p3e[1]], arr_f.clone(), sp)?;
    let (_, c3sp) = b.emit_const(b32, ConstVal::Atom(spent), spent_f.clone(), sp)?;
    b.set_region_results(b32, &[c3sp])?;
    let (b33, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap3ok) = b.emit_prim(b33, PrimOp::ArrayPush, &[p3e[0], p3e[1]], arr_f.clone(), sp)?;
    b.set_region_results(b33, &[ap3ok])?;
    let (_, g3e) = b.emit_gamma(
        r3e,
        p3e[1],
        &[],
        &[b30, b31, b32, b33],
        std::slice::from_ref(&arr_3err_f),
        sp,
    )?;
    b.set_region_results(r3e, &[g3e[0]])?;

    // Helper callee 2: `#nf` untouched, `#bad` untouched (zero spent atoms).
    let (fid_2err, r2e, p2e) = b.begin_function(
        interner.intern("callee_2err"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (b20, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2nf) = b.emit_const(b20, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b20, &[c2nf])?;
    let (b21, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2bad) = b.emit_const(b21, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(b21, &[c2bad])?;
    let (b22, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ap2ok) = b.emit_prim(b22, PrimOp::ArrayPush, &[p2e[0], p2e[1]], arr_f.clone(), sp)?;
    b.set_region_results(b22, &[ap2ok])?;
    let (_, g2e) = b.emit_gamma(
        r2e,
        p2e[1],
        &[],
        &[b20, b21, b22],
        std::slice::from_ref(&arr_2err_f),
        sp,
    )?;
    b.set_region_results(r2e, &[g2e[0]])?;

    // 3. `rc_restitute_else.rs` (243, 254, 398-400, 416) using FRESH owned local `a0 = ArrayMake`!
    let (_, r_re_fwd, p_rf) = b.begin_function(
        interner.intern("restitute_else_fwd_dead_and_unhandled"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, a0_rf) = b.emit_prim(r_re_fwd, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    let (eb_rf, ebp_rf) =
        b.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, c_rf) = b.emit_apply(
        eb_rf,
        ApplyTarget::Direct(fid_3err),
        &[ebp_rf[0], p_rf[0]],
        std::slice::from_ref(&arr_3err_f),
        sp,
    )?;
    b.set_region_results(eb_rf, &[c_rf[0]])?;
    let (ha_rf_nf, hap_rf_nf) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(nf_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(ha_rf_nf, &[hap_rf_nf[1]])?;
    let (ha_rf_sp, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(spent_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
    )?;
    let (_, fb_rf) = b.emit_prim(ha_rf_sp, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha_rf_sp, &[fb_rf])?;
    let (_, eh_rf) = b.emit_else_handle(
        r_re_fwd,
        eb_rf,
        &[
            ElseArm {
                atom: nf,
                handler: ha_rf_nf,
            },
            ElseArm {
                atom: spent,
                handler: ha_rf_sp,
            },
        ],
        None,
        &[a0_rf],
        std::slice::from_ref(&arr_3err_f),
        sp,
    )?;
    b.set_region_results(r_re_fwd, &[eh_rf[0]])?;

    // 3b. `rc_restitute_else.rs` rejections (51, 243, 250, 254, 257, 288, 293, 296) on FRESH owned local `a0`!
    for case_i in 0..8usize {
        let (_, r, p) = b.begin_function(
            interner.intern(&format!("re_else_rej_{case_i}")),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, a0) = b.emit_prim(r, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
        let (_, outer_a) = b.emit_prim(r, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        match case_i {
            0 => b.set_region_results(eb, &[outer_a])?, // line 51
            1 => {
                // used AFTER call directly (line 250)
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[a0, p[0], p[0]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                let (_, _ln) = b.emit_prim(eb, PrimOp::ArrayLen, &[a0], int_f.clone(), sp)?;
                b.set_region_results(eb, &[s])?;
            }
            2 => {
                // owned BEFORE call (line 257)
                let (_, _ap) =
                    b.emit_prim(eb, PrimOp::ArrayPush, &[a0, p[0]], arr_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[a0, p[0], p[0]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s])?;
            }
            6 => {
                // `tags.is_empty()` (`ArrayPush` -> line 243)
                let (_, ap) = b.emit_prim(eb, PrimOp::ArrayPush, &[a0, p[0]], arr_f.clone(), sp)?;
                b.set_region_results(eb, &[ap])?;
            }
            7 => {
                // nested Gamma mentioning `a0` AFTER `ArraySet` (`node_children_mention` -> line 254!)
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[a0, p[0], p[0]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, _ln) = b.emit_prim(gb0, PrimOp::ArrayLen, &[a0], int_f.clone(), sp)?;
                b.set_region_results(gb0, &[p[0]])?;
                let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                b.set_region_results(gb1, &[p[0]])?;
                let (_, _) =
                    b.emit_gamma(eb, p[1], &[], &[gb0, gb1], std::slice::from_ref(&int_f), sp)?;
                b.set_region_results(eb, &[s])?;
            }
            _ => {
                let (_, c) = b.emit_apply(
                    eb,
                    ApplyTarget::Direct(fid_3err),
                    &[a0, p[0]],
                    std::slice::from_ref(&arr_3err_f),
                    sp,
                )?;
                b.set_region_results(eb, &[c[0]])?;
            }
        }
        let (ha, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(spent_f.clone())])?;
        if case_i == 3 {
            b.set_region_results(ha, &[a0])?; // spent arm uses a0 -> line 288
        } else {
            let (_, fb) = b.emit_prim(ha, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
            b.set_region_results(ha, &[fb])?;
        }
        let def_arm = if case_i == 4 || case_i == 5 {
            let (df, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
            )?;
            if case_i == 4 {
                b.set_region_results(df, &[a0])?; // default arm uses a0 -> line 293
            } else {
                let (_, fb) = b.emit_prim(df, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
                b.set_region_results(df, &[fb])?; // default arm w/ uncovered untouched tags -> line 296
            }
            Some(df)
        } else {
            None
        };
        let (_, eho) = b.emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: spent,
                handler: ha,
            }],
            def_arm,
            &[],
            std::slice::from_ref(&arr_3err_f),
            sp,
        )?;
        b.set_region_results(r, &[eho[0]])?;
    }

    // 3c. `rc_restitute_gamma.rs` (95, 163, 166) + `rc_restitute_plan.rs` (2-slot ArraySet unhandled!).
    let (_, r_rg, p_rg) = b.begin_function(
        interner.intern("gamma_and_2slot_restitute"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr2_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    // fwd_slots.len() == 2 (line 95)
    let (_, as1) = b.emit_prim(
        r_rg,
        PrimOp::ArraySet,
        &[p_rg[0], p_rg[5], p_rg[5]],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, is1) = b.emit_prim(r_rg, PrimOp::AtomIs(oob), &[as1], bool_f.clone(), sp)?;
    let (g95_0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fb95) = b.emit_prim(g95_0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(g95_0, &[fb95])?;
    let (g95_1, gp95_1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(g95_1, &[gp95_1[0]])?;
    let (_, _o95) = b.emit_gamma(
        r_rg,
        is1,
        &[p_rg[0], p_rg[0]],
        &[g95_0, g95_1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // source_node takes p_rg[1] twice (line 163)
    let (_, as2) = b.emit_prim(
        r_rg,
        PrimOp::ArraySet,
        &[p_rg[1], p_rg[5], p_rg[1]],
        arr_oob_f,
        sp,
    )?;
    let (_, is2) = b.emit_prim(r_rg, PrimOp::AtomIs(oob), &[as2], bool_f.clone(), sp)?;
    let (g163_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fb163) = b.emit_prim(g163_0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(g163_0, &[fb163])?;
    let (g163_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g163_1, &[p_rg[1]])?;
    let (_, _o163) = b.emit_gamma(
        r_rg,
        is2,
        &[],
        &[g163_0, g163_1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // Gamma guard AtomIs(nf) on 2-tag callee fid_2err (line 166)
    let (_, c166) = b.emit_apply(
        r_rg,
        ApplyTarget::Direct(fid_2err),
        &[p_rg[2], p_rg[5]],
        std::slice::from_ref(&arr_2err_f),
        sp,
    )?;
    let (_, is3) = b.emit_prim(r_rg, PrimOp::AtomIs(nf), &[c166[0]], bool_f, sp)?;
    let (g166_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fb166) = b.emit_prim(g166_0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(g166_0, &[fb166])?;
    let (g166_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g166_1, &[p_rg[2]])?;
    let (_, _o166) = b.emit_gamma(
        r_rg,
        is3,
        &[],
        &[g166_0, g166_1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 2-slot ArraySet (slot 0 = arr2, slot 2 = arr) inside ElseHandle with empty arms -> register_restituted_call twice!
    let (eb2s, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, as2s) = b.emit_prim(
        eb2s,
        PrimOp::ArraySet,
        &[p_rg[3], p_rg[5], p_rg[4]],
        arr2_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb2s, &[as2s])?;
    let (_, o2s) = b.emit_else_handle(
        r_rg,
        eb2s,
        &[],
        None,
        &[],
        std::slice::from_ref(&arr2_oob_f),
        sp,
    )?;
    b.set_region_results(r_rg, &[o2s[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(plan.restitute_count() >= 1);
    Ok(())
}

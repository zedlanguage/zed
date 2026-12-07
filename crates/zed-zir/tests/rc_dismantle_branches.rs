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
fn dismantle_and_restitute_remaining_planner_branches() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_miss = interner.intern("missing");
    let oob = interner.intern("outOfBounds");
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let spent = interner.intern("spentErr");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t.clone());
    let outer_rec_t = ZirType::Record(vec![(f_xs, rec_t.clone()), (f_ys, arr_t.clone())]);
    let outer_rec_f = EdgeFact::typed(outer_rec_t);
    let tup_t = ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]);
    let tup_f = EdgeFact::typed(tup_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let spent_f = EdgeFact::typed(ZirType::Atom(Some(spent)));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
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

    // 1. `rc_dismantle.rs` (212, 218, 224, 264, 273, 282) + `rc_dismantle_layout.rs` (212, 256):
    //    - Dup + double Drop on Record;
    //    - RecordGet(missing); two RecordWith on same base; RecordWith with candidate Record as rhs;
    //    - RecordWith on Tuple (!layout.is_record -> line 212);
    //    - 2-step RecordWith chain where intermediate r1 is Duped (line 256);
    //    - Dying Record inside a restituted ElseHandler (line 224 `_ => {}`).
    let (_, r1, p1) = b.begin_function(
        interner.intern("dismantle_scan_edges"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(outer_rec_f.clone()),
            ParamSpec::new(tup_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    // Dup + two RecordWith on fresh `rec_dup` (rc_dismantle.rs:209, 270) + RecordWith rhs = fresh `rec_rhs` (279).
    let (_, rec_dup) = b.emit_prim(r1, PrimOp::RecordMake, &[p1[4], p1[4]], rec_f.clone(), sp)?;
    let (_, _w1a) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_xs),
        &[rec_dup, p1[4]],
        rec_f.clone(),
        sp,
    )?;
    let (_, _w1b) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_ys),
        &[rec_dup, p1[4]],
        rec_f.clone(),
        sp,
    )?;
    let (_, rec_rhs) = b.emit_prim(r1, PrimOp::RecordMake, &[p1[4], p1[4]], rec_f.clone(), sp)?;
    let (_, _w_rhs) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_xs),
        &[p1[2], rec_rhs],
        outer_rec_f,
        sp,
    )?;
    // RecordGet(missing) on fresh record (line 261).
    let (_, rec_m) = b.emit_prim(r1, PrimOp::RecordMake, &[p1[4], p1[4]], rec_f.clone(), sp)?;
    let (_, _bad_g) = b.emit_prim(r1, PrimOp::RecordGet(f_miss), &[rec_m], arr_f.clone(), sp)?;
    // RecordWith on fresh Tuple (rc_dismantle_layout.rs:212).
    let (_, tup_f0) = b.emit_prim(r1, PrimOp::TupleMake, &[p1[4], p1[5]], tup_f.clone(), sp)?;
    let (_, _tw) = b.emit_prim(r1, PrimOp::RecordWith(f_xs), &[tup_f0, p1[4]], tup_f, sp)?;
    // 2-step RecordWith chain where step 2 references missing field `f_miss` (rc_dismantle_layout.rs:248).
    let (_, rec_ch) = b.emit_prim(r1, PrimOp::RecordMake, &[p1[4], p1[4]], rec_f.clone(), sp)?;
    let (_, gx_ch) = b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[rec_ch], arr_f.clone(), sp)?;
    let (_, gx_p) = b.emit_prim(r1, PrimOp::ArrayPush, &[gx_ch, p1[5]], arr_f.clone(), sp)?;
    let (_, rw_mid) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_xs),
        &[rec_ch, gx_p],
        rec_f.clone(),
        sp,
    )?;
    let (_, rw_end) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_miss),
        &[rw_mid, p1[4]],
        rec_f.clone(),
        sp,
    )?;
    b.set_region_results(r1, &[rw_end])?;

    // Dying Record inside a restituted ElseHandler (hits `rc_dismantle.rs:224` `_ => {}` on Restitute!).
    let (_, r_rest_rec, p_rr) = b.begin_function(
        interner.intern("dying_rec_in_restituted_handler"),
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb_rr, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, s_rr) = b.emit_prim(
        eb_rr,
        PrimOp::ArraySet,
        &[p_rr[0], p_rr[1], p_rr[1]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(eb_rr, &[s_rr])?;
    let (ha_rr, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
    let (_, rec_h) = b.emit_prim(
        ha_rr,
        PrimOp::RecordMake,
        &[p_rr[0], p_rr[0]],
        rec_f.clone(),
        sp,
    )?;
    let (_, g_h) = b.emit_prim(ha_rr, PrimOp::RecordGet(f_xs), &[rec_h], arr_f.clone(), sp)?;
    let (_, p_h) = b.emit_prim(ha_rr, PrimOp::ArrayPush, &[g_h, p_rr[1]], arr_f.clone(), sp)?;
    b.set_region_results(ha_rr, &[p_h])?;
    let (_, eh_rr) = b.emit_else_handle(
        r_rest_rec,
        eb_rr,
        &[ElseArm {
            atom: oob,
            handler: ha_rr,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(r_rest_rec, &[eh_rr[0]])?;

    // 2. `rc_dismantle_else.rs`: ALL missed branches (56, 67, 121, 160, 163, 166, 300, 311,
    //    320, 331, 338, 347, 373, 394, 412, 418, 431, 434, 438, 442)!
    // 2a. Valid default_arm catching `#bad` (all_untouched = true -> line 166)!
    let (_, r_de_ok, p_do) = b.begin_function(
        interner.intern("else_shell_default_ok"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (eb_do, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, g_do) = b.emit_prim(
        eb_do,
        PrimOp::RecordGet(f_xs),
        &[p_do[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, c_do) = b.emit_apply(
        eb_do,
        ApplyTarget::Direct(fid_2err),
        &[g_do, p_do[1]],
        std::slice::from_ref(&arr_2err_f),
        sp,
    )?;
    b.set_region_results(eb_do, &[c_do[0]])?;
    let (ha_do, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, gh_do) = b.emit_prim(
        ha_do,
        PrimOp::RecordGet(f_xs),
        &[p_do[0]],
        arr_f.clone(),
        sp,
    )?;
    // Also read unrelated field `f_ys` in explicit handler -> hits line 431 (`continue`)!
    let (_, _gy_do) = b.emit_prim(
        ha_do,
        PrimOp::RecordGet(f_ys),
        &[p_do[0]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(ha_do, &[gh_do])?;
    let (ha_do_sp, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(spent_f.clone())])?;
    let (_, fb_do_sp) = b.emit_prim(ha_do_sp, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(ha_do_sp, &[fb_do_sp])?;
    let (def_do, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f.clone())])?;
    let (_, gd_do) = b.emit_prim(
        def_do,
        PrimOp::RecordGet(f_xs),
        &[p_do[0]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(def_do, &[gd_do])?;
    let (_, eh_do) = b.emit_else_handle(
        r_de_ok,
        eb_do,
        &[
            ElseArm {
                atom: nf,
                handler: ha_do,
            },
            ElseArm {
                atom: spent,
                handler: ha_do_sp,
            },
        ],
        Some(def_do),
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, rw_do) = b.emit_prim(
        r_de_ok,
        PrimOp::RecordWith(f_xs),
        &[p_do[0], eh_do[0]],
        rec_f.clone(),
        sp,
    )?;
    b.set_region_results(r_de_ok, &[rw_do])?;

    // 2b. `last_slot_read >= eh_pos` (line 56), `RecordWith` wrong field (lines 67, 121),
    //     `RecordWith` missing field (line 117?), `w_pos < eh_pos` (`_ => None` line 121),
    //     and `default_arm` rejections (160, 163)! All on FRESH `st = RecordMake` (`AliasClass::Fresh`)!
    for (case_i, name) in [
        "post_read",
        "wrong_with",
        "def_spent_get",
        "def_partial_noget",
        "with_miss_field",
        "with_before_else",
    ]
    .iter()
    .enumerate()
    {
        let (_, r, p) = b.begin_function(
            interner.intern(&format!("de_rej_{name}")),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, st) = b.emit_prim(r, PrimOp::RecordMake, &[p[0], p[0]], rec_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        let res_eb = if case_i == 2 || case_i == 3 {
            b.emit_apply(
                eb,
                ApplyTarget::Direct(fid_3err),
                &[gx, p[1]],
                std::slice::from_ref(&arr_3err_f),
                sp,
            )?
            .1[0]
        } else {
            b.emit_prim(
                eb,
                PrimOp::ArraySet,
                &[gx, p[1], p[1]],
                arr_oob_f.clone(),
                sp,
            )?
            .1
        };
        b.set_region_results(eb, &[res_eb])?;
        let arm_atom = if case_i == 2 || case_i == 3 { nf } else { oob };
        let arm_f = if case_i == 2 || case_i == 3 {
            nf_f.clone()
        } else {
            oob_f.clone()
        };
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(arm_f)])?;
        let (_, gh) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        b.set_region_results(ha, &[gh])?;
        let def_arm = if case_i == 2 || case_i == 3 {
            let (df, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
            )?;
            let dv = if case_i == 2 {
                b.emit_prim(df, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?
                    .1
            } else {
                b.emit_prim(df, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?
                    .1
            };
            b.set_region_results(df, &[dv])?;
            Some(df)
        } else {
            None
        };
        if case_i == 5 {
            // `with_before_else`: RecordWith before ElseHandle? No, RecordWith consumes `st` -> Dup.
            // To hit `_ => None` at line 121 without Dup: have `with_node: None, drop_site: None` (st unused? no)
            // OR `with_node: Some(w_pos < eh_pos)`: if `st` is used in RecordWith BEFORE ElseHandle, it gets Duped!
            // Instead: use `Tuple` with `RecordWith` so `trace_record_with_refill_mask` returns `None` (`117?`)!
            let (_, eho) = b.emit_else_handle(
                r,
                eb,
                &[ElseArm {
                    atom: arm_atom,
                    handler: ha,
                }],
                def_arm,
                &[],
                std::slice::from_ref(&arr_f),
                sp,
            )?;
            let (_, rw_m) = b.emit_prim(
                r,
                PrimOp::RecordWith(f_miss),
                &[st, eho[0]],
                rec_f.clone(),
                sp,
            )?;
            b.set_region_results(r, &[rw_m])?;
        } else {
            let (_, eho) = b.emit_else_handle(
                r,
                eb,
                &[ElseArm {
                    atom: arm_atom,
                    handler: ha,
                }],
                def_arm,
                &[],
                std::slice::from_ref(&arr_f),
                sp,
            )?;
            match case_i {
                0 => {
                    let (_, _post_g) =
                        b.emit_prim(r, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                    b.set_region_results(r, &[eho[0]])?;
                }
                1 => {
                    let (_, rw_bad) = b.emit_prim(
                        r,
                        PrimOp::RecordWith(f_ys),
                        &[st, eho[0]],
                        rec_f.clone(),
                        sp,
                    )?;
                    b.set_region_results(r, &[rw_bad])?;
                }
                4 => {
                    let (_, rw_m) = b.emit_prim(
                        r,
                        PrimOp::RecordWith(f_miss),
                        &[st, eho[0]],
                        rec_f.clone(),
                        sp,
                    )?;
                    b.set_region_results(r, &[rw_m])?;
                }
                _ => {
                    let (_, rw_ok) = b.emit_prim(
                        r,
                        PrimOp::RecordWith(f_xs),
                        &[st, eho[0]],
                        rec_f.clone(),
                        sp,
                    )?;
                    b.set_region_results(r, &[rw_ok])?;
                }
            }
        }
    }

    // 2c. `find_else_body_dismantle_call` & `find_single_body_agg_get` rejections (300,311,320,331,337,347,373,383,393)
    //     all using FRESH `st = RecordMake` (`AliasClass::Fresh`)!
    for case_i in 0..10usize {
        let (_, r, p) = b.begin_function(
            interner.intern(&format!("de_body_rej_{case_i}")),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, st) = b.emit_prim(r, PrimOp::RecordMake, &[p[0], p[0]], rec_f.clone(), sp)?;
        let (_, outer_v) = b.emit_prim(r, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        match case_i {
            0 => {
                // 2 results (line 300)
                let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[gx, p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s, p[1]])?;
            }
            1 => {
                // returns outer_v (def.region != body -> line 311)
                let (_, _gx) =
                    b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(eb, &[outer_v])?;
            }
            2 => {
                // passes gx twice to ArraySet (call_slot.is_some() -> line 320)
                let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, s) =
                    b.emit_prim(eb, PrimOp::ArraySet, &[gx, p[1], gx], arr_oob_f.clone(), sp)?;
                b.set_region_results(eb, &[s])?;
            }
            3 => {
                // Dup(gx) BEFORE ArraySet (use gx AFTER ArraySet -> rc_insert emits Dup(gx) before ArraySet -> line 329!)
                let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[gx, p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                let (_, _ap) =
                    b.emit_prim(eb, PrimOp::ArrayPush, &[gx, p[1]], arr_f.clone(), sp)?;
                b.set_region_results(eb, &[s])?;
            }
            4 => {
                // gx live after Borrowed `ArrayLen(gx)` (no Dup -> hits `is_live_after` line 337!)
                let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, l1) = b.emit_prim(eb, PrimOp::ArrayLen, &[gx], int_f.clone(), sp)?;
                let (_, _l2) = b.emit_prim(eb, PrimOp::ArrayLen, &[gx], int_f.clone(), sp)?;
                b.set_region_results(eb, &[l1])?;
            }
            5 => {
                // borrowed ArrayLen(gx) BEFORE ArraySet (line 347)
                let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, ln) = b.emit_prim(eb, PrimOp::ArrayLen, &[gx], int_f.clone(), sp)?;
                let (_, s) =
                    b.emit_prim(eb, PrimOp::ArraySet, &[gx, ln, p[1]], arr_oob_f.clone(), sp)?;
                b.set_region_results(eb, &[s])?;
            }
            6 => {
                // nested Gamma inside ElseBody mentioning st (line 373)
                let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, gx0) =
                    b.emit_prim(gb0, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(gb0, &[gx0])?;
                let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, gx1) =
                    b.emit_prim(gb1, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(gb1, &[gx1])?;
                let (_, go) =
                    b.emit_gamma(eb, p[2], &[], &[gb0, gb1], std::slice::from_ref(&arr_f), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[go[0], p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s])?;
            }
            7 => {
                // st passed to Borrowed non-projection (`ArrayLen(st)` -> NO Dup -> hits line 393!)
                let (_, _l) = b.emit_prim(eb, PrimOp::ArrayLen, &[st], int_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[outer_v, p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s])?;
            }
            8 => {
                // RecordGet(f_miss) inside ElseBody (hits `layout.field_for_op(op)?` line 383!)
                let (_, gm) =
                    b.emit_prim(eb, PrimOp::RecordGet(f_miss), &[st], arr_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[gm, p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s])?;
            }
            _ => {
                // RecordGet(f_xs) but result call does NOT use gx (call_slot? -> line 325)
                let (_, _gx) =
                    b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, s) = b.emit_prim(
                    eb,
                    PrimOp::ArraySet,
                    &[outer_v, p[1], p[1]],
                    arr_oob_f.clone(),
                    sp,
                )?;
                b.set_region_results(eb, &[s])?;
            }
        }
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
        let (_, gh) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        if case_i == 0 {
            b.set_region_results(ha, &[gh, p[1]])?;
            let (_, eho) = b.emit_else_handle(
                r,
                eb,
                &[ElseArm {
                    atom: oob,
                    handler: ha,
                }],
                None,
                &[],
                &[arr_f.clone(), int_f.clone()],
                sp,
            )?;
            b.set_region_results(r, &[eho[0]])?;
        } else {
            b.set_region_results(ha, &[gh])?;
            let out_f = if case_i == 4 {
                EdgeFact::unknown()
            } else {
                arr_f.clone()
            };
            let (_, eho) = b.emit_else_handle(
                r,
                eb,
                &[ElseArm {
                    atom: oob,
                    handler: ha,
                }],
                None,
                &[],
                std::slice::from_ref(&out_f),
                sp,
            )?;
            b.set_region_results(r, &[eho[0]])?;
        }
    }

    // 2d. `check_handler_agg_access` rejections (412, 418, 429?, 434, 438, 442) on FRESH `st = RecordMake`!
    for case_i in 0..7usize {
        let (_, r, p) = b.begin_function(
            interner.intern(&format!("de_ha_rej_{case_i}")),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, st) = b.emit_prim(r, PrimOp::RecordMake, &[p[0], p[0]], rec_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, gx) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        let (_, s) = b.emit_prim(
            eb,
            PrimOp::ArraySet,
            &[gx, p[1], p[1]],
            arr_oob_f.clone(),
            sp,
        )?;
        b.set_region_results(eb, &[s])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
        let mut def_arm = None;
        let out_ty = match case_i {
            0 => {
                // handler returns st directly (line 412 + line 136?)
                b.set_region_results(ha, &[st])?;
                EdgeFact::typed(ZirType::Unknown)
            }
            1 => {
                // handler has nested Gamma mentioning st (line 418)
                let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, g0) =
                    b.emit_prim(gb0, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(gb0, &[g0])?;
                let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                let (_, g1) =
                    b.emit_prim(gb1, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(gb1, &[g1])?;
                let (_, go) =
                    b.emit_gamma(ha, p[2], &[], &[gb0, gb1], std::slice::from_ref(&arr_f), sp)?;
                b.set_region_results(ha, &[go[0]])?;
                arr_f.clone()
            }
            2 => {
                // handler reads st.xs TWICE (line 434)
                let (_, g1) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, g2) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, l2) = b.emit_prim(ha, PrimOp::ArrayLen, &[g2], int_f.clone(), sp)?;
                let (_, o) = b.emit_prim(ha, PrimOp::ArrayPush, &[g1, l2], arr_f.clone(), sp)?;
                b.set_region_results(ha, &[o])?;
                arr_f.clone()
            }
            3 => {
                // handler has UNUSED RecordGet(f_xs) (line 438)
                let (_, _unused) =
                    b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                let (_, fb) = b.emit_prim(ha, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
                b.set_region_results(ha, &[fb])?;
                arr_f.clone()
            }
            4 => {
                // handler passes st to Borrowed non-projection (`ArrayLen(st)` -> NO Dup -> hits line 441!)
                let (_, _l) = b.emit_prim(ha, PrimOp::ArrayLen, &[st], int_f.clone(), sp)?;
                let (_, fb) = b.emit_prim(ha, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
                b.set_region_results(ha, &[fb])?;
                arr_f.clone()
            }
            5 => {
                // handler reads missing field `f_miss` (line 429?)
                let (_, gm) =
                    b.emit_prim(ha, PrimOp::RecordGet(f_miss), &[st], arr_f.clone(), sp)?;
                b.set_region_results(ha, &[gm])?;
                arr_f.clone()
            }
            _ => {
                // default_arm passes st to Borrowed non-projection -> NO Dup -> hits `line 144?`!
                let (_, gh) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
                b.set_region_results(ha, &[gh])?;
                let (df, _) = b.create_region(
                    RegionKind::ElseHandler,
                    &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
                )?;
                let (_, _dl) = b.emit_prim(df, PrimOp::ArrayLen, &[st], int_f.clone(), sp)?;
                let (_, fb) = b.emit_prim(df, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
                b.set_region_results(df, &[fb])?;
                def_arm = Some(df);
                arr_f.clone()
            }
        };
        let (_, eho) = b.emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            def_arm,
            &[],
            std::slice::from_ref(&out_ty),
            sp,
        )?;
        b.set_region_results(r, &[eho[0]])?;
    }

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(plan.dismantle_take_count() >= 1);
    assert!(plan.restitute_count() >= 1);
    Ok(())
}

//! Targeted branch-coverage sweep for `zed-zir` §2.4.1 outcome analysis /
//! restitution and §2.4.2 residual-shell dismantling + verifier edge cases.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn sweep_outcomes_row_map_atoms_and_gamma_else_restitute_branches() -> TestRes {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let bad = interner.intern("badKey");
    let oob = interner.intern("outOfBounds");
    let empty = interner.intern("empty");
    let port_s = interner.intern("io");
    let sp = Span::synthetic();

    let int_f = bounded(0, 100);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let empty_f = EdgeFact::typed(ZirType::Atom(Some(empty)));
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let any_atom_f = EdgeFact::typed(ZirType::Atom(None));
    let map_nf_f = EdgeFact::typed(ZirType::Union(vec![map_t.clone(), ZirType::Atom(Some(nf))]));
    let two_err_f = EdgeFact::typed(ZirType::Union(vec![
        map_t.clone(),
        ZirType::Atom(Some(nf)),
        ZirType::Atom(Some(bad)),
    ]));
    let arr_oob_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(oob)),
    ]));
    let pop_t = ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]);
    let pop_ret_f = EdgeFact::typed(ZirType::Union(vec![pop_t, ZirType::Atom(Some(empty))]));

    let mut b = ModuleBuilder::new();

    // 1. Callee with DIRECT owned Gamma-forwarded param (`gp[0]` directly consumed by MapSet!).
    //    Hits `rc_outcomes_row.rs` push_gamma_row_steps `fwd == vid` + closure AND `rc_outcomes_map.rs:348`!
    let (fid_g_fwd, r1, p1) = b.begin_function(
        interner.intern("callee_gamma_fwd_owned"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (b1a, bp1a) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, cnf1) = b.emit_const(b1a, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(b1a, &[cnf1])?;
    let (b1b, bp1b) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(map_f.clone())])?;
    let (_, ms1) = b.emit_prim(
        b1b,
        PrimOp::MapSet,
        &[bp1b[0], p1[1], p1[1]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(b1b, &[ms1])?;
    let _ = bp1a;
    let (_, g1) = b.emit_gamma(
        r1,
        p1[2],
        &[p1[0]],
        &[b1a, b1b],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(r1, &[g1[0]])?;

    // 2. Callee with Owned param forwarded into ElseHandle WITH default_arm (sibling branch returns p -> Owned!).
    //    Also covers `rc_outcomes_row.rs:349-384, 435, 457-462` & `rc_outcomes_map.rs:378-391`!
    let (fid_e_fwd, r2, p2) = b.begin_function(
        interner.intern("callee_else_fwd_default"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (b2_ret, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ms2) = b.emit_prim(
        b2_ret,
        PrimOp::MapSet,
        &[p2[0], p2[1], p2[1]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(b2_ret, &[ms2])?;
    let (b2_eh, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb2, ebp2) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, c2) = b.emit_apply(
        eb2,
        ApplyTarget::Direct(fid_g_fwd),
        &[ebp2[0], p2[1], p2[2]],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(eb2, &[c2[0]])?;
    let (ha2, hap2) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(nf_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, cbad2) = b.emit_const(ha2, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(ha2, &[cbad2])?;
    let (def2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(bad_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (_, cbad2d) = b.emit_const(def2, ConstVal::Atom(bad), bad_f.clone(), sp)?;
    b.set_region_results(def2, &[cbad2d])?;
    let _ = hap2;
    let (_, eh2) = b.emit_else_handle(
        b2_eh,
        eb2,
        &[ElseArm {
            atom: nf,
            handler: ha2,
        }],
        Some(def2),
        &[p2[0]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(b2_eh, &[eh2[0]])?;
    let (_, g2) = b.emit_gamma(
        r2,
        p2[2],
        &[],
        &[b2_ret, b2_eh],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(r2, &[g2[0]])?;

    // 3. Callee with outer-const atom, outer non-atom result, duplicate forwarded Gamma/Else,
    //    scrutinee==vid, LoadParam, earlier ElseHandle, Theta result, and duplicate Apply/Prim slots!
    let (_, r3, p3) = b.begin_function(
        interner.intern("callee_row_rejections"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    // Outer atom const defined in r3 and returned from inner branch (hits is_outer_atom!).
    let (nid_const_nf, c_outer_nf) = b.emit_const(r3, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    let (_, _lp) = b.emit_load_param(r3, 0, map_f.clone(), sp)?;
    // Branch 0: returns p3[0] directly (RegionParam -> results.push(empty)).
    let (b3_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b3_0, &[p3[0]])?;
    // Branch 1: returns outer c_outer_nf (is_outer_atom == true) after earlier ElseHandle reading p3[0].
    let (b3_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb3, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, k3) = b.emit_const(eb3, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, _mc3) = b.emit_prim(eb3, PrimOp::MapContains, &[p3[0], k3], bool_f.clone(), sp)?;
    b.set_region_results(eb3, &[k3])?;
    let (ha3, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, k3h) = b.emit_const(ha3, ConstVal::Int(Int::from(2)), bounded(2, 2), sp)?;
    b.set_region_results(ha3, &[k3h])?;
    let (_, _eh3) = b.emit_else_handle(
        b3_1,
        eb3,
        &[ElseArm {
            atom: nf,
            handler: ha3,
        }],
        None,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    // Inner Gamma returning outer `c_outer_nf` on branch 0 and duplicate forwarded `p3[0], p3[0]`!
    let (b3_1a, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    b.set_region_results(b3_1a, &[c_outer_nf])?;
    let (b3_1b, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    // Inner ElseHandle with duplicate forwarded `&[p3[0], p3[0]]` + Theta result!
    let (eb3d, _) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(map_f.clone())],
    )?;
    let (th3, tp3) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(map_f.clone())])?;
    let (_, fls3) = b.emit_const(th3, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th3, &[fls3, tp3[0]])?;
    let (_, th3_o) = b.emit_theta(eb3d, th3, &[p3[0]], std::slice::from_ref(&map_f), sp)?;
    b.set_region_results(eb3d, &[th3_o[0]])?;
    let (ha3d, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(nf_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(map_f.clone()),
        ],
    )?;
    b.set_region_results(ha3d, &[c_outer_nf])?;
    let (_, eh3d) = b.emit_else_handle(
        b3_1b,
        eb3d,
        &[ElseArm {
            atom: nf,
            handler: ha3d,
        }],
        None,
        &[p3[0], p3[0]],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(b3_1b, &[eh3d[0]])?;
    let (_, g3_in) = b.emit_gamma(
        b3_1,
        p3[3],
        &[p3[0], p3[0]],
        &[b3_1a, b3_1b],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(b3_1, &[g3_in[0]])?;
    let (_, g3) = b.emit_gamma(
        r3,
        p3[3],
        &[],
        &[b3_0, b3_1],
        std::slice::from_ref(&map_nf_f),
        sp,
    )?;
    b.set_region_results(r3, &[g3[0]])?;

    // 4. Callee passing same owned array to ArraySet at non-untouched/duplicate slots + bad ArraySet/ArrayPop types
    //    (covers `rc_outcomes_row.rs:261,271,287,293` & `rc_outcomes_map.rs:45,63,76,85,91,109`).
    let (fid_two_same, r4, p4) = b.begin_function(
        interner.intern("prim_and_apply_rejections"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    // ArraySet with bad input types & non-union output & 2-atom output & Atom(None) output & Atom val.
    let (_, _bad_as1) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[1], p4[1], p4[1]],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, _bad_as2) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], p4[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, _bad_as3) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], p4[1]],
        EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(nf)),
            ZirType::Atom(Some(bad)),
        ])),
        sp,
    )?;
    let (_, _bad_as4) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], p4[1]],
        EdgeFact::typed(ZirType::Union(vec![arr_t.clone(), ZirType::Atom(None)])),
        sp,
    )?;
    let (_, c_at) = b.emit_const(r4, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    let (_, _bad_as5) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], c_at],
        arr_oob_f.clone(),
        sp,
    )?;
    let (_, _bad_pop) = b.emit_prim(r4, PrimOp::ArrayPop, &[p4[1]], pop_ret_f.clone(), sp)?;
    // Return ArraySet with p4[0] at BOTH slot 0 AND slot 2 (owned_hits == 2 -> empty!).
    let (_, dup_as) = b.emit_prim(
        r4,
        PrimOp::ArraySet,
        &[p4[0], p4[1], p4[0]],
        arr_oob_f.clone(),
        sp,
    )?;
    b.set_region_results(r4, &[dup_as])?;
    let _ = fid_two_same;

    // 5. Tiny functions returning PortCall / Indirect / Theta / Lambda / Unknown param / 2-result
    //    (covers `rc_outcomes_atoms.rs:106,113,126,155,189,196,203`).
    let st_port_f = EdgeFact::typed(ZirType::State(port_s));
    let (_, ra1, pa1) = b.begin_function(
        interner.intern("ret_port"),
        &[ParamSpec::new(st_port_f.clone())],
        false,
        sp,
    )?;
    let (_, pco) = b.emit_port_call(
        ra1,
        port_s,
        PortOp::Read,
        &[pa1[0]],
        &[unk_f.clone(), st_port_f],
        sp,
    )?;
    b.set_region_results(ra1, &[pco[0]])?;

    let (_, ra2, pa2) = b.begin_function(
        interner.intern("ret_indirect"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, ind) = b.emit_apply(
        ra2,
        ApplyTarget::Indirect,
        &[pa2[0], pa2[1]],
        std::slice::from_ref(&any_atom_f),
        sp,
    )?;
    b.set_region_results(ra2, &[ind[0]])?;

    let (_, ra3, pa3) = b.begin_function(
        interner.intern("ret_theta"),
        &[ParamSpec::new(unk_f.clone())],
        false,
        sp,
    )?;
    let (tha3, tpa3) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk_f.clone())])?;
    let (_, flsa3) = b.emit_const(tha3, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tha3, &[flsa3, tpa3[0]])?;
    let (_, tho3) = b.emit_theta(ra3, tha3, &[pa3[0]], std::slice::from_ref(&unk_f), sp)?;
    b.set_region_results(ra3, &[tho3[0]])?;

    let (_, ra4, pa4) = b.begin_function(
        interner.intern("ret_unk_param_and_2res"),
        &[ParamSpec::new(unk_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(ra4, &[pa4[0], pa4[0]])?;

    let (_, ra5, _) = b.begin_function(interner.intern("ret_lambda"), &[], false, sp)?;
    let (lama5, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, cl5) = b.emit_const(lama5, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(lama5, &[cl5])?;
    let (_, lamv5) = b.emit_lambda(ra5, lama5, 0, 1, &[], unk_f, sp)?;
    b.set_region_results(ra5, &[lamv5])?;

    // 6. Gamma & ElseHandle restitution rejection + unused-arm dead-value + Not(AtomIs) + IsAnyAtom(2 atoms)
    //    (covers `rc_restitute_else.rs`, `rc_restitute_gamma.rs`, `rc_restitute_plan.rs`, `rc_outcomes_map.rs:157,180`).
    let (_, r6, p6) = b.begin_function(
        interner.intern("restitute_rejections_and_dead_arms"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    // 6a. ElseHandle (moved_outer) with unused explicit arm + unused default_arm + restituted arm!
    let (eb6a, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, c6a) = b.emit_apply(
        eb6a,
        ApplyTarget::Direct(fid_e_fwd),
        &[p6[0], p6[3], p6[4]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    b.set_region_results(eb6a, &[c6a[0]])?;
    let (ha6a_nf, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f.clone())])?;
    let (_, fb6a) = b.emit_prim(ha6a_nf, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    b.set_region_results(ha6a_nf, &[fb6a])?;
    let (ha6a_bad, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(bad_f.clone())])?;
    b.set_region_results(ha6a_bad, &[p6[0]])?;
    let (def6a, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(any_atom_f)])?;
    let (_, fb6ad) = b.emit_prim(def6a, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    b.set_region_results(def6a, &[fb6ad])?;
    let (_, _r6a) = b.emit_else_handle(
        r6,
        eb6a,
        &[
            ElseArm {
                atom: nf,
                handler: ha6a_nf,
            },
            ElseArm {
                atom: bad,
                handler: ha6a_bad,
            },
        ],
        Some(def6a),
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;

    // 6b. Gamma tag-guard with Not(AtomIs(empty)) + value used between ArrayPop and Gamma (rejected!)
    //     and Gamma tag-guard where forwarded param is used in BOTH branches (rejected!)
    //     and Gamma with IsAnyAtom on 2-atom callee (`fid_e_fwd`, rejected at atoms.len() != 1!).
    let (_, pop6) = b.emit_prim(r6, PrimOp::ArrayPop, &[p6[1]], pop_ret_f.clone(), sp)?;
    let (_, _between_len) = b.emit_prim(r6, PrimOp::ArrayLen, &[p6[1]], int_f.clone(), sp)?;
    let (_, is_e) = b.emit_prim(r6, PrimOp::AtomIs(empty), &[pop6], bool_f.clone(), sp)?;
    let (_, not_e) = b.emit_prim(r6, PrimOp::Not, &[is_e], bool_f.clone(), sp)?;
    let (bg6a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bg6a, &[p6[1]])?;
    let (bg6b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, t6) = b.emit_prim(bg6b, PrimOp::TupleGet(0), &[pop6], arr_f.clone(), sp)?;
    b.set_region_results(bg6b, &[t6])?;
    let (_, g6_rej) = b.emit_gamma(
        r6,
        not_e,
        &[],
        &[bg6a, bg6b],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 6c. Forwarded Gamma tag-guard where BOTH branches use forwarded param `bp[0]` -> rejected cleanly.
    let (_, pop6b) = b.emit_prim(r6, PrimOp::ArrayPop, &[p6[2]], pop_ret_f, sp)?;
    let (_, is_e2) = b.emit_prim(r6, PrimOp::AtomIs(empty), &[pop6b], bool_f.clone(), sp)?;
    let (bg6c0, bp6c0) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(bg6c0, &[bp6c0[0]])?;
    let (bg6c1, bp6c1) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])?;
    b.set_region_results(bg6c1, &[bp6c1[0]])?;
    let (_, g6_both) = b.emit_gamma(
        r6,
        is_e2,
        &[p6[2]],
        &[bg6c0, bg6c1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 6d. Gamma dying moved_outer value (`g6_both[0]`): unused in branch 0 (`LastUseSite::Unused`),
    //     used inside nested ElseHandle.body in branch 1 (`rc_restitute_plan.rs:444-448`)!
    let (bg6d0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, a_emp6) = b.emit_prim(bg6d0, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    b.set_region_results(bg6d0, &[a_emp6])?;
    let (bg6d1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb6d, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, as6d) = b.emit_prim(
        eb6d,
        PrimOp::ArraySet,
        &[g6_both[0], p6[3], p6[3]],
        arr_oob_f,
        sp,
    )?;
    b.set_region_results(eb6d, &[as6d])?;
    let (ha6d, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(ha6d, &[g6_both[0]])?;
    let (_, eh6d) = b.emit_else_handle(
        bg6d1,
        eb6d,
        &[ElseArm {
            atom: oob,
            handler: ha6d,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(bg6d1, &[eh6d[0]])?;
    let (_, g6_end) = b.emit_gamma(
        r6,
        p6[4],
        &[],
        &[bg6d0, bg6d1],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // 6e. IsAnyAtom on 2-atom callee (`fid_e_fwd`) -> `atoms.len() != 1` returns None in detect_gamma_tag_guard!
    let (_, mf6) = b.emit_prim(r6, PrimOp::MapMake, &[], map_f, sp)?;
    let (_, c2a) = b.emit_apply(
        r6,
        ApplyTarget::Direct(fid_e_fwd),
        &[mf6, p6[3], p6[4]],
        std::slice::from_ref(&two_err_f),
        sp,
    )?;
    let (_, is_any2) = b.emit_prim(r6, PrimOp::IsAnyAtom, &[c2a[0]], bool_f, sp)?;
    let (b2a0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2a0, &[g6_rej[0]])?;
    let (b2a1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b2a1, &[g6_end[0]])?;
    let (_, g_fin) = b.emit_gamma(r6, is_any2, &[], &[b2a0, b2a1], &[arr_f], sp)?;
    b.set_region_results(r6, &[g_fin[0]])?;

    let m = b.finish();
    let rc_plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc_plan)?;

    // Exercise `_ => false / Vec::new() / (_, true)` on NodeKind::Const in `rc_outcomes.rs`.
    let out = rc_plan.outcomes();
    assert!(!out.is_node_slot_untouched(&m, nid_const_nf, 0, nf));
    assert!(out.node_untouched_tags(&m, nid_const_nf, 0).is_empty());
    assert!(out.node_possible_atoms(&m, nid_const_nf).1);
    let _ = empty_f;
    Ok(())
}

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

use super::{bounded, compile_speed, emit_else_arr_get, emit_else_prim};
use crate::AtomTable;

#[test]
fn else_get_elide_bounds_and_hoisted_boxed_idx() {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let oob = interner.intern("outOfBounds");
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let idx_f = bounded(0, 10);
    let dyn_f = EdgeFact::typed(ZirType::Unknown);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let s1 = interner.intern("elide_else_get");
    let (_, r1, _) = b.begin_function(s1, &[], true, sp).expect("fn1");
    let (_, k10) = b
        .emit_const(r1, ConstVal::Int(Int::from(10)), bounded(10, 10), sp)
        .expect("k10");
    let (_, k20) = b
        .emit_const(r1, ConstVal::Int(Int::from(20)), bounded(20, 20), sp)
        .expect("k20");
    let (_, k0) = b
        .emit_const(r1, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("k0");
    let (_, mk) = b
        .emit_prim(r1, PrimOp::ArrayMake, &[k10, k20], arr_f.clone(), sp)
        .expect("mk");
    let m1 = emit_else_arr_get(&mut b, r1, mk, k0, oob, bounded(0, 100));
    b.set_region_results(r1, &[m1]).expect("r1 res");
    let s2 = interner.intern("hoisted_boxed_idx");
    let (_, r2, p2) = b
        .begin_function(
            s2,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(dyn_f.clone())],
            true,
            sp,
        )
        .expect("fn2");
    let (_, c0) = b
        .emit_const(r2, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("c0");
    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(dyn_f.clone()),
            ],
        )
        .expect("tb");
    let _m2 = emit_else_arr_get(&mut b, tb, tps[0], tps[2], oob, idx_f.clone());
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)
        .expect("c1");
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tps[1], c1], idx_f.clone(), sp)
        .expect("ni");
    let (_, cond) = b
        .emit_prim(tb, PrimOp::Lt, &[ni, c1], bool_f.clone(), sp)
        .expect("cond");
    b.set_region_results(tb, &[cond, tps[0], ni, tps[2]])
        .expect("tb res");
    let (_, tout) = b
        .emit_theta(
            r2,
            tb,
            &[p2[0], c0, p2[1]],
            &[arr_f.clone(), idx_f.clone(), dyn_f],
            sp,
        )
        .expect("theta");
    b.set_region_results(r2, &[tout[1]]).expect("r2 res");
    // Exercise live select_gamma (F32/F64/Unit/Atom) with non-exported internal functions
    // so params/results stay unboxed (SsaVal::Bool cond + UnboxedAtom/F32/F64/Unit outputs).
    let other_atom = interner.intern("otherAtom");
    let reprs = [
        ("sel_f32", EdgeFact::typed(ZirType::F32)),
        ("sel_f64", EdgeFact::typed(ZirType::F64)),
        ("sel_unit", EdgeFact::typed(ZirType::Unit)),
        ("sel_atom", EdgeFact::typed(ZirType::Atom(Some(oob)))),
    ];
    for (name, ff) in reprs {
        let sn = interner.intern(name);
        let (_, rn, pn) = b
            .begin_function(
                sn,
                &[
                    ParamSpec::new(idx_f.clone()),
                    ParamSpec::new(ff.clone()),
                    ParamSpec::new(ff.clone()),
                ],
                false,
                sp,
            )
            .expect("sel fn");
        let (_, k5) = b
            .emit_const(rn, ConstVal::Int(Int::from(5)), bounded(5, 5), sp)
            .expect("k5");
        let (_, cmp) = b
            .emit_prim(rn, PrimOp::Lt, &[pn[0], k5], bool_f.clone(), sp)
            .expect("cmp");
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bf");
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bt");
        if name == "sel_atom" {
            let af = EdgeFact::typed(ZirType::Atom(Some(oob)));
            let (_, a1) = b
                .emit_const(bf, ConstVal::Atom(oob), af.clone(), sp)
                .expect("a1");
            let (_, a2) = b
                .emit_const(bt, ConstVal::Atom(other_atom), af, sp)
                .expect("a2");
            b.set_region_results(bf, &[a1]).expect("bf res");
            b.set_region_results(bt, &[a2]).expect("bt res");
        } else {
            b.set_region_results(bf, &[pn[1]]).expect("bf res");
            b.set_region_results(bt, &[pn[2]]).expect("bt res");
        }
        let (_, gv) = b
            .emit_gamma(rn, cmp, &[], &[bf, bt], &[ff], sp)
            .expect("sel_g");
        b.set_region_results(rn, &[gv[0]]).expect("rn res");
    }
    let s3 = interner.intern("else_get_bool_reject");
    let (_, r3, p3) = b
        .begin_function(
            s3,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))),
                ParamSpec::new(bounded(0, 10)),
            ],
            true,
            sp,
        )
        .expect("fn3");
    let b_out = emit_else_arr_get(&mut b, r3, p3[0], p3[1], oob, bool_f.clone());
    b.set_region_results(r3, &[b_out]).expect("r3 res");
    let s4 = interner.intern("else_str_byte_bool_reject");
    let (_, r4, p4) = b
        .begin_function(
            s4,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
                ParamSpec::new(bounded(0, 10)),
            ],
            true,
            sp,
        )
        .expect("fn4");
    let sb_out = emit_else_prim(
        &mut b,
        r4,
        PrimOp::StrByteAt,
        &[p4[0], p4[1]],
        ZirType::Int,
        oob,
        bool_f.clone(),
    );
    b.set_region_results(r4, &[sb_out]).expect("r4 res");
    let s5 = interner.intern("theta_hoisted_mut_else_set");
    let (_, r5, p5) = b
        .begin_function(
            s5,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(idx_f.clone())],
            true,
            sp,
        )
        .expect("fn5");
    let (_, z5) = b
        .emit_const(r5, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)
        .expect("z5");
    let (tb5, tp5) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(idx_f.clone()),
                ParamSpec::new(idx_f.clone()),
            ],
        )
        .expect("tb5");
    let s_out = emit_else_prim(
        &mut b,
        tb5,
        PrimOp::ArraySet,
        &[tp5[0], tp5[1], tp5[1]],
        ZirType::Array(Box::new(ZirType::Int)),
        oob,
        arr_f.clone(),
    );
    let (_, one5) = b
        .emit_const(tb5, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)
        .expect("one5");
    let (_, ni5) = b
        .emit_prim(tb5, PrimOp::Add, &[tp5[1], one5], idx_f.clone(), sp)
        .expect("ni5");
    let (_, c5) = b
        .emit_prim(tb5, PrimOp::Lt, &[ni5, tp5[2]], bool_f.clone(), sp)
        .expect("c5");
    b.set_region_results(tb5, &[c5, s_out, ni5, tp5[2]])
        .expect("tb5 res");
    let (_, to5) = b
        .emit_theta(
            r5,
            tb5,
            &[p5[0], z5, p5[1]],
            &[arr_f, idx_f.clone(), idx_f.clone()],
            sp,
        )
        .expect("theta5");
    b.set_region_results(r5, &[to5[0]]).expect("r5 res");
    // Exercise eval_pure_prefix_nodes: fwd_vals, LoadParam, is_dead, cse_alias, const_fold.
    let s6 = interner.intern("select_prefix_cse_fold_load");
    let (_, r6, p6) = b
        .begin_function(
            s6,
            &[ParamSpec::new(idx_f.clone()), ParamSpec::new(idx_f.clone())],
            false,
            sp,
        )
        .expect("fn6");
    let (_, cmp6) = b
        .emit_prim(r6, PrimOp::Lt, &[p6[0], p6[1]], bool_f, sp)
        .expect("cmp6");
    let (bf6, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(idx_f.clone())])
        .expect("bf6");
    let (_, lp6f) = b.emit_load_param(bf6, 0, idx_f.clone(), sp).expect("lp6f");
    let (_, k3) = b
        .emit_const(bf6, ConstVal::Int(Int::from(3)), bounded(3, 3), sp)
        .expect("k3");
    let (_, _dead) = b
        .emit_prim(bf6, PrimOp::Add, &[lp6f, lp6f], bounded(0, 20), sp)
        .expect("dead");
    let (_, cf) = b
        .emit_prim(bf6, PrimOp::Add, &[k3, k3], bounded(6, 6), sp)
        .expect("cf");
    b.set_region_results(bf6, &[cf]).expect("bf6 res");
    let (bt6, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(idx_f.clone())])
        .expect("bt6");
    let (_, lp6) = b.emit_load_param(bt6, 0, idx_f.clone(), sp).expect("lp6");
    let (_, cse1) = b
        .emit_prim(bt6, PrimOp::Add, &[lp6, lp6], bounded(0, 20), sp)
        .expect("cse1");
    let (_, cse2) = b
        .emit_prim(bt6, PrimOp::Add, &[lp6, lp6], bounded(0, 20), sp)
        .expect("cse2");
    let _ = cse1;
    b.set_region_results(bt6, &[cse2]).expect("bt6 res");
    let (_, g6) = b
        .emit_gamma(r6, cmp6, &[p6[1]], &[bf6, bt6], &[bounded(0, 50)], sp)
        .expect("g6");
    b.set_region_results(r6, &[g6[0]]).expect("r6 res");
    compile_speed(b, atoms);
}

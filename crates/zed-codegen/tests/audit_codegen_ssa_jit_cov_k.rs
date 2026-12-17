//! Slice C2 final-10 coverage closure suite K (`#![forbid(unsafe_code)]`):
//! targets `ssa_fast_loop_stack_escape` (`NodeKind::Gamma` `row0` source) and
//! `ssa_fast_loop_2d_plan` early-return rejection guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, TypeTestCarrier, TypeTestNode, TypeTestSpec, ValueId, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0_i64),
        Int::from(1_000_000_i64),
    )))
}
fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn ps(ef: &EdgeFact) -> ParamSpec {
    ParamSpec::new(ef.clone())
}
fn cfg_speed(interner: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(interner),
    }
}

/// Covers `ssa_fast_loop_stack_escape.rs` (`is_stack_uniq_rec` `NodeKind::Gamma`
/// closures lines 351–360): feeds a `Gamma` whose branches each return a fresh
/// `ArrayMake` as `row0` into a 2D fast loop.
#[test]
fn fast_loop_2d_gamma_row0_hits_stack_uniq_gamma_branch() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_run = it.intern("run_2d_gamma_row0");
    let (r, p) = b.create_region(
        RegionKind::Function,
        &[ps(&bool_f()), ps(&int_f()), ps(&int_f())],
    )?;
    let _ = b.add_function(s_run, r, true, sp())?;
    let (flag, rows_p, cols_p) = (p[0], p[1], p[2]);
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;

    // `row0 = if flag { [1, 2, 3, 4] } else { [5, 6, 7, 8] }` -> `NodeKind::Gamma`.
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut e0 = Vec::new();
    for k in 1..=4_i64 {
        e0.push(
            b.emit_const(gb0, ConstVal::Int(Int::from(k)), int_f(), sp())?
                .1,
        );
    }
    let (_, a0) = b.emit_prim(gb0, PrimOp::ArrayMake, &e0, arr_i64_f(), sp())?;
    b.set_region_results(gb0, &[a0])?;

    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut e1 = Vec::new();
    for k in 5..=8_i64 {
        e1.push(
            b.emit_const(gb1, ConstVal::Int(Int::from(k)), int_f(), sp())?
                .1,
        );
    }
    let (_, a1) = b.emit_prim(gb1, PrimOp::ArrayMake, &e1, arr_i64_f(), sp())?;
    b.set_region_results(gb1, &[a1])?;

    let (_, row0_v) = b.emit_gamma(r, flag, &[], &[gb0, gb1], &[arr_i64_f()], sp())?;

    let (outer, op) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
    let (oi, orow) = (op[0], op[1]);
    let (_, z_o) = b.emit_const(outer, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, o_o) = b.emit_const(outer, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, seed_arr) = b.emit_prim(outer, PrimOp::ArrayMake, &[o_o], arr_i64_f(), sp())?;

    let (inner, ip) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
    let (ij, iout) = (ip[0], ip[1]);
    let (_, o_i) = b.emit_const(inner, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, v) = b.emit_prim(inner, PrimOp::ArrayGet, &[orow, ij], int_f(), sp())?;
    let (_, v1) = b.emit_prim(inner, PrimOp::Add, &[v, o_i], int_f(), sp())?;
    let (_, next_out) = b.emit_prim(inner, PrimOp::ArrayPush, &[iout, v1], arr_i64_f(), sp())?;
    let (_, j_p1) = b.emit_prim(inner, PrimOp::Add, &[ij, o_i], int_f(), sp())?;
    let (_, j_c) = b.emit_prim(inner, PrimOp::Lt, &[j_p1, cols_p], bool_f(), sp())?;
    b.set_region_results(inner, &[j_c, j_p1, next_out])?;

    let (_, in_o) = b.emit_theta(
        outer,
        inner,
        &[z_o, seed_arr],
        &[int_f(), arr_i64_f()],
        sp(),
    )?;
    let (_, i_p1) = b.emit_prim(outer, PrimOp::Add, &[oi, o_o], int_f(), sp())?;
    let (_, i_c) = b.emit_prim(outer, PrimOp::Lt, &[i_p1, rows_p], bool_f(), sp())?;
    b.set_region_results(outer, &[i_c, i_p1, in_o[1]])?;

    let (_, out_o) = b.emit_theta(r, outer, &[z0, row0_v[0]], &[int_f(), arr_i64_f()], sp())?;
    let (_, ans) = b.emit_prim(r, PrimOp::ArrayGet, &[out_o[1], z0], int_f(), sp())?;
    b.set_region_results(r, &[ans])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    for (fl_b, want) in [(false, 1_i64), (true, 1_i64)] {
        let out = jit.call_by_name_owned(
            s_run,
            &mut ctx,
            &[
                &OwnedWord::from_scalar(Word::bool(fl_b))?,
                &OwnedWord::from_scalar(Word::int(2))?,
                &OwnedWord::from_scalar(Word::int(3))?,
            ],
        )?;
        assert_eq!(out.as_raw_word(), Word::int(want));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

/// Covers `ssa_fast_loop_2d_plan.rs` early-return rejection guards:
/// (A) outer body has `Apply` (line 165), (B) mixed-repr `seed_elems` (line 196),
/// (C) non-zero `inner_iv0` (line 205), (D) guarded-inner `Gamma` with non-invariant
/// `pred_vid` (line 343) and non-Bool `pred_vid` (line 358).
#[test]
fn fast_loop_2d_plan_rejection_guards_fallback_soundly() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (hr, hp) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let f_id = b.add_function(it.intern("id_h"), hr, false, sp())?;
    let (_, hz) = b.emit_const(hr, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, hc) = b.emit_prim(hr, PrimOp::Lt, &[hp[0], hz], bool_f(), sp())?;
    let (hg0, hgp0) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    b.set_region_results(hg0, &[hgp0[0]])?;
    let (hg1, hgp1) = b.create_region(RegionKind::GammaBranch, &[ps(&int_f())])?;
    let (_, hrec) = b.emit_apply(hg1, ApplyTarget::Direct(f_id), &[hgp1[0]], &[int_f()], sp())?;
    b.set_region_results(hg1, &hrec)?;
    let (_, hgo) = b.emit_gamma(hr, hc, &[hp[0]], &[hg0, hg1], &[int_f()], sp())?;
    b.set_region_results(hr, &hgo)?;

    let mut fnames = Vec::new();
    for mode in 0..7_u8 {
        let nm = it.intern(&format!("rej_2d_{mode}"));
        fnames.push(nm);
        let (r, p) = b.create_region(
            RegionKind::Function,
            &[
                ps(&int_f()),
                ps(&int_f()),
                ps(&bool_f()),
                ps(&EdgeFact::unknown()),
            ],
        )?;
        let _ = b.add_function(nm, r, true, sp())?;
        let (rows_p, cols_p, flag_p, unk_p) = (p[0], p[1], p[2], p[3]);
        let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let (_, row0) = b.emit_prim(r, PrimOp::ArrayMake, &[c1, c1, c1], arr_i64_f(), sp())?;

        let (outer, op) = b.create_region(
            RegionKind::ThetaBody,
            &[ps(&int_f()), ps(&arr_i64_f()), ps(&bool_f())],
        )?;
        let (oi, orow, oflag) = (op[0], op[1], op[2]);
        let (_, z_o) = b.emit_const(outer, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
        let (_, o_o) = b.emit_const(outer, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let (_, f_o) = b.emit_const(outer, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp())?;
        let seed_v = if mode == 0 {
            let (_, app) =
                b.emit_apply(outer, ApplyTarget::Direct(f_id), &[oi], &[int_f()], sp())?;
            let (_, d) = b.emit_prim(outer, PrimOp::Sub, &[app[0], oi], int_f(), sp())?;
            b.emit_prim(outer, PrimOp::Add, &[o_o, d], int_f(), sp())?.1
        } else {
            o_o
        };
        let seed_arr = if mode == 1 {
            b.emit_prim(outer, PrimOp::ArrayMake, &[seed_v, f_o], arr_i64_f(), sp())?
                .1
        } else {
            b.emit_prim(outer, PrimOp::ArrayMake, &[seed_v], arr_i64_f(), sp())?
                .1
        };
        let (inner, ip) =
            b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
        let (ij, iout) = (ip[0], ip[1]);
        let (_, o_i) = b.emit_const(inner, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let (_, v) = b.emit_prim(inner, PrimOp::ArrayGet, &[orow, ij], int_f(), sp())?;
        let (_, next_out) = b.emit_prim(inner, PrimOp::ArrayPush, &[iout, v], arr_i64_f(), sp())?;
        let (_, j_p1) = b.emit_prim(inner, PrimOp::Add, &[ij, o_i], int_f(), sp())?;
        let (_, j_c) = b.emit_prim(inner, PrimOp::Lt, &[j_p1, cols_p], bool_f(), sp())?;
        b.set_region_results(inner, &[j_c, j_p1, next_out])?;

        let init_j = if mode == 2 { o_o } else { z_o };
        let next_row = if mode == 3 || mode == 4 || mode == 5 {
            let pred = if mode == 4 {
                unk_p
            } else if mode == 5 {
                flag_p
            } else {
                oflag
            };
            let (gf, gfp) =
                b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
            b.set_region_results(gf, &[gfp[0], gfp[1]])?;
            let (gt, gtp) =
                b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
            let (_, th) =
                b.emit_theta(gt, inner, &[gtp[0], gtp[1]], &[int_f(), arr_i64_f()], sp())?;
            b.set_region_results(gt, &th)?;
            let r1 = b
                .emit_gamma(
                    outer,
                    pred,
                    &[init_j, seed_arr],
                    &[gf, gt],
                    &[int_f(), arr_i64_f()],
                    sp(),
                )?
                .1[1];
            if mode == 5 {
                let (gf2, gfp2) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                b.set_region_results(gf2, &[gfp2[0], gfp2[1]])?;
                let (in2, ip2) =
                    b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
                let (_, o_i2) =
                    b.emit_const(in2, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
                let (_, v2) = b.emit_prim(in2, PrimOp::ArrayGet, &[orow, ip2[0]], int_f(), sp())?;
                let (_, no2) =
                    b.emit_prim(in2, PrimOp::ArrayPush, &[ip2[1], v2], arr_i64_f(), sp())?;
                let (_, jp2) = b.emit_prim(in2, PrimOp::Add, &[ip2[0], o_i2], int_f(), sp())?;
                let (_, jc2) = b.emit_prim(in2, PrimOp::Lt, &[jp2, cols_p], bool_f(), sp())?;
                b.set_region_results(in2, &[jc2, jp2, no2])?;
                let (gt2, gtp2) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                let (_, th2) =
                    b.emit_theta(gt2, in2, &[gtp2[0], gtp2[1]], &[int_f(), arr_i64_f()], sp())?;
                b.set_region_results(gt2, &th2)?;
                b.emit_gamma(
                    outer,
                    pred,
                    &[init_j, r1],
                    &[gf2, gt2],
                    &[int_f(), arr_i64_f()],
                    sp(),
                )?
                .1[1]
            } else {
                r1
            }
        } else {
            b.emit_theta(
                outer,
                inner,
                &[init_j, seed_arr],
                &[int_f(), arr_i64_f()],
                sp(),
            )?
            .1[1]
        };
        if mode == 6 {
            let _ = b.emit_prim(outer, PrimOp::Mul, &[oi, o_o], int_f(), sp())?;
        }
        let (_, i_p1) = b.emit_prim(outer, PrimOp::Add, &[oi, o_o], int_f(), sp())?;
        let (_, i_c) = b.emit_prim(outer, PrimOp::Lt, &[i_p1, rows_p], bool_f(), sp())?;
        let next_flag = if mode == 3 {
            b.emit_prim(outer, PrimOp::Not, &[oflag], bool_f(), sp())?.1
        } else {
            oflag
        };
        b.set_region_results(outer, &[i_c, i_p1, next_row, next_flag])?;

        let (_, out_o) = b.emit_theta(
            r,
            outer,
            &[z0, row0, flag_p],
            &[int_f(), arr_i64_f(), bool_f()],
            sp(),
        )?;
        let (_, ans) = b.emit_prim(r, PrimOp::ArrayGet, &[out_o[1], z0], int_f(), sp())?;
        b.set_region_results(r, &[ans])?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    for nm in fnames {
        let out = jit.call_by_name_owned(
            nm,
            &mut ctx,
            &[
                &OwnedWord::from_scalar(Word::int(2))?,
                &OwnedWord::from_scalar(Word::int(2))?,
                &OwnedWord::from_scalar(Word::bool(true))?,
                &OwnedWord::from_scalar(Word::bool(true))?,
            ],
        )?;
        assert_eq!(out.as_raw_word(), Word::int(1));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

/// Covers `ssa_type_test.rs`: `SsaVal::Word`, `SsaVal::Atom`, `negated: true`,
/// invalid bytes, and `TypeTestNode::Union`.
#[test]
fn type_test_covers_all_carriers_atom_and_fallbacks() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_fn = it.intern("tt_full");
    let ok_sym = it.intern("ok");

    let (r, p) = b.create_region(RegionKind::Function, &[ps(&EdgeFact::unknown())])?;
    let _ = b.add_function(s_fn, r, true, sp())?;
    let (_, atom_c) = b.emit_const(
        r,
        ConstVal::Atom(ok_sym),
        EdgeFact::typed(ZirType::Atom(Some(ok_sym))),
        sp(),
    )?;

    let specs: Vec<(Vec<u8>, ValueId)> = vec![
        (
            TypeTestSpec::carrier(TypeTestCarrier::Unit, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Bool, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Float, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Any, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Never, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Int, false).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Unit, true).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Any, true).encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::AnyAtom, false).encode(),
            atom_c,
        ),
        (b"ZEDTY\x01\x00\x00\xff".to_vec(), p[0]),
        (
            TypeTestSpec {
                negated: false,
                root: 99,
                nodes: vec![],
            }
            .encode(),
            p[0],
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Unit, false).encode(),
            b.emit_const(r, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?
                .1,
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Bool, false).encode(),
            b.emit_const(r, ConstVal::Bool(true), bool_f(), sp())?.1,
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Int, false).encode(),
            b.emit_const(r, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?
                .1,
        ),
        (
            TypeTestSpec::carrier(TypeTestCarrier::Float, false).encode(),
            b.emit_const(r, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp())?
                .1,
        ),
        (
            TypeTestSpec {
                negated: false,
                root: 2,
                nodes: vec![
                    TypeTestNode::Carrier(TypeTestCarrier::Int),
                    TypeTestNode::Carrier(TypeTestCarrier::Bool),
                    TypeTestNode::Union(vec![0, 1]),
                ],
            }
            .encode(),
            p[0],
        ),
    ];

    let mut acc = None;
    for (bytes, scrut) in specs {
        let (_, sv) = b.emit_const(
            r,
            ConstVal::Bytes(bytes),
            EdgeFact::typed(ZirType::Unit),
            sp(),
        )?;
        let (_, hit) = b.emit_prim(r, PrimOp::RangeContains, &[sv, scrut], bool_f(), sp())?;
        acc = Some(match acc {
            None => hit,
            Some(prev) => b.emit_prim(r, PrimOp::Or, &[prev, hit], bool_f(), sp())?.1,
        });
    }
    b.set_region_results(r, &[acc.unwrap_or(p[0])])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    for w in [Word::unit(), Word::bool(true), Word::f64(2.5), Word::int(9)] {
        let out = jit.call_by_name_owned(s_fn, &mut ctx, &[&OwnedWord::from_scalar(w)?])?;
        assert_eq!(out.as_raw_word(), Word::bool(true));
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

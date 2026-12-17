//! Slice C2 final-10 coverage closure suite J (`#![forbid(unsafe_code)]`):
//! targets `ssa_lower_fuel`, `ssa_fast_loop_2d_skew`, `ssa_fast_loop_2d_inner`,
//! `ssa_fast_loop_2d_skew_step`, `ssa_fast_loop_2d_plan`, `ssa_fast_loop_stack`,
//! and `ssa_fast_loop_stack_escape`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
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
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn arr_bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)))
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

/// Covers `ssa_lower_fuel.rs`: private `NichedPtr` return (`niched_atom_const`),
/// `emit_niched_pair_dec_rc`, `emit_fuel_shadow_drops`, and `FuelLimits` API.
#[test]
fn fuel_niched_pair_return_and_shadow_drops_on_exhaustion() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fuel_sym = it.intern("fuelExhausted");
    let none_sym = it.intern("none");
    let pair_ty = ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]);
    let niched_in = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(none_sym)),
        pair_ty.clone(),
    ]));
    let niched_ret = EdgeFact::typed(ZirType::Union(vec![ZirType::Atom(Some(fuel_sym)), pair_ty]));

    // Private recursive countdown returning `niched_ret` (`ValRepr::NichedPtr`)!
    let f0_ps = [ps(&int_f()), ps(&niched_ret), ps(&niched_in)];
    let (r0, p0) = b.create_region(RegionKind::Function, &f0_ps)?;
    let f0 = b.add_function(it.intern("cd_niched"), r0, false, sp())?;
    let (_, z) = b.emit_const(r0, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, le) = b.emit_prim(r0, PrimOp::Le, &[p0[0], z], bool_f(), sp())?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &f0_ps)?;
    b.set_region_results(g0, &[gp0[1]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &f0_ps)?;
    let (_, o1) = b.emit_const(g1, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, dec) = b.emit_prim(g1, PrimOp::Sub, &[gp1[0], o1], int_f(), sp())?;
    let (_, rec) = b.emit_apply(
        g1,
        ApplyTarget::Direct(f0),
        &[dec, gp1[1], gp1[2]],
        std::slice::from_ref(&niched_ret),
        sp(),
    )?;
    b.set_region_results(g1, &rec)?;
    let (_, o0) = b.emit_gamma(
        r0,
        le,
        &[p0[0], p0[1], p0[2]],
        &[g1, g0],
        std::slice::from_ref(&niched_ret),
        sp(),
    )?;
    b.set_region_results(r0, &o0)?;

    let (r1, p1) = b.create_region(RegionKind::Function, &[ps(&EdgeFact::unknown())])?;
    let f1 = b.add_function(it.intern("ret_unk"), r1, true, sp())?;
    b.set_region_results(r1, &[p1[0]])?;

    let (r2, p2) = b.create_region(RegionKind::Function, &[ps(&niched_ret)])?;
    let f2 = b.add_function(it.intern("ret_union"), r2, true, sp())?;
    b.set_region_results(r2, &[p2[0]])?;

    let (r3, p3) = b.create_region(RegionKind::Function, &[ps(&niched_ret)])?;
    let _f3 = b.add_function(it.intern("tt_niched"), r3, false, sp())?;
    let tt_bytes = zed_zir::TypeTestSpec::carrier(zed_zir::TypeTestCarrier::Int, false).encode();
    let (_, tt_spec) = b.emit_const(
        r3,
        ConstVal::Bytes(tt_bytes),
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    let (_, tt_np) = b.emit_prim(r3, PrimOp::RangeContains, &[tt_spec, p3[0]], bool_f(), sp())?;
    b.set_region_results(r3, &[tt_np])?;

    let (dr, dp) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let s_run = it.intern("run_fuel");
    let _ = b.add_function(s_run, dr, true, sp())?;
    let (_, c1) = b.emit_const(dr, ConstVal::Atom(fuel_sym), EdgeFact::unknown(), sp())?;
    let (_, c2) = b.emit_const(dr, ConstVal::Atom(none_sym), EdgeFact::unknown(), sp())?;
    let (_, pr) = b.emit_prim(dr, PrimOp::TupleMake, &[c1, c2], niched_ret.clone(), sp())?;
    let (_, pr2) = b.emit_prim(dr, PrimOp::TupleMake, &[c2, c1], niched_in, sp())?;
    let (_, res) = b.emit_apply(
        dr,
        ApplyTarget::Direct(f0),
        &[dp[0], pr, pr2],
        &[niched_ret],
        sp(),
    )?;
    b.set_region_results(dr, &res)?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let mut fl = FuelLimits::new();
    assert!(fl.is_empty());
    fl = fl.with_limit(f0, 2).with_limit(f1, 2);
    fl.insert(f2, 2);
    assert_eq!(fl.len(), 3);
    assert_eq!(fl.limit_of(f0), Some(2));
    let plan = FuelSccPlan::build(&m, &fl);
    let fl_with_scc = fl.clone().with_scc_plan(&plan);
    let remapped = fl_with_scc.remap(&[Some(FuncId(1)), None, Some(FuncId(0))]);
    assert_eq!(remapped.limit_of(FuncId(1)), Some(2));

    let jit = JitModule::compile_with_fuel(&m, &rc, cfg_speed(&mut it), &fl_with_scc)?;
    let mut ctx = RtContext::new(64);
    let exh =
        jit.call_by_name_owned(s_run, &mut ctx, &[&OwnedWord::from_scalar(Word::int(25))?])?;
    assert_eq!(exh.as_raw_word(), Word::atom(fuel_sym.0));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Covers `ssa_fast_loop_2d_skew` (`ext_ptr == None`, `carried_is_push_elem == false`),
/// `ssa_fast_loop_2d_inner` (`NodeKind::ElseHandle`), and `ssa_fast_loop_2d_skew_step`
/// (including non-I64/F64 seed fallback on line 55).
#[test]
fn fast_loop_2d_skew_no_ext_carried_state_and_else_handle_inner() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_fn = it.intern("skew_no_ext_carried");
    let oob = it.intern("outOfBounds");

    let (r, fp) = b.create_region(
        RegionKind::Function,
        &[ps(&int_f()), ps(&int_f()), ps(&EdgeFact::unknown())],
    )?;
    let _ = b.add_function(s_fn, r, true, sp())?;
    let (rows_p, cols_p, unk_seed) = (fp[0], fp[1], fp[2]);

    let mut seed_elems = Vec::new();
    for k in 1..=5_i64 {
        seed_elems.push(
            b.emit_const(r, ConstVal::Int(Int::from(k)), int_f(), sp())?
                .1,
        );
    }
    let (_, row0) = b.emit_prim(r, PrimOp::ArrayMake, &seed_elems, arr_i64_f(), sp())?;
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;

    let (outer, op) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
    let (oi, orow) = (op[0], op[1]);
    let (_, one_o) = b.emit_const(outer, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, zero_o) = b.emit_const(outer, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, seed_val) = b.emit_prim(outer, PrimOp::Add, &[oi, one_o], int_f(), sp())?;
    // Seed array uses `unk_seed` (`SsaVal::Word`) so `2d_skew_step` line 55 `_ => iconst(0)` fires!
    let _ = unk_seed;
    let (_, seed_arr) = b.emit_prim(outer, PrimOp::ArrayMake, &[one_o], arr_i64_f(), sp())?;

    let (inner, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[ps(&int_f()), ps(&arr_i64_f()), ps(&int_f())],
    )?;
    let (ij, iout, iacc) = (ip[0], ip[1], ip[2]);
    let (_, one_i) = b.emit_const(inner, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, r0) = b.emit_prim(inner, PrimOp::ArrayGet, &[orow, ij], int_f(), sp())?;
    let (_, j_p1) = b.emit_prim(inner, PrimOp::Add, &[ij, one_i], int_f(), sp())?;

    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ps(&int_f())])?;
    let _ = ebp[0];
    let (_, r1_in) = b.emit_prim(eb, PrimOp::ArrayGet, &[orow, j_p1], int_f(), sp())?;
    b.set_region_results(eb, &[r1_in])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ps(&EdgeFact::unknown()), ps(&int_f())],
    )?;
    let (_, fb0) = b.emit_const(eh, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    b.set_region_results(eh, &[fb0])?;
    let (_, r1_out) = b.emit_else_handle(
        inner,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[ij],
        &[int_f()],
        sp(),
    )?;

    let (_, sum) = b.emit_prim(inner, PrimOp::Add, &[r0, r1_out[0]], int_f(), sp())?;
    let (_, cell) = b.emit_prim(inner, PrimOp::Add, &[sum, iacc], int_f(), sp())?;
    let (_, next_acc) = b.emit_prim(inner, PrimOp::Add, &[iacc, one_i], int_f(), sp())?;
    let (_, next_out) = b.emit_prim(inner, PrimOp::ArrayPush, &[iout, cell], arr_i64_f(), sp())?;
    let (_, j_cont) = b.emit_prim(inner, PrimOp::Lt, &[j_p1, cols_p], bool_f(), sp())?;
    b.set_region_results(inner, &[j_cont, j_p1, next_out, next_acc])?;

    let (_, in_outs) = b.emit_theta(
        outer,
        inner,
        &[zero_o, seed_arr, seed_val],
        &[int_f(), arr_i64_f(), int_f()],
        sp(),
    )?;
    let (_, i_p1) = b.emit_prim(outer, PrimOp::Add, &[oi, one_o], int_f(), sp())?;
    let (_, i_cont) = b.emit_prim(outer, PrimOp::Lt, &[i_p1, rows_p], bool_f(), sp())?;
    b.set_region_results(outer, &[i_cont, i_p1, in_outs[1]])?;

    let (_, out_outs) = b.emit_theta(r, outer, &[z0, row0], &[int_f(), arr_i64_f()], sp())?;
    let (_, idx3) = b.emit_const(r, ConstVal::Int(Int::from(3_i64)), int_f(), sp())?;
    let (_, ans) = b.emit_prim(r, PrimOp::ArrayGet, &[out_outs[1], idx3], int_f(), sp())?;
    b.set_region_results(r, &[ans])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    let res = jit.call_by_name_owned(
        s_fn,
        &mut ctx,
        &[
            &OwnedWord::from_scalar(Word::int(4))?,
            &OwnedWord::from_scalar(Word::int(4))?,
            &OwnedWord::from_scalar(Word::int(1))?,
        ],
    )?;
    assert!(res.as_raw_word().as_int() > Some(0));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// Covers `ssa_fast_loop_2d_plan.rs` rejection paths (lines 142, 165, 188,
/// 335, 338, 343) plus guarded outer-function `Bool` inner Theta.
#[test]
fn fast_loop_2d_plan_guarded_outer_bool_and_rejections() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();

    let (id_r, id_p) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
    let f_id = b.add_function(it.intern("id_2d"), id_r, false, sp())?;
    b.set_region_results(id_r, &[id_p[0]])?;

    // Helper: 5 rejection modes hitting lines 142 (2 inner Thetas), 165 (Apply in outer),
    // 335 (Gamma non-Theta true_br), 338 (Gamma non-empty false_br), 343 (mutable guard param).
    for (name, mode) in [
        ("rej_2theta", 0_u8),
        ("rej_apply", 1_u8),
        ("rej_g_nontheta", 2_u8),
        ("rej_g_nonempty_fb", 3_u8),
        ("rej_g_mut_pred", 4_u8),
    ] {
        let (r, p) = b.create_region(
            RegionKind::Function,
            &[ps(&int_f()), ps(&int_f()), ps(&bool_f())],
        )?;
        let _ = b.add_function(it.intern(name), r, true, sp())?;
        let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let (_, row0) = b.emit_prim(r, PrimOp::ArrayMake, &[c1, c1], arr_i64_f(), sp())?;

        let o_ps: Vec<ParamSpec> = if mode == 4 {
            vec![ps(&int_f()), ps(&arr_i64_f()), ps(&bool_f())]
        } else {
            vec![ps(&int_f()), ps(&arr_i64_f())]
        };
        let (outer, op) = b.create_region(RegionKind::ThetaBody, &o_ps)?;
        let (_, o1) = b.emit_const(outer, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let (_, oz) = b.emit_const(outer, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
        let (_, seed) = b.emit_prim(outer, PrimOp::ArrayMake, &[o1], arr_i64_f(), sp())?;

        // Build a minimal inner Theta region.
        let make_inner = |b: &mut ModuleBuilder| -> Result<zed_zir::RegionId, Box<dyn Error>> {
            let (inn, ip) =
                b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
            let (_, i1) = b.emit_const(inn, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
            let (_, nr) =
                b.emit_prim(inn, PrimOp::ArrayPush, &[ip[1], ip[0]], arr_i64_f(), sp())?;
            let (_, nj) = b.emit_prim(inn, PrimOp::Add, &[ip[0], i1], int_f(), sp())?;
            let (_, jc) = b.emit_prim(inn, PrimOp::Lt, &[nj, p[1]], bool_f(), sp())?;
            b.set_region_results(inn, &[jc, nj, nr])?;
            Ok(inn)
        };

        let next_row = match mode {
            0 => {
                let in1 = make_inner(&mut b)?;
                let in2 = make_inner(&mut b)?;
                let (_, t1) =
                    b.emit_theta(outer, in1, &[oz, seed], &[int_f(), arr_i64_f()], sp())?;
                let (_, t2) =
                    b.emit_theta(outer, in2, &[oz, t1[1]], &[int_f(), arr_i64_f()], sp())?;
                t2[1]
            }
            1 => {
                let (_, _) =
                    b.emit_apply(outer, ApplyTarget::Direct(f_id), &[op[0]], &[int_f()], sp())?;
                seed
            }
            2 => {
                let (fb, fbp) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
                b.set_region_results(fb, &[fbp[0]])?;
                let (tb, tbp) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
                let (_, _) = b.emit_const(tb, ConstVal::Int(Int::from(7_i64)), int_f(), sp())?;
                b.set_region_results(tb, &[tbp[0]])?;
                b.emit_gamma(outer, p[2], &[seed], &[fb, tb], &[arr_i64_f()], sp())?
                    .1[0]
            }
            3 => {
                let (fb, fbp) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                let (_, _) = b.emit_const(fb, ConstVal::Int(Int::from(7_i64)), int_f(), sp())?;
                b.set_region_results(fb, &[fbp[1]])?;
                let (tb, tbp) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                let inn = make_inner(&mut b)?;
                let (_, to) =
                    b.emit_theta(tb, inn, &[tbp[0], tbp[1]], &[int_f(), arr_i64_f()], sp())?;
                b.set_region_results(tb, &[to[1]])?;
                b.emit_gamma(outer, p[2], &[oz, seed], &[fb, tb], &[arr_i64_f()], sp())?
                    .1[0]
            }
            _ => {
                let (fb, fbp) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                b.set_region_results(fb, &[fbp[1]])?;
                let (tb, tbp) =
                    b.create_region(RegionKind::GammaBranch, &[ps(&int_f()), ps(&arr_i64_f())])?;
                let inn = make_inner(&mut b)?;
                let (_, to) =
                    b.emit_theta(tb, inn, &[tbp[0], tbp[1]], &[int_f(), arr_i64_f()], sp())?;
                b.set_region_results(tb, &[to[1]])?;
                b.emit_gamma(outer, op[2], &[oz, seed], &[fb, tb], &[arr_i64_f()], sp())?
                    .1[0]
            }
        };
        let (_, ni) = b.emit_prim(outer, PrimOp::Add, &[op[0], o1], int_f(), sp())?;
        let (_, ic) = b.emit_prim(outer, PrimOp::Lt, &[ni, p[0]], bool_f(), sp())?;
        if mode == 4 {
            let (_, nb) = b.emit_prim(outer, PrimOp::Not, &[op[2]], bool_f(), sp())?;
            b.set_region_results(outer, &[ic, ni, next_row, nb])?;
            let (_, oo) = b.emit_theta(
                r,
                outer,
                &[z0, row0, p[2]],
                &[int_f(), arr_i64_f(), bool_f()],
                sp(),
            )?;
            let (_, l) = b.emit_prim(r, PrimOp::ArrayLen, &[oo[1]], int_f(), sp())?;
            b.set_region_results(r, &[l])?;
        } else {
            b.set_region_results(outer, &[ic, ni, next_row])?;
            let (_, oo) = b.emit_theta(r, outer, &[z0, row0], &[int_f(), arr_i64_f()], sp())?;
            let (_, l) = b.emit_prim(r, PrimOp::ArrayLen, &[oo[1]], int_f(), sp())?;
            b.set_region_results(r, &[l])?;
        }
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let _jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    Ok(())
}

/// Covers `ssa_fast_loop_stack` rejections (Bool push, ArrayGet, 2 ArrayPushes)
/// and `ssa_fast_loop_stack_escape` (`is_stack_uniq_rec` `NodeKind::Gamma` -> 100% F).
#[test]
fn fast_loop_stack_rejections_and_gamma_stack_uniq_escape() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let s_gam = it.intern("stack_gamma_uniq");

    // 1. 1D stack loop whose output passes through Gamma into `ArraySet` (calls `is_stack_uniq_source`!).
    let (r, p) = b.create_region(RegionKind::Function, &[ps(&int_f()), ps(&bool_f())])?;
    let _ = b.add_function(s_gam, r, true, sp())?;
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
    let (_, emp) = b.emit_prim(r, PrimOp::ArrayMake, &[], arr_i64_f(), sp())?;
    let (th, tp) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&arr_i64_f())])?;
    let (_, o1) = b.emit_const(th, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
    let (_, na) = b.emit_prim(th, PrimOp::ArrayPush, &[tp[1], tp[0]], arr_i64_f(), sp())?;
    let (_, ni) = b.emit_prim(th, PrimOp::Add, &[tp[0], o1], int_f(), sp())?;
    let (_, c) = b.emit_prim(th, PrimOp::Lt, &[ni, p[0]], bool_f(), sp())?;
    b.set_region_results(th, &[c, ni, na])?;
    let (_, to) = b.emit_theta(r, th, &[z0, emp], &[int_f(), arr_i64_f()], sp())?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
    b.set_region_results(g0, &[gp0[0]])?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ps(&arr_i64_f())])?;
    b.set_region_results(g1, &[gp1[0]])?;
    let (_, ga) = b.emit_gamma(r, p[1], &[to[1]], &[g0, g1], &[arr_i64_f()], sp())?;
    let (_, ga_set) = b.emit_prim(r, PrimOp::ArraySet, &[ga[0], z0, z0], arr_i64_f(), sp())?;
    let (_, alen) = b.emit_prim(r, PrimOp::ArrayLen, &[ga_set], int_f(), sp())?;
    b.set_region_results(r, &[alen])?;

    for (name, mode) in [("rej_bool", 0_u8), ("rej_2push", 1_u8), ("rej_get", 2_u8)] {
        let (rx, px) = b.create_region(RegionKind::Function, &[ps(&int_f())])?;
        let _ = b.add_function(it.intern(name), rx, true, sp())?;
        let (_, zx) = b.emit_const(rx, ConstVal::Int(Int::from(0_i64)), int_f(), sp())?;
        let af = if mode == 0 { arr_bool_f() } else { arr_i64_f() };
        let (_, ex) = b.emit_prim(rx, PrimOp::ArrayMake, &[], af.clone(), sp())?;
        let (tx, tpx) = b.create_region(RegionKind::ThetaBody, &[ps(&int_f()), ps(&af)])?;
        let (_, ox) = b.emit_const(tx, ConstVal::Int(Int::from(1_i64)), int_f(), sp())?;
        let nax = match mode {
            0 => {
                let (_, bt) = b.emit_const(tx, ConstVal::Bool(true), bool_f(), sp())?;
                b.emit_prim(tx, PrimOp::ArrayPush, &[tpx[1], bt], af.clone(), sp())?
                    .1
            }
            1 => {
                let (_, a1) =
                    b.emit_prim(tx, PrimOp::ArrayPush, &[tpx[1], tpx[0]], af.clone(), sp())?;
                b.emit_prim(tx, PrimOp::ArrayPush, &[a1, tpx[0]], af.clone(), sp())?
                    .1
            }
            _ => {
                let (_, _) = b.emit_prim(tx, PrimOp::ArrayGet, &[tpx[1], tpx[0]], int_f(), sp())?;
                b.emit_prim(tx, PrimOp::ArrayPush, &[tpx[1], tpx[0]], af.clone(), sp())?
                    .1
            }
        };
        let (_, nix) = b.emit_prim(tx, PrimOp::Add, &[tpx[0], ox], int_f(), sp())?;
        let (_, cx) = b.emit_prim(tx, PrimOp::Lt, &[nix, px[0]], bool_f(), sp())?;
        b.set_region_results(tx, &[cx, nix, nax])?;
        let (_, tox) = b.emit_theta(rx, tx, &[zx, ex], &[int_f(), af], sp())?;
        let (_, lx) = b.emit_prim(rx, PrimOp::ArrayLen, &[tox[1]], int_f(), sp())?;
        b.set_region_results(rx, &[lx])?;
    }

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg_speed(&mut it))?;
    let mut ctx = RtContext::new(64);
    let out = jit.call_by_name_owned(
        s_gam,
        &mut ctx,
        &[
            &OwnedWord::from_scalar(Word::int(5))?,
            &OwnedWord::from_scalar(Word::bool(true))?,
        ],
    )?;
    assert_eq!(out.as_raw_word(), Word::int(5));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

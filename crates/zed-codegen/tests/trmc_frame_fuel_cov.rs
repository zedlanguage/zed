//! Edge-case, AOT, radix-32 `PVecRoot` hole, and validation coverage for
//! Value-Hole TRMC (`BoxAllocZeroed` / `WriteHoleSlot`), stack `FrameCallable`,
//! and runtime `@fuel(n)` lowering (`Pillars 2 & 3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AotConfig, AtomTable, CodegenError, FuelLimits, JitConfig, JitModule, OptLevel,
    emit_module_object_with_fuel, rt_owned,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, Purity,
    RegionId, RegionKind, ShareRoots, ValueId, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_f32() -> EdgeFact {
    EdgeFact::typed(ZirType::F32)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}
fn emit_unit(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Unit, f_unit(), sp())?.1)
}
fn ep(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ef: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, ef, sp())?.1)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown]))
}
fn jit_cfg(atoms: AtomTable) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        atoms,
    }
}

#[test]
fn pvec_radix32_value_hole_deep_tree_shared_and_oob_coverage() -> TestRes {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("boxTag");
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. 70-element `PVecRoot` (`len = 70 > 64`, `body.shift == 5` radix-32 tree):
    //    fill hole at `idx = 5` (walks internal `PVecNode` -> leaf `PVecNode`) AND `idx = 68` (tail),
    //    then read back both slots and verify exact values + `live_objects() == 0`.
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b.begin_function(interner.intern("pvec_deep_hole"), &[], true, sp())?;
    b.set_entry(fid);
    let d_arr = emit_i64(&mut b, r, 1)?;
    let (_, u) = b.emit_const(r, ConstVal::Unit, f_unit(), sp())?;
    let v_zero = emit_i64(&mut b, r, 0)?;
    let mut args = vec![d_arr];
    for i in 0..70 {
        args.push(if i == 5 || i == 68 { u } else { v_zero });
    }
    let (_, arr70) = b.emit_prim(r, PrimOp::BoxAllocZeroed, &args, f_unk(), sp())?;
    let i5 = emit_i64(&mut b, r, 5)?;
    let i68 = emit_i64(&mut b, r, 68)?;
    let v5 = emit_i64(&mut b, r, 555)?;
    let v68 = emit_i64(&mut b, r, 688)?;
    let (_, _) = b.emit_prim(r, PrimOp::WriteHoleSlot, &[arr70, i5, v5], f_unit(), sp())?;
    let (_, _) = b.emit_prim(r, PrimOp::WriteHoleSlot, &[arr70, i68, v68], f_unit(), sp())?;
    let (_, got5) = b.emit_prim(r, PrimOp::ArrayGet, &[arr70, i5], f_unk(), sp())?;
    let (_, got68) = b.emit_prim(r, PrimOp::ArrayGet, &[arr70, i68], f_unk(), sp())?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[got5, got68], f_unk(), sp())?;
    b.set_region_results(r, &[sum])?;
    let m1 = b.finish();
    let rc1 = plan_module_rc(&m1)?;
    let jit1 = JitModule::compile(&m1, &rc1, jit_cfg(atoms))?;
    let mut ctx = RtContext::default();
    let out = jit1.call_func_owned(fid, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_int(), Some(1243));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Shared `PVecNode` rejection: `ArrayPush` shares `root` `PVecNode` (`refcount == 2`)
    //    so `WriteHoleSlot(arr70, 5, 123)` MUST reject with `#typeMismatch` + zero leaks.
    let mut sb = ModuleBuilder::new();
    let (sfid, sr, _) = sb.begin_function(interner.intern("pvec_shared_hole"), &[], true, sp())?;
    sb.set_entry(sfid);
    let sd_arr = emit_i64(&mut sb, sr, 1)?;
    let (_, su) = sb.emit_const(sr, ConstVal::Unit, f_unit(), sp())?;
    let sv0 = emit_i64(&mut sb, sr, 0)?;
    let mut sargs = vec![sd_arr];
    for i in 0..70 {
        sargs.push(if i == 5 { su } else { sv0 });
    }
    let (_, sarr) = sb.emit_prim(sr, PrimOp::BoxAllocZeroed, &sargs, f_unk(), sp())?;
    let (_, sclone) = sb.emit_prim(sr, PrimOp::ArrayPush, &[sarr, sv0], f_unk(), sp())?;
    let si5 = emit_i64(&mut sb, sr, 5)?;
    let sv123 = emit_i64(&mut sb, sr, 123)?;
    let (_, sres) = sb.emit_prim(
        sr,
        PrimOp::WriteHoleSlot,
        &[sarr, si5, sv123],
        f_unk(),
        sp(),
    )?;
    let (_, _) = sb.emit_prim(sr, PrimOp::ArrayLen, &[sclone], f_int(), sp())?;
    sb.set_region_results(sr, &[sres])?;
    let ms = sb.finish();
    let rcs = plan_module_rc(&ms)?;
    let jits = JitModule::compile(&ms, &rcs, jit_cfg(atoms))?;
    let outs = jits.call_func_owned(sfid, &mut ctx, &[])?;
    assert_eq!(outs.as_ref(&ctx.heap)?.as_atom(), Some(atoms.type_mismatch));
    ctx.heap.release(outs)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // 3. Out-of-bounds `WriteHoleSlot` on `PVecRoot` (`idx = 1`) AND `AtomPayload` (`idx = 1`).
    let mut ob = ModuleBuilder::new();
    let (of1, or1, _) = ob.begin_function(interner.intern("oob_pvec"), &[], true, sp())?;
    let od1 = emit_i64(&mut ob, or1, 1)?;
    let (_, ou1) = ob.emit_const(or1, ConstVal::Unit, f_unit(), sp())?;
    let (_, oarr) = ob.emit_prim(or1, PrimOp::BoxAllocZeroed, &[od1, ou1], f_unk(), sp())?;
    let oi_oob = emit_i64(&mut ob, or1, 1)?;
    let (_, ores1) = ob.emit_prim(
        or1,
        PrimOp::WriteHoleSlot,
        &[oarr, oi_oob, od1],
        f_unk(),
        sp(),
    )?;
    ob.set_region_results(or1, &[ores1])?;

    let (of2, or2, _) = ob.begin_function(interner.intern("oob_atom"), &[], true, sp())?;
    let (_, otag) = ob.emit_const(or2, ConstVal::Atom(tag_sym), f_unk(), sp())?;
    let (_, ou2) = ob.emit_const(or2, ConstVal::Unit, f_unit(), sp())?;
    let (_, ocell) = ob.emit_prim(or2, PrimOp::BoxAllocZeroed, &[otag, ou2], f_unk(), sp())?;
    let oi1 = emit_i64(&mut ob, or2, 1)?;
    let (_, ores2) = ob.emit_prim(
        or2,
        PrimOp::WriteHoleSlot,
        &[ocell, oi1, oi1],
        f_unk(),
        sp(),
    )?;
    ob.set_region_results(or2, &[ores2])?;
    ob.set_entry(of1);
    let mo = ob.finish();
    let rco = plan_module_rc(&mo)?;
    let jito = JitModule::compile(&mo, &rco, jit_cfg(atoms))?;
    for fid_chk in [of1, of2] {
        let res = jito.call_func_owned(fid_chk, &mut ctx, &[])?;
        assert_eq!(res.as_ref(&ctx.heap)?.as_atom(), Some(atoms.out_of_bounds));
        ctx.heap.release(res)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn box_alloc_zeroed_and_write_hole_slot_backend_validation_errors() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Invalid `BoxAllocZeroed` constant descriptor (`Bool(true)`).
    let mut b1 = ModuleBuilder::new();
    let (f1, r1, _) = b1.begin_function(interner.intern("bad_desc_bool"), &[], true, sp())?;
    b1.set_entry(f1);
    let (_, bt) = b1.emit_const(r1, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, u1) = b1.emit_const(r1, ConstVal::Unit, f_unit(), sp())?;
    let (_, v1) = b1.emit_prim(r1, PrimOp::BoxAllocZeroed, &[bt, u1], f_unk(), sp())?;
    b1.set_region_results(r1, &[v1])?;
    let m1 = b1.finish();
    let rc1 = plan_module_rc(&m1)?;
    assert!(matches!(
        JitModule::compile(&m1, &rc1, jit_cfg(atoms)),
        Err(CodegenError::Backend(_))
    ));

    // 2. Non-const `BoxAllocZeroed` descriptor (function parameter).
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("bad_desc_param"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (_, u2) = b2.emit_const(r2, ConstVal::Unit, f_unit(), sp())?;
    let (_, v2) = b2.emit_prim(r2, PrimOp::BoxAllocZeroed, &[p2[0], u2], f_unk(), sp())?;
    b2.set_region_results(r2, &[v2])?;
    let m2 = b2.finish();
    let rc2 = plan_module_rc(&m2)?;
    assert!(matches!(
        JitModule::compile(&m2, &rc2, jit_cfg(atoms)),
        Err(CodegenError::Backend(_))
    ));

    // 3. Wrong arity on `WriteHoleSlot` (2 inputs instead of 3) — bypasses ZIR validation if manually mutated.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("bad_hole_arity"),
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b3.set_entry(f3);
    let (_, v3) = b3.emit_prim(
        r3,
        PrimOp::WriteHoleSlot,
        &[p3[0], p3[1], p3[1]],
        f_unit(),
        sp(),
    )?;
    b3.set_region_results(r3, &[v3])?;
    let mut m3 = b3.finish();
    let rc3 = plan_module_rc(&m3)?;
    // Truncate node inputs span from 3 -> 2 to verify backend fail-closed guard.
    if let Some(node) = m3.nodes.get_mut(zed_zir::NodeId(0)) {
        node.inputs.len = 2;
    }
    assert!(JitModule::compile(&m3, &rc3, jit_cfg(atoms)).is_err());

    // 4. `BoxAllocZeroed(ConstVal::Atom(_), a, b)` with 2 fields (!= 1) rejected fail-closed.
    let mut b4 = ModuleBuilder::new();
    let tag_sym = interner.intern("badAtomArity");
    let (f4, r4, _) = b4.begin_function(interner.intern("bad_atom_fields"), &[], true, sp())?;
    b4.set_entry(f4);
    let (_, ta) = b4.emit_const(
        r4,
        ConstVal::Atom(tag_sym),
        EdgeFact::typed(ZirType::Atom(Some(tag_sym))),
        sp(),
    )?;
    let (_, u4a) = b4.emit_const(r4, ConstVal::Unit, f_unit(), sp())?;
    let (_, u4b) = b4.emit_const(r4, ConstVal::Unit, f_unit(), sp())?;
    let (_, v4) = b4.emit_prim(r4, PrimOp::BoxAllocZeroed, &[ta, u4a, u4b], f_unk(), sp())?;
    b4.set_region_results(r4, &[v4])?;
    let m4 = b4.finish();
    let rc4 = plan_module_rc(&m4)?;
    assert!(matches!(
        JitModule::compile(&m4, &rc4, jit_cfg(atoms)),
        Err(CodegenError::Backend(_))
    ));
    Ok(())
}

#[test]
fn write_hole_slot_negative_controls_fail_closed_with_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    let run_hole_case = |mode: u8, atomic_share: bool| -> Result<String, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let mut local_int = Interner::new();
        let (fid, body, _) = b.begin_function(local_int.intern("hole_neg"), &[], true, sp())?;
        let u = emit_unit(&mut b, body)?;
        let c0 = emit_i64(&mut b, body, 0)?;
        let c1 = emit_i64(&mut b, body, 1)?;
        let c5 = emit_i64(&mut b, body, 5)?;
        let neg1 = emit_i64(&mut b, body, -1)?;
        let val = b
            .emit_prim(body, PrimOp::TupleMake, &[c1, c5], f_tup2(), sp())?
            .1;
        let cell = match mode {
            0 => c1,
            1 => {
                b.emit_const(
                    body,
                    ConstVal::Str("not_a_hole_box".to_owned()),
                    f_unk(),
                    sp(),
                )?
                .1
            }
            _ => {
                b.emit_prim(body, PrimOp::BoxAllocZeroed, &[c0, c1, u], f_tup2(), sp())?
                    .1
            }
        };
        let idx = match mode {
            2 => u,
            3 => neg1,
            4 => c5,
            5 => c0,
            _ => c1,
        };
        let out = b
            .emit_prim(
                body,
                PrimOp::WriteHoleSlot,
                &[cell, idx, val],
                f_unk().with_purity(Purity::Impure),
                sp(),
            )?
            .1;
        b.set_region_results(body, &[out])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let cfg = jit_cfg(atoms);
        let jit = if atomic_share {
            let mut roots = ShareRoots::default();
            roots.parallel_regions.insert(body);
            JitModule::compile_with_share_roots(&m, &rc, cfg, &roots)?
        } else {
            JitModule::compile(&m, &rc, cfg)?
        };
        let mut ctx = RtContext::default();
        let res = jit.call_func_owned(fid, &mut ctx, &[])?;
        let text = rt_owned::format_word_ref_canonical(&ctx, res.as_ref(&ctx.heap)?)?;
        ctx.heap.release(res)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok(text)
    };

    let tm = format!("atom:{}", atoms.type_mismatch);
    let oob = format!("atom:{}", atoms.out_of_bounds);
    assert_eq!(run_hole_case(0, false)?, tm);
    assert_eq!(run_hole_case(1, false)?, tm);
    assert_eq!(run_hole_case(2, false)?, tm);
    assert_eq!(run_hole_case(3, false)?, oob);
    assert_eq!(run_hole_case(4, false)?, oob);
    assert_eq!(run_hole_case(5, false)?, tm);
    assert_eq!(run_hole_case(6, false)?, "unit");

    let mut b_at = ModuleBuilder::new();
    let (fid_at, body_at, _) =
        b_at.begin_function(interner.intern("hole_atomic"), &[], true, sp())?;
    let c0 = emit_i64(&mut b_at, body_at, 0)?;
    let c1 = emit_i64(&mut b_at, body_at, 1)?;
    let u = emit_unit(&mut b_at, body_at)?;
    let t_true = b_at
        .emit_const(body_at, ConstVal::Bool(true), f_bool(), sp())?
        .1;
    let cell_v = b_at
        .emit_prim(
            body_at,
            PrimOp::BoxAllocZeroed,
            &[c0, c1, u],
            f_tup2(),
            sp(),
        )?
        .1;
    let (br_f, _) = b_at.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let uf = emit_unit(&mut b_at, br_f)?;
    b_at.set_region_results(br_f, &[uf])?;
    let (br_par, bp_par) =
        b_at.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let p_c1 = emit_i64(&mut b_at, br_par, 1)?;
    let p_c9 = emit_i64(&mut b_at, br_par, 9)?;
    let val_at = b_at
        .emit_prim(br_par, PrimOp::TupleMake, &[p_c1, p_c9], f_tup2(), sp())?
        .1;
    let out_par = b_at
        .emit_prim(
            br_par,
            PrimOp::WriteHoleSlot,
            &[bp_par[0], p_c1, val_at],
            f_unk().with_purity(Purity::Impure),
            sp(),
        )?
        .1;
    b_at.set_region_results(br_par, &[out_par])?;
    let (_, gout_at) = b_at.emit_gamma(
        body_at,
        t_true,
        &[cell_v],
        &[br_f, br_par],
        &[f_unk()],
        sp(),
    )?;
    b_at.set_region_results(body_at, &[gout_at[0]])?;
    b_at.set_entry(fid_at);
    let m_at = b_at.finish();
    let rc_at = plan_module_rc(&m_at)?;
    let mut roots_at = ShareRoots::default();
    roots_at.parallel_regions.insert(br_par);
    let jit_at = JitModule::compile_with_share_roots(&m_at, &rc_at, jit_cfg(atoms), &roots_at)?;
    let mut ctx_at = RtContext::default();
    let res_at = jit_at.call_func_owned(fid_at, &mut ctx_at, &[])?;
    let txt_at = rt_owned::format_word_ref_canonical(&ctx_at, res_at.as_ref(&ctx_at.heap)?)?;
    ctx_at.heap.release(res_at)?;
    assert_eq!(ctx_at.heap.live_objects(), 0);
    assert_eq!(txt_at, tm);
    let _ = run_hole_case(6, true)?;
    Ok(())
}

#[test]
fn restituted_fuel_exhausted_leaves_arg_alive_and_rejects_theta_fuel_restitution() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let fuel_sym = SymId(atoms.fuel_exhausted);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_ef = EdgeFact::typed(arr_t.clone());
    let fuel_ef = EdgeFact::typed(ZirType::Atom(Some(fuel_sym)));
    let res_ef = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(fuel_sym))]));
    let ps2 = [ParamSpec::new(arr_ef.clone()), ParamSpec::new(f_int())];

    // Part A: `callee_fuel(arr, n)` returns `#fuelExhausted` untouched when `n < 0`,
    // recurses passing `arr` untouched for `n > 0`, and pushes on `n == 0`.
    // Under `@fuel(5)` + `else #fuelExhausted => arr`, `n = 6` trips fuel in `exh_blk`
    // and MUST keep `arr` alive for `outer`'s handler (zero UAF/double-free, `live_objects() == 0`).
    let mut b = ModuleBuilder::new();
    let (ff, fr, fps) = b.begin_function(interner.intern("callee_f_rest"), &ps2, false, sp())?;
    let z0 = emit_i64(&mut b, fr, 0)?;
    let flt = b
        .emit_prim(fr, PrimOp::Lt, &[fps[1], z0], f_bool(), sp())?
        .1;
    let (br_nn, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_neg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let fa = b
        .emit_const(br_neg, ConstVal::Atom(fuel_sym), fuel_ef.clone(), sp())?
        .1;
    b.set_region_results(br_neg, &[fa])?;
    let z1 = emit_i64(&mut b, br_nn, 0)?;
    let feq = b
        .emit_prim(br_nn, PrimOp::Eq, &[fps[1], z1], f_bool(), sp())?
        .1;
    let (br_step, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_done, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let p99 = emit_i64(&mut b, br_done, 99)?;
    let done_a = ep(
        &mut b,
        br_done,
        PrimOp::ArrayPush,
        &[fps[0], p99],
        arr_ef.clone(),
    )?;
    b.set_region_results(br_done, &[done_a])?;
    let one = emit_i64(&mut b, br_step, 1)?;
    let nm1 = ep(&mut b, br_step, PrimOp::Sub, &[fps[1], one], f_int())?;
    let rcall = b
        .emit_apply(
            br_step,
            ApplyTarget::Direct(ff),
            &[fps[0], nm1],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(br_step, &[rcall])?;
    let g2 = b
        .emit_gamma(
            br_nn,
            feq,
            &[],
            &[br_step, br_done],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(br_nn, &[g2])?;
    let g1 = b
        .emit_gamma(
            fr,
            flt,
            &[],
            &[br_nn, br_neg],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(fr, &[g1])?;

    let (fm, mr, mps) = b.begin_function(
        interner.intern("outer_f_rest"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (a42, a9) = (emit_i64(&mut b, mr, 42)?, emit_i64(&mut b, mr, 9)?);
    let arr = b
        .emit_prim(mr, PrimOp::ArrayMake, &[a42, a9], arr_ef.clone(), sp())?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let call = b
        .emit_apply(
            eb,
            ApplyTarget::Direct(ff),
            &[arr, mps[0]],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(eb, &[call])?;
    let (hf, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fuel_ef.clone())])?;
    b.set_region_results(hf, &[arr])?;
    let eo = b
        .emit_else_handle(
            mr,
            eb,
            &[ElseArm {
                atom: fuel_sym,
                handler: hf,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(mr, &[eo])?;
    b.set_entry(fm);
    let m_ok = b.finish();
    let rc_ok = plan_module_rc(&m_ok)?;
    assert!(!rc_ok.restituted_calls.is_empty());
    assert!(
        rc_ok
            .outcomes()
            .func_summary(ff)
            .is_some_and(|s| s.is_param_untouched(0, fuel_sym))
    );
    let run_case = |jit: &JitModule, fid, inp, exp| -> TestRes {
        let mut ctx = RtContext::default();
        let out = jit.call_func_owned(fid, &mut ctx, &[&OwnedWord::int(inp)])?;
        let txt = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(txt, exp, "inp={inp}");
        Ok(())
    };
    let fuel5 = FuelLimits::new().with_limit(ff, 5);
    for po in [false, true] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: po,
            atoms,
        };
        let jit = JitModule::compile_with_fuel(&m_ok, &rc_ok, cfg, &fuel5)?;
        for (inp, exp) in [
            (-1, "array:[int:42,int:9]"),
            (5, "array:[int:42,int:9,int:99]"),
            (6, "array:[int:42,int:9]"),
        ] {
            run_case(&jit, fm, inp, exp)?;
        }
    }

    // Part B: Restituted `#fuelExhausted` callee with `@fuel(n)` AND a `Theta` loop executes soundly.
    let mut bt = ModuleBuilder::new();
    let (ft, ftr, ftps) =
        bt.begin_function(interner.intern("callee_theta_f"), &ps2, false, sp())?;
    let tz0 = emit_i64(&mut bt, ftr, 0)?;
    let tlt = ep(&mut bt, ftr, PrimOp::Lt, &[ftps[1], tz0], f_bool())?;
    let (t_ok, _) = bt.create_region(RegionKind::GammaBranch, &[])?;
    let (t_neg, _) = bt.create_region(RegionKind::GammaBranch, &[])?;
    let tfa = bt
        .emit_const(t_neg, ConstVal::Atom(fuel_sym), fuel_ef.clone(), sp())?
        .1;
    bt.set_region_results(t_neg, &[tfa])?;
    let (tb, tbp) = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (tone, tz1) = (emit_i64(&mut bt, tb, 1)?, emit_i64(&mut bt, tb, 0)?);
    let tnk = ep(&mut bt, tb, PrimOp::Sub, &[tbp[0], tone], f_int())?;
    let tcont = ep(&mut bt, tb, PrimOp::Gt, &[tnk, tz1], f_bool())?;
    bt.set_region_results(tb, &[tcont, tnk])?;
    let (_, tout) = bt.emit_theta(t_ok, tb, &[ftps[1]], &[f_int()], sp())?;
    let tpush = ep(
        &mut bt,
        t_ok,
        PrimOp::ArrayPush,
        &[ftps[0], tout[0]],
        arr_ef.clone(),
    )?;
    bt.set_region_results(t_ok, &[tpush])?;
    let tg = bt
        .emit_gamma(
            ftr,
            tlt,
            &[],
            &[t_ok, t_neg],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    bt.set_region_results(ftr, &[tg])?;
    let (ftm, fmr, fmps) = bt.begin_function(
        interner.intern("outer_theta_f"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (ta1, ta2) = (emit_i64(&mut bt, fmr, 1)?, emit_i64(&mut bt, fmr, 2)?);
    let tarr = ep(&mut bt, fmr, PrimOp::ArrayMake, &[ta1, ta2], arr_ef.clone())?;
    let (teb, _) = bt.create_region(RegionKind::ElseBody, &[])?;
    let res_s = [res_ef];
    let tcall = bt
        .emit_apply(teb, ApplyTarget::Direct(ft), &[tarr, fmps[0]], &res_s, sp())?
        .1[0];
    bt.set_region_results(teb, &[tcall])?;
    let (thf, _) = bt.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fuel_ef)])?;
    bt.set_region_results(thf, &[tarr])?;
    let arm_t = [ElseArm {
        atom: fuel_sym,
        handler: thf,
    }];
    let arr_s = [arr_ef];
    let teo = bt
        .emit_else_handle(fmr, teb, &arm_t, None, &[], &arr_s, sp())?
        .1[0];
    bt.set_region_results(fmr, &[teo])?;
    bt.set_entry(ftm);
    let m_th = bt.finish();
    let rc_th = plan_module_rc(&m_th)?;
    assert!(!rc_th.restituted_calls.is_empty());
    let jit_th = JitModule::compile_with_fuel(
        &m_th,
        &rc_th,
        jit_cfg(atoms),
        &FuelLimits::new().with_limit(ft, 5),
    )?;
    run_case(&jit_th, ftm, -1, "array:[int:1,int:2]")?;
    run_case(&jit_th, ftm, 3, "array:[int:1,int:2,int:0]")?;
    run_case(&jit_th, ftm, 10, "array:[int:1,int:2]")?;
    Ok(())
}

#[test]
fn self_tail_call_lambda_via_load_param_disables_frame_callable() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f_fn1 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let (f_id, r_id, _) = b.begin_function(interner.intern("mk_id_lp"), &[], true, sp())?;
    let (l_id, l_ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(l_id, &[l_ps[0]])?;
    let id_fn = b.emit_lambda(r_id, l_id, 1, 1, &[], f_fn1.clone(), sp())?.1;
    b.set_region_results(r_id, &[id_fn])?;

    let f_ps = [ParamSpec::new(f_int()), ParamSpec::new(f_fn1.clone())];
    let (f_rec, r_rec, ps) = b.begin_function(interner.intern("f_lp_tail"), &f_ps, true, sp())?;
    let c0 = emit_i64(&mut b, r_rec, 0)?;
    let done = ep(&mut b, r_rec, PrimOp::Le, &[ps[0], c0], f_bool())?;
    let (br_rec, br_r) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let (br_base, br_b) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let b0 = emit_i64(&mut b, br_base, 0)?;
    let cb_base = b
        .emit_apply(
            br_base,
            ApplyTarget::Indirect,
            &[br_b[1], b0],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(br_base, &[cb_base])?;

    let (r1, c7) = (emit_i64(&mut b, br_rec, 1)?, emit_i64(&mut b, br_rec, 7)?);
    let nm1 = ep(&mut b, br_rec, PrimOp::Sub, &[br_r[0], r1], f_int())?;
    let tup = ep(&mut b, br_rec, PrimOp::TupleMake, &[br_r[0], c7], f_tup2())?;
    let lps = [ParamSpec::new(f_int()), ParamSpec::new(f_tup2())];
    let (gl, gp) = b.create_region(RegionKind::Lambda, &lps)?;
    let p0 = ep(&mut b, gl, PrimOp::TupleGet(0), &[gp[1]], f_int())?;
    let sum = ep(&mut b, gl, PrimOp::Add, &[gp[0], p0], f_int())?;
    b.set_region_results(gl, &[sum])?;
    let g = b
        .emit_lambda(br_rec, gl, 1, 1, &[tup], f_fn1.clone(), sp())?
        .1;
    let t_true = b
        .emit_const(br_rec, ConstVal::Bool(true), f_bool(), sp())?
        .1;
    let (in_f, _) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let zf = emit_i64(&mut b, in_f, -1)?;
    b.set_region_results(in_f, &[zf])?;
    // Inner Gamma reads forwarded `g` via explicit `NodeKind::LoadParam { index: 1 }`!
    let (in_t, _) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let lp_n = b.emit_load_param(in_t, 0, f_int(), sp())?.1;
    let lp_g = b.emit_load_param(in_t, 1, f_fn1.clone(), sp())?.1;
    let tcall = b
        .emit_apply(
            in_t,
            ApplyTarget::Direct(f_rec),
            &[lp_n, lp_g],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(in_t, &[tcall])?;
    let g_in = b
        .emit_gamma(br_rec, t_true, &[nm1, g], &[in_f, in_t], &[f_int()], sp())?
        .1[0];
    b.set_region_results(br_rec, &[g_in])?;
    let gout = b
        .emit_gamma(r_rec, done, &ps, &[br_rec, br_base], &[f_int()], sp())?
        .1[0];
    b.set_region_results(r_rec, &[gout])?;

    let (fm, rm, mps) = b.begin_function(
        interner.intern("main_lp"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let idv = b
        .emit_apply(rm, ApplyTarget::Direct(f_id), &[], &[f_fn1], sp())?
        .1[0];
    let out = b
        .emit_apply(
            rm,
            ApplyTarget::Direct(f_rec),
            &[mps[0], idv],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(rm, &[out])?;
    b.set_entry(fm);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    for po in [false, true] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: po,
            atoms,
        };
        let jit = JitModule::compile(&m, &rc, cfg)?;
        assert_eq!(
            jit.frame_callables_lowered(),
            0,
            "LoadParam self-tail lambda must stay heap-boxed"
        );
        for (inp, exp) in [(0, "int:0"), (2, "int:1")] {
            let mut ctx = RtContext::default();
            let w_in = OwnedWord::int(inp);
            let res = jit.call_func_owned(fm, &mut ctx, &[&w_in])?;
            let txt = rt_owned::format_word_ref_canonical(&ctx, res.as_ref(&ctx.heap)?)?;
            ctx.heap.release(res)?;
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(txt, exp);
        }
    }
    Ok(())
}

#[test]
fn fuel_aot_theta_nontail_owned_rc_and_all_placeholder_reprs_coverage() -> TestRes {
    let mut interner = Interner::new();
    let other_atom = interner.intern("otherTag");
    let atoms = AtomTable::from_interner(&mut interner);
    let mut limits = FuelLimits::new();
    limits.insert(FuncId(0), 99);
    limits.insert(FuncId(0), 4);
    assert_eq!(limits.limit_of(FuncId(0)), Some(4));

    let mut b = ModuleBuilder::new();

    // f_tail_rc(n: Int, pair: (Int, Int)) -> Unknown
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let f_tup = EdgeFact::typed(tup_ty);
    let f_fn1 = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (f_tail, rt, pt) = b.begin_function(
        interner.intern("f_tail_rc"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup.clone())],
        true,
        sp(),
    )?;
    let (_, tz) = b.emit_const(rt, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, tc) = b.emit_prim(rt, PrimOp::Le, &[pt[0], tz], f_bool(), sp())?;
    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup.clone())],
    )?;
    let (_, lt0) = b.emit_prim(lb, PrimOp::TupleGet(0), &[lps[1]], f_int(), sp())?;
    let (_, lsum) = b.emit_prim(lb, PrimOp::Add, &[lps[0], lt0], f_int(), sp())?;
    b.set_region_results(lb, &[lsum])?;
    let (_, clo) = b.emit_lambda(rt, lb, 1, 1, &[pt[1]], f_fn1, sp())?;
    let (_, c1) = b.emit_const(rt, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, _used) = b.emit_apply(rt, ApplyTarget::Indirect, &[clo, c1], &[f_int()], sp())?;
    let (tb0, tp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup.clone())],
    )?;
    let (_, t1) = b.emit_const(tb0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, tsub) = b.emit_prim(tb0, PrimOp::Sub, &[tp0[0], t1], f_int(), sp())?;
    let (_, ntup) = b.emit_prim(tb0, PrimOp::TupleMake, &[tsub, t1], f_tup.clone(), sp())?;
    let (_, trec) = b.emit_apply(
        tb0,
        ApplyTarget::Direct(f_tail),
        &[tsub, ntup],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(tb0, &[trec[0]])?;
    let (tb1, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup)],
    )?;
    let (_, td) = b.emit_const(tb1, ConstVal::Int(Int::from(42)), f_int(), sp())?;
    b.set_region_results(tb1, &[td])?;
    let (_, tg) = b.emit_gamma(rt, tc, &[pt[0], pt[1]], &[tb0, tb1], &[f_unk()], sp())?;
    b.set_region_results(rt, &[tg[0]])?;

    // f_theta_all(n: Int) -> Unknown (Theta carries all 7 ValReprs).
    let f_at = EdgeFact::typed(ZirType::Atom(Some(other_atom)));
    let (f_th, rth, pth) = b.begin_function(
        interner.intern("f_theta_all"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, i_u) = b.emit_const(rth, ConstVal::Unit, f_unit(), sp())?;
    let (_, i_b) = b.emit_const(rth, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, i_f32) = b.emit_const(rth, ConstVal::F32(CanonF32::new(1.0)), f_f32(), sp())?;
    let (_, i_f64) = b.emit_const(rth, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
    let (_, i_at) = b.emit_const(rth, ConstVal::Atom(other_atom), f_at.clone(), sp())?;
    let th_specs = [
        ParamSpec::new(f_unk()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_bool()),
        ParamSpec::new(f_unit()),
        ParamSpec::new(f_f32()),
        ParamSpec::new(f_f64()),
        ParamSpec::new(f_at.clone()),
    ];
    let (th_body, thp) = b.create_region(RegionKind::ThetaBody, &th_specs)?;
    let (_, thz) = b.emit_const(th_body, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, th1) = b.emit_const(th_body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, th_cont) = b.emit_prim(th_body, PrimOp::Gt, &[thp[1], thz], f_bool(), sp())?;
    let (_, th_next) = b.emit_prim(th_body, PrimOp::Sub, &[thp[1], th1], f_int(), sp())?;
    b.set_region_results(
        th_body,
        &[
            th_cont, thp[0], th_next, thp[2], thp[3], thp[4], thp[5], thp[6],
        ],
    )?;
    let (_, th_out) = b.emit_theta(
        rth,
        th_body,
        &[pth[0], pth[0], i_b, i_u, i_f32, i_f64, i_at],
        &[f_unk(), f_int(), f_bool(), f_unit(), f_f32(), f_f64(), f_at],
        sp(),
    )?;
    b.set_region_results(rth, &[th_out[0]])?;

    // f_nontail_union(n: Int) -> Union([Int, Atom(other)]) (non-tail recursion).
    let f_union = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(other_atom)),
    ]));
    let (f_nt, rnt, pnt) = b.begin_function(
        interner.intern("f_nontail_union"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, ntz) = b.emit_const(rnt, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, ntc) = b.emit_prim(rnt, PrimOp::Le, &[pnt[0], ntz], f_bool(), sp())?;
    let (nb0, np0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, n1) = b.emit_const(nb0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, nsub) = b.emit_prim(nb0, PrimOp::Sub, &[np0[0], n1], f_int(), sp())?;
    let (_, nrec) = b.emit_apply(
        nb0,
        ApplyTarget::Direct(f_nt),
        &[nsub],
        std::slice::from_ref(&f_union),
        sp(),
    )?;
    let (_, nadd) = b.emit_prim(nb0, PrimOp::Add, &[nrec[0], n1], f_union.clone(), sp())?;
    b.set_region_results(nb0, &[nadd])?;
    let (nb1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, nbz) = b.emit_const(nb1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(nb1, &[nbz])?;
    let (_, ng) = b.emit_gamma(rnt, ntc, &[pnt[0]], &[nb0, nb1], &[f_union], sp())?;
    b.set_region_results(rnt, &[ng[0]])?;

    b.set_entry(f_th);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let fuel = FuelLimits::new()
        .with_limit(f_tail, 3)
        .with_limit(f_th, 3)
        .with_limit(f_nt, 3);

    // Compile through BOTH JIT (with proof_opts = true so Theta unboxes all 6 scalar/unit/atom ValReprs!)
    // and AOT `ObjectModule`!
    let mut cfg_fast_po = jit_cfg(atoms);
    cfg_fast_po.enable_proof_opts = true;
    let jit = JitModule::compile_with_fuel(&m, &rc, cfg_fast_po, &fuel)?;
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: false,
        ..AotConfig::default()
    };
    let obj = emit_module_object_with_fuel(&m, &rc, None, None, &aot_cfg, &fuel)?;
    assert!(!obj.bytes.is_empty());

    let mut ctx = RtContext::default();
    let w7 = OwnedWord::int(7);
    let w8 = OwnedWord::int(8);
    let pair = ctx.heap.alloc_tuple_owned(&[&w7, &w8])?;
    let n20 = OwnedWord::int(20);
    let r_tail = jit.call_func_owned(f_tail, &mut ctx, &[&n20, &pair])?;
    assert_eq!(
        r_tail.as_ref(&ctx.heap)?.as_atom(),
        Some(atoms.fuel_exhausted)
    );
    ctx.heap.release(r_tail)?;
    ctx.heap.release(pair)?;

    let r_th = jit.call_func_owned(f_th, &mut ctx, &[&n20])?;
    assert_eq!(
        r_th.as_ref(&ctx.heap)?.as_atom(),
        Some(atoms.fuel_exhausted)
    );
    ctx.heap.release(r_th)?;

    let r_nt = jit.call_func_owned(f_nt, &mut ctx, &[&n20])?;
    assert_eq!(
        r_nt.as_ref(&ctx.heap)?.as_atom(),
        Some(atoms.fuel_exhausted)
    );
    ctx.heap.release(r_nt)?;

    // Also exercise unboxed F32 comparison fast paths in `ssa_prim::try_fast_f32_binop`
    // via a callee taking opaque `F32` params (prevents compile-time constant folding!).
    let mut fb = ModuleBuilder::new();
    let (f_cmp, r_cmp, fp) = fb.begin_function(
        interner.intern("f32_cmps"),
        &[ParamSpec::new(f_f32()), ParamSpec::new(f_f32())],
        true,
        sp(),
    )?;
    let (_, c_eq) = fb.emit_prim(r_cmp, PrimOp::Eq, &[fp[0], fp[1]], f_bool(), sp())?;
    let (_, c_ne) = fb.emit_prim(r_cmp, PrimOp::Ne, &[fp[0], fp[1]], f_bool(), sp())?;
    let (_, c_le) = fb.emit_prim(r_cmp, PrimOp::Le, &[fp[0], fp[1]], f_bool(), sp())?;
    let (_, c_gt) = fb.emit_prim(r_cmp, PrimOp::Gt, &[fp[0], fp[1]], f_bool(), sp())?;
    let (_, c_ge) = fb.emit_prim(r_cmp, PrimOp::Ge, &[fp[0], fp[1]], f_bool(), sp())?;
    let (_, o1) = fb.emit_prim(r_cmp, PrimOp::Or, &[c_eq, c_ne], f_bool(), sp())?;
    let (_, o2) = fb.emit_prim(r_cmp, PrimOp::Or, &[c_le, c_gt], f_bool(), sp())?;
    let (_, o3) = fb.emit_prim(r_cmp, PrimOp::Or, &[o1, o2], f_bool(), sp())?;
    let (_, o4) = fb.emit_prim(r_cmp, PrimOp::Or, &[o3, c_ge], f_bool(), sp())?;
    fb.set_region_results(r_cmp, &[o4])?;
    let (f_wrap, r_wrap, _) = fb.begin_function(interner.intern("f32_wrap"), &[], true, sp())?;
    fb.set_entry(f_wrap);
    let (_, fa) = fb.emit_const(r_wrap, ConstVal::F32(CanonF32::new(1.5)), f_f32(), sp())?;
    let (_, fbv) = fb.emit_const(r_wrap, ConstVal::F32(CanonF32::new(2.5)), f_f32(), sp())?;
    let (_, fcall) = fb.emit_apply(
        r_wrap,
        ApplyTarget::Direct(f_cmp),
        &[fa, fbv],
        &[f_bool()],
        sp(),
    )?;
    fb.set_region_results(r_wrap, &[fcall[0]])?;
    let fm = fb.finish();
    let frc = plan_module_rc(&fm)?;
    let mut fcfg = jit_cfg(atoms);
    fcfg.enable_proof_opts = true;
    let fjit = JitModule::compile(&fm, &frc, fcfg)?;
    let fres = fjit.call_func_owned(f_wrap, &mut ctx, &[])?;
    assert_eq!(fres.as_ref(&ctx.heap)?.as_bool(), Some(true));
    ctx.heap.release(fres)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

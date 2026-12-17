//! Direct ZIR-builder coverage for `ssa_slp/mem.rs`, `ssa_slp/schedule.rs`,
//! `ssa_slp/plan.rs`, and `ssa_slp.rs`: contiguous `FlatF64`/`FlatI64` 128-bit
//! `VecLoad`/`VecStore` fast paths, cold slow-path fallbacks (OOB, non-flat,
//! shared `rc > 1`), NaN canonicalization, `-0.0`, subnormals, relative indices
//! (`i, i+1`, `1+i`, `i-1, i`), intervening-write barrier, and AOT emission.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif,
    emit_module_object,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{MainLimits, OwnedWord, PortCaps, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(lo)),
            hi: Some(Int::from(hi)),
        }),
        ..DomainSummary::default()
    });
    f
}

fn compile_and_clif(
    module: &zed_zir::ZirModule,
    interner: &mut Interner,
) -> Result<(JitModule, String), Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let atoms = AtomTable::from_interner(interner);
    let clif = dump_module_clif(module, &rc, atoms, OptLevel::Speed, true)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: false,
        stack_limit: 4096,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "slp_mem_cov".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let _obj = emit_module_object(module, &rc, None, None, &aot_cfg)?;
    Ok((jit, clif))
}

#[test]
fn ssa_slp_flat_f64_i64_vec_load_store_fast_and_slow_paths() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f64_f = EdgeFact::typed(ZirType::F64);
    let i_f = bounded_i64(0, 1000);
    let i_small = bounded_i64(-10, 1000);

    // 1. FlatF64 VecLoad (const 0, 1 and rel i-1, i, 1+i) + F64X2 arithmetic + VecStore (const 0, 1)
    let f_f64_sym = interner.intern("vec_f64_load_store");
    let (_, r1, p1) = b.begin_function(
        f_f64_sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(i_small.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp,
    )?;
    let (a, idx, v0, v1) = (p1[0], p1[1], p1[2], p1[3]);
    let (_, c0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, idx_m1) = b.emit_prim(r1, PrimOp::Sub, &[idx, c1], i_small.clone(), sp)?;
    let (_, c1_p_idx) = b.emit_prim(r1, PrimOp::Add, &[c1, idx], i_small.clone(), sp)?;
    // Consecutive loads: idx - 1 and idx (offset -1 and 0 -> VecLoad F64X2)
    let (_, lm1) = b.emit_prim(r1, PrimOp::ArrayGet, &[a, idx_m1], f64_f.clone(), sp)?;
    let (_, l0) = b.emit_prim(r1, PrimOp::ArrayGet, &[a, idx], f64_f.clone(), sp)?;
    let (_, lp1) = b.emit_prim(r1, PrimOp::ArrayGet, &[a, c1_p_idx], f64_f.clone(), sp)?;
    let (_, s0) = b.emit_prim(r1, PrimOp::Add, &[lm1, v0], f64_f.clone(), sp)?;
    let (_, s1) = b.emit_prim(r1, PrimOp::Add, &[l0, v1], f64_f.clone(), sp)?;
    // Consecutive stores at 0 and 1 -> VecStore F64X2 (NaN canonicalization + rc == 1 fast path)
    let (_, a1) = b.emit_prim(r1, PrimOp::ArraySet, &[a, c0, s0], arr_f.clone(), sp)?;
    let (_, a2) = b.emit_prim(r1, PrimOp::ArraySet, &[a1, c1, s1], arr_f.clone(), sp)?;
    // Read back a2[0] + a2[1] via VecLoad F64X2 (const 0, 1)
    let (_, r0) = b.emit_prim(r1, PrimOp::ArrayGet, &[a2, c0], f64_f.clone(), sp)?;
    let (_, r1v) = b.emit_prim(r1, PrimOp::ArrayGet, &[a2, c1], f64_f.clone(), sp)?;
    let (_, sum0) = b.emit_prim(r1, PrimOp::Add, &[r0, r1v], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(r1, PrimOp::Add, &[sum0, lp1], f64_f.clone(), sp)?;
    b.set_region_results(r1, &[sum])?;

    // 2. FlatI64 VecLoad (i, i + 1) + I64X2 arithmetic + VecStore (i, i + 1)
    let f_i64_sym = interner.intern("vec_i64_load_store");
    let (_, r2, p2) = b.begin_function(
        f_i64_sym,
        &[ParamSpec::new(arr_i.clone()), ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (ai, ii) = (p2[0], p2[1]);
    let (_, ic1) = b.emit_const(r2, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, ii_p1) = b.emit_prim(r2, PrimOp::Add, &[ii, ic1], i_f.clone(), sp)?;
    let (_, x0) = b.emit_prim(r2, PrimOp::ArrayGet, &[ai, ii], i_f.clone(), sp)?;
    let (_, x1) = b.emit_prim(r2, PrimOp::ArrayGet, &[ai, ii_p1], i_f.clone(), sp)?;
    let (_, y0) = b.emit_prim(r2, PrimOp::Add, &[x0, ic1], i_f.clone(), sp)?;
    let (_, y1) = b.emit_prim(r2, PrimOp::Add, &[x1, ic1], i_f.clone(), sp)?;
    let (_, ai1) = b.emit_prim(r2, PrimOp::ArraySet, &[ai, ii, y0], arr_i.clone(), sp)?;
    let (_, ai2) = b.emit_prim(r2, PrimOp::ArraySet, &[ai1, ii_p1, y1], arr_i.clone(), sp)?;
    let (_, z0) = b.emit_prim(r2, PrimOp::ArrayGet, &[ai2, ii], i_f.clone(), sp)?;
    let (_, z1) = b.emit_prim(r2, PrimOp::ArrayGet, &[ai2, ii_p1], i_f.clone(), sp)?;
    let (_, isum) = b.emit_prim(r2, PrimOp::Add, &[z0, z1], i_f.clone(), sp)?;
    b.set_region_results(r2, &[isum])?;

    // 3. Guard edge cases: intervening ArraySet barrier, negative const idx, non-contiguous loads,
    //    double-used intermediate array, boxed elem, non-Add/Sub idx, and @cryptosafe skip.
    let f_edge_sym = interner.intern("vec_mem_guards");
    let (_, r3, p3) = b.begin_function(
        f_edge_sym,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ],
        true,
        sp,
    )?;
    let (ae, ie, se) = (p3[0], p3[1], p3[2]);
    let (_, neg1) = b.emit_const(r3, ConstVal::Int(Int::from(-1)), i_small.clone(), sp)?;
    let (_, k0) = b.emit_const(r3, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, k1) = b.emit_const(r3, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, k3) = b.emit_const(r3, ConstVal::Int(Int::from(3)), i_f.clone(), sp)?;
    let (_, kf) = b.emit_const(r3, ConstVal::F64(CanonF64::new(2.0)), f64_f.clone(), sp)?;
    let (_, imul) = b.emit_prim(r3, PrimOp::Mul, &[ie, k3], i_f.clone(), sp)?;
    // Negative const idx skipped, intervening ArraySet breaks load pairing, non-adjacent k0/k3 skipped
    let (_, gneg) = b.emit_prim(r3, PrimOp::ArrayGet, &[ae, neg1], f64_f.clone(), sp)?;
    let (_, g0) = b.emit_prim(r3, PrimOp::ArrayGet, &[ae, k0], f64_f.clone(), sp)?;
    let (_, mid) = b.emit_prim(r3, PrimOp::ArraySet, &[ae, k0, kf], arr_f.clone(), sp)?;
    let (_, g1) = b.emit_prim(r3, PrimOp::ArrayGet, &[ae, k1], f64_f.clone(), sp)?;
    let (_, g3) = b.emit_prim(r3, PrimOp::ArrayGet, &[ae, k3], f64_f.clone(), sp)?;
    let (_, gmul) = b.emit_prim(r3, PrimOp::ArrayGet, &[ae, imul], f64_f.clone(), sp)?;
    // Boxed ArraySet skipped, non-adjacent ArraySet skipped, double-used mid skipped
    let (_, _sb) = b.emit_prim(r3, PrimOp::ArraySet, &[mid, k1, se], arr_f.clone(), sp)?;
    let (_, s_gap) = b.emit_prim(r3, PrimOp::ArraySet, &[mid, k3, g0], arr_f.clone(), sp)?;
    let (_, _tail) = b.emit_prim(r3, PrimOp::ArraySet, &[s_gap, k0, g1], arr_f, sp)?;
    let (_, e0) = b.emit_prim(r3, PrimOp::Add, &[g0, g1], f64_f.clone(), sp)?;
    let (_, e1) = b.emit_prim(r3, PrimOp::Add, &[gneg, g3], f64_f.clone(), sp)?;
    let (_, e2) = b.emit_prim(r3, PrimOp::Add, &[e0, e1], f64_f.clone(), sp)?;
    let (_, out_e) = b.emit_prim(r3, PrimOp::Add, &[e2, gmul], f64_f.clone(), sp)?;
    b.set_region_results(r3, &[out_e])?;

    // 4. @cryptosafe function with consecutive loads/stores -> must skip VecLoad/VecStore
    let f_cry_sym = interner.intern("vec_crypto_skip");
    let (cry_fid, r4, p4) =
        b.begin_function(f_cry_sym, &[ParamSpec::new(arr_i.clone())], true, sp)?;
    let (_, cc0) = b.emit_const(r4, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, cc1) = b.emit_const(r4, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, cg0) = b.emit_prim(r4, PrimOp::ArrayGet, &[p4[0], cc0], i_f.clone(), sp)?;
    let (_, cg1) = b.emit_prim(r4, PrimOp::ArrayGet, &[p4[0], cc1], i_f.clone(), sp)?;
    let (_, csum) = b.emit_prim(r4, PrimOp::Add, &[cg0, cg1], i_f, sp)?;
    b.set_region_results(r4, &[csum])?;

    let mut module = b.finish();
    module.cryptosafe_funcs.push(cry_fid);

    let (jit, clif) = compile_and_clif(&module, &mut interner)?;
    assert!(
        clif.contains("load.f64x2") && clif.contains("load.i64x2"),
        "expected load.f64x2 and load.i64x2 in CLIF:\n{clif}"
    );

    // Execute FlatF64 fast path (unique rc == 1) + NaN / -0.0 / subnormal + shared rc > 1 slow path
    let mut ctx = RtContext::new(4096);
    let mk_f64_arr = |ctx: &mut RtContext, xs: &[f64]| -> Result<OwnedWord, Box<dyn Error>> {
        let owned: Vec<OwnedWord> = xs
            .iter()
            .map(|&x| OwnedWord::from_scalar(Word::f64(x)))
            .collect::<Result<_, _>>()?;
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let arr = ctx.heap.alloc_array_owned(&refs)?;
        for w in owned {
            ctx.heap.release(w)?;
        }
        Ok(arr)
    };
    let mk_i64_arr = |ctx: &mut RtContext, xs: &[i64]| -> Result<OwnedWord, Box<dyn Error>> {
        let owned: Vec<OwnedWord> = xs
            .iter()
            .map(|&x| OwnedWord::from_scalar(Word::int(x)))
            .collect::<Result<_, _>>()?;
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let arr = ctx.heap.alloc_array_owned(&refs)?;
        for w in owned {
            ctx.heap.release(w)?;
        }
        Ok(arr)
    };

    // Fast path: unique FlatF64 [10.0, 20.0, 30.0], idx=1, v0=1.5, v1=2.5 -> (10+1.5)+(20+2.5)=34.0
    let a_uniq = mk_f64_arr(&mut ctx, &[10.0, 20.0, 30.0])?;
    let idx1 = OwnedWord::from_scalar(Word::int(1))?;
    let v0w = OwnedWord::from_scalar(Word::f64(1.5))?;
    let v1w = OwnedWord::from_scalar(Word::f64(2.5))?;
    let res = jit.call_by_name_owned(f_f64_sym, &mut ctx, &[&a_uniq, &idx1, &v0w, &v1w])?;
    assert_eq!(res.as_f64(), Some(64.0));
    ctx.heap.release(res)?;
    ctx.heap.release(a_uniq)?;

    // Slow path (shared rc > 1) + IEEE-754 -0.0 and subnormal 5e-324
    let a_shared = mk_f64_arr(&mut ctx, &[0.0, 0.0, 0.0])?;
    let a_dup = ctx.heap.retain_owned(&a_shared)?;
    let nz = OwnedWord::from_scalar(Word::f64(-0.0))?;
    let sub = OwnedWord::from_scalar(Word::f64(5.0e-324))?;
    let res_sh = jit.call_by_name_owned(f_f64_sym, &mut ctx, &[&a_shared, &idx1, &nz, &sub])?;
    assert_eq!(res_sh.as_f64(), Some(5.0e-324));
    ctx.heap.release(res_sh)?;
    ctx.heap.release(a_shared)?;
    ctx.heap.release(a_dup)?;
    ctx.heap.release(nz)?;
    ctx.heap.release(sub)?;

    // NaN canonicalization on VecStore fast path
    let a_nan = mk_f64_arr(&mut ctx, &[1.0, 2.0, 3.0])?;
    let nan_w = OwnedWord::from_scalar(Word::f64(f64::NAN))?;
    let res_nan = jit.call_by_name_owned(f_f64_sym, &mut ctx, &[&a_nan, &idx1, &nan_w, &v1w])?;
    assert!(res_nan.as_f64().is_some_and(f64::is_nan));
    ctx.heap.release(res_nan)?;
    ctx.heap.release(a_nan)?;
    ctx.heap.release(nan_w)?;

    // FlatI64 fast path (unique rc == 1) and slow path (shared rc > 1)
    let ai_uniq = mk_i64_arr(&mut ctx, &[10, 20, 30])?;
    let idx0 = OwnedWord::from_scalar(Word::int(0))?;
    let r_i = jit.call_by_name_owned(f_i64_sym, &mut ctx, &[&ai_uniq, &idx0])?;
    assert_eq!(r_i.as_int(), Some(32));
    ctx.heap.release(r_i)?;
    ctx.heap.release(ai_uniq)?;

    let ai_sh = mk_i64_arr(&mut ctx, &[5, 7, 9])?;
    let ai_dup = ctx.heap.retain_owned(&ai_sh)?;
    let r_ish = jit.call_by_name_owned(f_i64_sym, &mut ctx, &[&ai_sh, &idx0])?;
    assert_eq!(r_ish.as_int(), Some(14));
    ctx.heap.release(r_ish)?;
    ctx.heap.release(ai_sh)?;
    ctx.heap.release(ai_dup)?;

    ctx.heap.release(idx0)?;
    ctx.heap.release(idx1)?;
    ctx.heap.release(v0w)?;
    ctx.heap.release(v1w)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects must be 0");
    Ok(())
}

#[test]
fn ssa_slp_ops_plan_schedule_and_hoisted_coverage() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let i_f = bounded_i64(-1000, 1000);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let str_f = EdgeFact::typed(ZirType::Str);

    // Intrinsic MathSqrt helper
    let sqrt_sym = interner.intern("math_sqrt");
    let (sqrt_fid, sqrt_r, sqrt_p) =
        b.begin_function(sqrt_sym, &[ParamSpec::new(f64_f.clone())], false, sp)?;
    b.set_region_results(sqrt_r, &[sqrt_p[0]])?;

    // 1. Sub, Neg, Sqrt, squaring (x*x -> same operand slot), const-vec operands,
    //    cross-depth independent pair, unprofitable i64 pair, and string blob const.
    let f_ops_sym = interner.intern("slp_ops_cov");
    let (_, r, ps) = b.begin_function(
        f_ops_sym,
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (x0, x1) = (ps[0], ps[1]);
    let (_, cf2) = b.emit_const(r, ConstVal::F64(CanonF64::new(2.0)), f64_f.clone(), sp)?;
    let (_, cf3) = b.emit_const(r, ConstVal::F64(CanonF64::new(3.0)), f64_f.clone(), sp)?;
    let (_, _sblob) = b.emit_const(r, ConstVal::Str("slp_blob".to_owned()), str_f, sp)?;
    // Squaring: x0*x0 and x1*x1 (hits op_vecs[slot - 1] reuse)
    let (_, sq0) = b.emit_prim(r, PrimOp::Mul, &[x0, x0], f64_f.clone(), sp)?;
    let (_, sq1) = b.emit_prim(r, PrimOp::Mul, &[x1, x1], f64_f.clone(), sp)?;
    // Const-vec Sub: sq0 - 2.0, sq1 - 3.0 (hits fsub + emit_const_vec)
    let (_, sub0) = b.emit_prim(r, PrimOp::Sub, &[sq0, cf2], f64_f.clone(), sp)?;
    let (_, sub1) = b.emit_prim(r, PrimOp::Sub, &[sq1, cf3], f64_f.clone(), sp)?;
    // Sqrt pair (hits IntrinsicId::MathSqrt in plan.rs + sqrt in ssa_slp.rs)
    let (_, rt0) = b.emit_apply(
        r,
        zed_zir::ApplyTarget::Direct(sqrt_fid),
        &[sub0],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, rt1) = b.emit_apply(
        r,
        zed_zir::ApplyTarget::Direct(sqrt_fid),
        &[sub1],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    // Neg pair (hits fneg in ssa_slp.rs)
    let (_, ng0) = b.emit_prim(r, PrimOp::Neg, &[rt0[0]], f64_f.clone(), sp)?;
    let (_, ng1) = b.emit_prim(r, PrimOp::Neg, &[rt1[0]], f64_f.clone(), sp)?;
    // Cross-depth independent F64 Add pair: depth 0 (x0+cf2) and depth 5 (ng0+cf3)
    let (_, cd0) = b.emit_prim(r, PrimOp::Add, &[x0, cf2], f64_f.clone(), sp)?;
    let (_, cd1) = b.emit_prim(r, PrimOp::Add, &[ng0, cf3], f64_f.clone(), sp)?;
    let (_, fsum0) = b.emit_prim(r, PrimOp::Add, &[ng1, cd0], f64_f.clone(), sp)?;
    let (_, fsum1) = b.emit_prim(r, PrimOp::Add, &[fsum0, cd1], f64_f.clone(), sp)?;
    b.set_region_results(r, &[fsum1])?;

    // Unprofitable isolated i64 Add pair (hits schedule.rs active[ci] = false)
    let f_unp_sym = interner.intern("slp_unprof_i64");
    let (_, ur, ups) = b.begin_function(
        f_unp_sym,
        &[
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(i_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, u0) = b.emit_prim(ur, PrimOp::Add, &[ups[0], ups[1]], i_f.clone(), sp)?;
    let (_, u1) = b.emit_prim(ur, PrimOp::Add, &[ups[2], ups[3]], i_f.clone(), sp)?;
    let (_, ui) = b.emit_prim(ur, PrimOp::Add, &[u0, u1], i_f.clone(), sp)?;
    b.set_region_results(ur, &[ui])?;

    // 2. Theta loop with FlatF64 VecLoad (hits hoisted flat vec closures in ssa_slp/mem.rs + Theta in plan.rs)
    let f_loop_sym = interner.intern("slp_theta_hoist");
    let (_, lr, lps) = b.begin_function(
        f_loop_sym,
        &[ParamSpec::new(arr_f), ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    let (la, ln) = (lps[0], lps[1]);
    let (_, z0) = b.emit_const(lr, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, fz) = b.emit_const(lr, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?;
    let (tb, tps) = b.create_region(
        zed_zir::RegionKind::ThetaBody,
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(f64_f.clone())],
    )?;
    let (ti, tacc) = (tps[0], tps[1]);
    let (_, tc1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, tc2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    let (_, tip1) = b.emit_prim(tb, PrimOp::Add, &[ti, tc1], i_f.clone(), sp)?;
    let (_, tg0) = b.emit_prim(tb, PrimOp::ArrayGet, &[la, ti], f64_f.clone(), sp)?;
    let (_, tg1) = b.emit_prim(tb, PrimOp::ArrayGet, &[la, tip1], f64_f.clone(), sp)?;
    let (_, tpair) = b.emit_prim(tb, PrimOp::Add, &[tg0, tg1], f64_f.clone(), sp)?;
    let (_, tnacc) = b.emit_prim(tb, PrimOp::Add, &[tacc, tpair], f64_f.clone(), sp)?;
    let (_, tni) = b.emit_prim(tb, PrimOp::Add, &[ti, tc2], i_f.clone(), sp)?;
    let (_, tcond) = b.emit_prim(
        tb,
        PrimOp::Lt,
        &[tni, ln],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[tcond, tni, tnacc])?;
    let (_, touts) = b.emit_theta(lr, tb, &[z0, fz], &[i_f, f64_f], sp)?;
    b.set_region_results(lr, &[touts[1]])?;

    let mut module = b.finish();
    module.intrinsics.push(zed_zir::IntrinsicTag {
        func: sqrt_fid,
        id: zed_zir::IntrinsicId::MathSqrt,
    });

    // Compile with OptLevel::Fast / enable_proof_opts: false too (hits plan.rs L205)
    let rc = plan_module_rc(&module)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let _clif_off = dump_module_clif(&module, &rc, atoms, OptLevel::Fast, false)?;

    let (jit, clif) = compile_and_clif(&module, &mut interner)?;
    assert!(clif.contains("fsub") && clif.contains("fneg") && clif.contains("sqrt"));

    let mut ctx = RtContext::new(4096);
    let w3 = OwnedWord::from_scalar(Word::f64(3.0))?;
    let w4 = OwnedWord::from_scalar(Word::f64(4.0))?;
    let i1 = OwnedWord::from_scalar(Word::int(1))?;
    let i2 = OwnedWord::from_scalar(Word::int(2))?;
    let r_ops = jit.call_by_name_owned(f_ops_sym, &mut ctx, &[&w3, &w4])?;
    let r_unp = jit.call_by_name_owned(f_unp_sym, &mut ctx, &[&i1, &i2, &i1, &i2])?;
    assert_eq!(r_unp.as_int(), Some(6));
    ctx.heap.release(r_unp)?;
    assert!(r_ops.as_f64().is_some_and(f64::is_finite));
    ctx.heap.release(r_ops)?;

    let owned_elems: Vec<OwnedWord> = [1.0, 2.0, 3.0, 4.0]
        .iter()
        .map(|&x| OwnedWord::from_scalar(Word::f64(x)))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = owned_elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in owned_elems {
        ctx.heap.release(w)?;
    }
    let n4 = OwnedWord::from_scalar(Word::int(4))?;
    let r_loop = jit.call_by_name_owned(f_loop_sym, &mut ctx, &[&arr, &n4])?;
    assert_eq!(r_loop.as_f64(), Some(10.0));
    ctx.heap.release(r_loop)?;
    ctx.heap.release(arr)?;
    ctx.heap.release(n4)?;
    ctx.heap.release(w3)?;
    ctx.heap.release(w4)?;
    ctx.heap.release(i1)?;
    ctx.heap.release(i2)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn cross_depth_leftover_fdiv_pair_packs_in_clif() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let sym = interner.intern("xdepth_fdiv");
    let (_, rid, params) = b.begin_function(
        sym,
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    // d0 at depth 0, sum at depth 0 -> d1 at depth 1; independent FDivs pair via leftover pass.
    let (_, d0) = b.emit_prim(rid, PrimOp::Div, &[params[0], params[1]], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[params[0], params[1]], f64_f.clone(), sp)?;
    let (_, d1) = b.emit_prim(rid, PrimOp::Div, &[sum, params[1]], f64_f.clone(), sp)?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[d0, d1], f64_f, sp)?;
    b.set_region_results(rid, &[out])?;
    let module = b.finish();
    let (jit, clif) = compile_and_clif(&module, &mut interner)?;
    assert!(
        clif.contains("splat.f64x2") && clif.contains("fdiv "),
        "expected cross-depth fdiv.f64x2 pack:\n{clif}"
    );
    let mut ctx = RtContext::new(4096);
    let a = OwnedWord::from_scalar(Word::f64(6.0))?;
    let c = OwnedWord::from_scalar(Word::f64(2.0))?;
    let res = jit.call_by_name_owned(sym, &mut ctx, &[&a, &c])?;
    assert_eq!(res.as_f64(), Some(7.0));
    ctx.heap.release(res)?;
    ctx.heap.release(a)?;
    ctx.heap.release(c)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

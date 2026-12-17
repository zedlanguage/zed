//! Wave P2B self-tail BCE & unswitch unit tests (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ApplyTarget, ModuleBuilder, PrimOp, RegionKind, plan_module_rc};

use super::{TestRes, arr_i64_f, bool_f, int_f, k_bool, k_int, ps, sp};
use crate::{JitConfig, JitModule, OptLevel};

#[test]
fn tail_bce_covers_comm_add_multistep_sub_shr64_gamma_le_and_unswitch_stack_guard() -> TestRes {
    // 1. Self-tail loop with:
    //    - non-tail helper call (forces needs_stack_guard == true in ssa_flat_mut_unswitch!)
    //    - commutative `1 + i`, large `+ 32` (rejected), `Shr` by 64 (rejected),
    //    - inner Gamma merging `le_bound` (`if flag { i + 1 } else { i }`),
    //    - multi-step decrement `pos - 2` under `pos >= 2`,
    //    - shared (rc == 2) input exercising cold fallback path!
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (h_id, hr, hp) =
        b.begin_function(it.intern("helper"), &[ps(&int_f(0, 1000))], true, sp())?;
    let c999 = k_int(&mut b, hr, 999)?;
    let (_, hgt) = b.emit_prim(hr, PrimOp::Gt, &[hp[0], c999], bool_f(), sp())?;
    let (hg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(hg0, &[hp[0]])?;
    let (hg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let hc1 = k_int(&mut b, hg1, 1)?;
    let (_, hm1) = b.emit_prim(hg1, PrimOp::Sub, &[hp[0], hc1], int_f(0, 1000), sp())?;
    let (_, hrec) = b.emit_apply(
        hg1,
        ApplyTarget::Direct(h_id),
        &[hm1],
        &[int_f(0, 1000)],
        sp(),
    )?;
    let (_, hadd) = b.emit_prim(hg1, PrimOp::Add, &[hrec[0], hc1], int_f(0, 1001), sp())?;
    b.set_region_results(hg1, &[hadd])?;
    let (_, hout) = b.emit_gamma(hr, hgt, &[], &[hg0, hg1], &[int_f(0, 1001)], sp())?;
    b.set_region_results(hr, &hout)?;

    let (fid, r, p) = b.begin_function(
        it.intern("decr2"),
        &[
            ps(&arr_i64_f()),
            ps(&arr_i64_f()),
            ps(&int_f(0, 100)),
            ps(&int_f(0, 100)),
            ps(&bool_f()),
        ],
        true,
        sp(),
    )?;
    let (arr, arr2, pos, k_idx, flag) = (p[0], p[1], p[2], p[3], p[4]);
    let c2 = k_int(&mut b, r, 2)?;
    let c64 = k_int(&mut b, r, 64)?;
    let c32 = k_int(&mut b, r, 32)?;
    let (_, lp_pos) = b.emit_load_param(r, 2, int_f(0, 100), sp())?;
    let (_, ge2) = b.emit_prim(r, PrimOp::Ge, &[lp_pos, c2], bool_f(), sp())?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, hv) = b.emit_apply(
        g0,
        ApplyTarget::Direct(h_id),
        &[pos],
        &[int_f(0, 1000)],
        sp(),
    )?;
    let (_, h_plus) = b.emit_prim(g0, PrimOp::Add, &[hv[0], c2], int_f(0, 1002), sp())?;
    b.set_region_results(g0, &[h_plus])?;

    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p2) = b.emit_prim(g1, PrimOp::Sub, &[pos, c2], int_f(0, 100), sp())?;
    let c1 = k_int(&mut b, g1, 1)?;
    let (_, _shr1) = b.emit_prim(g1, PrimOp::Shr, &[p2, c1], int_f(0, 100), sp())?;
    let (_, _shr64) = b.emit_prim(g1, PrimOp::Shr, &[p2, c64], int_f(0, 100), sp())?;
    let (_, _add32) = b.emit_prim(g1, PrimOp::Add, &[c32, p2], int_f(0, 200), sp())?;
    let (_, _comm1) = b.emit_prim(g1, PrimOp::Add, &[c2, p2], int_f(0, 200), sp())?;
    let (_, _mul_other) = b.emit_prim(g1, PrimOp::Mul, &[p2, c2], int_f(0, 200), sp())?;
    // Gamma merging le_bound (p2 is in_b, pos is le_bound -> merged result is le_bound)
    let (mg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mg0, &[pos])?;
    let (mg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mg1, &[p2])?;
    let (_, _merged_le) = b.emit_gamma(g1, flag, &[], &[mg0, mg1], &[int_f(0, 100)], sp())?;
    let (mg2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mg2, &[k_idx])?;
    let (mg3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mg3, &[pos])?;
    let (_, _merged_none) = b.emit_gamma(g1, flag, &[], &[mg2, mg3], &[int_f(0, 100)], sp())?;

    // Guarded `k_idx >= 2` -> `k_idx - 1` (min_val without le_bound, hits tail_bce.rs:148)
    let (_, kge2) = b.emit_prim(g1, PrimOp::Ge, &[k_idx, c2], bool_f(), sp())?;
    let (kg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(kg0, &[k_idx])?;
    let (kg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, km1) = b.emit_prim(kg1, PrimOp::Sub, &[k_idx, c1], int_f(0, 100), sp())?;
    b.set_region_results(kg1, &[km1])?;
    let (_, _ksub) = b.emit_gamma(g1, kge2, &[], &[kg0, kg1], &[int_f(0, 100)], sp())?;
    let (_, aset) = b.emit_prim(g1, PrimOp::ArraySet, &[arr, p2, p2], arr_i64_f(), sp())?;
    let (_, aset2) = b.emit_prim(g1, PrimOp::ArraySet, &[arr2, k_idx, p2], arr_i64_f(), sp())?;
    let (_, rec) = b.emit_apply(
        g1,
        ApplyTarget::Direct(fid),
        &[aset, aset2, p2, k_idx, flag],
        &[int_f(0, 1000)],
        sp(),
    )?;
    b.set_region_results(g1, &rec)?;
    let (_, out) = b.emit_gamma(r, ge2, &[], &[g0, g1], &[int_f(0, 1000)], sp())?;
    b.set_region_results(r, &out)?;

    // Hoisted self-tail function with no integer induction param -> hits tail_bce.rs:443
    let (nfid, nr, np) = b.begin_function(
        it.intern("no_bce"),
        &[ps(&arr_i64_f()), ps(&bool_f())],
        true,
        sp(),
    )?;
    let (ng0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ng0, &[np[0]])?;
    let (ng1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let nz = k_int(&mut b, ng1, 0)?;
    let (_, nset) = b.emit_prim(ng1, PrimOp::ArraySet, &[np[0], nz, nz], arr_i64_f(), sp())?;
    let nfls = k_bool(&mut b, ng1, false)?;
    let (_, nrec) = b.emit_apply(
        ng1,
        ApplyTarget::Direct(nfid),
        &[nset, nfls],
        &[arr_i64_f()],
        sp(),
    )?;
    b.set_region_results(ng1, &nrec)?;
    let (_, nout) = b.emit_gamma(nr, np[1], &[], &[ng0, ng1], &[arr_i64_f()], sp())?;
    b.set_region_results(nr, &nout)?;

    let (_, mkr, _) = b.begin_function(it.intern("mk"), &[], true, sp())?;
    let mut elems = Vec::new();
    for i in 0..8i64 {
        elems.push(k_int(&mut b, mkr, i)?);
    }
    let (_, mk_a) = b.emit_prim(mkr, PrimOp::ArrayMake, &elems, arr_i64_f(), sp())?;
    b.set_region_results(mkr, &[mk_a])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..Default::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let arr_w = jit.call_by_name_owned(it.intern("mk"), &mut ctx, &[])?;
    let arr2_w = jit.call_by_name_owned(it.intern("mk"), &mut ctx, &[])?;
    let p_w = OwnedWord::int(8);
    let k_w = OwnedWord::int(0);
    let f_w = OwnedWord::bool(false);
    // Borrowed call (rc bumped -> exercises cold fallback!)
    let res = jit.call_by_name_owned(
        it.intern("decr2"),
        &mut ctx,
        &[&arr_w, &arr2_w, &p_w, &k_w, &f_w],
    )?;
    assert_eq!(res.as_int(), Some(2));
    // Moved call (rc == 1 -> exercises fast unswitched path + unproven arr2 fallback!)
    let mut mv = [
        crate::JitArg::Move(arr_w),
        crate::JitArg::Move(arr2_w),
        crate::JitArg::Move(p_w),
        crate::JitArg::Move(k_w),
        crate::JitArg::Move(f_w),
    ];
    let res2 = jit.call_by_name_move(it.intern("decr2"), &mut ctx, &mut mv)?;
    assert_eq!(res2.as_int(), Some(2));
    for w in [res, res2] {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on `slp_vec/iso.rs` and `slp_vec/mem.rs`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, Purity, ZirType};

use super::mem::{IndexBase, classify_index};
use super::{SlpConfig, SlpOp, plan_strict_ieee_slp};
use crate::vectorize::SimdTargetSpec;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn pspec(interner: &mut Interner, name: &str, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(interner.intern(name)),
        fact,
    }
}

#[test]
fn avx2_four_wide_load_mul_sub_add_store_and_sum_index() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps = vec![
        pspec(&mut interner, "a", arr_fact()),
        pspec(&mut interner, "b", arr_fact()),
        pspec(&mut interner, "c", arr_fact()),
        pspec(&mut interner, "i", i64_fact()),
        pspec(&mut interner, "j", i64_fact()),
        pspec(&mut interner, "s", f64_fact()),
    ];
    let main_sym = interner.intern("main");
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    let (arr_a, arr_b, mut arr_c, idx_i, idx_j, scale) = (
        params[0], params[1], params[2], params[3], params[4], params[5],
    );

    // Build `base = idx_i + idx_j` and `idx_j + idx_i` for IndexBase::Sum normalization.
    let (_, sum_ij) = b.emit_prim(rid, PrimOp::Add, &[idx_i, idx_j], i64_fact(), sp())?;
    let (_, sum_ji) = b.emit_prim(rid, PrimOp::Add, &[idx_j, idx_i], i64_fact(), sp())?;

    // Build `2 + i` and `i - 2` to exercise both peel_const_offset branches.
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), i64_fact(), sp())?;
    let (_, k_plus_i) = b.emit_prim(rid, PrimOp::Add, &[c2, idx_i], i64_fact(), sp())?;
    let (_, i_minus_k) = b.emit_prim(rid, PrimOp::Sub, &[idx_i, c2], i64_fact(), sp())?;

    let mut idxs = Vec::new();
    for k in 0..4i64 {
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), i64_fact(), sp())?;
        let (_, iv) = b.emit_prim(rid, PrimOp::Add, &[sum_ij, ck], i64_fact(), sp())?;
        idxs.push(iv);
    }

    let mut la = Vec::new();
    let mut lb = Vec::new();
    for &iv in &idxs {
        let (_, va) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, iv], f64_fact(), sp())?;
        let (_, vb) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_b, iv], f64_fact(), sp())?;
        la.push(va);
        lb.push(vb);
    }

    // Two consumer trees fed by `la`:
    // 1) `la[k] * scale` (shared scalar operand, hits exact `want_other` match)
    // 2) `(la[k] * lb[k]) - (la[k] * scale)` then `+ lb[k]` then `ArraySet` into `arr_c`.
    let mut scaled = Vec::new();
    let mut prods = Vec::new();
    for k in 0..4 {
        let (_, sc) = b.emit_prim(rid, PrimOp::Mul, &[la[k], scale], f64_fact(), sp())?;
        let (_, pr) = b.emit_prim(rid, PrimOp::Mul, &[la[k], lb[k]], f64_fact(), sp())?;
        scaled.push(sc);
        prods.push(pr);
    }
    let mut diffs = Vec::new();
    for k in 0..4 {
        let (_, df) = b.emit_prim(rid, PrimOp::Sub, &[prods[k], scaled[k]], f64_fact(), sp())?;
        diffs.push(df);
    }
    let mut sums = Vec::new();
    for k in 0..4 {
        let (_, sm) = b.emit_prim(rid, PrimOp::Add, &[diffs[k], lb[k]], f64_fact(), sp())?;
        sums.push(sm);
    }
    for k in 0..4 {
        let (_, next_c) = b.emit_prim(
            rid,
            PrimOp::ArraySet,
            &[arr_c, idxs[k], sums[k]],
            arr_fact(),
            sp(),
        )?;
        arr_c = next_c;
    }
    b.set_region_results(rid, &[arr_c])?;
    let m = b.finish();

    assert_eq!(classify_index(&m, sum_ij), classify_index(&m, sum_ji));
    assert!(matches!(classify_index(&m, sum_ij).0, IndexBase::Sum(_, _)));
    assert_eq!(classify_index(&m, k_plus_i), (IndexBase::Rel(idx_i), 2));
    assert_eq!(classify_index(&m, i_minus_k), (IndexBase::Rel(idx_i), -2));

    let avx2 = SlpConfig::for_target(SimdTargetSpec::avx2());
    let plan = plan_strict_ieee_slp(&m, &avx2)?;
    let loads4 = plan
        .packs
        .iter()
        .filter(|p| p.op == SlpOp::VecLoad && p.lanes == 4)
        .count();
    let stores4 = plan
        .packs
        .iter()
        .filter(|p| p.op == SlpOp::VecStore && p.lanes == 4)
        .count();
    let arith4 = plan
        .packs
        .iter()
        .filter(|p| matches!(p.op, SlpOp::Mul | SlpOp::Sub | SlpOp::Add) && p.lanes == 4)
        .count();
    assert!(loads4 >= 2, "expected >=2 4-lane VecLoads, got {loads4}");
    assert!(stores4 >= 1, "expected >=1 4-lane VecStore, got {stores4}");
    assert!(arith4 >= 3, "expected >=3 4-lane arith packs, got {arith4}");

    let sse2 = SlpConfig::for_target(SimdTargetSpec::neon());
    let plan128 = plan_strict_ieee_slp(&m, &sse2)?;
    assert!(
        plan128
            .packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.lanes == 2)
    );
    assert!(
        plan128
            .packs
            .iter()
            .any(|p| p.op == SlpOp::VecStore && p.lanes == 2)
    );
    Ok(())
}

#[test]
fn iso_depth_skew_dependency_and_max_depth_guards() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps = vec![
        pspec(&mut interner, "arr", arr_fact()),
        pspec(&mut interner, "x", f64_fact()),
        pspec(&mut interner, "y", f64_fact()),
    ];
    let main_sym = interner.intern("main");
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    let (arr, x, y) = (params[0], params[1], params[2]);

    // Deep chain of 10 muls so lane1 has depth skew > MAX_DEPTH_SKEW (8) vs lane0.
    let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[x, y], f64_fact(), sp())?;
    let mut cur = x;
    for _ in 0..10 {
        let (_, next) = b.emit_prim(rid, PrimOp::Mul, &[cur, y], f64_fact(), sp())?;
        cur = next;
    }
    let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[cur, y], f64_fact(), sp())?;
    // Dependent pair in same bucket: d0 = a0 + y, d1 = d0 + y.
    let (_, d0) = b.emit_prim(rid, PrimOp::Add, &[a0, y], f64_fact(), sp())?;
    let (_, d1) = b.emit_prim(rid, PrimOp::Add, &[d0, y], f64_fact(), sp())?;

    // Contiguous loads where lane0 feeds Add and lane1 feeds Sub (consumer mismatch).
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), i64_fact(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), i64_fact(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), i64_fact(), sp())?;
    let (_, l0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, c0], f64_fact(), sp())?;
    let (_, l1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, c1], f64_fact(), sp())?;
    let (_, u0) = b.emit_prim(rid, PrimOp::Add, &[l0, y], f64_fact(), sp())?;
    let (_, u1) = b.emit_prim(rid, PrimOp::Sub, &[l1, y], f64_fact(), sp())?;

    // Impure ArrayGet + non-contiguous store (0, 5) to exercise memory guard branches.
    let mut imp = f64_fact();
    imp.purity = Purity::Impure;
    let (_, _imp_load) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, c0], imp, sp())?;
    let (_, s0) = b.emit_prim(rid, PrimOp::ArraySet, &[arr, c0, u0], arr_fact(), sp())?;
    let (_, s1) = b.emit_prim(rid, PrimOp::ArraySet, &[s0, c5, u1], arr_fact(), sp())?;

    let (_, res) = b.emit_prim(rid, PrimOp::Add, &[a1, d1], f64_fact(), sp())?;
    b.set_region_results(rid, &[res, s1])?;
    let m = b.finish();

    let mut shallow = SlpConfig::for_target(SimdTargetSpec::avx2());
    shallow.max_tree_depth = 0;
    let p_shallow = plan_strict_ieee_slp(&m, &shallow)?;
    assert!(p_shallow.packs.iter().any(|p| p.op == SlpOp::VecLoad));

    let normal = SlpConfig::for_target(SimdTargetSpec::avx2());
    let p_normal = plan_strict_ieee_slp(&m, &normal)?;
    assert!(
        !p_normal.packs.iter().any(|p| p.op == SlpOp::VecStore),
        "non-contiguous stores (0, 5) must not pack"
    );
    Ok(())
}

#[test]
fn seed_from_mem_loads_without_store_and_cross_region_growth() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps = vec![
        pspec(&mut interner, "a", arr_fact()),
        pspec(&mut interner, "b", arr_fact()),
        pspec(&mut interner, "s", f64_fact()),
    ];
    let main_sym = interner.intern("main");
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    let (arr_a, arr_b, scale) = (params[0], params[1], params[2]);

    // 4 contiguous VecLoads with NO VecStore so `seed_from_mem_loads` claims their consumers!
    let mut la = Vec::new();
    let mut lb = Vec::new();
    for k in 0..4i64 {
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k)), i64_fact(), sp())?;
        let (_, va) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, ck], f64_fact(), sp())?;
        let (_, vb) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_b, ck], f64_fact(), sp())?;
        la.push(va);
        lb.push(vb);
    }
    // Add slot-mismatch, non-eligible, and op-mismatch distractors on la[1] before valid match.
    let (_, _slot_mis) = b.emit_prim(rid, PrimOp::Mul, &[scale, la[1]], f64_fact(), sp())?;
    let (_, _op_mis) = b.emit_prim(rid, PrimOp::Add, &[la[1], scale], f64_fact(), sp())?;
    let (_, _non_elig) = b.emit_prim(
        rid,
        PrimOp::Lt,
        &[la[1], scale],
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;

    // 1) Shared scalar consumer `la[k] * scale` (hits exact `want_other` match).
    // 2) Distinct-operand consumer `la[k] * lb[k]` (hits `fallback` match + grow_bottom_up).
    let mut sc = Vec::new();
    let mut pr = Vec::new();
    for k in 0..4 {
        let (_, s_k) = b.emit_prim(rid, PrimOp::Mul, &[la[k], scale], f64_fact(), sp())?;
        let (_, p_k) = b.emit_prim(rid, PrimOp::Mul, &[la[k], lb[k]], f64_fact(), sp())?;
        sc.push(s_k);
        pr.push(p_k);
    }
    // Pairwise horizontal reduction (no VecStore) + unused contiguous load pair.
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), i64_fact(), sp())?;
    let (_, c11) = b.emit_const(rid, ConstVal::Int(Int::from(11)), i64_fact(), sp())?;
    let (_, _u0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, c10], f64_fact(), sp())?;
    let (_, _u1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, c11], f64_fact(), sp())?;

    // Partial-consumer contiguous pair (only lane 0 has a consumer, lane 1 has none).
    let (_, c20) = b.emit_const(rid, ConstVal::Int(Int::from(20)), i64_fact(), sp())?;
    let (_, c21) = b.emit_const(rid, ConstVal::Int(Int::from(21)), i64_fact(), sp())?;
    let (_, p0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, c20], f64_fact(), sp())?;
    let (_, _p1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr_a, c21], f64_fact(), sp())?;
    let (_, _p0_use) = b.emit_prim(rid, PrimOp::Add, &[p0, scale], f64_fact(), sp())?;

    // Two independent ops fed into a `Sub` consumer (hits consumer_signature PrimOp::Sub).
    let (_, d0) = b.emit_prim(rid, PrimOp::Sub, &[pr[0], sc[0]], f64_fact(), sp())?;
    let (_, d1) = b.emit_prim(rid, PrimOp::Sub, &[pr[1], sc[1]], f64_fact(), sp())?;
    let (_, d2) = b.emit_prim(rid, PrimOp::Sub, &[pr[2], sc[2]], f64_fact(), sp())?;
    let (_, d3) = b.emit_prim(rid, PrimOp::Sub, &[pr[3], sc[3]], f64_fact(), sp())?;
    let (_, r01) = b.emit_prim(rid, PrimOp::Add, &[d0, d1], f64_fact(), sp())?;
    let (_, r23) = b.emit_prim(rid, PrimOp::Add, &[d2, d3], f64_fact(), sp())?;
    let (_, tot) = b.emit_prim(rid, PrimOp::Sub, &[r01, r23], f64_fact(), sp())?;
    b.set_region_results(rid, &[tot])?;
    let m = b.finish();

    let avx2 = SlpConfig::for_target(SimdTargetSpec::avx2());
    let plan = plan_strict_ieee_slp(&m, &avx2)?;
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::VecLoad && p.lanes == 4)
    );
    assert!(
        plan.packs
            .iter()
            .any(|p| p.op == SlpOp::Mul && p.lanes == 4)
    );

    // Also test max_tree_depth = 1 to exercise level >= max_depth inside grow_bottom_up.
    let mut d1_cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    d1_cfg.max_tree_depth = 1;
    let plan_d1 = plan_strict_ieee_slp(&m, &d1_cfg)?;
    assert!(!plan_d1.packs.is_empty());
    Ok(())
}

#[test]
fn iso_grow_bottom_up_mismatch_depth_limit_and_cross_region() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps = vec![
        pspec(&mut interner, "arr", arr_fact()),
        pspec(&mut interner, "x", f64_fact()),
        pspec(&mut interner, "y", f64_fact()),
        pspec(&mut interner, "cond", EdgeFact::typed(ZirType::Bool)),
    ];
    let main_sym = interner.intern("main");
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    let (arr, x, y, cond) = (params[0], params[1], params[2], params[3]);

    // 1) Op-mismatch in grow_bottom_up: lane0 fed by Mul, lane1 fed by Sub (hits iso.rs:136).
    let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[x, y], f64_fact(), sp())?;
    let (_, s1) = b.emit_prim(rid, PrimOp::Sub, &[x, y], f64_fact(), sp())?;
    let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[m0, y], f64_fact(), sp())?;
    let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[s1, y], f64_fact(), sp())?;
    // 2) Claimed node in same IsoKey bucket + 3-deep store chain for max_tree_depth=1.
    let (_, b0) = b.emit_prim(rid, PrimOp::Add, &[a0, x], f64_fact(), sp())?;
    let (_, b1) = b.emit_prim(rid, PrimOp::Add, &[a1, x], f64_fact(), sp())?;
    let (_, b2) = b.emit_prim(rid, PrimOp::Add, &[x, x], f64_fact(), sp())?;
    let (_, b3) = b.emit_prim(rid, PrimOp::Add, &[y, x], f64_fact(), sp())?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), i64_fact(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), i64_fact(), sp())?;
    let (_, st0) = b.emit_prim(rid, PrimOp::ArraySet, &[arr, c0, b0], arr_fact(), sp())?;
    let (_, st1) = b.emit_prim(rid, PrimOp::ArraySet, &[st0, c1, b1], arr_fact(), sp())?;

    // 3) Child GammaBranch reading parent-region values (hits vd.region != rid in lines 81 & 190-191).
    let (br0, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, g0) = b.emit_prim(br0, PrimOp::Add, &[x, y], f64_fact(), sp())?;
    let (_, g1_pre) = b.emit_prim(br0, PrimOp::Mul, &[x, y], f64_fact(), sp())?;
    let (_, g1) = b.emit_prim(br0, PrimOp::Add, &[g1_pre, y], f64_fact(), sp())?;
    let (_, g_sum) = b.emit_prim(br0, PrimOp::Add, &[g0, g1], f64_fact(), sp())?;
    b.set_region_results(br0, &[g_sum])?;

    let (br1, _) = b.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    b.set_region_results(br1, &[x])?;
    let (_, g_out) = b.emit_gamma(rid, cond, &[], &[br0, br1], &[f64_fact()], sp())?;

    let (_, tail) = b.emit_prim(rid, PrimOp::Add, &[b2, b3], f64_fact(), sp())?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[tail, g_out[0]], f64_fact(), sp())?;
    b.set_region_results(rid, &[out, st1])?;
    let m = b.finish();

    let mut cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg.max_tree_depth = 1;
    let plan = plan_strict_ieee_slp(&m, &cfg)?;
    assert!(!plan.packs.is_empty());
    Ok(())
}

#[test]
fn iso_bucket_claimed_skip_and_consumer_fallback() -> Result<(), Box<dyn std::error::Error>> {
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let ps = [
        pspec(&mut interner, "arr", arr_fact()),
        pspec(&mut interner, "p0", f64_fact()),
        pspec(&mut interner, "p1", f64_fact()),
        pspec(&mut interner, "p2", f64_fact()),
        pspec(&mut interner, "p3", f64_fact()),
        pspec(&mut interner, "p4", f64_fact()),
    ];
    let main_sym = interner.intern("main");
    let (fid, rid, params) = b.begin_function(main_sym, &ps, true, sp())?;
    b.set_entry(fid);
    let (arr, p0, p1, p2, p3, p4) = (
        params[0], params[1], params[2], params[3], params[4], params[5],
    );

    // 1) Bucket claimed-skip (iso.rs lines 391-392):
    // a2, a3 have consumer_key=(0,0) while a0, a1 have consumer_key=(1,0),
    // so avail sorts [a2, a3, a0, a1]. Packing (a2, a3) grows bottom-up and
    // claims (a0, a1), so pos=2 hits claimed.contains(&avail[pos]).
    let (_, a0) = b.emit_prim(rid, PrimOp::Add, &[p0, p1], f64_fact(), sp())?;
    let (_, a1) = b.emit_prim(rid, PrimOp::Add, &[p2, p3], f64_fact(), sp())?;
    let (_, a2) = b.emit_prim(rid, PrimOp::Add, &[a0, p4], f64_fact(), sp())?;
    let (_, a3) = b.emit_prim(rid, PrimOp::Add, &[a1, p4], f64_fact(), sp())?;

    // 2) pick_matching_consumer second fallback (iso.rs line 247):
    // ld0 used with p0; ld1 used by TWO Mul nodes with distinct other operands (p1, p2).
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), i64_fact(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), i64_fact(), sp())?;
    let (_, ld0) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, c0], f64_fact(), sp())?;
    let (_, ld1) = b.emit_prim(rid, PrimOp::ArrayGet, &[arr, c1], f64_fact(), sp())?;
    let (_, m0) = b.emit_prim(rid, PrimOp::Mul, &[ld0, p0], f64_fact(), sp())?;
    let (_, m1a) = b.emit_prim(rid, PrimOp::Mul, &[ld1, p1], f64_fact(), sp())?;
    let (_, m1b) = b.emit_prim(rid, PrimOp::Mul, &[ld1, p2], f64_fact(), sp())?;

    b.set_region_results(rid, &[a2, a3, m0, m1a, m1b])?;
    let m = b.finish();

    let cfg = SlpConfig::for_target(SimdTargetSpec::neon());
    let plan = plan_strict_ieee_slp(&m, &cfg)?;
    assert!(!plan.packs.is_empty());
    Ok(())
}

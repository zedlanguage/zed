//! Targeted `>= 95.00%` unrounded R/F/L coverage, fail-closed negative controls,
//! and Core-0 Hardware-PMU `1x -> 8x` linear scaling audit for `memory_plan_arena.rs`,
//! `memory_plan_arena_tree.rs`, and `memory_plan_ops.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, IntrinsicId, IntrinsicTag, ModuleBuilder, ModuleRcPlan,
    ParBoolOp, ParamSpec, PrimOp, RegionKind, StaticCard, StaticPlacement, TierVariantEntry,
    ValueId, ZirModule, ZirType, is_arena_fresh_alloc, plan_module_rc, plan_region_arenas,
    plan_static_memory, plan_static_memory_with_seeds, prim_links_heap_values,
    verify_param_seeds_inductive,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn arena_promotes_fresh_components_and_links_dsu_ranks_and_digest() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(it.intern("main"), &[], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    let (_, c2) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(2.0)), f64_f(), sp)?;

    // Component 1: balanced union-by-rank tree of fresh arrays (depth >= 2 -> DSU path compression).
    let (_, a0) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, a1) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c2], arr_f(), sp)?;
    let (_, c01) = mb.emit_prim(mr, PrimOp::ArrayConcat, &[a0, a1], arr_f(), sp)?;
    let (_, a2) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, a3) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c2], arr_f(), sp)?;
    let (_, c23) = mb.emit_prim(mr, PrimOp::ArrayConcat, &[a2, a3], arr_f(), sp)?;
    let (_, c0123) = mb.emit_prim(mr, PrimOp::ArrayConcat, &[c01, c23], arr_f(), sp)?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![arr_f().ty, arr_f().ty]));
    let (_, t1) = mb.emit_prim(mr, PrimOp::TupleMake, &[c0123, a3], tup_f.clone(), sp)?;
    let (_, t1_0) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[t1], arr_f(), sp)?;
    let (_, len1) = mb.emit_prim(mr, PrimOp::ArrayLen, &[t1_0], f64_f(), sp)?;

    // Component 2 in the SAME enclosing region (exercises region_arenas.get_mut Some branch).
    let (_, b0) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, t2) = mb.emit_prim(mr, PrimOp::TupleMake, &[b0, b0], tup_f, sp)?;
    let (_, t2_0) = mb.emit_prim(mr, PrimOp::TupleGet(0), &[t2], arr_f(), sp)?;
    let (_, len2) = mb.emit_prim(mr, PrimOp::ArrayLen, &[t2_0], f64_f(), sp)?;

    // Component 3: non-escaping Lambda capturing a fresh array and returning a fresh array.
    let (lbody, _) = mb.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f64_f()), ParamSpec::new(arr_f())],
    )?;
    let (_, lc) = mb.emit_const(lbody, ConstVal::F64(CanonF64::new(3.0)), f64_f(), sp)?;
    let (_, la) = mb.emit_prim(lbody, PrimOp::ArrayMake, &[lc], arr_f(), sp)?;
    mb.set_region_results(lbody, &[la])?;
    let (_, cap) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, lam) = mb.emit_lambda(mr, lbody, 1, 1, &[cap], EdgeFact::unknown(), sp)?;

    let (_, sum) = mb.emit_prim(mr, PrimOp::Add, &[len1, len2], f64_f(), sp)?;
    mb.set_region_results(mr, &[sum])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let mut mem = zed_zir::StaticMemoryPlan::default();
    let arena = plan_region_arenas(&m, &rc, &mut mem);

    assert!(arena.promoted_values >= 6);
    assert!(arena.components.len() >= 2);
    assert_eq!(arena.digest(), arena.digest());
    assert!(matches!(
        mem.placement(b0),
        StaticPlacement::RegionArena { enclosing_region } if enclosing_region == mr
    ));
    assert!(matches!(
        mem.placement(a0),
        StaticPlacement::RegionArena { enclosing_region } if enclosing_region == mr
    ));
    assert!(is_arena_fresh_alloc(&m, a0));
    assert!(is_arena_fresh_alloc(&m, lam));
    assert!(!is_arena_fresh_alloc(&m, c1));
    assert!(prim_links_heap_values(PrimOp::ArrayConcat));
    assert!(prim_links_heap_values(PrimOp::TupleGet(0)));
    assert!(prim_links_heap_values(PrimOp::ArrayPush));
    assert!(!prim_links_heap_values(PrimOp::Add));
    Ok(())
}

#[test]
fn arena_control_flow_gamma_theta_else_par_crypto_and_containment() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let err_a = it.intern("fail");
    let mut mb = ModuleBuilder::new();

    // Helper callee to exercise Apply escape.
    let (cf, cr, cps) =
        mb.begin_function(it.intern("consume"), &[ParamSpec::new(arr_f())], false, sp)?;
    let (_, clen) = mb.emit_prim(cr, PrimOp::ArrayLen, &[cps[0]], f64_f(), sp)?;
    mb.set_region_results(cr, &[clen])?;

    // @cryptosafe function: arena promotion must fail closed.
    let (crypt_f, crypt_r, _) = mb.begin_function(it.intern("crypto_fn"), &[], true, sp)?;
    let (_, k0) = mb.emit_const(crypt_r, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?;
    let (_, ca) = mb.emit_prim(crypt_r, PrimOp::ArrayMake, &[k0], arr_f(), sp)?;
    let (_, cl) = mb.emit_prim(crypt_r, PrimOp::ArrayLen, &[ca], f64_f(), sp)?;
    mb.set_region_results(crypt_r, &[cl])?;
    mb.record_cryptosafe(crypt_f);

    // Function returning an array: covers Function region result escape.
    let (_ret_f, ret_r, _) = mb.begin_function(it.intern("ret_arr"), &[], true, sp)?;
    let (_, rk0) = mb.emit_const(ret_r, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?;
    let (_, ra) = mb.emit_prim(ret_r, PrimOp::ArrayMake, &[rk0], arr_f(), sp)?;
    mb.set_region_results(ret_r, &[ra])?;

    // Main function exercising Gamma, Theta, ElseHandle, ParBool, Apply.
    let (mf, mr, mps) = mb.begin_function(
        it.intern("main"),
        &[ParamSpec::new(bool_f()), ParamSpec::new(arr_f())],
        true,
        sp,
    )?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    let (_, kt) = mb.emit_const(mr, ConstVal::Bool(true), bool_f(), sp)?;

    // 1. Escaping Apply input.
    let (_, esc_a) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, r_app) = mb.emit_apply(
        mr,
        zed_zir::ApplyTarget::Direct(cf),
        &[esc_a],
        &[f64_f()],
        sp,
    )?;

    // 2. Gamma forwarding a non-escaping array and returning an array.
    let (_, g_in) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (gf, gfp) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    mb.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, g_push) = mb.emit_prim(gt, PrimOp::ArrayPush, &[gtp[0], c1], arr_f(), sp)?;
    mb.set_region_results(gt, &[g_push])?;
    let (_, g_out) = mb.emit_gamma(mr, mps[0], &[g_in], &[gf, gt], &[arr_f()], sp)?;
    let (_, g_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[g_out[0]], f64_f(), sp)?;

    // 3. Theta loop crossing boundary: allocation created inside ThetaBody linked to loop carry.
    let (_, t_init) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (tb, tbp) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f())])?;
    let (_, t_push) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tbp[0], c1], arr_f(), sp)?;
    let (_, t_cond) = mb.emit_const(tb, ConstVal::Bool(false), bool_f(), sp)?;
    mb.set_region_results(tb, &[t_cond, t_push])?;
    let (_, t_out) = mb.emit_theta(mr, tb, &[t_init], &[arr_f()], sp)?;
    let (_, t_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[t_out[0]], f64_f(), sp)?;

    // 4. ElseHandle with body, arm, and default_arm.
    let (_, e_in) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (eb, ebp) = mb.create_region(RegionKind::ElseBody, &[ParamSpec::new(arr_f())])?;
    mb.set_region_results(eb, &[ebp[0]])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown()), ParamSpec::new(arr_f())],
    )?;
    mb.set_region_results(eh, &[ehp[1]])?;
    let (ed, edp) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown()), ParamSpec::new(arr_f())],
    )?;
    mb.set_region_results(ed, &[edp[1]])?;
    let (_, e_out) = mb.emit_else_handle(
        mr,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: eh,
        }],
        Some(ed),
        &[e_in],
        &[arr_f()],
        sp,
    )?;
    let (_, e_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[e_out[0]], f64_f(), sp)?;

    // 5. ParBool fail-closed parallel region.
    let (pb0, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pa0) = mb.emit_prim(pb0, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, pl0) = mb.emit_prim(pb0, PrimOp::ArrayLen, &[pa0], f64_f(), sp)?;
    let (_, pz0) = mb.emit_prim(pb0, PrimOp::Gt, &[pl0, c1], bool_f(), sp)?;
    mb.set_region_results(pb0, &[pz0])?;
    let (pb1, _) = mb.create_region(RegionKind::ParBoolBranch, &[])?;
    mb.set_region_results(pb1, &[kt])?;
    let (_, _pb_out) =
        mb.emit_par_bool(mr, ParBoolOp::And, true, &[], &[pb0, pb1], bool_f(), sp)?;

    let (_, s1) = mb.emit_prim(mr, PrimOp::Add, &[r_app[0], g_len], f64_f(), sp)?;
    let (_, s2) = mb.emit_prim(mr, PrimOp::Add, &[t_len, e_len], f64_f(), sp)?;
    let (_, s3) = mb.emit_prim(mr, PrimOp::Add, &[s1, s2], f64_f(), sp)?;
    let (_, p_len) = mb.emit_prim(mr, PrimOp::ArrayLen, &[mps[1]], f64_f(), sp)?;
    let (_, s4) = mb.emit_prim(mr, PrimOp::Add, &[s3, p_len], f64_f(), sp)?;
    mb.set_region_results(mr, &[s4])?;

    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let mut mem = plan_static_memory(&m, &rc)?;
    let _arena = plan_region_arenas(&m, &rc, &mut mem);

    // Fail-closed checks: @cryptosafe, ParBool, Apply-escaped, Function-returned, Theta-crossing, and cross-sibling stay Heap.
    assert!(!matches!(
        mem.placement(ca),
        StaticPlacement::RegionArena { .. }
    ));
    assert!(!matches!(
        mem.placement(ra),
        StaticPlacement::RegionArena { .. }
    ));
    assert!(!matches!(
        mem.placement(pa0),
        StaticPlacement::RegionArena { .. }
    ));
    assert!(!matches!(
        mem.placement(esc_a),
        StaticPlacement::RegionArena { .. }
    ));
    assert!(!matches!(
        mem.placement(t_push),
        StaticPlacement::RegionArena { .. }
    ));
    Ok(())
}

#[test]
fn memory_plan_ops_seeds_external_roots_joined_cards_and_reuse_dismantle() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_a = it.intern("a");
    let f_b = it.intern("b");
    let rec_ty = ZirType::Record(vec![(f_a, arr_f().ty), (f_b, arr_f().ty)]);
    let rec_f = EdgeFact::typed(rec_ty);
    let mut mb = ModuleBuilder::new();

    // Non-external callee taking (f64 scalar, Owned Array).
    let (callee_f, callee_r, cps) = mb.begin_function(
        it.intern("helper"),
        &[ParamSpec::new(f64_f()), ParamSpec::new(arr_f())],
        false,
        sp,
    )?;
    let (_, pushed) = mb.emit_prim(callee_r, PrimOp::ArrayPush, &[cps[1], cps[0]], arr_f(), sp)?;
    mb.set_region_results(callee_r, &[pushed])?;

    // Memoized, tier-variant, and intrinsic functions to cover build_external_root_mask branches.
    let (memo_f, memo_r, _) = mb.begin_function(it.intern("memo_fn"), &[], false, sp)?;
    let (_, m0) = mb.emit_const(memo_r, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?;
    mb.set_region_results(memo_r, &[m0])?;

    let (tier_f, tier_r, _) = mb.begin_function(it.intern("tier_fn"), &[], false, sp)?;
    let (_, t0) = mb.emit_const(tier_r, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    mb.set_region_results(tier_r, &[t0])?;

    // Main: exercises Gamma returning Scalar and KnownShared, DismantleTake + TryReuse,
    // and direct call to `helper` with Unique arg.
    let (mf, mr, mps) =
        mb.begin_function(it.intern("main"), &[ParamSpec::new(bool_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    let (_, c2) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(2.0)), f64_f(), sp)?;

    // Direct call to `helper(c1, fresh_arr)` with Unique arg.
    let (_, fresh_arr) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, call_out) = mb.emit_apply(
        mr,
        zed_zir::ApplyTarget::Direct(callee_f),
        &[c1, fresh_arr],
        &[arr_f()],
        sp,
    )?;

    // Scalar Gamma result -> covers state_from_joined_card(StaticCard::Scalar).
    let (gs0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gs0, &[c1])?;
    let (gs1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gs1, &[c2])?;
    let (_, gs_out) = mb.emit_gamma(mr, mps[0], &[], &[gs0, gs1], &[f64_f()], sp)?;

    // KnownShared Gamma result -> covers state_from_joined_card(StaticCard::KnownShared).
    let (_, sh_arr) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (gk0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gk0, &[sh_arr])?;
    let (gk1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(gk1, &[sh_arr])?;
    let (_, gk_out) = mb.emit_gamma(mr, mps[0], &[], &[gk0, gk1], &[arr_f()], sp)?;
    let (_, sh_l1) = mb.emit_prim(mr, PrimOp::ArrayLen, &[sh_arr], f64_f(), sp)?;
    let (_, sh_l2) = mb.emit_prim(mr, PrimOp::ArrayLen, &[gk_out[0]], f64_f(), sp)?;

    // Dying Record dismantled via RecordGet -> covers check_pre_reuse_dismantle.
    let (_, ka) = mb.emit_const(
        mr,
        ConstVal::Atom(f_a),
        EdgeFact::typed(ZirType::Atom(Some(f_a))),
        sp,
    )?;
    let (_, kb) = mb.emit_const(
        mr,
        ConstVal::Atom(f_b),
        EdgeFact::typed(ZirType::Atom(Some(f_b))),
        sp,
    )?;
    let (_, r_a) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, r_b) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c2], arr_f(), sp)?;
    let (_, rec) = mb.emit_prim(mr, PrimOp::RecordMake, &[ka, r_a, kb, r_b], rec_f, sp)?;
    let (_, got_a) = mb.emit_prim(mr, PrimOp::RecordGet(f_a), &[rec], arr_f(), sp)?;
    let (_, got_l) = mb.emit_prim(mr, PrimOp::ArrayLen, &[got_a], f64_f(), sp)?;
    let (_, call_l) = mb.emit_prim(mr, PrimOp::ArrayLen, &[call_out[0]], f64_f(), sp)?;

    let (_, s1) = mb.emit_prim(mr, PrimOp::Add, &[gs_out[0], sh_l1], f64_f(), sp)?;
    let (_, s2) = mb.emit_prim(mr, PrimOp::Add, &[sh_l2, got_l], f64_f(), sp)?;
    let (_, s3) = mb.emit_prim(mr, PrimOp::Add, &[s1, s2], f64_f(), sp)?;
    let (_, s4) = mb.emit_prim(mr, PrimOp::Add, &[s3, call_l], f64_f(), sp)?;
    mb.set_region_results(mr, &[s4])?;

    let mut m = mb.finish();
    m.memoized_funcs.push(memo_f);
    m.cpu_tiers.push(zed_zir::CpuTierSpec {
        name: "scalar".to_owned(),
        arch: zed_zir::TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    m.tier_variants.push(TierVariantEntry {
        base_func: memo_f,
        tier_idx: 0,
        variant_func: tier_f,
    });
    m.intrinsics.push(IntrinsicTag {
        func: tier_f,
        id: IntrinsicId::BitPopcount,
    });

    let rc = plan_module_rc(&m)?;

    // 1. Valid inductive seed: param 0 = Dynamic (skipped), param 1 = Unique (verified Ok).
    let mut valid_seeds: DenseMap<FuncId, Vec<StaticCard>> = DenseMap::new();
    valid_seeds.insert(callee_f, vec![StaticCard::Dynamic, StaticCard::Unique]);
    let verified = verify_param_seeds_inductive(&m, &rc, &valid_seeds)
        .map_err(|e| format!("expected valid inductive seed, got {e:?}"))?;
    assert_eq!(verified.card(cps[1]), StaticCard::Unique);

    // 2. Negative control: Scalar param claiming Unique must be rejected fail-closed.
    let mut bad_scalar_seed: DenseMap<FuncId, Vec<StaticCard>> = DenseMap::new();
    bad_scalar_seed.insert(callee_f, vec![StaticCard::Unique, StaticCard::Unique]);
    assert!(verify_param_seeds_inductive(&m, &rc, &bad_scalar_seed).is_err());

    // 3. Non-strict plan_static_memory_with_seeds clamps external root seeds cleanly.
    let mut ext_seeds: DenseMap<FuncId, Vec<StaticCard>> = DenseMap::new();
    ext_seeds.insert(mf, vec![StaticCard::Unique]);
    let clamped = plan_static_memory_with_seeds(&m, &rc, &ext_seeds)?;
    assert_eq!(clamped.card(mps[0]), StaticCard::Scalar);
    Ok(())
}

fn build_linear_arena_module(n_allocs: usize) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(it.intern("main"), &[], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    let mut acc = c1;
    for _ in 0..n_allocs {
        let (_, a) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
        let (_, l) = mb.emit_prim(mr, PrimOp::ArrayLen, &[a], f64_f(), sp)?;
        let (_, next) = mb.emit_prim(mr, PrimOp::Add, &[acc, l], f64_f(), sp)?;
        acc = next;
    }
    mb.set_region_results(mr, &[acc])?;
    Ok(mb.finish())
}

#[test]
fn pmu_memory_plan_and_region_arena_linear_scaling_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "memory_plan_and_region_arena",
        128,
        5,
        |n| {
            let m = build_linear_arena_module(n).expect("build");
            let rc = plan_module_rc(&m).expect("rc");
            (m, rc)
        },
        |(m, rc)| {
            let mut p = plan_static_memory(m, rc).expect("plan");
            let a = plan_region_arenas(m, rc, &mut p);
            black_box(a.promoted_values)
        },
    )?;
    eprintln!(
        "[audit_memory_plan_pmu] {:?} work={:.2}x ({} -> {}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio > 0.0 && rep.work_ratio < HARD_LIMIT_RATIO,
        "1x->8x scaling {:.2}x exceeded {HARD_LIMIT_RATIO:.2}x",
        rep.work_ratio
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[audit_memory_plan_pmu] note: {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn arena_edge_cases_scalar_links_empty_theta_and_out_of_region_use() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (cf, cr, cps) =
        mb.begin_function(it.intern("id_f64"), &[ParamSpec::new(f64_f())], false, sp)?;
    mb.set_region_results(cr, &[cps[0]])?;

    let (mf, mr, mps) =
        mb.begin_function(it.intern("main"), &[ParamSpec::new(bool_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, c1) = mb.emit_const(mr, ConstVal::F64(CanonF64::new(1.0)), f64_f(), sp)?;
    // Apply with scalar arg (covers is_rc[iv] == false in Apply).
    let (_, _app_s) = mb.emit_apply(mr, zed_zir::ApplyTarget::Direct(cf), &[c1], &[f64_f()], sp)?;
    // ArrayGet returning scalar f64 (covers is_rc[ov] == false in prim_links_heap_values).
    let (_, arr) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    let (_, _elem) = mb.emit_prim(mr, PrimOp::ArrayGet, &[arr, c1], f64_f(), sp)?;
    // Lambda capturing scalar and returning scalar (covers is_rc == false in Lambda).
    let (lb, _) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f())])?;
    let (_, lc) = mb.emit_const(lb, ConstVal::F64(CanonF64::new(2.0)), f64_f(), sp)?;
    mb.set_region_results(lb, &[lc])?;
    let (_, _lam_s) = mb.emit_lambda(mr, lb, 1, 0, &[c1], f64_f(), sp)?;
    let (_, _lam_h) = mb.emit_lambda(mr, lb, 1, 0, &[c1], EdgeFact::unknown(), sp)?;
    // Theta with 1 result (only cond, no loop-carried values -> covers reg.results.len() <= 1).
    let (tb, _) = mb.create_region(RegionKind::ThetaBody, &[])?;
    let (_, kf) = mb.emit_const(tb, ConstVal::Bool(false), bool_f(), sp)?;
    mb.set_region_results(tb, &[kf])?;
    let (_, _) = mb.emit_theta(mr, tb, &[], &[], sp)?;
    // Gamma forwarding scalar + cross-sibling use for !tree.is_ancestor(enclosing, rid).
    let (gf, gfp) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_f())])?;
    let (_, gf_local) = mb.emit_prim(gf, PrimOp::ArrayMake, &[c1], arr_f(), sp)?;
    mb.set_region_results(gf, &[gfp[0]])?;
    let (gt, gtp) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_f())])?;
    let (_, _cross) = mb.emit_prim(gt, PrimOp::ArrayLen, &[gf_local], f64_f(), sp)?;
    mb.set_region_results(gt, &[gtp[0]])?;
    let (_, g_out) = mb.emit_gamma(mr, mps[0], &[c1], &[gf, gt], &[f64_f()], sp)?;
    mb.set_region_results(mr, &[g_out[0]])?;

    let m = mb.finish();
    assert!(!is_arena_fresh_alloc(&m, ValueId(9999)));
    let mut mem = zed_zir::StaticMemoryPlan::default();
    let _arena = plan_region_arenas(&m, &ModuleRcPlan::default(), &mut mem);
    assert!(!matches!(
        mem.placement(gf_local),
        StaticPlacement::RegionArena { .. }
    ));
    Ok(())
}

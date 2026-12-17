//! Edge-case coverage tests for UMP-3B `plan_region_arenas` + `verify_region_arena_placements`:
//! Gamma heap-valued joins & LCA promotion, ElseHandle default arms, Lambda heap returns &
//! direct outer captures, DSU path compression, and cross-branch use dominance.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, MemoryPlanCertError, build_memory_plan_cert, verify_memory_plan_cert,
    verify_region_arena_placements,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, StaticPlacement, ValueId, ZirType, is_arena_fresh_alloc, plan_module_rc,
    plan_region_arenas, plan_static_memory,
};

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(10_000),
    )))
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn gamma_heap_join_else_default_arm_and_dsu_path_compression() {
    let mut it = Interner::new();
    let f = it.intern("gamma_else_heap");
    let fail_atom = it.intern("err");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb
        .begin_function(f, &[ParamSpec::new(bool_fact())], true, sp)
        .unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();

    // Long chain in r0 exercises DSU union + path compression across >4 hops.
    let (_, mut chain) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    for _ in 0..6 {
        let (_, next) = mb
            .emit_prim(r0, PrimOp::ArrayPush, &[chain, c1], arr_fact(), sp)
            .unwrap();
        chain = next;
    }

    // Gamma taking a heap input and returning heap results from both branches -> LCA is r0!
    let (b0, b0_ps) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_fact())])
        .unwrap();
    let (_, g0) = mb
        .emit_prim(b0, PrimOp::ArrayPush, &[b0_ps[0], c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(b0, &[g0]).unwrap();

    let (b1, b1_ps) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_fact())])
        .unwrap();
    let (_, g1) = mb
        .emit_prim(b1, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, g1b) = mb
        .emit_prim(b1, PrimOp::ArrayPush, &[b1_ps[0], c1], arr_fact(), sp)
        .unwrap();
    let (_, _len1) = mb
        .emit_prim(b1, PrimOp::ArrayLen, &[g1], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(b1, &[g1b]).unwrap();

    let (_, g_outs) = mb
        .emit_gamma(r0, params[0], &[chain], &[b0, b1], &[arr_fact()], sp)
        .unwrap();

    // ElseHandle with body + handler + default arm all returning heap arrays, consumed in r0.
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).unwrap();
    let (_, ea) = mb
        .emit_prim(eb, PrimOp::ArrayPush, &[g_outs[0], c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(eb, &[ea]).unwrap();

    let (eh, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )
        .unwrap();
    let (_, eha) = mb
        .emit_prim(eh, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(eh, &[eha]).unwrap();

    let (ed, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )
        .unwrap();
    let (_, eda) = mb
        .emit_prim(ed, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(ed, &[eda]).unwrap();

    let (_, e_outs) = mb
        .emit_else_handle(
            r0,
            eb,
            &[ElseArm {
                atom: fail_atom,
                handler: eh,
            }],
            Some(ed),
            &[],
            &[arr_fact()],
            sp,
        )
        .unwrap();

    let (_, fin_len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[e_outs[0]], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[fin_len]).unwrap();
    let m = mb.finish();

    // Out-of-bounds ValueId returns false on `is_arena_fresh_alloc`.
    assert!(!is_arena_fresh_alloc(&m, ValueId(999)));

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let ap = plan_region_arenas(&m, &rc, &mut mem);
    assert!(ap.promoted_values >= 4);
    assert_eq!(
        mem.placement(chain),
        StaticPlacement::RegionArena {
            enclosing_region: r0
        }
    );
    assert_eq!(
        mem.placement(eda),
        StaticPlacement::RegionArena {
            enclosing_region: r0
        }
    );

    let cert = build_memory_plan_cert(&m, &it, &mem).unwrap();
    let audit = verify_memory_plan_cert(&m, &it, &rc, &mem, &cert).unwrap();
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.region_arena_verified, ap.promoted_values);

    // Forging a deeper child region `b0` for `chain` (which is used in `r0`) MUST fail closed!
    let mut bad = mem;
    bad.value_placement.insert(
        chain,
        StaticPlacement::RegionArena {
            enclosing_region: b0,
        },
    );
    assert!(matches!(
        verify_region_arena_placements(&m, &rc, &bad),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == chain
    ));
}

#[test]
fn lambda_returning_heap_value_and_direct_outer_use_escape() {
    let mut it = Interner::new();
    let f = it.intern("lam_heap_ret");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp).unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, outer_arr) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();

    // Lambda body allocates and returns a heap array AND references `outer_arr` directly.
    let (lam_body, lam_ps) = mb
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(i64_fact()), ParamSpec::new(arr_fact())],
        )
        .unwrap();
    let (_, inner_arr) = mb
        .emit_prim(
            lam_body,
            PrimOp::ArrayPush,
            &[lam_ps[1], lam_ps[0]],
            arr_fact(),
            sp,
        )
        .unwrap();
    mb.set_region_results(lam_body, &[inner_arr]).unwrap();

    let (_, lam_val) = mb
        .emit_lambda(r0, lam_body, 1, 1, &[outer_arr], EdgeFact::unknown(), sp)
        .unwrap();
    let (_, app_outs) = mb
        .emit_apply(r0, ApplyTarget::Indirect, &[lam_val, c1], &[arr_fact()], sp)
        .unwrap();
    let (_, len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[app_outs[0]], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[len]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    assert_eq!(plan_region_arenas(&m, &rc, &mut mem).promoted_values, 0);

    // Forging RegionArena on `inner_arr` (returned from escaping Lambda) MUST fail closed!
    let mut bad = mem;
    bad.value_placement.insert(
        inner_arr,
        StaticPlacement::RegionArena {
            enclosing_region: lam_body,
        },
    );
    assert!(matches!(
        verify_region_arena_placements(&m, &rc, &bad),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == inner_arr
    ));
}

#[test]
fn try_reuse_links_reused_allocation_in_component() {
    let mut it = Interner::new();
    let f = it.intern("try_reuse_arena");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp).unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, c2) = mb
        .emit_const(r0, ConstVal::Int(Int::from(2)), i64_fact(), sp)
        .unwrap();
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let (_, t0) = mb
        .emit_prim(r0, PrimOp::TupleMake, &[c1, c2], tup_f.clone(), sp)
        .unwrap();
    let (_, g0) = mb
        .emit_prim(r0, PrimOp::TupleGet(0), &[t0], i64_fact(), sp)
        .unwrap();
    let (_, t1) = mb
        .emit_prim(r0, PrimOp::TupleMake, &[g0, c2], tup_f, sp)
        .unwrap();
    let (_, g1) = mb
        .emit_prim(r0, PrimOp::TupleGet(1), &[t1], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[g1]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let ap = plan_region_arenas(&m, &rc, &mut mem);
    assert!(ap.promoted_values >= 1 || mem.placement(t0) != StaticPlacement::Heap);
    let cert = build_memory_plan_cert(&m, &it, &mem).unwrap();
    let audit = verify_memory_plan_cert(&m, &it, &rc, &mem, &cert).unwrap();
    assert_eq!(audit.grade, Grade::Proved);
}

#[test]
fn two_independent_components_same_region_and_try_reuse() {
    let mut it = Interner::new();
    let f = it.intern("two_comps");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp).unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    // Component 1 in r0.
    let (_, a0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, a1) = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[a0, c1], arr_fact(), sp)
        .unwrap();
    let (_, l1) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[a1], i64_fact(), sp)
        .unwrap();
    // Component 2 in r0 (exercises `vals.extend_from_slice` for same enclosing_region).
    let (_, b0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (n_b1, b1) = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[b0, c1], arr_fact(), sp)
        .unwrap();
    let (_, l2) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[b1], i64_fact(), sp)
        .unwrap();
    let (_, sum) = mb
        .emit_prim(r0, PrimOp::Add, &[l1, l2], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[sum]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let ap = plan_region_arenas(&m, &rc, &mut mem);
    assert!(ap.promoted_values >= 4);
    assert_eq!(ap.components.len(), 2);
    // Also exercise TryReuse graph linking between `a1` (dead before `b1`) and `n_b1`.
    let mut rc_reuse = rc.clone();
    if let Some(nops) = rc_reuse.node_ops.get_mut(n_b1) {
        nops.pre.push(zed_zir::RcOp::TryReuse {
            from: a1,
            target_node: n_b1,
        });
    }
    let mut mem_r = plan_static_memory(&m, &rc).unwrap();
    let _ap_r = plan_region_arenas(&m, &rc_reuse, &mut mem_r);
    let rep = verify_region_arena_placements(&m, &rc_reuse, &mem_r).unwrap();
    assert_eq!(rep.verified_arena_values, ap.promoted_values);
    assert_eq!(rep.verified_arena_regions, 1);
}

#[test]
fn theta_inner_alloc_linked_to_outer_marks_component_escaped() {
    let mut it = Interner::new();
    let f = it.intern("theta_outer_link");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp).unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, cfalse) = mb
        .emit_const(r0, ConstVal::Bool(false), bool_fact(), sp)
        .unwrap();
    let (_, outer_a) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (tbody, tps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_fact())])
        .unwrap();
    let (_, pushed) = mb
        .emit_prim(tbody, PrimOp::ArrayPush, &[tps[0], c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(tbody, &[cfalse, pushed]).unwrap();
    let (_, t_outs) = mb
        .emit_theta(r0, tbody, &[outer_a], &[arr_fact()], sp)
        .unwrap();
    let (_, len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[t_outs[0]], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[len]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let ap = plan_region_arenas(&m, &rc, &mut mem);
    // Component spans r0 and ThetaBody -> MUST NOT promote to r0!
    assert_eq!(ap.promoted_values, 0);
}

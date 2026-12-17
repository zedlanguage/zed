//! Exhaustive soundness and forgery-rejection tests for UMP-3B
//! `plan_region_arenas` (`zed-zir`) + `verify_region_arena_placements` /
//! `verify_memory_plan_cert` (`zed-verify`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, MemoryPlanCertError, build_memory_plan_cert, verify_memory_plan_cert,
    verify_region_arena_placements,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind,
    StaticPlacement, WorkQuantum, ZirType, plan_module_rc, plan_region_arenas, plan_static_memory,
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

fn assert_forge_rejected(
    m: &zed_zir::ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    base: &zed_zir::StaticMemoryPlan,
    target: zed_zir::ValueId,
    enc: RegionId,
) {
    let mut forged = base.clone();
    forged.value_placement.insert(
        target,
        StaticPlacement::RegionArena {
            enclosing_region: enc,
        },
    );
    assert!(matches!(
        verify_region_arena_placements(m, rc, &forged),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == target
    ));
}

fn tup_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]))
}

#[test]
fn region_arena_promotes_and_certifies_non_escaping_connected_component() {
    let mut it = Interner::new();
    let f = it.intern("arena_chain");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f, &[], true, sp).unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, a0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, a1) = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[a0, c1], arr_fact(), sp)
        .unwrap();
    let (_, t0) = mb
        .emit_prim(r0, PrimOp::TupleMake, &[a1, c1], tup_fact(), sp)
        .unwrap();
    let (_, p0) = mb
        .emit_prim(r0, PrimOp::TupleGet(0), &[t0], arr_fact(), sp)
        .unwrap();
    let (_, len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[p0], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[len]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let arena_plan = plan_region_arenas(&m, &rc, &mut mem);
    let d1 = arena_plan.digest();
    let mut mem_dup = plan_static_memory(&m, &rc).unwrap();
    let d2 = plan_region_arenas(&m, &rc, &mut mem_dup).digest();
    assert_eq!(d1, d2);

    assert!(arena_plan.promoted_values >= 2);
    assert_eq!(mem.stats.region_arena_values, arena_plan.promoted_values);
    assert!(
        arena_plan
            .region_arenas
            .get(r0)
            .is_some_and(|v| !v.is_empty())
    );
    assert!(arena_plan.region_arenas.get(RegionId(99)).is_none());
    assert!(mem.placement(a0).is_region_arena());
    assert_eq!(
        mem.placement(a0),
        StaticPlacement::RegionArena {
            enclosing_region: r0
        }
    );

    let cert = build_memory_plan_cert(&m, &it, &mem).unwrap();
    let audit = verify_memory_plan_cert(&m, &it, &rc, &mem, &cert).unwrap();
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.region_arena_verified, arena_plan.promoted_values);

    let standalone = verify_region_arena_placements(&m, &rc, &mem).unwrap();
    assert_eq!(standalone.verified_arena_values, arena_plan.promoted_values);
    assert_eq!(standalone.verified_arena_regions, 1);

    // Tampering a placement without updating cert fails with CertMismatch.
    let mut tampered = mem.clone();
    tampered.value_placement.insert(a0, StaticPlacement::Heap);
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &tampered, &cert),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    // Forging an out-of-bounds enclosing region fails closed.
    let mut forged = mem.clone();
    forged.value_placement.insert(
        a0,
        StaticPlacement::RegionArena {
            enclosing_region: RegionId(999),
        },
    );
    let forged_cert = build_memory_plan_cert(&m, &it, &forged).unwrap();
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &forged, &forged_cert),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == a0
    ));

    // Forging RegionArena on a scalar value fails closed.
    let mut scalar_forge = mem;
    scalar_forge.value_placement.insert(
        c1,
        StaticPlacement::RegionArena {
            enclosing_region: r0,
        },
    );
    assert!(matches!(
        verify_region_arena_placements(&m, &rc, &scalar_forge),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == c1
    ));
}

#[test]
fn region_arena_rejects_escaped_return_and_forged_partner() {
    let mut it = Interner::new();
    let f = it.intern("escape_ret");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb
        .begin_function(f, &[ParamSpec::new(arr_fact())], true, sp)
        .unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, a0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, a1) = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[a0, c1], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[a1]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let arena_plan = plan_region_arenas(&m, &rc, &mut mem);
    assert_eq!(arena_plan.promoted_values, 0);

    // Forging RegionArena on either the returned value OR its connected partner `a0` OR param fails.
    for target in [a0, a1, params[0]] {
        assert_forge_rejected(&m, &rc, &mem, target, r0);
    }
}

#[test]
fn region_arena_gamma_theta_and_else_handle_containment_and_forgeries() {
    let mut it = Interner::new();
    let f = it.intern("gamma_theta_else");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb
        .begin_function(f, &[ParamSpec::new(bool_fact())], true, sp)
        .unwrap();
    mb.set_entry(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, cfalse) = mb
        .emit_const(r0, ConstVal::Bool(false), bool_fact(), sp)
        .unwrap();

    // Gamma with branch-local non-escaping arena allocation.
    let (b0, b0_ps) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i64_fact())])
        .unwrap();
    let (_, ga0) = mb
        .emit_prim(b0, PrimOp::ArrayMake, &[b0_ps[0]], arr_fact(), sp)
        .unwrap();
    let (_, ga1) = mb
        .emit_prim(b0, PrimOp::ArrayPush, &[ga0, b0_ps[0]], arr_fact(), sp)
        .unwrap();
    let (_, glen) = mb
        .emit_prim(b0, PrimOp::ArrayLen, &[ga1], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(b0, &[glen]).unwrap();

    let (b1, b1_ps) = mb
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i64_fact())])
        .unwrap();
    mb.set_region_results(b1, &[b1_ps[0]]).unwrap();
    let (_, g_outs) = mb
        .emit_gamma(r0, params[0], &[c1], &[b0, b1], &[i64_fact()], sp)
        .unwrap();

    // ElseHandle with body-local arena allocation.
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).unwrap();
    let (_, ea0) = mb
        .emit_prim(eb, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, ea1) = mb
        .emit_prim(eb, PrimOp::ArrayPush, &[ea0, c1], arr_fact(), sp)
        .unwrap();
    let (_, elen) = mb
        .emit_prim(eb, PrimOp::ArrayLen, &[ea1], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(eb, &[elen]).unwrap();
    let (eh, _) = mb
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )
        .unwrap();
    mb.set_region_results(eh, &[g_outs[0]]).unwrap();
    let fail_atom = it.intern("err");
    let (_, e_outs) = mb
        .emit_else_handle(
            r0,
            eb,
            &[ElseArm {
                atom: fail_atom,
                handler: eh,
            }],
            None,
            &[],
            &[i64_fact()],
            sp,
        )
        .unwrap();

    // Theta with iteration-local non-escaping allocation vs loop-carried allocation.
    let (_, init_arr) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (tbody, tps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(i64_fact()), ParamSpec::new(arr_fact())],
        )
        .unwrap();
    let (_, tmp0) = mb
        .emit_prim(tbody, PrimOp::ArrayMake, &[tps[0]], arr_fact(), sp)
        .unwrap();
    let (_, tmp1) = mb
        .emit_prim(tbody, PrimOp::ArrayPush, &[tmp0, tps[0]], arr_fact(), sp)
        .unwrap();
    let (_, tmp_len) = mb
        .emit_prim(tbody, PrimOp::ArrayLen, &[tmp1], i64_fact(), sp)
        .unwrap();
    let (_, carried) = mb
        .emit_prim(tbody, PrimOp::ArrayPush, &[tps[1], tmp_len], arr_fact(), sp)
        .unwrap();
    mb.set_region_results(tbody, &[cfalse, tmp_len, carried])
        .unwrap();
    let (_, t_outs) = mb
        .emit_theta(
            r0,
            tbody,
            &[e_outs[0], init_arr],
            &[i64_fact(), arr_fact()],
            sp,
        )
        .unwrap();

    let (_, fin_len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[t_outs[1]], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[fin_len]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    let arena_plan = plan_region_arenas(&m, &rc, &mut mem);
    assert!(arena_plan.promoted_values >= 3);
    assert_eq!(
        mem.placement(ga0),
        StaticPlacement::RegionArena {
            enclosing_region: b0
        }
    );
    assert_eq!(
        mem.placement(ea0),
        StaticPlacement::RegionArena {
            enclosing_region: eb
        }
    );
    assert_eq!(
        mem.placement(tmp0),
        StaticPlacement::RegionArena {
            enclosing_region: tbody
        }
    );
    assert!(!mem.placement(carried).is_region_arena());

    let cert = build_memory_plan_cert(&m, &it, &mem).unwrap();
    let audit = verify_memory_plan_cert(&m, &it, &rc, &mem, &cert).unwrap();
    assert_eq!(audit.grade, Grade::Proved);

    // Forgeries: outer-theta region, sibling branch, and loop-carried value MUST all fail!
    assert_forge_rejected(&m, &rc, &mem, tmp0, r0);
    assert_forge_rejected(&m, &rc, &mem, ga0, b1);
    assert_forge_rejected(&m, &rc, &mem, carried, tbody);
}

#[test]
fn region_arena_isolates_cryptosafe_parfork_lambda_and_portcall() {
    let mut it = Interner::new();
    let sp = Span::synthetic();

    // 1. @cryptosafe function: never promoted; forged placement rejected.
    let fc = it.intern("crypto_fn");
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(fc, &[], true, sp).unwrap();
    mb.set_entry(fid);
    mb.record_cryptosafe(fid);
    let (_, c1) = mb
        .emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, a0) = mb
        .emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)
        .unwrap();
    let (_, a1) = mb
        .emit_prim(r0, PrimOp::ArrayPush, &[a0, c1], arr_fact(), sp)
        .unwrap();
    let (_, len) = mb
        .emit_prim(r0, PrimOp::ArrayLen, &[a1], i64_fact(), sp)
        .unwrap();
    mb.set_region_results(r0, &[len]).unwrap();
    let m = mb.finish();

    let rc = plan_module_rc(&m).unwrap();
    let mut mem = plan_static_memory(&m, &rc).unwrap();
    assert_eq!(plan_region_arenas(&m, &rc, &mut mem).promoted_values, 0);
    assert_forge_rejected(&m, &rc, &mem, a0, r0);

    // 2. ParFork region: never promoted; forged placement rejected.
    let fp_fn = it.intern("par_fn");
    let mut mbp = ModuleBuilder::new();
    let (fidp, rp0, _) = mbp.begin_function(fp_fn, &[], true, sp).unwrap();
    mbp.set_entry(fidp);
    let (_, pk1) = mbp
        .emit_const(rp0, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (pr0, _) = mbp.create_region(RegionKind::ParForkBranch, &[]).unwrap();
    let (_, pa0) = mbp
        .emit_prim(pr0, PrimOp::ArrayMake, &[pk1], arr_fact(), sp)
        .unwrap();
    let (_, pa1) = mbp
        .emit_prim(pr0, PrimOp::ArrayPush, &[pa0, pk1], arr_fact(), sp)
        .unwrap();
    let (_, plen) = mbp
        .emit_prim(pr0, PrimOp::ArrayLen, &[pa1], i64_fact(), sp)
        .unwrap();
    mbp.set_region_results(pr0, &[plen]).unwrap();
    let (pr1, _) = mbp.create_region(RegionKind::ParForkBranch, &[]).unwrap();
    mbp.set_region_results(pr1, &[pk1]).unwrap();
    let (_, par_outs) = mbp
        .emit_par_fork(
            rp0,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Always,
                spec_arm_mask: 0,
                guard: None,
                forwarded_inputs: &[],
                branches: &[pr0, pr1],
                branch_quanta: vec![
                    WorkQuantum::constant(100, 100, 0),
                    WorkQuantum::constant(100, 100, 0),
                ],
                out_facts: &[i64_fact(), i64_fact()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .unwrap();
    mbp.set_region_results(rp0, &[par_outs[0]]).unwrap();
    let mp = mbp.finish();
    let rcp = plan_module_rc(&mp).unwrap();
    let mut memp = plan_static_memory(&mp, &rcp).unwrap();
    assert_eq!(plan_region_arenas(&mp, &rcp, &mut memp).promoted_values, 0);
    assert_forge_rejected(&mp, &rcp, &memp, pa0, pr0);

    // 3. Lambda capture + Apply escape: captured value MUST NOT promote, forged rejected.
    let fl = it.intern("lam_escape");
    let mut mb2 = ModuleBuilder::new();
    let (fid2, r2, _) = mb2.begin_function(fl, &[], true, sp).unwrap();
    mb2.set_entry(fid2);
    let (_, k1) = mb2
        .emit_const(r2, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, cap_arr) = mb2
        .emit_prim(r2, PrimOp::ArrayMake, &[k1], arr_fact(), sp)
        .unwrap();
    let (lam_body, lam_ps) = mb2
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(i64_fact()), ParamSpec::new(arr_fact())],
        )
        .unwrap();
    let (_, lam_len) = mb2
        .emit_prim(lam_body, PrimOp::ArrayLen, &[lam_ps[1]], i64_fact(), sp)
        .unwrap();
    mb2.set_region_results(lam_body, &[lam_len]).unwrap();
    let (_, lam_val) = mb2
        .emit_lambda(r2, lam_body, 1, 1, &[cap_arr], EdgeFact::unknown(), sp)
        .unwrap();
    let (_, app_outs) = mb2
        .emit_apply(r2, ApplyTarget::Indirect, &[lam_val, k1], &[i64_fact()], sp)
        .unwrap();
    mb2.set_region_results(r2, &[app_outs[0]]).unwrap();
    let m2 = mb2.finish();

    let rc2 = plan_module_rc(&m2).unwrap();
    let mut mem2 = plan_static_memory(&m2, &rc2).unwrap();
    assert_eq!(plan_region_arenas(&m2, &rc2, &mut mem2).promoted_values, 0);
    assert_forge_rejected(&m2, &rc2, &mem2, cap_arr, r2);

    // 4. PortCall escape + empty-arena fast path.
    let fp = it.intern("port_escape");
    let port_sym = it.intern("io_port");
    let mut mb3 = ModuleBuilder::new();
    let (fid3, r3, _) = mb3.begin_function(fp, &[], true, sp).unwrap();
    mb3.set_entry(fid3);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let (_, st0) = mb3
        .emit_const(r3, ConstVal::Unit, unit_f.clone(), sp)
        .unwrap();
    let (_, p1) = mb3
        .emit_const(r3, ConstVal::Int(Int::from(1)), i64_fact(), sp)
        .unwrap();
    let (_, pa) = mb3
        .emit_prim(r3, PrimOp::ArrayMake, &[p1], arr_fact(), sp)
        .unwrap();
    let (_, pouts) = mb3
        .emit_port_call(
            r3,
            port_sym,
            PortOp::Push,
            &[st0, pa],
            &[EdgeFact::typed(ZirType::State(port_sym))],
            sp,
        )
        .unwrap();
    mb3.set_region_results(r3, &[pouts[0]]).unwrap();
    let m3 = mb3.finish();

    let rc3 = plan_module_rc(&m3).unwrap();
    let mut mem3 = plan_static_memory(&m3, &rc3).unwrap();
    assert_eq!(plan_region_arenas(&m3, &rc3, &mut mem3).promoted_values, 0);
    let empty_rep = verify_region_arena_placements(&m3, &rc3, &mem3).unwrap();
    assert_eq!(empty_rep.verified_arena_values, 0);
    assert_eq!(empty_rep.verified_arena_regions, 0);

    assert_forge_rejected(&m3, &rc3, &mem3, pa, r3);
}

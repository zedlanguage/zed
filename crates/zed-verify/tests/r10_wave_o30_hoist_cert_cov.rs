//! Wave O30 `HoistCert` branch-coverage tests (`Const`, `discharged`, `Union`, `ElseHandle`, `ParFork`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, HoistCert, HoistCheckError, HoistStepCert, HoistStepKind, compute_hoist_cert_digest,
    verify_hoist_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ForkMode, JoinMode, ModuleBuilder, NodeId, ParForkEmitSpec,
    ParamSpec, PrimOp, RegionKind, ValueId, WorkQuantum, ZirModule, ZirType, alpha_hash_module,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    steps: Vec<HoistStepCert>,
    non_zero: Vec<NodeId>,
    discharged: Vec<NodeId>,
) -> Result<HoistCert, Box<dyn Error>> {
    let before_hash = alpha_hash_module(before, interner)?;
    let after_hash = alpha_hash_module(after, interner)?;
    let cert_digest =
        compute_hoist_cert_digest(before_hash, after_hash, &steps, &non_zero, &discharged);
    Ok(HoistCert {
        before_hash,
        after_hash,
        steps,
        known_non_zero_trip_loops: non_zero,
        discharged_fallible_nodes: discharged,
        cert_digest,
    })
}

#[test]
fn hoist_cert_covers_const_discharged_union_else_parfork_and_unsupported() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("cov_fn"),
        &[pi.clone(), pi.clone()],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, ctrue) = b.emit_const(r_fn, ConstVal::Bool(true), fb.clone(), sp)?;
    let (r_theta, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (n_tc1, tc1) = b.emit_const(r_theta, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_theta, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (n_inv, v_inv) = b.emit_prim(r_theta, PrimOp::Mul, &[tp[2], tp[2]], fi.clone(), sp)?;
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_g0, &[v_inv])?;
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_g1, &[tc0])?;
    let (n_gamma, g_outs) = b.emit_gamma(
        r_theta,
        ctrue,
        &[],
        &[r_g0, r_g1],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (_, v_acc) = b.emit_prim(r_theta, PrimOp::Add, &[tp[1], g_outs[0]], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_theta, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_theta, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_theta, &[v_cont, v_i, v_acc, tp[2]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_fn,
        r_theta,
        &[fp[0], c0, fp[1]],
        &[fi.clone(), fi.clone(), fi.clone()],
        sp,
    )?;

    let (r_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(r_eb, &[t_outs[1]])?;
    let p_unk = ParamSpec::typed(None, ZirType::Unknown);
    let (r_ea, _) = b.create_region(RegionKind::ElseHandler, std::slice::from_ref(&p_unk))?;
    b.set_region_results(r_ea, &[fp[0]])?;
    let (r_ed, _) = b.create_region(RegionKind::ElseHandler, &[p_unk])?;
    b.set_region_results(r_ed, &[fp[0]])?;
    let atom = interner.intern("err");
    let (_, eh_outs) = b.emit_else_handle(
        r_fn,
        r_eb,
        &[ElseArm {
            atom,
            handler: r_ea,
        }],
        Some(r_ed),
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;

    let (r_pf, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(r_pf, &[eh_outs[0]])?;
    let (r_pf2, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(r_pf2, &[fp[0]])?;
    let (_, pf_outs) = b.emit_par_fork(
        r_fn,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[r_pf, r_pf2],
            out_facts: &[fi.clone(), fi],
            branch_quanta: vec![
                WorkQuantum::new(1, 1, 0, 0, false),
                WorkQuantum::new(1, 1, 0, 0, false),
            ],
            spec_mem_headroom_pct: 10,
            cryptosafe: true,
        },
        sp,
    )?;
    b.set_region_results(r_fn, &[pf_outs[0]])?;
    let before = b.finish();
    validate_module(&before)?;

    // 1. Valid Const hoist + non-empty discharged_fallible_nodes.
    let mut after_c = before.clone();
    if let Some(n) = after_c.nodes.get_mut(n_tc1) {
        n.region = r_fn;
    }
    let tc1_outs: Vec<ValueId> = after_c.node_outputs(n_tc1).unwrap_or(&[]).to_vec();
    for v in tc1_outs {
        if let Some(d) = after_c.values.get_mut(v) {
            d.region = r_fn;
        }
    }
    if let Some(r) = after_c.regions.get_mut(r_theta) {
        r.nodes.retain(|&x| x != n_tc1);
    }
    if let Some(r) = after_c.regions.get_mut(r_fn) {
        let mut next = Vec::with_capacity(r.nodes.len() + 1);
        for &x in &r.nodes {
            if x == n_theta {
                next.push(n_tc1);
            }
            next.push(x);
        }
        r.nodes = next;
    }
    validate_module(&after_c)?;
    let s_const = HoistStepCert {
        node: n_tc1,
        from_region: r_theta,
        to_region: r_fn,
        from_depth: 1,
        to_depth: 0,
        kind: HoistStepKind::InitOnce,
        remapped_inputs: 0,
    };
    let c_const = make_cert(
        &before,
        &after_c,
        &interner,
        vec![s_const],
        vec![],
        vec![n_inv],
    )?;
    assert_eq!(
        verify_hoist_cert(&before, &after_c, &c_const, &interner)?.grade,
        Grade::Proved
    );

    // 2. UnsupportedNodeKind (Gamma).
    let s_g = HoistStepCert {
        node: n_gamma,
        ..s_const
    };
    let c_g = make_cert(&before, &before, &interner, vec![s_g], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&before, &before, &c_g, &interner),
        Err(HoistCheckError::UnsupportedNodeKind(n_gamma))
    );

    // 3. Union(Int, Unknown) output admits atom -> FallibleInZeroTripLoop.
    let mut union_mod = before.clone();
    let inv_out = union_mod.node_outputs(n_inv).unwrap_or(&[])[0];
    union_mod.edge_facts[inv_out.0 as usize].ty =
        ZirType::Union(vec![ZirType::Int, ZirType::Unknown]);
    let s_u = HoistStepCert {
        node: n_inv,
        remapped_inputs: 2,
        ..s_const
    };
    let c_u = make_cert(&union_mod, &union_mod, &interner, vec![s_u], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&union_mod, &union_mod, &c_u, &interner),
        Err(HoistCheckError::FallibleInZeroTripLoop(n_inv))
    );
    Ok(())
}

#[test]
fn hoist_cert_covers_invalid_after_and_theta_in_gamma_in_theta() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("nested_cov"),
        &[pi.clone(), pi.clone()],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, c1) = b.emit_const(r_fn, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, ctrue) = b.emit_const(r_fn, ConstVal::Bool(true), fb.clone(), sp)?;

    // Outer Theta (depth 1) -> GammaBranch (depth 1) -> Inner Theta (depth 2).
    let (r_t1, tp1) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone()])?;
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (r_t2, tp2) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi])?;
    let (n_deep, v_deep) = b.emit_prim(r_t2, PrimOp::Add, &[c1, tp2[1]], fi.clone(), sp)?;
    let (_, v_i2) = b.emit_prim(r_t2, PrimOp::Sub, &[tp2[0], c1], fi.clone(), sp)?;
    let (_, v_k2) = b.emit_prim(r_t2, PrimOp::Gt, &[v_i2, c0], fb.clone(), sp)?;
    b.set_region_results(r_t2, &[v_k2, v_i2, v_deep])?;
    let (n_t2, t2_outs) =
        b.emit_theta(r_g0, r_t2, &[tp1[0], fp[1]], &[fi.clone(), fi.clone()], sp)?;
    b.set_region_results(r_g0, &[t2_outs[1]])?;
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_g1, &[fp[1]])?;
    let (_, g_outs) = b.emit_gamma(
        r_t1,
        ctrue,
        &[],
        &[r_g0, r_g1],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (_, v_i1) = b.emit_prim(r_t1, PrimOp::Sub, &[tp1[0], c1], fi.clone(), sp)?;
    let (_, v_k1) = b.emit_prim(r_t1, PrimOp::Gt, &[v_i1, c0], fb, sp)?;
    b.set_region_results(r_t1, &[v_k1, v_i1, g_outs[0]])?;
    let (_, t1_outs) = b.emit_theta(r_fn, r_t1, &[fp[0], fp[1]], &[fi.clone(), fi], sp)?;
    b.set_region_results(r_fn, &[t1_outs[1]])?;
    let before = b.finish();
    validate_module(&before)?;

    // 1. InvalidAfterModule rejection.
    let mut bad_after = before.clone();
    bad_after.par_fork_plans.push(zed_zir::ParForkPlan {
        node: n_t2,
        branch_quanta: Vec::new(),
        guard: None,
        spec_mem_headroom_pct: 10,
        cryptosafe: true,
    });
    let c_empty = make_cert(&before, &before, &interner, vec![], vec![], vec![])?;
    assert!(matches!(
        verify_hoist_cert(&before, &bad_after, &c_empty, &interner),
        Err(HoistCheckError::InvalidAfterModule(_))
    ));

    // 2. Hoisting from depth 2 -> depth 0 across GammaBranch triggers find_hoist_target None -> CrossesConditional.
    let s_cross = HoistStepCert {
        node: n_deep,
        from_region: r_t2,
        to_region: r_fn,
        from_depth: 2,
        to_depth: 0,
        kind: HoistStepKind::InitOnce,
        remapped_inputs: 0,
    };
    let c_cross = make_cert(&before, &before, &interner, vec![s_cross], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&before, &before, &c_cross, &interner),
        Err(HoistCheckError::CrossesConditional(n_deep))
    );

    // 3. Hoisting from depth 2 -> depth 1 (r_g0) with `c1` defined in `r_fn` exercises parent_region walk in region_dominates.
    let s_d1 = HoistStepCert {
        node: n_deep,
        from_region: r_t2,
        to_region: r_g0,
        from_depth: 2,
        to_depth: 1,
        kind: HoistStepKind::LoopInvariant {
            target_depth: 1,
            lazy_guarded: false,
        },
        remapped_inputs: 0,
    };
    let c_d1 = make_cert(&before, &before, &interner, vec![s_d1], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&before, &before, &c_d1, &interner),
        Err(HoistCheckError::LoopVariantDependency(n_deep))
    );
    Ok(())
}

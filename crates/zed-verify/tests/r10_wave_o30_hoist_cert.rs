//! Wave O30 independent `HoistCert` verification and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, HoistCert, HoistCheckError, HoistStepCert, HoistStepKind, compute_hoist_cert_digest,
    verify_hoist_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParForkPlan, ParamSpec, PrimOp, Purity,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, alpha_hash_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct LoopFixture {
    before: ZirModule,
    interner: Interner,
    r_fn: RegionId,
    r_theta: RegionId,
    n_theta: NodeId,
    n_inv: NodeId,
    n_var: NodeId,
    n_div: NodeId,
    n_gamma_op: NodeId,
    r_gamma: RegionId,
    v_fn_k: ValueId,
}

fn build_loop_fixture(cryptosafe: bool) -> Result<LoopFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("loop_fn"),
        &[pi.clone(), pi.clone()],
        true,
        sp,
    )?;
    b.set_entry(fid);
    if cryptosafe {
        b.record_cryptosafe(fid);
    }
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, ctrue) = b.emit_const(r_fn, ConstVal::Bool(true), fb.clone(), sp)?;
    let (r_theta, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi])?;
    let (_, tc1) = b.emit_const(r_theta, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_theta, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let mut fi_u = fi.clone();
    fi_u.alias = AliasClass::Unique;
    let (n_inv, v_inv) = b.emit_prim(r_theta, PrimOp::Mul, &[tp[2], tp[2]], fi_u, sp)?;
    let (n_div, v_div) = b.emit_prim(r_theta, PrimOp::Div, &[tp[2], tc1], fi.clone(), sp)?;
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (n_gamma_op, v_g0) = b.emit_prim(r_g0, PrimOp::Add, &[tp[2], tc1], fi.clone(), sp)?;
    b.set_region_results(r_g0, &[v_g0])?;
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_g1, &[tc0])?;
    let (_, g_outs) = b.emit_gamma(
        r_theta,
        ctrue,
        &[],
        &[r_g0, r_g1],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (n_var, v_acc1) = b.emit_prim(r_theta, PrimOp::Add, &[tp[1], v_inv], fi.clone(), sp)?;
    let (_, v_acc2) = b.emit_prim(r_theta, PrimOp::Add, &[v_acc1, v_div], fi.clone(), sp)?;
    let (_, v_acc3) = b.emit_prim(r_theta, PrimOp::Add, &[v_acc2, g_outs[0]], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_theta, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_theta, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_theta, &[v_cont, v_i, v_acc3, tp[2]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_fn,
        r_theta,
        &[fp[0], c0, fp[1]],
        &[fi.clone(), fi.clone(), fi],
        sp,
    )?;
    b.set_region_results(r_fn, &[t_outs[1]])?;
    let before = b.finish();
    validate_module(&before)?;
    Ok(LoopFixture {
        before,
        interner,
        r_fn,
        r_theta,
        n_theta,
        n_inv,
        n_var,
        n_div,
        n_gamma_op,
        r_gamma: r_g0,
        v_fn_k: fp[1],
    })
}

fn splice_single_hoist(
    before: &ZirModule,
    nid: NodeId,
    to_region: RegionId,
    anchor_theta: NodeId,
    new_inputs: &[ValueId],
) -> Result<ZirModule, Box<dyn Error>> {
    let mut after = before.clone();
    let start = after.value_pool.len() as u32;
    let len = new_inputs.len() as u32;
    after.value_pool.extend_from_slice(new_inputs);
    let outs: Vec<ValueId> = after.node_outputs(nid).unwrap_or(&[]).to_vec();
    let from_region = after.nodes.get(nid).ok_or("missing node")?.region;
    if let Some(n) = after.nodes.get_mut(nid) {
        n.region = to_region;
        n.inputs = zed_zir::IdSpan::new(start, len);
    }
    for v in outs {
        if let Some(d) = after.values.get_mut(v) {
            d.region = to_region;
        }
        if let Some(f) = after.edge_facts.get_mut(v.0 as usize)
            && f.alias == AliasClass::Unique
        {
            f.alias = AliasClass::Shared;
        }
    }
    if let Some(r) = after.regions.get_mut(from_region) {
        r.nodes.retain(|&x| x != nid);
    }
    if let Some(r) = after.regions.get_mut(to_region) {
        let mut next = Vec::with_capacity(r.nodes.len() + 1);
        for &x in &r.nodes {
            if x == anchor_theta {
                next.push(nid);
            }
            next.push(x);
        }
        r.nodes = next;
    }
    validate_module(&after)?;
    Ok(after)
}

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

fn base_step(fx: &LoopFixture) -> HoistStepCert {
    HoistStepCert {
        node: fx.n_inv,
        from_region: fx.r_theta,
        to_region: fx.r_fn,
        from_depth: 1,
        to_depth: 0,
        kind: HoistStepKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        },
        remapped_inputs: 2,
    }
}

#[test]
fn hoist_cert_verifies_valid_loop_invariant_and_init_once_hoists() -> TestRes {
    let fx = build_loop_fixture(false)?;
    let after = splice_single_hoist(
        &fx.before,
        fx.n_inv,
        fx.r_fn,
        fx.n_theta,
        &[fx.v_fn_k, fx.v_fn_k],
    )?;
    let step_li = base_step(&fx);
    let cert_li = make_cert(
        &fx.before,
        &after,
        &fx.interner,
        vec![step_li],
        vec![],
        vec![],
    )?;
    let rep = verify_hoist_cert(&fx.before, &after, &cert_li, &fx.interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.steps_verified, 1);

    let step_io = HoistStepCert {
        kind: HoistStepKind::InitOnce,
        ..step_li
    };
    let cert_io = make_cert(
        &fx.before,
        &after,
        &fx.interner,
        vec![step_io],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &cert_io, &fx.interner)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn hoist_cert_rejects_hash_digest_and_structural_tampering() -> TestRes {
    let fx = build_loop_fixture(false)?;
    let after = splice_single_hoist(
        &fx.before,
        fx.n_inv,
        fx.r_fn,
        fx.n_theta,
        &[fx.v_fn_k, fx.v_fn_k],
    )?;
    let step = base_step(&fx);

    let mut bad_digest = make_cert(&fx.before, &after, &fx.interner, vec![step], vec![], vec![])?;
    bad_digest.cert_digest = Digest::from_bytes([0x5a; 32]);
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &bad_digest, &fx.interner),
        Err(HoistCheckError::CertDigestMismatch)
    );

    let before_hash = alpha_hash_module(&fx.before, &fx.interner)?;
    let after_hash = alpha_hash_module(&after, &fx.interner)?;
    let bad_h1 = Digest::from_bytes([0x11; 32]);
    let cert_bb = HoistCert {
        before_hash: bad_h1,
        after_hash,
        steps: vec![step],
        known_non_zero_trip_loops: vec![],
        discharged_fallible_nodes: vec![],
        cert_digest: compute_hoist_cert_digest(bad_h1, after_hash, &[step], &[], &[]),
    };
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &cert_bb, &fx.interner),
        Err(HoistCheckError::BeforeHashMismatch)
    );

    let bad_h2 = Digest::from_bytes([0x22; 32]);
    let cert_ba = HoistCert {
        before_hash,
        after_hash: bad_h2,
        steps: vec![step],
        known_non_zero_trip_loops: vec![],
        discharged_fallible_nodes: vec![],
        cert_digest: compute_hoist_cert_digest(before_hash, bad_h2, &[step], &[], &[]),
    };
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &cert_ba, &fx.interner),
        Err(HoistCheckError::AfterHashMismatch)
    );

    let c_empty = make_cert(&fx.before, &after, &fx.interner, vec![], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &c_empty, &fx.interner),
        Err(HoistCheckError::StructuralReplayMismatch)
    );
    let c_dup = make_cert(
        &fx.before,
        &after,
        &fx.interner,
        vec![step, step],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &c_dup, &fx.interner),
        Err(HoistCheckError::DuplicateStepNode(fx.n_inv))
    );

    let oob = HoistStepCert {
        node: NodeId(9999),
        ..step
    };
    let c_oob = make_cert(&fx.before, &after, &fx.interner, vec![oob], vec![], vec![])?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &after, &c_oob, &fx.interner),
        Err(HoistCheckError::NodeOutOfBounds(NodeId(9999)))
    );

    let check_bad = |s: HoistStepCert| -> Result<Result<_, HoistCheckError>, Box<dyn Error>> {
        let c = make_cert(&fx.before, &after, &fx.interner, vec![s], vec![], vec![])?;
        Ok(verify_hoist_cert(&fx.before, &after, &c, &fx.interner))
    };
    assert!(matches!(
        check_bad(HoistStepCert {
            from_region: fx.r_fn,
            ..step
        })?,
        Err(HoistCheckError::RegionMismatch { .. })
    ));
    assert!(matches!(
        check_bad(HoistStepCert {
            to_depth: 1,
            kind: HoistStepKind::LoopInvariant {
                target_depth: 1,
                lazy_guarded: false,
            },
            ..step
        })?,
        Err(HoistCheckError::DepthNotShallower { .. })
    ));
    assert!(matches!(
        check_bad(HoistStepCert {
            to_region: fx.r_theta,
            ..step
        })?,
        Err(HoistCheckError::TargetRegionMismatch { .. })
    ));
    assert!(matches!(
        check_bad(HoistStepCert {
            remapped_inputs: 0,
            ..step
        })?,
        Err(HoistCheckError::RemapCountMismatch { .. })
    ));
    Ok(())
}

#[test]
fn hoist_cert_enforces_cryptosafe_purity_conditional_fallibility_and_invariance() -> TestRes {
    let fx_cs = build_loop_fixture(true)?;
    let s_cs = HoistStepCert {
        kind: HoistStepKind::InitOnce,
        ..base_step(&fx_cs)
    };
    let c_cs = make_cert(
        &fx_cs.before,
        &fx_cs.before,
        &fx_cs.interner,
        vec![s_cs],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx_cs.before, &fx_cs.before, &c_cs, &fx_cs.interner),
        Err(HoistCheckError::CryptosafeNode(fx_cs.n_inv))
    );

    let fx = build_loop_fixture(false)?;
    let mut impure_mod = fx.before.clone();
    let inv_out = impure_mod.node_outputs(fx.n_inv).unwrap_or(&[])[0];
    impure_mod.edge_facts[inv_out.0 as usize].purity = Purity::Impure;
    let s_imp = HoistStepCert {
        kind: HoistStepKind::InitOnce,
        ..base_step(&fx)
    };
    let c_imp = make_cert(
        &impure_mod,
        &impure_mod,
        &fx.interner,
        vec![s_imp],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&impure_mod, &impure_mod, &c_imp, &fx.interner),
        Err(HoistCheckError::ImpureNode(fx.n_inv))
    );

    let s_cond = HoistStepCert {
        node: fx.n_gamma_op,
        from_region: fx.r_gamma,
        remapped_inputs: 1,
        ..s_imp
    };
    let c_cond = make_cert(
        &fx.before,
        &fx.before,
        &fx.interner,
        vec![s_cond],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &fx.before, &c_cond, &fx.interner),
        Err(HoistCheckError::CrossesConditional(fx.n_gamma_op))
    );

    let s_div = HoistStepCert {
        node: fx.n_div,
        remapped_inputs: 1,
        ..s_imp
    };
    let c_div_bad = make_cert(
        &fx.before,
        &fx.before,
        &fx.interner,
        vec![s_div],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &fx.before, &c_div_bad, &fx.interner),
        Err(HoistCheckError::FallibleInZeroTripLoop(fx.n_div))
    );
    let c_div_nz = make_cert(
        &fx.before,
        &fx.before,
        &fx.interner,
        vec![s_div],
        vec![fx.n_theta],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &fx.before, &c_div_nz, &fx.interner),
        Err(HoistCheckError::LoopVariantDependency(fx.n_div))
    );

    let s_var = HoistStepCert {
        node: fx.n_var,
        remapped_inputs: 0,
        ..s_imp
    };
    let c_var = make_cert(
        &fx.before,
        &fx.before,
        &fx.interner,
        vec![s_var],
        vec![],
        vec![],
    )?;
    assert_eq!(
        verify_hoist_cert(&fx.before, &fx.before, &c_var, &fx.interner),
        Err(HoistCheckError::LoopVariantDependency(fx.n_var))
    );

    let mut bad_mod = fx.before.clone();
    bad_mod.par_fork_plans.push(ParForkPlan {
        node: fx.n_theta,
        branch_quanta: Vec::new(),
        guard: None,
        spec_mem_headroom_pct: 10,
        cryptosafe: true,
    });
    assert!(matches!(
        verify_hoist_cert(&bad_mod, &fx.before, &c_var, &fx.interner),
        Err(HoistCheckError::InvalidBeforeModule(_))
    ));
    Ok(())
}

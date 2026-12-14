//! Adversarial audit and coverage closure tests for `zed-verify` (Part A):
//! filtered `ThetaStreamToFold` replay (`emit_stream_filter_gamma`), rich RVSDG
//! node cloning/splicing/hashing (`Lambda`, `LoadParam`, `Return`, `ParBool`,
//! `ElseHandle`, `PortCall`, `ParFork`, `AliasClass::Region`, `KeyPath`), and
//! TRMC/deforest precondition negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest,
    rec_fuse_check::{RecFuseModuleHasher, compute_module_region_orders},
    verify_rec_fuse_cert, verify_rec_fuse_step,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, ForkMode, JoinMode, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, OriginDescriptor, ParBoolOp, ParForkEmitSpec,
    ParamSpec, PortOp, PrimOp, RegionKind, ValueKeyPath, WorkQuantum, ZirType, alpha_hash_module,
    validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn rec_fuse_filtered_theta_stream_and_rich_node_clone_splice_hash() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let err_sym = interner.intern("err");
    let port_sym = interner.intern("io");
    let k_sym = interner.intern("k");

    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    b.set_entry(ef);

    // Rich untouched nodes in `er` so `clone_node_iterative`, `VerifyEmitter`,
    // `splice_func_patch`, and `RecFuseModuleHasher` exercise every NodeKind!
    let mut reg_fact = f_int();
    reg_fact.alias = AliasClass::Region(er);
    let (_, lp0) = b.emit_load_param(er, 0, reg_fact, sp())?;

    // Lambda
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, _lam) = b.emit_lambda(er, lb, 1, 1, &[], EdgeFact::unknown(), sp())?;

    // ParBool
    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = b.emit_const(pb0, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pb0, &[bt0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt1) = b.emit_const(pb1, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(pb1, &[bt1])?;
    let _ = b.emit_par_bool(er, ParBoolOp::And, false, &[], &[pb0, pb1], f_bool(), sp())?;

    // ElseHandle with arm + default
    let (eh_body, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eh_body, &[ebp[0]])?;
    let (eh_arm, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_sym))),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(eh_arm, &[eap[1]])?;
    let (eh_def, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Unknown),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(eh_def, &[edp[1]])?;
    let _ = b.emit_else_handle(
        er,
        eh_body,
        &[ElseArm {
            atom: err_sym,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[lp0],
        &[f_int()],
        sp(),
    )?;

    // ParFork
    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc0) = b.emit_const(pf0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(pf0, &[pfc0])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc1) = b.emit_const(pf1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(pf1, &[pfc1])?;
    let pf_brs = [pf0, pf1];
    let pf_facts = [f_int(), f_int()];
    let _ = b.emit_par_fork(
        er,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &pf_brs,
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &pf_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;

    // Valid filtered ThetaStreamToFold: producer Theta has a filter Gamma around ArrayPush
    // with TWO forwarded values (pp[1] array + pp[0] non-array) so both branches in
    // `emit_stream_filter_gamma` execute!
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
    let (g0, g0p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(g0, &[g0p[0], g0p[1]])?;
    let (g1, g1p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
    )?;
    let (_, g1_v) = b.emit_prim(g1, PrimOp::Add, &[g1p[1], g1p[1]], f_int(), sp())?;
    let (_, psh) = b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], g1_v], f_arr_int(), sp())?;
    b.set_region_results(g1, &[psh, g1_v])?;
    let (_, ga) = b.emit_gamma(
        pb,
        ep[1],
        &[pp[1], ni],
        &[g0, g1],
        &[f_arr_int(), f_int()],
        sp(),
    )?;
    let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[ct, ni, ga[0]])?;
    let (pth, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;

    // Guarded consumer Theta fold
    let bsp = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (ln, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
    let (_, gt) = b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
    let (eb, ebp2) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    b.set_region_results(eb, &[ebp2[2]])?;
    let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rbp[0], tbp[0]], f_int(), sp())?;
    let (_, o2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], o2], f_int(), sp())?;
    let (_, ct2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rbp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[ct2, ni2, na])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (cg, cgo) = b.emit_gamma(er, gt, &[po[1], lv, z], &[eb, rb], &[f_int()], sp())?;
    b.set_region_results(er, &[cgo[0]])?;

    // Also add a second function containing Return + PortCall for RecFuseModuleHasher coverage
    let helper_sym = interner.intern("helper");
    let f_st = EdgeFact::typed(ZirType::State(port_sym));
    let (_, hr, hp) = b.begin_function(
        helper_sym,
        &[ParamSpec::new(f_st.clone()), ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    let (_, pc_o) =
        b.emit_port_call(hr, port_sym, PortOp::Read, &[hp[0]], &[f_int(), f_st], sp())?;
    let _ = b.emit_return(hr, &[pc_o[0], pc_o[1]], sp())?;
    b.set_region_results(hr, &[pc_o[0], pc_o[1]])?;

    let mut before = b.finish();
    before.keypaths.push(ValueKeyPath {
        value: lp0,
        source: Some(ep[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(k_sym)]),
        origin: OriginDescriptor::default(),
    });
    validate_module(&before)?;

    // Run verify_rec_fuse_step with `after = before`: replay runs ALL of
    // `emit_fused_stream_theta` -> `emit_stream_filter_gamma` -> `clone_node_iterative`
    // -> `splice_func_patch` -> `RecFuseModuleHasher` and fails cleanly on DigestMismatch!
    let step = RecFuseStep {
        kind: RecFuseKind::RecContainerFuse,
        witness: RecFuseWitness::RecContainerFuse {
            caller_func: ef,
            caller_region: er,
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            producer_node: pth,
            consumer_node: cg,
            intermediate_value: po[1],
            aux_node: Some(ln),
            fused_node: NodeId(0),
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 1,
        },
        before_step_digest: alpha_hash_module(&before, &interner)?,
        after_step_digest: alpha_hash_module(&before, &interner)?,
    };
    let err0 = verify_rec_fuse_step(&before, &before, &step, &interner);
    assert!(matches!(
        err0,
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));
    // Sweep candidate fused_node handles so replay reaches splice + RecFuseModuleHasher!
    let mut hit_digest = false;
    for nid in 0..(before.nodes.len() as u32 + 64) {
        let mut s2 = step;
        if let RecFuseWitness::RecContainerFuse {
            ref mut fused_node, ..
        } = s2.witness
        {
            *fused_node = NodeId(nid);
        }
        if matches!(
            verify_rec_fuse_step(&before, &before, &s2, &interner),
            Err(RecFuseCheckError::ReplayDigestMismatch { .. })
        ) {
            hit_digest = true;
            break;
        }
    }
    assert!(hit_digest, "expected replay to reach splice + hash");

    // Exercise RecFuseModuleHasher directly on rich module
    // (covers Lambda/ParFork/ElseHandle/LoadParam/Return/ParBool).
    let before_digest = alpha_hash_module(&before, &interner)?;
    let orders = compute_module_region_orders(&before)?;
    let remap_idx = vec![None; before.nodes.len()];
    let mut kp_idx = vec![None; before.values.len()];
    for (i, kp) in before.keypaths.iter().enumerate() {
        kp_idx[kp.value.0 as usize] = Some(i);
    }
    let _hasher = RecFuseModuleHasher::new(
        &before,
        &orders,
        &remap_idx,
        &kp_idx,
        before_digest,
        &interner,
    )?;

    // Exercise verify_rec_fuse_cert AfterDigestMismatch (line 434 of rec_fuse_check.rs)
    let mut bad_cert = RecFuseCert {
        before_digest,
        after_digest: Digest::from_bytes([0xAB; 32]),
        steps: vec![step],
        cert_digest: Digest::from_bytes([0u8; 32]),
    };
    bad_cert.cert_digest = compute_rec_fuse_cert_digest(&bad_cert);
    assert!(matches!(
        verify_rec_fuse_cert(&before, &before, &bad_cert, &interner),
        Err(RecFuseCheckError::AfterDigestMismatch)
    ));
    Ok(())
}

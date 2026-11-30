//! Targeted edge-case coverage for validator, alpha hasher, and legacy `ZirGraph`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, NodeId, NodeKind,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirError, ZirGraph,
    ZirNode, ZirOp, ZirRegion, ZirType, alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn covers_validator_origin_orphan_region_and_arity_edge_branches() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let a = interner.intern("err");
    let p = interner.intern("io");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Orphan region (unattached to any FuncDef or structural node) is rejected.
    let mut b = ModuleBuilder::new();
    let (r_orphan, p_orph) =
        b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(r_orphan, &[p_orph[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OrphanRegion { region }) if region == r_orphan
    ));

    // 2. Duplicate child region ownership (same GammaBranch used twice).
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::typed(None, ZirType::Bool)], true, span)?;
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_gamma(r0, p0[0], &[], &[br, br], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::DuplicateRegionOwnership { .. })
    ));

    // 3. ValueOriginMismatch for orphaned RegionParam and NodeOutput in `values` arena.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (_, c) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(r0, &[p0[0], c])?;
    let mut m_param = b.finish();
    m_param.values.get_mut(p0[0]).ok_or("v0")?.origin = ValueOrigin::RegionParam {
        region: r0,
        index: 5,
    };
    assert!(matches!(
        validate_module(&m_param),
        Err(ZirError::ValueOriginMismatch { .. })
    ));

    // Orphaned ValueDef pointing to RegionParam slot after params cleared.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _ = p0;
    let mut m_clear_p = b.finish();
    m_clear_p.regions.get_mut(r0).ok_or("r0")?.params.clear();
    assert!(matches!(
        validate_module(&m_clear_p),
        Err(ZirError::ValueOriginMismatch { .. })
    ));

    // Orphaned ValueDef pointing to NodeOutput slot after outputs cleared.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (n_c, _) = b.emit_const(r0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span)?;
    let mut m_clear_o = b.finish();
    m_clear_o.nodes.get_mut(n_c).ok_or("nc")?.outputs = IdSpan::EMPTY;
    assert!(matches!(
        validate_module(&m_clear_o),
        Err(ZirError::ValueOriginMismatch { .. })
    ));

    // NodeRegionMismatch (node in r0 says region = r1).
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (r1, _) = b.create_region(RegionKind::Function, &[])?;
    let (n_c, _) = b.emit_const(r0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span)?;
    let mut m_reg_mis = b.finish();
    m_reg_mis.nodes.get_mut(n_c).ok_or("nc")?.region = r1;
    assert!(matches!(
        validate_module(&m_reg_mis),
        Err(ZirError::NodeRegionMismatch { .. })
    ));

    // Apply::Direct with OOB FuncId.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_apply(r0, ApplyTarget::Direct(FuncId(88)), &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::FuncOutOfBounds { .. })
    ));

    // Apply::Indirect with 0 inputs, and Lambda arity mismatch with Unknown EdgeFact type.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_apply(r0, ApplyTarget::Indirect, &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(r0, lb, 1, 1, &[], EdgeFact::unknown(), span)?;
    let _ = b.emit_apply(r0, ApplyTarget::Indirect, &[lam, p0[0], p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch { .. })
    ));

    // Gamma with 0 inputs.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_node(
        r0,
        NodeKind::Gamma {
            branches: IdSpan::EMPTY,
        },
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));

    // PortCall::Read wrong outputs & PortCall::Sync 0 outputs.
    let mut b = ModuleBuilder::new();
    let st = EdgeFact::typed(ZirType::State(p));
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(st.clone())], true, span)?;
    let _ = b.emit_port_call(
        r0,
        p,
        PortOp::Read,
        &[p0[0]],
        std::slice::from_ref(&st),
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch {
            expected: 2,
            got: 1,
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(st)], true, span)?;
    let _ = b.emit_port_call(r0, p, PortOp::Sync, &[p0[0]], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::OutputArityMismatch {
            expected: 1,
            got: 0,
            ..
        })
    ));

    // ElseHandle default_arm arity mismatch & child-node forward scope violation.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let _ = b.emit_else_handle(r0, eb, &[], Some(eh_def), &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionArityMismatch {
            role: "else-handle default params",
            ..
        })
    ));

    // Child Lambda node uses a value defined AFTER the Lambda in parent region (`use_node: Some`).
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (r_lam, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, lam) = b.emit_lambda(r0, r_lam, 0, 1, &[], EdgeFact::unknown(), span)?;
    let (_, v_later) = b.emit_const(r0, ConstVal::Int(Int::from(3)), int_f.clone(), span)?;
    let (_, v_neg) = b.emit_prim(r_lam, PrimOp::Neg, &[v_later], int_f, span)?;
    b.set_region_results(r_lam, &[v_neg])?;
    b.set_region_results(r0, &[lam])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    let _ = a;
    Ok(())
}

#[test]
fn covers_hash_error_paths_and_legacy_none_result() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Direct call to OOB FuncId in `alpha_hash_module`.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_apply(r0, ApplyTarget::Direct(FuncId(77)), &[], &[], span)?;
    assert!(matches!(
        alpha_hash_module(&b.finish(), &interner),
        Err(ZirError::FuncOutOfBounds { .. })
    ));

    // 2. Direct region cycle caught inside `alpha_hash_region`.
    let mut b = ModuleBuilder::new();
    let (r_loop, p_loop) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, outs) = b.emit_theta(
        r_loop,
        r_loop,
        &[p_loop[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r_loop, &[outs[0]])?;
    assert!(matches!(
        alpha_hash_region(&b.finish(), r_loop, &interner),
        Err(ZirError::RegionCycle { .. })
    ));

    // 3. Value cycle caught inside `alpha_hash_module`.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (n0, v1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, v2) = b.emit_prim(r0, PrimOp::Add, &[p0[0], v1], int_f.clone(), span)?;
    b.set_region_results(r0, &[v2])?;
    let mut cyc = b.finish();
    let idx = cyc.value_pool.len() as u32;
    cyc.value_pool.push(v2);
    let node0 = cyc.nodes.get_mut(n0).ok_or("n0")?;
    node0.kind = NodeKind::Prim(PrimOp::Neg);
    node0.inputs = IdSpan::new(idx, 1);
    assert!(matches!(
        alpha_hash_module(&cyc, &interner),
        Err(ZirError::ValueCycle { .. })
    ));

    // 4. Out-of-scope value in node input & in region results caught by `alpha_hash_module`.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (_, r1, p1) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], false, span)?;
    let _ = b.emit_prim(r0, PrimOp::Neg, &[p1[0]], int_f.clone(), span)?;
    b.set_region_results(r1, &[p1[0]])?;
    assert!(matches!(
        alpha_hash_module(&b.finish(), &interner),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (_, r1, p1) = b.begin_function(f, &[ParamSpec::new(int_f)], false, span)?;
    b.set_region_results(r0, &[p1[0]])?;
    b.set_region_results(r1, &[p1[0]])?;
    assert!(matches!(
        alpha_hash_module(&b.finish(), &interner),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));

    // 5. Legacy ZirGraph with result: None, multi-region lifting, and invalid to_module.
    let no_res = ZirGraph {
        regions: vec![
            ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![],
                }],
                result: None,
            },
            ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstBool(false),
                    inputs: vec![],
                }],
                result: Some(NodeId(0)),
            },
        ],
    };
    assert_eq!(no_res.validate(), Ok(()));
    let _ = no_res.content_address();
    let lifted = no_res.to_module(&mut interner)?;
    validate_module(&lifted)?;
    assert!(ZirGraph::default().to_module(&mut interner).is_err());

    // 6. OOB handles in Gamma / ElseHandle / Theta / Lambda checked by validator.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_node(
        r0,
        NodeKind::Gamma {
            branches: IdSpan::new(0, 5),
        },
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_node(
        r0,
        NodeKind::ElseHandle {
            body: r0,
            arms: IdSpan::new(0, 5),
            default_arm: None,
        },
        &[],
        &[],
        span,
    )?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PoolRangeOutOfBounds {
            pool: "else_arm_pool",
            ..
        })
    ));

    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let _ = b.emit_theta(r0, RegionId(99), &[], &[], span)?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionOutOfBounds { .. })
    ));

    let _ = (
        ElseArm {
            atom: f,
            handler: RegionId(0),
        },
        ValueId(0),
    );
    Ok(())
}

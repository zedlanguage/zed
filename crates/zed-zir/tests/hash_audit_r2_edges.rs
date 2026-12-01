//! Negative and malformed edge-case tests for α-invariant hashing and scope validation.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, IdSpan, KeyPath, LineageTransform, ModuleBuilder, NodeId,
    OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirError,
    ZirType, alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn hash_and_scope_malformed_cycle_dup_body_and_oob_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_f);

    // 1. Function-owned direct region cycle.
    let mut b_cyc = ModuleBuilder::new();
    let (r_loop, p_loop) =
        b_cyc.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let (_, th_o) = b_cyc.emit_theta(r_loop, r_loop, &[p_loop[0]], one_int, sp)?;
    b_cyc.set_region_results(r_loop, &[th_o[0]])?;
    let _ = b_cyc.add_function(interner.intern("self_reg_cyc"), r_loop, true, sp)?;
    assert!(matches!(
        alpha_hash_module(&b_cyc.finish(), &interner),
        Err(ZirError::RegionCycle { .. })
    ));

    // 2. Duplicate function body ownership hits region_digests cache and root dedup.
    let mut b_dup = ModuleBuilder::new();
    let (r_sh, p_sh) = b_dup.create_region(RegionKind::Function, &[ParamSpec::new(bool_f)])?;
    let (br_sh, _) = b_dup.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_one) = b_dup.emit_const(br_sh, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b_dup.set_region_results(br_sh, &[v_one])?;
    let (_, g_sh) = b_dup.emit_gamma(r_sh, p_sh[0], &[], &[br_sh], one_int, sp)?;
    b_dup.set_region_results(r_sh, &[g_sh[0]])?;
    let _ = b_dup.add_function(interner.intern("dup_a"), r_sh, true, sp)?;
    let _ = b_dup.add_function(interner.intern("dup_b"), r_sh, false, sp)?;
    let _ = alpha_hash_module(&b_dup.finish(), &interner)?;

    // 3. OOB input ValueId, OOB detached NodeId, OOB param, OOB child region, OOB keypath, OOB outputs.
    let mut b_oob = ModuleBuilder::new();
    let (_, r_oob, p_oob) = b_oob.begin_function(
        interner.intern("oob_in"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b_oob.emit_const(r_oob, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (n_add, v_sum) = b_oob.emit_prim(r_oob, PrimOp::Add, &[p_oob[0], c1], int_f.clone(), sp)?;
    b_oob.set_region_results(r_oob, &[v_sum])?;
    let mut m_oob = b_oob.finish();
    let bad_start = u32::try_from(m_oob.value_pool.len()).map_err(|_| "u32")?;
    m_oob.value_pool.push(ValueId(999));
    m_oob.nodes.get_mut(n_add).ok_or("n_add")?.inputs = IdSpan::new(bad_start, 1);
    assert!(matches!(
        alpha_hash_module(&m_oob, &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut b_det = ModuleBuilder::new();
    let (r_det, _) = b_det.create_region(RegionKind::Function, &[])?;
    let (n_cd, cd) = b_det.emit_const(r_det, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    b_det.set_region_results(r_det, &[cd])?;
    let m_det_base = b_det.finish();

    let mut m_det_node = m_det_base.clone();
    m_det_node
        .regions
        .get_mut(r_det)
        .ok_or("r_det")?
        .nodes
        .push(NodeId(999));
    assert!(matches!(
        alpha_hash_region(&m_det_node, r_det, &interner),
        Err(ZirError::NodeOutOfBounds { .. })
    ));

    let mut m_det_param = m_det_base.clone();
    m_det_param
        .regions
        .get_mut(r_det)
        .ok_or("r_det")?
        .params
        .push(ValueId(999));
    assert!(matches!(
        alpha_hash_region(&m_det_param, r_det, &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut m_out_span = m_det_base.clone();
    m_out_span.nodes.get_mut(n_cd).ok_or("n_cd")?.outputs = IdSpan::new(999, 1);
    assert!(matches!(
        alpha_hash_region(&m_out_span, r_det, &interner),
        Err(ZirError::PoolRangeOutOfBounds { .. })
    ));

    let mut m_out_val = m_det_base;
    let out_idx = u32::try_from(m_out_val.value_pool.len()).map_err(|_| "u32")?;
    m_out_val.value_pool.push(ValueId(999));
    m_out_val.nodes.get_mut(n_cd).ok_or("n_cd")?.outputs = IdSpan::new(out_idx, 1);
    assert!(matches!(
        alpha_hash_region(&m_out_val, r_det, &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    let mut b_co = ModuleBuilder::new();
    let (r_co, p_co) =
        b_co.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let _ = b_co.emit_theta(r_co, RegionId(999), &[p_co[0]], one_int, sp)?;
    assert!(matches!(
        alpha_hash_region(&b_co.finish(), r_co, &interner),
        Err(ZirError::RegionOutOfBounds {
            region: RegionId(999),
            ..
        })
    ));

    let mut b_ko = ModuleBuilder::new();
    let (r_ko, p_ko) =
        b_ko.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    b_ko.set_region_results(r_ko, &[p_ko[0]])?;
    let mut m_ko = b_ko.finish();
    m_ko.keypaths.push(ValueKeyPath::derived(
        p_ko[0],
        ValueId(999),
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    assert!(matches!(
        alpha_hash_region(&m_ko, r_ko, &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // 4. NodeOutput keypath inside Lambda referencing later sibling in parent region.
    let mut b_lkp = ModuleBuilder::new();
    let (_, r_p, _) = b_lkp.begin_function(interner.intern("lam_kp_fwd"), &[], true, sp)?;
    let (r_lam, _) = b_lkp.create_region(RegionKind::Lambda, &[])?;
    let (_, lam_val) = b_lkp.emit_lambda(r_p, r_lam, 0, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, v_later) = b_lkp.emit_const(r_p, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    let (_, v_in_lam) = b_lkp.emit_const(r_lam, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b_lkp.set_region_results(r_lam, &[v_in_lam])?;
    b_lkp.set_region_results(r_p, &[lam_val])?;
    b_lkp.attach_keypath(ValueKeyPath::derived(
        v_in_lam,
        v_later,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ))?;
    assert!(matches!(
        validate_module(&b_lkp.finish()),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    // 5. Self-recursive function with ScopeViolation exercises recursive error propagation.
    let mut b_re = ModuleBuilder::new();
    let (r_re, p_re) =
        b_re.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let fid_re = b_re.add_function(interner.intern("bad_rec"), r_re, true, sp)?;
    let _ = b_re.emit_apply(r_re, ApplyTarget::Direct(fid_re), &[p_re[0]], one_int, sp)?;
    b_re.set_region_results(r_re, &[ValueId(999)])?;
    assert!(matches!(
        alpha_hash_module(&b_re.finish(), &interner),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    Ok(())
}

//! Adversarial audit and coverage closure tests for `zed-zir` (Part D):
//! closes the final 7 production files (`type_test`, `port_ops`, `rc_plan`,
//! `keypath_hash`, `hash/scc/dead`, `rc_verify_ext`, `validate_ports/par_fork`)
//! to `>= 95.0%` unrounded Region/Function/Line coverage.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ForkMode, JoinMode, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, OriginDescriptor, ParForkEmitSpec, ParamSpec, PrimOp,
    RegionKind, TYPE_TEST_SPEC_MAGIC, TypeTestSpec, ValueId, ValueKeyPath, WorkQuantum, ZirError,
    ZirGraph, ZirNode, ZirOp, ZirRegion, ZirType, alpha_hash_module, decode_type_test_spec_value,
    plan_module_rc, type_test_spec_bytes, validate_module, verify_rc_balance,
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
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}

#[test]
fn type_test_spec_bytes_non_bytes_const_and_param_return_none() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("tt_none");
    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_unit()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(ef);
    let (_, c_unit) = b.emit_const(er, ConstVal::Unit, f_unit(), sp())?;
    let (_, c_bad_bytes) = b.emit_const(er, ConstVal::Bytes(vec![0u8; 4]), f_unit(), sp())?;
    let (_, p_unit) = b.emit_prim(er, PrimOp::Add, &[ep[1], ep[1]], f_unit(), sp())?;
    b.set_region_results(er, &[ep[0], c_unit, c_bad_bytes, p_unit])?;
    let m = b.finish();

    // Non-Unit type, RegionParam origin, non-Const node, non-Bytes Const, non-magic Bytes
    assert!(type_test_spec_bytes(&m, ep[1]).is_none());
    assert!(type_test_spec_bytes(&m, ep[0]).is_none());
    assert!(type_test_spec_bytes(&m, p_unit).is_none());
    assert!(type_test_spec_bytes(&m, c_unit).is_none());
    assert!(decode_type_test_spec_value(&m, c_bad_bytes).is_none());
    assert!(type_test_spec_bytes(&m, ValueId(999)).is_none());

    let mk_hdr = |count: u32| {
        let mut v = Vec::new();
        v.extend_from_slice(TYPE_TEST_SPEC_MAGIC);
        v.push(0); // negated = false
        v.extend_from_slice(&0u32.to_le_bytes()); // root = 0
        v.extend_from_slice(&count.to_le_bytes());
        v
    };

    // Inter (tag 13) with out-of-bounds child index -> hits read_child_list + tag 13 None
    let mut inter_bad = mk_hdr(1);
    inter_bad.push(13);
    inter_bad.extend_from_slice(&1u32.to_le_bytes());
    inter_bad.extend_from_slice(&99u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&inter_bad).is_none());

    // Record (tag 10) with out-of-bounds child index -> hits tag 10 read_child None
    let mut rec_bad = mk_hdr(1);
    rec_bad.push(10);
    rec_bad.push(0);
    rec_bad.extend_from_slice(&1u32.to_le_bytes());
    rec_bad.extend_from_slice(&0u32.to_le_bytes());
    rec_bad.extend_from_slice(&99u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&rec_bad).is_none());

    // Atom (tag 5) with invalid UTF-8 name -> hits decode_atom_name None
    let mut atom_bad = mk_hdr(1);
    atom_bad.push(5);
    atom_bad.extend_from_slice(&2u32.to_le_bytes());
    atom_bad.extend_from_slice(&[0xFF, 0xFE]);
    assert!(TypeTestSpec::decode(&atom_bad).is_none());
    Ok(())
}

#[test]
fn port_ops_atom_predicate_budget_exhausted_and_param_cond() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("deep_and");
    let a_sym = interner.intern("ok");
    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(ef);
    let (_, is_a) = b.emit_prim(er, PrimOp::AtomIs(a_sym), &[ep[1]], f_bool(), sp())?;
    // Deeply nested PrimOp::And chain (> 16 levels) to exhaust prove_atom_predicate_on budget!
    let mut cur = ep[0];
    for _ in 0..40 {
        let (_, nxt) = b.emit_prim(er, PrimOp::And, &[cur, is_a], f_bool(), sp())?;
        cur = nxt;
    }
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(b0, &[c0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(b1, &[c1])?;
    let (_, g) = b.emit_gamma(er, cur, &[], &[b0, b1], &[f_int()], sp())?;
    b.set_region_results(er, &[g[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(())
}

#[test]
fn rc_plan_legacy_select_arity_mismatch_rejected() {
    let mut interner = Interner::new();
    let g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: Vec::new(),
                },
                ZirNode {
                    op: ZirOp::ConstI64(2),
                    inputs: Vec::new(),
                },
                ZirNode {
                    op: ZirOp::Select,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        }],
    };
    assert!(matches!(
        g.to_module(&mut interner),
        Err(ZirError::ArityMismatch {
            expected: 3,
            got: 2,
            ..
        })
    ));
}

#[test]
fn keypath_hash_out_of_scope_dep_returns_scope_violation() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("kp_scope");
    let k_sym = interner.intern("k");
    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(ef);
    let f2_sym = interner.intern("kp_other");
    let (_, r2, p2) = b.begin_function(f2_sym, &[ParamSpec::new(f_int())], false, sp())?;
    b.set_region_results(r2, &[p2[0]])?;
    let (_, c1) = b.emit_const(er, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(er, &[c1])?;
    let mut m = b.finish();
    // Attach keypath on `c1` (NodeOutput in f1) referencing `p2[0]` (in f2, not in value_digests!)
    m.keypaths.push(ValueKeyPath {
        value: c1,
        source: Some(p2[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(k_sym)]),
        origin: OriginDescriptor::default(),
    });
    assert!(matches!(
        alpha_hash_module(&m, &interner),
        Err(ZirError::ScopeViolation { .. })
    ));
    // Also test RegionParam owner (use_node = None branch in lookup_dep_digest)
    m.keypaths[0].value = ep[0];
    assert!(matches!(
        alpha_hash_module(&m, &interner),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    Ok(())
}

#[test]
fn hash_scc_dead_par_fork_inside_mutual_scc() -> Res {
    let mut interner = Interner::new();
    let fa_sym = interner.intern("fa");
    let fb_sym = interner.intern("fb");
    let mut b = ModuleBuilder::new();
    let (fa, ra, pa) = b.begin_function(fa_sym, &[ParamSpec::new(f_int())], true, sp())?;
    let (fb, rb, pb) = b.begin_function(fb_sym, &[ParamSpec::new(f_int())], false, sp())?;
    b.set_entry(fa);

    // fa calls fb inside a ParFork branch -> exercises ChildRole::ParFork in hash/scc/dead.rs!
    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c_fb) = b.emit_apply(pf0, ApplyTarget::Direct(fb), &[pa[0]], &[f_int()], sp())?;
    b.set_region_results(pf0, &[c_fb[0]])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c1) = b.emit_const(pf1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(pf1, &[c1])?;
    let pf_brs = [pf0, pf1];
    let pf_facts = [f_int(), f_int()];
    let _ = b.emit_par_fork(
        ra,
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
    let (_, live_fb) = b.emit_apply(ra, ApplyTarget::Direct(fb), &[pa[0]], &[f_int()], sp())?;
    b.set_region_results(ra, &[live_fb[0]])?;

    // fb calls fa -> forms a 2-function mutual SCC!
    let (_, c_fa) = b.emit_apply(rb, ApplyTarget::Direct(fa), &[pb[0]], &[f_int()], sp())?;
    b.set_region_results(rb, &[c_fa[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    let _ = alpha_hash_module(&m, &interner)?;
    Ok(())
}

#[test]
fn rc_verify_ext_value_used_after_node_and_load_param() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("rc_ext");
    let cal_sym = interner.intern("cal");
    let mut arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    arr_f.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (cf, cr, cp) = b.begin_function(cal_sym, &[ParamSpec::new(arr_f.clone())], false, sp())?;
    b.set_region_results(cr, &[cp[0]])?;

    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(arr_f.clone())], true, sp())?;
    b.set_entry(ef);
    let (_, c1) = b.emit_apply(
        er,
        ApplyTarget::Direct(cf),
        &[ep[0]],
        &[arr_f.clone()],
        sp(),
    )?;
    // Later LoadParam referencing ep[0] -> hits value_used_after_node_in_region LoadParam closure!
    let (_, lp0) = b.emit_load_param(er, 0, arr_f.clone(), sp())?;
    let (_, tup) = b.emit_prim(
        er,
        PrimOp::TupleMake,
        &[c1[0], lp0],
        EdgeFact::unknown(),
        sp(),
    )?;
    b.set_region_results(er, &[tup])?;

    let m = b.finish();
    validate_module(&m)?;
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    Ok(())
}

#[test]
fn validate_ports_par_fork_spec_select_poly_cond_violation() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("spec_poly");
    let f_poly = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_poly.clone())], true, sp())?;
    b.set_entry(ef);

    // cond_br returns PolyState -> hits validate_ports/par_fork.rs:174 (MSG_BAD_OUT)!
    let (cond_br, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(cond_br, &[ep[0]])?;
    let (arm0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c0) = b.emit_const(arm0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(arm0, &[c0])?;
    let (arm1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c1) = b.emit_const(arm1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(arm1, &[c1])?;
    let brs = [cond_br, arm0, arm1];
    let out_facts = [f_int()];
    let (_, pf_o) = b.emit_par_fork(
        er,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b11,
            guard: None,
            forwarded_inputs: &[],
            branches: &brs,
            branch_quanta: vec![
                WorkQuantum::default(),
                WorkQuantum::default(),
                WorkQuantum::default(),
            ],
            out_facts: &out_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    b.set_region_results(er, &[pf_o[0]])?;
    let m = b.finish();
    assert!(validate_module(&m).is_err());
    Ok(())
}

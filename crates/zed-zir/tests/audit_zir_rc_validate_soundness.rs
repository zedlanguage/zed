//! Adversarial soundness, panic-freedom, and coverage-closure regressions for
//! `zed-zir` Slice A: Perceus RC (`rc_*`), structural & port validation
//! (`validate*`), tree-shaking (`tree_shake*`), layout algebra (`layout*`),
//! and α-invariant structural hashing (`hash*`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::layout::{
    LayoutDim, LayoutError, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout, eval_layout_offset,
};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, NodeId,
    NodeKind, ParamSpec, PortOp, PrimOp, RcOp, RcPlanError, RegionId, RegionKind, TreeShakeRoots,
    ValueId, ZirError, ZirModule, ZirType, alpha_hash_module, plan_module_rc, tree_shake_module,
    tree_shake_with_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_str_gamma_module(interner: &mut Interner) -> Result<ZirModule, ZirError> {
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b.begin_function(
        interner.intern("gamma_rc"),
        &[ParamSpec::new(bool_f), ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (r_then, pt) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
    let (_, c_sfx) = b.emit_const(r_then, ConstVal::Str("_ok".to_string()), str_f.clone(), syn)?;
    let (_, cat) = b.emit_prim(
        r_then,
        PrimOp::SeqConcat,
        &[pt[0], c_sfx],
        str_f.clone(),
        syn,
    )?;
    b.set_region_results(r_then, &[cat])?;

    let (r_else, _pe) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
    let (_, c_alt) = b.emit_const(r_else, ConstVal::Str("alt".to_string()), str_f.clone(), syn)?;
    b.set_region_results(r_else, &[c_alt])?;

    let (_, outs) = b.emit_gamma(root, ps[0], &[ps[1]], &[r_then, r_else], &[str_f], syn)?;
    b.set_region_results(root, &[outs[0]])?;
    Ok(b.finish())
}

#[test]
fn t01_swizzle_spec_basis_masks_shift_overflow_hardened() -> TestRes {
    // Directly constructed invalid SwizzleSpec values must never panic on shift overflow.
    let bad_base = SwizzleSpec {
        bits: 2,
        base: 64,
        shift: 2,
        width_bits: 64,
    };
    let m1 = bad_base.basis_masks();
    assert_eq!(m1.len(), 64);

    let bad_width = SwizzleSpec {
        bits: 3,
        base: 0,
        shift: 3,
        width_bits: 200,
    };
    let m2 = bad_width.basis_masks();
    assert_eq!(m2.len(), 64);

    let bad_shift = SwizzleSpec {
        bits: 2,
        base: 0,
        shift: 99,
        width_bits: 8,
    };
    let m3 = bad_shift.basis_masks();
    assert_eq!(m3.len(), 8);

    // Constructors and validators still fail closed on all invalid specs.
    assert!(matches!(
        SwizzleSpec::new(2, 64, 2, 64),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        SwizzleSpec::new(3, 0, 3, 65),
        Err(LayoutError::InvalidSwizzle { .. })
    ));
    assert!(matches!(
        LayoutSwizzle::from_spec(bad_base),
        Err(LayoutError::InvalidSwizzle { .. })
    ));

    // Valid swizzle remains exact and bijective.
    let ok = LayoutSwizzle::from_spec(SwizzleSpec::new(3, 0, 3, 8)?)?;
    ok.validate()?;
    for x in 0u64..256 {
        assert_eq!(ok.apply_inverse(ok.apply(x)), x);
    }
    Ok(())
}

#[test]
fn t02_rc_gamma_conservation_and_tampered_fault_detection() -> TestRes {
    let mut interner = Interner::new();
    let module = build_str_gamma_module(&mut interner)?;
    validate_module(&module)?;
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;

    // Fault 1: Inject duplicate drop on an owned value -> verifier rejects double-drop/use-after-drop.
    let mut bad_double_drop = plan.clone();
    let root_rid = module.funcs.get(FuncId(0)).ok_or("missing func 0")?.body;
    let first_nid = *module
        .regions
        .get(root_rid)
        .ok_or("missing root")?
        .nodes
        .first()
        .ok_or("missing node")?;
    let param_str = module.regions.get(root_rid).ok_or("missing root")?.params[1];
    if let Some(nops) = bad_double_drop.node_ops.get_mut(first_nid) {
        nops.pre.push(RcOp::Drop(param_str));
        nops.pre.push(RcOp::Drop(param_str));
    }
    assert!(verify_rc_balance(&module, &bad_double_drop).is_err());

    // Fault 2: Inject unmatched Dup at region exit -> verifier rejects leak.
    let mut bad_leak = plan;
    if let Some(rplan) = bad_leak.regions.get_mut(root_rid) {
        rplan.exit_ops.push(RcOp::Dup(param_str));
    }
    assert!(matches!(
        verify_rc_balance(&module, &bad_leak),
        Err(RcPlanError::LeakedValue { .. } | RcPlanError::UseAfterDrop { .. })
    ));
    Ok(())
}

#[test]
fn t03_rc_theta_and_else_handle_load_param_conservation() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let atom_sym = interner.intern("err_tag");
    let union_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Str,
        ZirType::Atom(Some(atom_sym)),
    ]));

    // Build an ElseHandle whose body uses LoadParam on the forwarded heap-RC parameter.
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b.begin_function(
        interner.intern("else_load_param"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (r_body, _bp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, loaded) = b.emit_load_param(r_body, 0, str_f.clone(), syn)?;
    let (_, c_sfx) = b.emit_const(r_body, ConstVal::Str("!".to_string()), str_f.clone(), syn)?;
    let (_, joined) = b.emit_prim(r_body, PrimOp::SeqConcat, &[loaded, c_sfx], union_f, syn)?;
    b.set_region_results(r_body, &[joined])?;

    let (r_arm, hp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(atom_sym)))),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    b.set_region_results(r_arm, &[hp[1]])?;

    let (_, eh_outs) = b.emit_else_handle(
        root,
        r_body,
        &[ElseArm {
            atom: atom_sym,
            handler: r_arm,
        }],
        None,
        &[ps[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    // Chain into a Theta loop carrying the heap-RC string.
    let (r_theta, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(str_f.clone())])?;
    let (_, c_false) = b.emit_const(r_theta, ConstVal::Bool(false), bool_f, syn)?;
    let (_, c_step) = b.emit_const(r_theta, ConstVal::Str(".".to_string()), str_f.clone(), syn)?;
    let (_, next_s) = b.emit_prim(
        r_theta,
        PrimOp::SeqConcat,
        &[tp[0], c_step],
        str_f.clone(),
        syn,
    )?;
    b.set_region_results(r_theta, &[c_false, next_s])?;

    let (_, th_outs) = b.emit_theta(root, r_theta, &[eh_outs[0]], &[str_f], syn)?;
    b.set_region_results(root, &[th_outs[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;
    Ok(())
}

#[test]
fn t04_validate_malformed_zir_panic_free_and_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    // 1. OOB entry FuncId
    let mut m = ZirModule::new();
    m.entry = Some(FuncId(99));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::FuncOutOfBounds { .. })
    ));

    // 2. Mismatched edge_facts / node_spans table lengths
    let mut m = build_str_gamma_module(&mut interner)?;
    m.edge_facts.pop();
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::EdgeFactTableMismatch { .. })
    ));
    let mut m = build_str_gamma_module(&mut interner)?;
    m.node_spans.pop();
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::NodeSpanTableMismatch { .. })
    ));

    // 3. OOB ConstId, NodeId, RegionId, ValueId in region/node
    let mut m = build_str_gamma_module(&mut interner)?;
    if let Some(n) = m.nodes.get_mut(NodeId(0)) {
        n.kind = NodeKind::Const(ConstId(777));
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ConstOutOfBounds { .. })
    ));

    let mut m = build_str_gamma_module(&mut interner)?;
    if let Some(r) = m.regions.get_mut(RegionId(0)) {
        r.nodes.push(NodeId(999));
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::NodeOutOfBounds { .. })
    ));

    let mut m = build_str_gamma_module(&mut interner)?;
    if let Some(r) = m.regions.get_mut(RegionId(0)) {
        r.results.push(ValueId(999));
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // 4. OOB value_pool span
    let mut m = build_str_gamma_module(&mut interner)?;
    if let Some(n) = m.nodes.get_mut(NodeId(0)) {
        n.inputs = IdSpan::new(u32::MAX - 2, 10);
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::PoolRangeOutOfBounds { .. })
    ));

    // 5. Boundary ValueRepr mismatch: UnboxedScalar (Bool) passed to HeapRc (Str) param
    let mut b = ModuleBuilder::new();
    let (f_callee, r_callee, cp) = b.begin_function(
        interner.intern("takes_str"),
        &[ParamSpec::new(str_f.clone())],
        false,
        syn,
    )?;
    b.set_region_results(r_callee, &[cp[0]])?;
    let (_, r_main, _) = b.begin_function(interner.intern("main_bad_repr"), &[], true, syn)?;
    let (_, c_bool) = b.emit_const(r_main, ConstVal::Bool(true), bool_f, syn)?;
    let (_, outs) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_callee),
        &[c_bool],
        &[str_f],
        syn,
    )?;
    b.set_region_results(r_main, &[outs[0]])?;
    let bad_repr = b.finish();
    assert!(matches!(
        validate_module(&bad_repr),
        Err(ZirError::BoundaryReprMismatch { .. })
    ));

    // 6. Linear port state fork violation (same State token consumed twice)
    let port_sym = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(port_sym));
    let mut b = ModuleBuilder::new();
    let (_, r_port, pp) = b.begin_function(
        interner.intern("port_fork_err"),
        &[ParamSpec::new(st_f.clone())],
        true,
        syn,
    )?;
    let (_, c1) = b.emit_const(
        r_port,
        ConstVal::Int(Int::from(1i64)),
        EdgeFact::typed(ZirType::Int),
        syn,
    )?;
    let (_, s1) = b.emit_port_call(
        r_port,
        port_sym,
        PortOp::Push,
        &[pp[0], c1],
        std::slice::from_ref(&st_f),
        syn,
    )?;
    let (_, _s2) = b.emit_port_call(r_port, port_sym, PortOp::Push, &[pp[0], c1], &[st_f], syn)?;
    b.set_region_results(r_port, &[s1[0]])?;
    let bad_port = b.finish();
    assert!(matches!(
        validate_module(&bad_port),
        Err(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}

#[test]
fn t05_tree_shake_reachability_and_alpha_hash_invariance() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // Module with: entry -> live_leaf, plus unreachable dead_fn.
    let mut b = ModuleBuilder::new();
    let (f_dead, r_dead, _) = b.begin_function(interner.intern("dead"), &[], false, syn)?;
    let (_, c_dead) = b.emit_const(r_dead, ConstVal::Int(Int::from(999i64)), int_f.clone(), syn)?;
    b.set_region_results(r_dead, &[c_dead])?;

    let (f_leaf, r_leaf, lp) = b.begin_function(
        interner.intern("leaf"),
        &[ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    let (_, c_one) = b.emit_const(r_leaf, ConstVal::Int(Int::from(1i64)), int_f.clone(), syn)?;
    let (_, add) = b.emit_prim(r_leaf, PrimOp::Add, &[lp[0], c_one], int_f.clone(), syn)?;
    b.set_region_results(r_leaf, &[add])?;

    let (f_entry, r_entry, ep) = b.begin_function(
        interner.intern("entry"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    let (_, call_outs) = b.emit_apply(
        r_entry,
        ApplyTarget::Direct(f_leaf),
        &[ep[0]],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r_entry, &[call_outs[0]])?;
    b.set_entry(f_entry);
    let full = b.finish();
    validate_module(&full)?;

    let (shaken, rc_plan, stats) = tree_shake_with_rc(&full, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    verify_rc_balance(&shaken, &rc_plan)?;
    assert_eq!(stats.funcs_before, 3);
    assert_eq!(stats.funcs_after, 2);
    assert_eq!(stats.funcs_removed, 1);
    assert!(!stats.is_reachable(f_dead));
    assert!(stats.is_reachable(f_leaf));
    assert!(stats.is_reachable(f_entry));

    // α-invariance: building the exact same two live functions in reversed FuncId order
    // with renamed binders must yield the identical α-hash digest.
    let mut b2 = ModuleBuilder::new();
    let int_f2 = EdgeFact::typed(ZirType::Int);
    let (g_entry, gr_entry, gep) = b2.begin_function(
        interner.intern("renamed_entry"),
        &[ParamSpec::new(int_f2.clone())],
        true,
        syn,
    )?;
    let (g_leaf, gr_leaf, glp) = b2.begin_function(
        interner.intern("renamed_leaf"),
        &[ParamSpec::new(int_f2.clone())],
        false,
        syn,
    )?;
    let (_, gc_one) =
        b2.emit_const(gr_leaf, ConstVal::Int(Int::from(1i64)), int_f2.clone(), syn)?;
    let (_, gadd) = b2.emit_prim(gr_leaf, PrimOp::Add, &[glp[0], gc_one], int_f2.clone(), syn)?;
    b2.set_region_results(gr_leaf, &[gadd])?;
    let (_, gouts) = b2.emit_apply(
        gr_entry,
        ApplyTarget::Direct(g_leaf),
        &[gep[0]],
        &[int_f2],
        syn,
    )?;
    b2.set_region_results(gr_entry, &[gouts[0]])?;
    b2.set_entry(g_entry);
    let permuted = b2.finish();
    validate_module(&permuted)?;

    assert_eq!(
        alpha_hash_module(&shaken, &interner)?,
        alpha_hash_module(&permuted, &interner)?
    );

    // Explicit OOB root must fail closed.
    assert!(matches!(
        tree_shake_module(&full, &TreeShakeRoots::explicit(vec![FuncId(42)])),
        Err(ZirError::FuncOutOfBounds { .. })
    ));
    Ok(())
}

#[test]
fn t06_deep_iterative_chain_and_large_layout_arithmetic() -> TestRes {
    // 2,000-node sequential chain validates, plans RC, and verifies iteratively without stack overflow.
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b.begin_function(
        interner.intern("deep_chain"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (_, c_dot) = b.emit_const(root, ConstVal::Str(".".to_string()), str_f.clone(), syn)?;
    let mut cur = ps[0];
    for _ in 0..2_000 {
        let (_, nxt) = b.emit_prim(root, PrimOp::SeqConcat, &[cur, c_dot], str_f.clone(), syn)?;
        cur = nxt;
    }
    b.set_region_results(root, &[cur])?;
    let module = b.finish();
    validate_module(&module)?;
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;

    // Huge 128-bit static layout dimensions use arbitrary-precision Int without overflow.
    let big = LayoutDim::Static(Int::from(1u64 << 40));
    let lay = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(big.clone(), LayoutDim::one()),
        LayoutMode::leaf(big.clone(), big),
    ]));
    lay.validate()?;
    let env = FastHashMap::default();
    let off = eval_layout_offset(&lay, &[Int::from(5u64), Int::from(3u64)], &env)?;
    assert_eq!(off, Int::from(3u64 * (1u64 << 40) + 5u64));
    Ok(())
}

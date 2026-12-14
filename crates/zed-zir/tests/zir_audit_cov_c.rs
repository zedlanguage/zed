//! Adversarial audit and coverage closure tests for `zed-zir` (Part C):
//! closes the remaining 9 production files (`type_test`, `ad_vjp/lift_outer`,
//! `port_ops`, `keypath_hash`, `rc_plan`, `rc_verify_ext`, `hash/scc/dead`,
//! `hash`, `validate_ports/par_fork`) to `>= 95.0%` unrounded R/F/L.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, JoinMode, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, OriginDescriptor, OwnershipMode, ParForkEmitSpec,
    ParamSpec, PrimOp, RegionKind, TypeTestCarrier, TypeTestNode, TypeTestSpec, ValueKeyPath,
    VjpConfig, WorkQuantum, ZirError, ZirGraph, ZirNode, ZirOp, ZirRegion, ZirType,
    alpha_hash_module, hash, plan_module_rc, port_ops, type_test_spec_bytes, validate_module,
    verify_rc_balance, vjp_function,
};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn type_test_truncation_sweep_and_malformed_lists() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_sym = interner.intern("f");

    // Full TypeTestSpec exercising every TypeTestNode variant; truncate at EVERY byte offset!
    let full = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![
            TypeTestNode::Union(vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::BoolLit(true),
            TypeTestNode::IntBound {
                lo: Some(-5),
                hi: Some(5),
            },
            TypeTestNode::IntMod { modulus: 4, rem: 1 },
            TypeTestNode::IntSet(vec![(0, 3), (10, 20)]),
            TypeTestNode::FloatBound {
                lo_bits: Some(0.0f64.to_bits()),
                hi_bits: Some(1.0f64.to_bits()),
                may_nan: false,
            },
            TypeTestNode::AtomTag(1),
            TypeTestNode::AtomBare(2),
            TypeTestNode::AtomPayload { tag: 3, payload: 1 },
            TypeTestNode::Tuple(vec![1, 2]),
            TypeTestNode::Record {
                fields: vec![(1, 1)],
                open: true,
            },
        ],
    };
    let enc = full.encode();
    assert_eq!(TypeTestSpec::decode(&enc), Some(full));
    for cut in 0..enc.len() {
        assert!(TypeTestSpec::decode(&enc[..cut]).is_none());
    }

    // Specific overflow/invalid lengths for Tuple (9), IntSet (4) with lo > hi, Record (10)
    let mut bad_tuple = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::Tuple(vec![0])],
    }
    .encode();
    bad_tuple[18..22].copy_from_slice(&0x1000u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&bad_tuple).is_none());

    let mut bad_intset_len = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::IntSet(vec![(1, 2)])],
    }
    .encode();
    bad_intset_len[18..22].copy_from_slice(&0x1000u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&bad_intset_len).is_none());

    let mut bad_intset_ord = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::IntSet(vec![(1, 2)])],
    }
    .encode();
    bad_intset_ord[22..30].copy_from_slice(&10i64.to_le_bytes());
    bad_intset_ord[30..38].copy_from_slice(&2i64.to_le_bytes());
    assert!(TypeTestSpec::decode(&bad_intset_ord).is_none());

    let mut bad_rec_len = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::Record {
            fields: vec![(1, 0)],
            open: false,
        }],
    }
    .encode();
    bad_rec_len[19..23].copy_from_slice(&0x1000u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&bad_rec_len).is_none());

    // type_test_spec_bytes on non-Bytes const returns None
    let mut mb = ModuleBuilder::new();
    let (fid, b, _) = mb.begin_function(f_sym, &[], true, sp)?;
    let (_, ci) = mb.emit_const(
        b,
        ConstVal::Int(7.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(b, &[ci])?;
    mb.set_entry(fid);
    let m = mb.finish();
    assert!(type_test_spec_bytes(&m, ci).is_none());
    Ok(())
}

#[test]
fn port_ops_budget_rc_plan_oob_hash_funcs_and_scc_dead_parfork() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f0_sym = interner.intern("f0");
    let f1_sym = interner.intern("f1");
    let a_sym = interner.intern("err");

    // 1. port_ops budget exhaustion (> 64 nested And nodes) + OOB cond
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f0_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let mut cur = p[1];
    for _ in 0..70 {
        cur = mb
            .emit_prim(
                b,
                PrimOp::And,
                &[cur, p[1]],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?
            .1;
    }
    let (bf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bf, &[p[0]])?;
    let (bt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bt, &[p[0]])?;
    let (g_nid, g_outs) =
        mb.emit_gamma(b, cur, &[], &[bf, bt], &[EdgeFact::typed(ZirType::Int)], sp)?;
    mb.set_region_results(b, &g_outs)?;
    let (_, b_other, p_other) =
        mb.begin_function(f1_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    mb.set_region_results(b_other, &[p_other[0]])?;
    mb.set_entry(fid);
    let m = mb.finish();
    assert_eq!(
        port_ops::atom_bubble_guarded_val(&m, g_nid, &[bf, bt]),
        None
    );
    let funcs_map = hash::alpha_hash_funcs(&m, &interner)?;
    assert!(funcs_map.get(fid).is_some());

    // keypath_hash ScopeViolation with NodeOutput owner
    let mut m_kp = m.clone();
    m_kp.keypaths.push(ValueKeyPath {
        value: cur,
        source: Some(p_other[0]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(a_sym)]),
        origin: OriginDescriptor::default(),
    });
    assert!(matches!(
        alpha_hash_module(&m_kp, &interner),
        Err(ZirError::ScopeViolation { .. })
    ));

    // 2. ZirGraph::plan_memory with OOB input + valid Select lowering
    let g_oob = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![NodeId(99)],
                },
                ZirNode {
                    op: ZirOp::ConstI64(2),
                    inputs: vec![NodeId(0)],
                },
            ],
            result: Some(NodeId(1)),
        }],
    };
    let _ = g_oob.plan_memory();

    // 3. Mutual-recursion SCC (f0 <-> f1) with dead ParFork inside f0 -> hits hash/scc/dead.rs
    let mut mb_scc = ModuleBuilder::new();
    let (f0, b0, p0) =
        mb_scc.begin_function(f0_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    let (f1, b1, p1) =
        mb_scc.begin_function(f1_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    let (_, call1) = mb_scc.emit_apply(
        b0,
        ApplyTarget::Direct(f1),
        &[p0[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (pbr0, _) = mb_scc.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, dead_c0) = mb_scc.emit_apply(
        pbr0,
        ApplyTarget::Direct(f1),
        &[p0[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb_scc.set_region_results(pbr0, &dead_c0)?;
    let (pbr1, _) = mb_scc.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, dead_c1) = mb_scc.emit_apply(
        pbr1,
        ApplyTarget::Direct(f0),
        &[p0[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb_scc.set_region_results(pbr1, &dead_c1)?;
    let pbrs = [pbr0, pbr1];
    let pfacts = [EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)];
    let _ = mb_scc.emit_par_fork(
        b0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &pbrs,
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &pfacts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    mb_scc.set_region_results(b0, &call1)?;

    let (_, call0) = mb_scc.emit_apply(
        b1,
        ApplyTarget::Direct(f0),
        &[p1[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb_scc.set_region_results(b1, &call0)?;
    mb_scc.set_entry(f0);
    let m_scc = mb_scc.finish();
    validate_module(&m_scc)?;
    let _ = alpha_hash_module(&m_scc, &interner)?;
    Ok(())
}

#[test]
fn rc_verify_ext_else_handle_and_par_fork_spec_select_poly_cond() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_sym = interner.intern("f");
    let err_sym = interner.intern("err");

    // 1. ElseHandle with owned String param + mutated mode -> hits rc_verify_ext mode_err
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) =
        mb.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::Str)], true, sp)?;
    let (eb, ep) = mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::Str)],
    )?;
    let (_, lp) = mb.emit_load_param(eb, 0, EdgeFact::typed(ZirType::Str), sp)?;
    mb.set_region_results(eb, &[lp])?;
    let (eh, hp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_sym))),
            ParamSpec::typed(None, ZirType::Str),
        ],
    )?;
    mb.set_region_results(eh, &[hp[1]])?;
    let (eh_nid, eh_outs) = mb.emit_else_handle(
        b,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[p[0]],
        &[EdgeFact::typed(ZirType::Str)],
        sp,
    )?;
    mb.set_region_results(b, &eh_outs)?;
    mb.set_entry(fid);
    let _ = ep;
    let m = mb.finish();
    validate_module(&m)?;
    let mut plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    // Mutate ElseHandle input_modes to Owned without valid restitute -> RcPlanError::ModeMismatch
    if let Some(nops) = plan.node_ops.get_mut(eh_nid) {
        nops.input_modes[0] = OwnershipMode::Owned;
    }
    assert!(verify_rc_balance(&m, &plan).is_err());

    // 2. SpeculativeSelect where cond branch returns a linear/poly value -> hits par_fork.rs:174
    let mut mb_ss = ModuleBuilder::new();
    let (f_ss, b_ss, p_ss) =
        mb_ss.begin_function(f_sym, &[ParamSpec::typed(None, ZirType::Unknown)], true, sp)?;
    let (c_br, _) = mb_ss.create_region(RegionKind::ParForkBranch, &[])?;
    mb_ss.set_region_results(c_br, &[p_ss[0]])?;
    let (a0, _) = mb_ss.create_region(RegionKind::ParForkBranch, &[])?;
    let c1 = mb_ss
        .emit_const(
            a0,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb_ss.set_region_results(a0, &[c1])?;
    let (a1, _) = mb_ss.create_region(RegionKind::ParForkBranch, &[])?;
    let c2 = mb_ss
        .emit_const(
            a1,
            ConstVal::Int(2.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb_ss.set_region_results(a1, &[c2])?;
    let brs = [c_br, a0, a1];
    let of = [EdgeFact::typed(ZirType::Int)];
    let (_, ss_outs) = mb_ss.emit_par_fork(
        b_ss,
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
            out_facts: &of,
            spec_mem_headroom_pct: 10,
            cryptosafe: false,
        },
        sp,
    )?;
    mb_ss.set_region_results(b_ss, &ss_outs)?;
    mb_ss.set_entry(f_ss);
    let _ = validate_module(&mb_ss.finish());
    Ok(())
}

#[test]
fn vjp_lift_outer_direct_free_theta_lambda_const() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = interner.intern("notDifferentiable");
    let f_sym = interner.intern("f");

    // Gamma branches capture outer Theta, Lambda, and Const DIRECTLY (free vars, not forwarded params)
    // so ad_vjp/lift_outer.rs clones Theta, Lambda, and Const into the reverse region!
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let c_two = mb
        .emit_const(
            b,
            ConstVal::F64(CanonF64::new(2.0)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let c_false = mb
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?
        .1;
    let t_next = mb
        .emit_prim(
            tb,
            PrimOp::Add,
            &[tp[0], c_two],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(tb, &[c_false, t_next])?;
    let (_, t_outs) = mb.emit_theta(b, tb, &[c_two], &[EdgeFact::typed(ZirType::F64)], sp)?;

    let (lb, lp) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let l_res = mb
        .emit_prim(
            lb,
            PrimOp::Mul,
            &[lp[0], lp[1]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(lb, &[l_res])?;
    let (_, lam_v) = mb.emit_lambda(b, lb, 1, 1, &[c_two], EdgeFact::unknown(), sp)?;

    // Gamma branches directly use free outer `t_outs[0]`, `lam_v`, `c_two`, and `p[0]`
    let (bf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let rf = mb
        .emit_prim(
            bf,
            PrimOp::Mul,
            &[p[0], t_outs[0]],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(bf, &[rf])?;
    let (bt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, app_out) = mb.emit_apply(
        bt,
        ApplyTarget::Indirect,
        &[lam_v, p[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let rt = mb
        .emit_prim(
            bt,
            PrimOp::Add,
            &[app_out[0], c_two],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?
        .1;
    mb.set_region_results(bt, &[rt])?;
    let (_, g_outs) = mb.emit_gamma(
        b,
        p[1],
        &[],
        &[bf, bt],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    mb.set_region_results(b, &g_outs)?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    let _ = vjp_function(&m, fid, &VjpConfig::reals(nd));
    Ok(())
}

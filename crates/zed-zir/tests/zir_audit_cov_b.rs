//! Adversarial audit and coverage closure tests for `zed-zir` (Part B):
//! `niche`, `interval_set` / `interval_set_ops`, `port_ops`, `type_test`,
//! `rc_plan`, `keypath_hash`, `hash/scc/dead`, and `validate_ports/par_fork`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    CanonicalNicheContext, ConstVal, EdgeFact, ForkMode, IntervalLoweringPlan, JoinMode, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, NodeId, OriginDescriptor, ParForkEmitSpec, ParamSpec,
    PrimOp, RegionKind, TestIntervalSetSpec, TypeTestCarrier, TypeTestSpec, ValueId, ValueKeyPath,
    WorkQuantum, ZirError, ZirGraph, ZirInterval, ZirNode, ZirOp, ZirRegion, ZirType,
    alpha_hash_module, classify_canonical_niche, is_interval_set_make_value, port_ops,
    type_test_spec_bytes, validate_module, zir_intervals_union,
};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn niche_and_interval_set_edge_cases() {
    let ctx = CanonicalNicheContext::default();

    // 1. Direct ZirType::Atom(_) in classify_non_union
    let mut wrap_ctx = ctx;
    wrap_ctx.sole_singleton_wrapper = true;
    let plan_atom = classify_canonical_niche(&ZirType::Atom(Some(SymId(1))), None, wrap_ctx);
    assert_eq!(plan_atom.register_bytes, 8);

    // 2. flatten_union_spilled: > 32 arms with duplicates -> Inline
    let dup_arms: Vec<ZirType> = (0..35)
        .map(|i| ZirType::Atom(Some(SymId(i % 3))))
        .chain(std::iter::once(ZirType::Str))
        .collect();
    let plan_dup = classify_canonical_niche(&ZirType::Union(dup_arms), None, ctx);
    assert_eq!(plan_dup.inline_atom_len, 3);

    // 3. flatten_union_spilled: > 32 arms with Atom(None) -> None (STANDARD_WORD_PLAN)
    let mut bad_arms: Vec<ZirType> = (0..34).map(|i| ZirType::Atom(Some(SymId(i)))).collect();
    bad_arms.push(ZirType::Atom(None));
    let plan_bad = classify_canonical_niche(&ZirType::Union(bad_arms), None, ctx);
    assert!(!plan_bad.tag_bits_eliminated);

    // 4. flatten_union_spilled: > 32 arms with two non-atom payloads -> None
    let mut two_pay: Vec<ZirType> = (0..34).map(|i| ZirType::Atom(Some(SymId(i)))).collect();
    two_pay.push(ZirType::Bool);
    two_pay.push(ZirType::Int);
    let plan_two = classify_canonical_niche(&ZirType::Union(two_pay), None, ctx);
    assert!(!plan_two.tag_bits_eliminated);

    // 5. flatten_union_spilled: > 32 nested Union arms with 1 payload and 0 atoms
    let nested_empty: Vec<ZirType> = (0..34)
        .map(|_| ZirType::Union(vec![]))
        .chain(std::iter::once(ZirType::Bool))
        .collect();
    let plan_zero_atoms = classify_canonical_niche(&ZirType::Union(nested_empty), None, ctx);
    assert_eq!(plan_zero_atoms.register_bytes, 8);

    // 6. Nested Union spilling past MAX_INLINE_NICHE_ATOMS during inline walk
    let inner = ZirType::Union((0..36).map(|i| ZirType::Atom(Some(SymId(i)))).collect());
    let plan_spill = classify_canonical_niche(&ZirType::Union(vec![inner]), None, ctx);
    assert_eq!(plan_spill.register_bytes, 8);

    // 7. ZirInterval::new + with_negated + DensePrefixSplit with prefix_span <= 64
    assert!(ZirInterval::new(5, 10).is_some());
    assert!(ZirInterval::new(10, 5).is_none());
    let ivs = vec![
        ZirInterval::singleton(0),
        ZirInterval::singleton(2),
        ZirInterval::singleton(4),
        ZirInterval::singleton(6),
        ZirInterval::singleton(8),
        ZirInterval::singleton(10),
        ZirInterval::singleton(1_000_000),
    ];
    let spec = TestIntervalSetSpec::new(ivs, false).with_negated(true);
    assert!(spec.negated);
    let plan = spec.classify_strategy();
    assert!(matches!(
        plan,
        IntervalLoweringPlan::DensePrefixSplit { .. }
    ));

    // 8. zir_intervals_union covering (Some, None), (None, Some), overlapping tail
    let u = zir_intervals_union(
        &[ZirInterval::singleton(10), ZirInterval::singleton(20)],
        &[ZirInterval::singleton(1), ZirInterval::singleton(11)],
    );
    assert_eq!(
        u,
        vec![
            ZirInterval::singleton(1),
            ZirInterval { lo: 10, hi: 11 },
            ZirInterval::singleton(20),
        ]
    );
}

#[test]
fn port_ops_type_test_rc_plan_and_keypath_hash_errors() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_sym = interner.intern("f");
    let a_sym = interner.intern("err");

    // 1. port_ops::atom_bubble_guarded_val with And / Or / param
    let mut mb = ModuleBuilder::new();
    let (fid, b, p) = mb.begin_function(
        f_sym,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let (_, is_a) = mb.emit_prim(
        b,
        PrimOp::AtomIs(a_sym),
        &[p[0]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, and_v) = mb.emit_prim(
        b,
        PrimOp::And,
        &[p[1], is_a],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, or_v) = mb.emit_prim(
        b,
        PrimOp::Or,
        &[is_a, is_a],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (bf, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bf, &[p[0]])?;
    let (bt, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bt, &[p[0]])?;
    let (g_and, g_and_o) = mb.emit_gamma(
        b,
        and_v,
        &[],
        &[bf, bt],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (bf2, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bf2, &[p[0]])?;
    let (bt2, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bt2, &[p[0]])?;
    let (g_or, _) = mb.emit_gamma(
        b,
        or_v,
        &[],
        &[bf2, bt2],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (bf3, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bf3, &[p[0]])?;
    let (bt3, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(bt3, &[p[0]])?;
    let (g_param, _) = mb.emit_gamma(
        b,
        p[1],
        &[],
        &[bf3, bt3],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mb.set_region_results(b, &g_and_o)?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;

    assert_eq!(
        port_ops::atom_bubble_guarded_val(&m, g_and, &[bf, bt]),
        Some(p[0])
    );
    assert_eq!(
        port_ops::atom_bubble_guarded_val(&m, g_or, &[bf2, bt2]),
        Some(p[0])
    );
    assert_eq!(
        port_ops::atom_bubble_guarded_val(&m, g_param, &[bf3, bt3]),
        None
    );
    assert!(!is_interval_set_make_value(&m, ValueId(999)));
    assert!(type_test_spec_bytes(&m, ValueId(999)).is_none());

    // 2. TypeTestSpec::decode invalid/truncated/bad-tag negative controls
    let valid_tt = TypeTestSpec::carrier(TypeTestCarrier::Int, false).encode();
    assert!(TypeTestSpec::decode(&valid_tt).is_some());
    assert!(TypeTestSpec::decode(&valid_tt[..5]).is_none());
    let mut bad_magic = valid_tt.clone();
    bad_magic[0] = b'X';
    assert!(TypeTestSpec::decode(&bad_magic).is_none());
    // Regression: untrusted count = u32::MAX in 17-byte header must fail closed without OOM.
    let mut oom_hdr = valid_tt[..17].to_vec();
    oom_hdr[13..17].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(TypeTestSpec::decode(&oom_hdr).is_none());
    let mut bad_root = valid_tt.clone();
    bad_root[9..13].copy_from_slice(&999u32.to_le_bytes());
    assert!(TypeTestSpec::decode(&bad_root).is_none());

    // 3. ZirGraph::plan_memory + legacy Select arity mismatch
    let g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::Select,
                    inputs: vec![NodeId(0)],
                },
            ],
            result: Some(NodeId(1)),
        }],
    };
    let _plan = g.plan_memory();
    assert!(matches!(
        g.to_module(&mut interner),
        Err(ZirError::ArityMismatch {
            expected: 3,
            got: 1,
            ..
        })
    ));

    // 4. keypath_hash ValueOutOfBounds (OOB dep) + ScopeViolation (dep not yet hashed)
    let mut m_kp = m.clone();
    m_kp.keypaths.push(ValueKeyPath {
        value: and_v,
        source: Some(ValueId(999)),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(a_sym)]),
        origin: OriginDescriptor::default(),
    });
    assert!(matches!(
        alpha_hash_module(&m_kp, &interner),
        Err(ZirError::ValueOutOfBounds { .. })
    ));
    let mut m_kp_scope = m.clone();
    m_kp_scope.keypaths.push(ValueKeyPath {
        value: p[0],
        source: Some(and_v),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(a_sym)]),
        origin: OriginDescriptor::default(),
    });
    assert!(matches!(
        alpha_hash_module(&m_kp_scope, &interner),
        Err(ZirError::ScopeViolation { .. })
    ));

    // 5. Dead/SCC hashing with ParFork child role
    let mut mb_pf = ModuleBuilder::new();
    let (fid_pf, b_pf, _) = mb_pf.begin_function(f_sym, &[], true, sp)?;
    let (br0, _) = mb_pf.create_region(RegionKind::ParForkBranch, &[])?;
    let c1 = mb_pf
        .emit_const(
            br0,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb_pf.set_region_results(br0, &[c1])?;
    let (br1, _) = mb_pf.create_region(RegionKind::ParForkBranch, &[])?;
    let c2 = mb_pf
        .emit_const(
            br1,
            ConstVal::Int(2.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb_pf.set_region_results(br1, &[c2])?;
    let brs = [br0, br1];
    let out_facts = [EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Int)];
    let (_pf_n, _pf_outs) = mb_pf.emit_par_fork(
        b_pf,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &brs,
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &out_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let c_ret = mb_pf
        .emit_const(
            b_pf,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?
        .1;
    mb_pf.set_region_results(b_pf, &[c_ret])?;
    mb_pf.set_entry(fid_pf);
    let m_pf = mb_pf.finish();
    validate_module(&m_pf)?;
    let _ = alpha_hash_module(&m_pf, &interner)?;
    Ok(())
}

//! Targeted coverage tests for ZIR builder, validator, and scope fast/slow paths.

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ConstVal, EdgeFact, IntrinsicId, KeyPath, LineageTransform, ModuleBuilder, NodeKind,
    OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath,
    ZirError, ZirType, validate_module,
};

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}

#[test]
fn cov_builder_named_intrinsic_set_fact_and_bounds() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let p_name = interner.intern("x");
    let port_name = interner.intern("io");
    let (fid, root, ps) = b
        .begin_function(
            interner.intern("f"),
            &[ParamSpec::named(p_name, int_f.clone())],
            true,
            sp(),
        )
        .expect("begin_function");
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);
    b.set_fact(ps[0], EdgeFact::typed(ZirType::Int))
        .expect("set_fact ok");
    assert!(matches!(
        b.set_fact(ValueId(999), int_f.clone()),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // Out-of-bounds region checks across emit_single_out and emit_node_core.
    let bad_reg = RegionId(999);
    assert!(matches!(
        b.emit_const(bad_reg, ConstVal::Int(Int::from(1)), int_f.clone(), sp()),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(matches!(
        b.emit_prim(bad_reg, PrimOp::Neg, &[ps[0]], int_f.clone(), sp()),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(matches!(
        b.emit_gamma(
            bad_reg,
            ps[0],
            &[ps[0]],
            &[root],
            std::slice::from_ref(&int_f),
            sp()
        ),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(matches!(
        b.emit_port_call(
            bad_reg,
            port_name,
            PortOp::Read,
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp(),
        ),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(matches!(
        b.emit_node(
            bad_reg,
            NodeKind::Prim(PrimOp::Neg),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp(),
        ),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    assert!(matches!(
        b.set_region_results(bad_reg, &[ps[0]]),
        Err(ZirError::RegionOutOfBounds { .. })
    ));

    // Duplicate keypath annotation via builder.
    let kp = ValueKeyPath {
        value: ps[0],
        source: None,
        transform: LineageTransform::Preserve,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    };
    b.attach_keypath(kp.clone()).expect("first kp");
    assert!(matches!(
        b.attach_keypath(kp),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    b.set_region_results(root, &[ps[0]]).expect("set results");
    let module = b.finish();
    validate_module(&module).expect("valid module");
}

#[test]
fn cov_validate_records_finite_set_and_remaps() {
    let mut interner = Interner::new();

    // 1. Valid 10-field record (>8 fields hits HashSet path in check_edge_facts).
    let fields_ok: Vec<_> = (0..10)
        .map(|i| (interner.intern(&format!("f{i}")), ZirType::Int))
        .collect();
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("rec_ok"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Record(
                fields_ok.clone(),
            )))],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    validate_module(&b.finish()).expect("10-field unique record valid");

    // 2. Duplicate field in >8-field record (HashSet duplicate path).
    let mut fields_dup_big = fields_ok;
    fields_dup_big[9].0 = fields_dup_big[0].0;
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("rec_dup_big"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Record(
                fields_dup_big,
            )))],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    // 3. Duplicate field in <=8-field record (inline scan duplicate path).
    let s0 = interner.intern("dup");
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("rec_dup_small"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Record(vec![
                (s0, ZirType::Int),
                (s0, ZirType::Bool),
            ])))],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    // 4. Unsorted finite_set domain rejected.
    let mut bad_fact = EdgeFact::typed(ZirType::Int);
    bad_fact.domain = Some(zed_zir::DomainSummary {
        interval: None,
        is_bottom: false,
        congruence: None,
        finite_set: Some(vec![Int::from(5), Int::from(5)]),
    });
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("bad_fset"),
            &[ParamSpec::new(bad_fact)],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    // 5. Missing remap metadata on PrimOp::Reindex.
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("remap_test"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("begin");
    let (_, rout) = b
        .emit_prim(root, PrimOp::Reindex, &[ps[0], ps[0]], int_f, sp())
        .expect("remap");
    b.set_region_results(root, &[rout]).expect("res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::InvalidRemap { .. })
    ));
}

#[test]
fn cov_validate_scope_topo_fallback_and_violations() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Out-of-order nodes in same region -> exercises DiGraphBuilder + topo_sort fallback!
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("out_of_order"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("begin");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, sum) = b
        .emit_prim(root, PrimOp::Add, &[ps[0], c1], int_f.clone(), sp())
        .expect("sum");
    b.set_region_results(root, &[sum]).expect("res");
    let mut m = b.finish();
    if let Some(reg) = m.regions.get_mut(root) {
        reg.nodes.reverse();
    }
    validate_module(&m).expect("acyclic out-of-order region validates via topo_sort");

    // 2. Function body with wrong RegionKind -> RegionKindMismatch.
    if let Some(reg) = m.regions.get_mut(root) {
        reg.kind = RegionKind::GammaBranch;
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::RegionKindMismatch { .. })
    ));

    // 3. Cross-sibling scope violation in node input.
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("scope_viol"),
            &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("begin");
    let (r_then, t_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("then");
    let (_, t_val) = b
        .emit_prim(r_then, PrimOp::Neg, &[t_ps[0]], int_f.clone(), sp())
        .expect("t_val");
    b.set_region_results(r_then, &[t_val]).expect("then res");

    let (r_else, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("else");
    let (_, bad_use) = b
        .emit_prim(r_else, PrimOp::Neg, &[t_val], int_f.clone(), sp())
        .expect("bad_use");
    b.set_region_results(r_else, &[bad_use]).expect("else res");
    let (_, outs) = b
        .emit_gamma(root, ps[0], &[ps[1]], &[r_then, r_else], &[int_f], sp())
        .expect("gamma");
    b.set_region_results(root, &outs).expect("root res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation { .. })
    ));
    let _ = root.index();
}

#[test]
fn cov_validate_dup_keypath_origin_and_result_scope_violation() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Duplicate keypath entry directly in module.keypaths.
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("dup_kp"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    let mut m = b.finish();
    let kp = ValueKeyPath {
        value: ps[0],
        source: None,
        transform: LineageTransform::Preserve,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    };
    m.keypaths.push(kp.clone());
    m.keypaths.push(kp);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    // 2. ValueOriginMismatch: corrupt param index on ps[0].
    m.keypaths.clear();
    if let Some(vdef) = m.values.get_mut(ps[0]) {
        vdef.origin = zed_zir::ValueOrigin::RegionParam {
            region: root,
            index: 9,
        };
    }
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueOriginMismatch { .. })
    ));

    // 3. Region-result ScopeViolation: r_else returns t_val defined in sibling r_then.
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("res_scope"),
            &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("begin");
    let (r_then, t_ps) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("then");
    let (_, t_val) = b
        .emit_prim(r_then, PrimOp::Neg, &[t_ps[0]], int_f.clone(), sp())
        .expect("t_val");
    b.set_region_results(r_then, &[t_val]).expect("then res");

    let (r_else, _) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("else");
    b.set_region_results(r_else, &[t_val])
        .expect("bad else res");
    let (_, outs) = b
        .emit_gamma(root, ps[0], &[ps[1]], &[r_then, r_else], &[int_f], sp())
        .expect("gamma");
    b.set_region_results(root, &outs).expect("root res");
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation { .. })
    ));
}

#[test]
fn cov_validate_types_alias_orphan_and_ownership() {
    let mut interner = Interner::new();
    let complex_ty = ZirType::Function {
        params: vec![
            ZirType::Tuple(vec![ZirType::Array(Box::new(ZirType::Int))]),
            ZirType::Union(vec![
                ZirType::Set(Box::new(ZirType::Bool)),
                ZirType::Range(Box::new(ZirType::Int)),
            ]),
        ],
        results: vec![ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))],
    };
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("types_ok"),
            &[ParamSpec::new(EdgeFact::typed(complex_ty))],
            true,
            sp(),
        )
        .expect("begin");
    b.set_region_results(root, &[ps[0]]).expect("res");
    let mut m = b.finish();
    validate_module(&m).expect("complex types valid");

    // Out-of-bounds AliasClass::Region
    m.edge_facts[0].alias = zed_zir::AliasClass::Region(RegionId(99));
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    m.edge_facts[0].alias = zed_zir::AliasClass::Unknown;

    // DuplicateNodeOwnership and OrphanNode (valid & out-of-bounds region)
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b2 = ModuleBuilder::new();
    let (_, r2, _) = b2
        .begin_function(interner.intern("own"), &[], true, sp())
        .expect("begin");
    let (n0, c0) = b2
        .emit_const(r2, ConstVal::Int(Int::from(1)), int_f, sp())
        .expect("c0");
    b2.set_region_results(r2, &[c0]).expect("res");
    let mut m2 = b2.finish();
    m2.regions.get_mut(r2).expect("r2").nodes.push(n0);
    assert!(matches!(
        validate_module(&m2),
        Err(ZirError::DuplicateNodeOwnership { .. })
    ));
    m2.regions.get_mut(r2).expect("r2").nodes.clear();
    assert!(matches!(
        validate_module(&m2),
        Err(ZirError::OrphanNode { .. })
    ));
    m2.nodes.get_mut(n0).expect("n0").region = RegionId(99);
    assert!(matches!(
        validate_module(&m2),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
}

#[test]
fn cov_validate_scope_keypath_and_ctrl_cap_deps() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("kp_scope"),
            &[
                ParamSpec::new(bool_f),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("begin");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, sum) = b
        .emit_prim(root, PrimOp::Add, &[ps[1], c1], int_f.clone(), sp())
        .expect("sum");
    // Valid keypath on RegionParam (ps[2] depends on ps[1], dep_idx < owner_idx)
    b.attach_keypath(ValueKeyPath {
        value: ps[2],
        source: Some(ps[1]),
        transform: LineageTransform::Preserve,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    })
    .expect("kp param");
    // Valid keypath on NodeOutput (sum depends on ps[1] and c1 via dynamic index)
    let dyn_kp = KeyPath::root().child(zed_zir::KeyStep::DynamicKey(c1));
    b.attach_keypath(ValueKeyPath {
        value: sum,
        source: Some(ps[1]),
        transform: LineageTransform::Preserve,
        keypath: dyn_kp,
        origin: OriginDescriptor::new(None, sp()),
    })
    .expect("kp node");
    // Gamma capturing sum out-of-order exercises ctrl_cap_deps in topo_sort fallback
    let (r_t, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("rt");
    b.set_region_results(r_t, &[sum]).expect("rt res");
    let (r_e, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("re");
    b.set_region_results(r_e, &[ps[2]]).expect("re res");
    let (_, outs) = b
        .emit_gamma(root, ps[0], &[], &[r_t, r_e], &[int_f], sp())
        .expect("gamma");
    b.set_region_results(root, &outs).expect("root res");
    let mut m = b.finish();
    m.regions.get_mut(root).expect("root").nodes.reverse();
    validate_module(&m).expect("valid kp + reversed ctrl_cap gamma");

    // Invalid RegionParam keypath (ps[1] depending on ps[2], dep_idx > owner_idx)
    m.keypaths[0].value = ps[1];
    m.keypaths[0].source = Some(ps[2]);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ScopeViolation { .. })
    ));
}

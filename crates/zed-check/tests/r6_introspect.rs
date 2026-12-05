//! End-to-end integration tests for on-demand compile-time introspection `::`
//! reads, all 12 normative `Shape` constructors, `Constraints` cells,
//! hash-consed `ZirView`, and monomorphic introspective generics
//! (`design/04-02 §5.2`, `design/04-04 §3`, `design/04-06 §8`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    ArmCheckResult, CallableOperand, ConstraintsCell, DeclRefMeta, DoubleColonCategory,
    E_INTROSPECT_CYCLIC_CELL, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_GENERIC_ARM_ERROR,
    E_INTROSPECT_GENERIC_SIGNATURE, E_INTROSPECT_NON_SUBTERM_REC, E_INTROSPECT_STAGE_VIOLATION,
    E_INTROSPECT_UNENUMERABLE, EntailmentVerdict, EnumValue, EvalStage, FieldDesc, IntrospectMeta,
    IntrospectShape, IntrospectStage, IntrospectiveGenericDef, IntrospectiveInstantiation,
    MemberAccessKind, NotReadableReason, ParamDesc, ParamKind, ZirNodeKindView, ZirRefReadability,
    ZirView, check_introspective_generic, classify_double_colon_read, collect_regular_subterms,
    extract_constraints_cell, read_callable_residual, read_callable_zir, read_constraints_checked,
    read_decl_name, read_level_names, read_type_fields, read_type_members, read_type_shape,
    read_type_values, validate_callable_introspect_operand,
};
use zed_domains::{Congruence, FloatInterval64, IntDomain, Interval};
use zed_hash::{FastHashSet, Hasher};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_types::{FacetRegistry, FloatDomain, TypeArena};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind,
    PortOp, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn introspect_all_12_shapes_queries_values_and_constraints() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, f64_ty, str_ty, bytes_ty, unit_ty, never_ty, any_ty, any_atom) = (
        a.int_ty, a.bool_ty, a.f64_ty, a.str_ty, a.bytes_ty, a.unit, a.never, a.any, a.any_atom,
    );
    let mut i = Interner::new();
    let reg = FacetRegistry::with_prelude();
    let span = Span::synthetic();

    // `::` vs `.` classification (`design/04-04 §3`).
    assert_ne!(
        MemberAccessKind::DotFieldOrUfcs,
        MemberAccessKind::DoubleColonFact
    );
    assert_eq!(
        classify_double_colon_read("units", &reg),
        Some(DoubleColonCategory::AttachedFact)
    );
    assert_eq!(
        classify_double_colon_read("export", &reg),
        Some(DoubleColonCategory::AttachedFact)
    );
    assert_eq!(
        classify_double_colon_read("shape", &reg),
        Some(DoubleColonCategory::StaticStructure)
    );
    assert_eq!(
        classify_double_colon_read("minLen", &reg),
        Some(DoubleColonCategory::StaticStructure)
    );
    assert_eq!(
        classify_double_colon_read("domain", &reg),
        Some(DoubleColonCategory::CollectionLevelMeta)
    );
    assert_eq!(
        classify_double_colon_read("nfc", &reg),
        Some(DoubleColonCategory::CollectionLevelMeta)
    );
    assert_eq!(classify_double_colon_read("unknown_attr", &reg), None);

    // All 12 normative `Shape` constructors (`design/04-06 §8.2`).
    let mut meta = IntrospectMeta::default();
    let (f_x, f_sec, t_ok, t_err) = (
        i.intern("x"),
        i.intern("secret"),
        i.intern("ok"),
        i.intern("err"),
    );
    let iv_ty = a.int_interval(Interval::from_i64(0, 10));
    for (ty, expected) in [
        (iv_ty, "int"),
        (f64_ty, "f64"),
        (unit_ty, "()"),
        (never_ty, "never"),
    ] {
        assert!(matches!(
            read_type_shape(&mut a, &i, ty, &meta, None),
            IntrospectShape::Scalar { ref name, .. } if name == expected
        ));
    }

    meta.grammars.insert(str_ty, "EmailGrammar".into());
    assert!(matches!(
        read_type_shape(&mut a, &i, str_ty, &meta, None),
        IntrospectShape::String { ref name, syntax: Some(ref g), .. } if name == "Utf8String" && g == "EmailGrammar"
    ));
    assert!(matches!(
        read_type_shape(&mut a, &i, bytes_ty, &meta, None),
        IntrospectShape::String { ref name, .. } if name == "Bytes"
    ));

    let (a_ok, a_err) = (a.atom(t_ok), a.atom_payload(t_err, int_ty));
    assert!(matches!(
        read_type_shape(&mut a, &i, a_ok, &meta, None),
        IntrospectShape::Atom { ref name, payload: None } if name == "ok"
    ));
    assert!(matches!(
        read_type_shape(&mut a, &i, a_err, &meta, None),
        IntrospectShape::Atom { ref name, payload: Some(p) } if name == "err" && p == int_ty
    ));
    assert!(matches!(
        read_type_shape(&mut a, &i, any_atom, &meta, None),
        IntrospectShape::Atom { ref name, payload: Some(_) } if name == "_"
    ));

    let s_ty = a.record([(f_x, int_ty), (f_sec, bool_ty)]);
    meta.type_names.insert(s_ty, "Money".into());
    meta.declaring_units.insert(s_ty, "core.money".into());
    meta.declared_fields.insert(
        s_ty,
        vec![
            FieldDesc {
                key: f_x,
                name: "x".into(),
                value_type: int_ty,
                default_digest: None,
                facet_digests: Vec::new(),
                is_local: false,
            },
            FieldDesc {
                key: f_sec,
                name: "secret".into(),
                value_type: bool_ty,
                default_digest: None,
                facet_digests: Vec::new(),
                is_local: true,
            },
        ],
    );
    assert_eq!(read_decl_name(&meta, s_ty), Some("Money"));
    assert_eq!(
        read_type_fields(&mut a, &i, s_ty, &meta, Some("core.money"), span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        2
    );
    assert_eq!(
        read_type_fields(&mut a, &i, s_ty, &meta, Some("other.unit"), span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        1
    );
    assert_eq!(
        read_type_fields(&mut a, &i, int_ty, &meta, None, span)
            .expect_err("non-struct")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );

    let iface_ty = a.record([(f_x, int_ty)]);
    meta.interface_types.insert(iface_ty, "HasX".into());
    assert!(matches!(
        read_type_shape(&mut a, &i, iface_ty, &meta, None),
        IntrospectShape::Interface { ref name, ref fields } if name == "HasX" && fields.len() == 1
    ));

    let tup_ty = a.tuple([int_ty, bool_ty]);
    assert!(matches!(
        read_type_shape(&mut a, &i, tup_ty, &meta, None),
        IntrospectShape::Tuple { ref items } if items.len() == 2
    ));
    let u_ty = a.union([a_ok, a_err]);
    meta.declared_union_members.insert(u_ty, vec![a_err, a_ok]);
    assert_eq!(
        read_type_members(&mut a, &i, u_ty, &meta, span).map_err(|d| format!("{d:?}"))?,
        vec![a_err, a_ok]
    );
    assert_eq!(
        read_type_members(&mut a, &i, int_ty, &meta, span)
            .expect_err("non-union")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let morph_ty = a.bounded_morphism(never_ty, str_ty, int_ty, true);
    let (arr_ty, set_ty, rng_ty) = (a.array(int_ty), a.set(int_ty), a.finite_range(int_ty));
    for mty in [morph_ty, arr_ty, set_ty, rng_ty] {
        assert!(matches!(
            read_type_shape(&mut a, &i, mty, &meta, None),
            IntrospectShape::Morphism { .. }
        ));
    }
    assert_eq!(
        read_level_names(&a, arr_ty, &meta),
        vec!["_".to_owned(), "_".to_owned()]
    );
    let fn_ty = a.func([int_ty], bool_ty);
    meta.fn_params.insert(
        fn_ty,
        vec![ParamDesc {
            name: Some("n".into()),
            kind: ParamKind::Named,
            value_type: int_ty,
            default_digest: None,
        }],
    );
    assert!(matches!(
        read_type_shape(&mut a, &i, fn_ty, &meta, None),
        IntrospectShape::Function { ref params, result } if params.len() == 1 && result == bool_ty
    ));
    let neg_ty = a.neg(int_ty);
    assert!(matches!(
        read_type_shape(&mut a, &i, neg_ty, &meta, None),
        IntrospectShape::Negation { of } if of == int_ty
    ));
    let inter_ty = a.diff(any_ty, int_ty);
    assert!(matches!(
        read_type_shape(&mut a, &i, inter_ty, &meta, None),
        IntrospectShape::Intersection { .. } | IntrospectShape::Negation { .. }
    ));
    let ref_w = a.atom(i.intern("PrimeInt"));
    let pred_d = Hasher::with_domain("pred").finish();
    meta.refined_predicates.insert(ref_w, (int_ty, pred_d));
    assert_eq!(
        read_type_shape(&mut a, &i, ref_w, &meta, None),
        IntrospectShape::Refined {
            base: int_ty,
            predicate_digest: pred_d,
        }
    );

    // `T::values` finite enumeration & unbounded refusals.
    assert_eq!(
        read_type_values(&mut a, &i, bool_ty, 64, span).map_err(|d| format!("{d:?}"))?,
        vec![EnumValue::Bool(false), EnumValue::Bool(true)]
    );
    let even_dom = IntDomain::reduce(
        Interval::from_i64(0, 4),
        Congruence::new(Int::from(2i64), Int::zero()),
        None,
    )
    .ok_or("even")?;
    let even_ty = a.int_domain(even_dom);
    assert_eq!(
        read_type_values(&mut a, &i, even_ty, 64, span).map_err(|d| format!("{d:?}"))?,
        vec![
            EnumValue::Int(Int::from(0i64)),
            EnumValue::Int(Int::from(2i64)),
            EnumValue::Int(Int::from(4i64)),
        ]
    );
    let (closed_rec, pair_fin, pay_fin) = (
        a.closed_record([(f_x, bool_ty)]),
        a.tuple([bool_ty, a_ok]),
        a.atom_payload(t_err, bool_ty),
    );
    let union_fin = a.union([a_ok, pay_fin]);
    assert_eq!(
        read_type_values(&mut a, &i, closed_rec, 64, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        2
    );
    assert_eq!(
        read_type_values(&mut a, &i, pair_fin, 64, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        2
    );
    assert_eq!(
        read_type_values(&mut a, &i, union_fin, 64, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        3
    );
    assert_eq!(
        read_type_values(&mut a, &i, int_ty, 64, span)
            .expect_err("inf")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    assert_eq!(
        read_type_values(&mut a, &i, str_ty, 64, span)
            .expect_err("str")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let big_r = a.int_interval(Interval::from_i64(0, 500));
    assert_eq!(
        read_type_values(&mut a, &i, big_r, 16, span)
            .expect_err("cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );

    // Normative declaration restriction & stage ceiling on `f::zir` / `f::residual`.
    let decl_op = CallableOperand::DeclaredFn {
        func_id: FuncId(0),
        body: RegionId(0),
        name: "f".into(),
    };
    let lam_op = CallableOperand::LiteralLambda { body: RegionId(1) };
    let ref_op = CallableOperand::ZirRef {
        func_id: FuncId(0),
        body: RegionId(0),
    };
    let local_op = CallableOperand::LocalFnValue {
        var_name: "g".into(),
    };
    assert_eq!(
        read_callable_zir(&decl_op, span).map_err(|d| format!("{d:?}"))?,
        (RegionId(0), IntrospectStage::Semantic)
    );
    assert_eq!(
        validate_callable_introspect_operand(&lam_op, "zir", span).map_err(|d| format!("{d:?}"))?,
        RegionId(1)
    );
    assert_eq!(
        validate_callable_introspect_operand(&ref_op, "zir", span).map_err(|d| format!("{d:?}"))?,
        RegionId(0)
    );
    assert_eq!(
        validate_callable_introspect_operand(&local_op, "zir", span)
            .expect_err("local")
            .code
            .0,
        E_INTROSPECT_DECL_REQUIRED
    );
    assert_eq!(
        read_callable_residual(&decl_op, EvalStage::CompileTime, span)
            .map_err(|d| format!("{d:?}"))?,
        (RegionId(0), IntrospectStage::CompileTimeOnly)
    );
    assert_eq!(
        read_callable_residual(&decl_op, EvalStage::Runtime, span)
            .expect_err("rt")
            .code
            .0,
        E_INTROSPECT_STAGE_VIOLATION
    );

    // `::constraints` cell, 6 shorthands, meet, entails, stage & acyclicity.
    let neg_iv = a.int_interval(Interval::from_i64(-5, -1));
    let len_dom =
        IntDomain::reduce(Interval::from_i64(2, 8), Congruence::top(), None).ok_or("len")?;
    let arr_len_ty = a.array_len(int_ty, len_dom);
    let flt_ty = a.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        2.5,
    ))));
    let c_even = extract_constraints_cell(&a, even_ty, None);
    assert_eq!(c_even.min(), Some(&Int::from(0i64)));
    assert_eq!(c_even.max(), Some(&Int::from(4i64)));
    assert_eq!(c_even.range(), Some((&Int::from(0i64), &Int::from(4i64))));
    assert_eq!(c_even.residue(), Some((&Int::zero(), &Int::from(2i64))));
    let c_wide = extract_constraints_cell(&a, iv_ty, None);
    assert_eq!(c_even.entails(&c_wide), EntailmentVerdict::Entailed);
    assert_eq!(c_wide.entails(&c_even), EntailmentVerdict::Unknown);
    assert_eq!(
        c_even.entails(&extract_constraints_cell(&a, neg_iv, None)),
        EntailmentVerdict::Refuted
    );
    let c_arr = extract_constraints_cell(&a, arr_len_ty, None);
    assert_eq!(
        (c_arr.min_len(), c_arr.max_len()),
        (Some(&Int::from(2i64)), Some(&Int::from(8i64)))
    );
    assert!(extract_constraints_cell(&a, flt_ty, None).floats.is_some());
    let mut active = FastHashSet::default();
    assert!(read_constraints_checked(&c_even, 1, &active, EvalStage::Runtime, span).is_ok());
    active.insert(1);
    assert_eq!(
        read_constraints_checked(&c_even, 1, &active, EvalStage::CompileTime, span)
            .expect_err("cyc")
            .code
            .0,
        E_INTROSPECT_CYCLIC_CELL
    );
    let mut c_user = ConstraintsCell::empty_for(int_ty);
    c_user.is_user_domain = true;
    assert_eq!(
        read_constraints_checked(&c_user, 2, &active, EvalStage::Runtime, span)
            .expect_err("rt")
            .code
            .0,
        E_INTROSPECT_STAGE_VIOLATION
    );
    assert!(read_constraints_checked(&c_user, 2, &active, EvalStage::CompileTime, span).is_ok());
    Ok(())
}

fn push_val(m: &mut ZirModule, reg: RegionId, origin: ValueOrigin, ty: ZirType) -> ValueId {
    let vid = ValueId(m.values.len() as u32);
    let _ = m.values.try_push(ValueDef {
        region: reg,
        origin,
        name: None,
    });
    m.edge_facts.push(EdgeFact::typed(ty));
    vid
}

fn push_node(
    m: &mut ZirModule,
    reg: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    ty: ZirType,
) -> (NodeId, ValueId) {
    let s = m.value_pool.len() as u32;
    m.value_pool.extend_from_slice(ins);
    let nid = NodeId(m.nodes.len() as u32);
    let out = push_val(
        m,
        reg,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        ty,
    );
    let os = m.value_pool.len() as u32;
    m.value_pool.push(out);
    let _ = m.nodes.try_push(Node {
        region: reg,
        kind,
        inputs: IdSpan::new(s, ins.len() as u32),
        outputs: IdSpan::new(os, 1),
    });
    m.node_spans.push(Span::synthetic());
    if let Some(r) = m.regions.get_mut(reg) {
        r.nodes.push(nid);
    }
    (nid, out)
}

#[test]
fn zir_view_dag_address_uses_ref_order_and_introspective_generics() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, str_ty) = (a.int_ty, a.str_ty);
    let mut i = Interner::new();
    let span = Span::synthetic();
    let mut m = ZirModule::new();
    let (r_main, r_help, r_l1, r_l2) = (RegionId(0), RegionId(1), RegionId(2), RegionId(3));
    for kind in [
        RegionKind::Function,
        RegionKind::Function,
        RegionKind::Lambda,
        RegionKind::Lambda,
    ] {
        let _ = m.regions.try_push(Region {
            kind,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
    }
    let (f_main, f_z, f_a, f_b) = (FuncId(0), FuncId(1), FuncId(2), FuncId(3));
    for (n, body) in [
        ("main", r_main),
        ("z_local", r_help),
        ("a_foreign", r_help),
        ("b_helper", r_help),
    ] {
        let _ = m.funcs.try_push(FuncDef {
            name: i.intern(n),
            body,
            exported: true,
            span,
        });
    }
    let p0 = push_val(
        &mut m,
        r_main,
        ValueOrigin::RegionParam {
            region: r_main,
            index: 0,
        },
        ZirType::Int,
    );
    if let Some(r) = m.regions.get_mut(r_main) {
        r.params.push(p0);
    }
    let (c1, c2) = (zed_zir::ConstId(0), zed_zir::ConstId(1));
    let _ = m.consts.try_push(ConstVal::Int(Int::from(1i64)));
    let _ = m.consts.try_push(ConstVal::Int(Int::from(2i64)));
    let (n_c1, v_c1) = push_node(&mut m, r_main, NodeKind::Const(c1), &[], ZirType::Int);
    let (n_a1, v_a1) = push_node(
        &mut m,
        r_main,
        NodeKind::Prim(PrimOp::Add),
        &[p0, v_c1],
        ZirType::Int,
    );
    let (n_a2, v_a2) = push_node(
        &mut m,
        r_main,
        NodeKind::Prim(PrimOp::Add),
        &[v_c1, p0],
        ZirType::Int,
    );
    let (n_mul, v_mul) = push_node(
        &mut m,
        r_main,
        NodeKind::Prim(PrimOp::Mul),
        &[v_a1, v_a2],
        ZirType::Int,
    );
    let (_, v_z) = push_node(
        &mut m,
        r_main,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f_z),
        },
        &[v_mul],
        ZirType::Int,
    );
    let (_, v_b) = push_node(
        &mut m,
        r_main,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f_b),
        },
        &[v_z],
        ZirType::Int,
    );
    let (n_ca, v_a) = push_node(
        &mut m,
        r_main,
        NodeKind::Apply {
            target: ApplyTarget::Direct(f_a),
        },
        &[v_b],
        ZirType::Int,
    );
    let (_, vl1) = push_node(&mut m, r_l1, NodeKind::Const(c1), &[], ZirType::Int);
    if let Some(r) = m.regions.get_mut(r_l1) {
        r.results.push(vl1);
    }
    let (_, vl2) = push_node(&mut m, r_l2, NodeKind::Const(c2), &[], ZirType::Int);
    if let Some(r) = m.regions.get_mut(r_l2) {
        r.results.push(vl2);
    }
    let (n_l1, _) = push_node(
        &mut m,
        r_main,
        NodeKind::Lambda {
            body: r_l1,
            param_count: 0,
            result_count: 1,
        },
        &[],
        ZirType::Unknown,
    );
    let (n_l2, _) = push_node(
        &mut m,
        r_main,
        NodeKind::Lambda {
            body: r_l2,
            param_count: 0,
            result_count: 1,
        },
        &[],
        ZirType::Unknown,
    );
    let port = i.intern("stdout");
    let _ = push_node(
        &mut m,
        r_main,
        NodeKind::PortCall {
            port,
            op: PortOp::Push,
        },
        &[v_a],
        ZirType::Unit,
    );
    let (n_ind, _) = push_node(
        &mut m,
        r_main,
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        },
        &[v_a],
        ZirType::Int,
    );
    let (n_lp, _) = push_node(
        &mut m,
        r_main,
        NodeKind::LoadParam { index: 0 },
        &[],
        ZirType::Int,
    );
    let (n_ret, _) = push_node(&mut m, r_main, NodeKind::Return, &[v_a], ZirType::Int);
    let br_s = m.region_pool.len() as u32;
    m.region_pool.push(r_l1);
    let (n_gam, _) = push_node(
        &mut m,
        r_main,
        NodeKind::Gamma {
            branches: IdSpan::new(br_s, 1),
        },
        &[v_a],
        ZirType::Int,
    );
    let (n_th, _) = push_node(
        &mut m,
        r_main,
        NodeKind::Theta { body: r_l2 },
        &[v_a],
        ZirType::Int,
    );
    let arm_s = m.else_arm_pool.len() as u32;
    m.else_arm_pool.push(ElseArm {
        atom: i.intern("err"),
        handler: r_l2,
    });
    let (n_eh, _) = push_node(
        &mut m,
        r_main,
        NodeKind::ElseHandle {
            body: r_l1,
            arms: IdSpan::new(arm_s, 1),
            default_arm: Some(r_l2),
        },
        &[v_a],
        ZirType::Int,
    );
    if let Some(r) = m.regions.get_mut(r_main) {
        r.results.push(v_a);
    }

    let fn_ty = a.func([int_ty], int_ty);
    let decls = vec![
        DeclRefMeta {
            func_id: f_main,
            unit_name: "app".into(),
            decl_name: "main".into(),
            written_pos: 0,
            shape_ty: fn_ty,
            is_foreign_local: false,
            is_bodyless_foreign: false,
        },
        DeclRefMeta {
            func_id: f_z,
            unit_name: "lib.z".into(),
            decl_name: "secret".into(),
            written_pos: 10,
            shape_ty: fn_ty,
            is_foreign_local: true,
            is_bodyless_foreign: false,
        },
        DeclRefMeta {
            func_id: f_a,
            unit_name: "ffi.c".into(),
            decl_name: "puts".into(),
            written_pos: 1,
            shape_ty: fn_ty,
            is_foreign_local: false,
            is_bodyless_foreign: true,
        },
        DeclRefMeta {
            func_id: f_b,
            unit_name: "app".into(),
            decl_name: "helper".into(),
            written_pos: 2,
            shape_ty: fn_ty,
            is_foreign_local: false,
            is_bodyless_foreign: false,
        },
    ];
    let mut view = ZirView::build(&m, &i, decls);
    assert_eq!(view.kind(n_c1), Some(ZirNodeKindView::Const));
    assert_eq!(view.kind(n_a1), Some(ZirNodeKindView::Prim(PrimOp::Add)));
    assert_eq!(view.kind(n_ca), Some(ZirNodeKindView::Reference(f_a)));
    assert_eq!(view.kind(n_ind), Some(ZirNodeKindView::ApplyIndirect));
    assert_eq!(view.kind(n_lp), Some(ZirNodeKindView::LoadParam(0)));
    assert_eq!(view.kind(n_ret), Some(ZirNodeKindView::Return));
    assert_eq!(view.kind(n_gam), Some(ZirNodeKindView::Gamma));
    assert_eq!(view.kind(n_th), Some(ZirNodeKindView::Theta(r_l2)));
    assert_eq!(view.kind(n_eh), Some(ZirNodeKindView::ElseHandle(r_l1)));
    assert_eq!(view.operands(n_a1), Some(&[p0, v_c1][..]));
    assert_eq!(view.value_type(v_mul), Some(&ZirType::Int));
    assert!(view.node_digest(n_c1).is_some() && view.decl_ref(f_b).is_some());

    let addr1 = view
        .address(n_l1, EvalStage::CompileTime, span)
        .map_err(|d| format!("{d:?}"))?
        .to_owned();
    let addr2 = view
        .address(n_l2, EvalStage::CompileTime, span)
        .map_err(|d| format!("{d:?}"))?
        .to_owned();
    assert!(addr1.len() == 64 && addr1 != addr2);
    assert_eq!(
        view.address(n_c1, EvalStage::Runtime, span)
            .expect_err("rt")
            .code
            .0,
        E_INTROSPECT_STAGE_VIOLATION
    );
    assert_eq!(
        view.address(NodeId(9999), EvalStage::CompileTime, span)
            .expect_err("oob")
            .code
            .0,
        E_INTROSPECT_STAGE_VIOLATION
    );

    let reach = view.reachable(r_main);
    assert_eq!(reach.iter().filter(|&&id| id == n_c1).count(), 1);
    let pos = |n| reach.iter().position(|&id| id == n).ok_or("missing");
    assert!(
        pos(n_c1)? < pos(n_a1)?
            && pos(n_c1)? < pos(n_a2)?
            && pos(n_a1)? < pos(n_mul)?
            && pos(n_a2)? < pos(n_mul)?
    );

    let c1_uses = view.uses(r_main, v_c1).to_vec();
    assert_eq!(c1_uses, vec![n_a1, n_a2]);
    assert_eq!(view.uses(r_main, v_c1), &c1_uses[..]);

    let refs = view.refs_for_region(r_main);
    let keys: Vec<(&str, &str, u32)> = refs
        .iter()
        .map(|r| (r.unit_name.as_str(), r.decl_name.as_str(), r.written_pos))
        .collect();
    assert_eq!(
        keys,
        vec![
            ("app", "helper", 2),
            ("ffi.c", "puts", 1),
            ("lib.z", "secret", 10)
        ]
    );
    assert_eq!(refs[0].zir, ZirRefReadability::Readable(r_help));
    assert_eq!(
        refs[1].zir,
        ZirRefReadability::NotReadable(NotReadableReason::BodylessForeign)
    );
    assert_eq!(
        refs[2].zir,
        ZirRefReadability::NotReadable(NotReadableReason::ForeignLocal)
    );

    // Monomorphic introspective generics (`design/04-06 §8.3`).
    let (nil_s, cons_s) = (i.intern("nil"), i.intern("cons"));
    let xv = a.mu_var(0);
    let pair_ix = a.tuple([int_ty, xv]);
    let cons_p = a.atom_payload(cons_s, pair_ix);
    let nil_a = a.atom(nil_s);
    let body = a.union([nil_a, cons_p]);
    let list_ty = a.mu(Some(i.intern("List")), body)?;
    let subs = collect_regular_subterms(&mut a, list_ty);
    assert!(subs.contains(&list_ty) && subs.contains(&int_ty));
    let grow = a.tuple([list_ty, list_ty]);
    assert!(!subs.contains(&grow));

    let def_ok = IntrospectiveGenericDef {
        name: "encode_json".into(),
        has_explicit_signature: true,
        signature_ty: Some(fn_ty),
        span,
    };
    let inst_ok = IntrospectiveInstantiation {
        type_arg: list_ty,
        call_site: span,
        recursive_calls: vec![(int_ty, span), (list_ty, span)],
        arm_results: vec![ArmCheckResult {
            arm_label: "#union".into(),
            result: Ok(str_ty),
        }],
    };
    check_introspective_generic(&mut a, &i, &def_ok, &inst_ok).map_err(|ds| format!("{ds:?}"))?;

    let def_bad = IntrospectiveGenericDef {
        name: "bad_gen".into(),
        has_explicit_signature: false,
        signature_ty: None,
        span,
    };
    let inst_bad = IntrospectiveInstantiation {
        type_arg: list_ty,
        call_site: span,
        recursive_calls: vec![(grow, span)],
        arm_results: vec![ArmCheckResult {
            arm_label: "#struct".into(),
            result: Err("missing encoder".into()),
        }],
    };
    let g_errs = check_introspective_generic(&mut a, &i, &def_bad, &inst_bad).expect_err("3 errs");
    assert_eq!(g_errs.len(), 3);
    assert!(
        g_errs
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_GENERIC_SIGNATURE)
    );
    assert!(
        g_errs
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_GENERIC_ARM_ERROR && d.headline.contains("#struct"))
    );
    assert!(
        g_errs
            .iter()
            .any(|d| d.code.0 == E_INTROSPECT_NON_SUBTERM_REC)
    );
    Ok(())
}

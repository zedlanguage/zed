//! Targeted edge-case integration tests for compile-time introspection
//! (`constraints.rs`, `generic.rs`, `queries.rs`, `shape.rs`, `zir_view.rs`,
//! `zir_view_hash.rs`) covering all lattice combinations, all `ConstVal` and
//! `PrimOp` hashing paths, all `TypeNode` subterm walks, and bounded refusal
//! edges (`design/04-02 §5.2`, `design/04-06 §8`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CallableOperand, ConstraintsCell, DeclRefMeta, E_INTROSPECT_DECL_REQUIRED,
    E_INTROSPECT_UNENUMERABLE, EntailmentVerdict, EnumValue, EvalStage, FieldDesc, IntrospectMeta,
    IntrospectShape, NotReadableReason, ZirNodeKindView, ZirRefReadability, ZirView,
    collect_regular_subterms, extract_constraints_cell, read_callable_residual, read_callable_zir,
    read_level_names, read_type_shape, read_type_values,
};
use zed_domains::{Congruence, FiniteSet, FloatInterval64, IntDomain, Interval};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_types::{FloatDomain, TypeArena, TypeId};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, Node, NodeId, NodeKind,
    ParBoolOp, PortOp, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn introspect_constraints_meet_entails_and_shorthands_edges() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, str_ty) = (a.int_ty, a.str_ty);
    let empty_c = ConstraintsCell::empty_for(int_ty);
    assert_eq!(empty_c.min(), None);
    assert_eq!(empty_c.max(), None);
    assert_eq!(empty_c.range(), None);
    assert_eq!(empty_c.residue(), None);
    assert_eq!(empty_c.min_len(), None);
    assert_eq!(empty_c.max_len(), None);

    let unbounded = extract_constraints_cell(&a, int_ty, None);
    assert_eq!(unbounded.min(), None);
    assert_eq!(unbounded.max(), None);
    assert_eq!(unbounded.range(), None);
    assert_eq!(unbounded.residue(), None);

    // Explicit `len_domain` + `FiniteSet` extraction + `min_len`/`max_len` unbounded high.
    let nonneg_len =
        IntDomain::reduce(Interval::at_least(Int::zero()), Congruence::top(), None).ok_or("l")?;
    let c_str = extract_constraints_cell(&a, str_ty, Some(&nonneg_len));
    assert_eq!(c_str.min_len(), Some(&Int::zero()));
    assert_eq!(c_str.max_len(), None);
    let set_ty = a.int_set(FiniteSet::from_elements([
        Int::from(2i64),
        Int::from(4i64),
        Int::from(6i64),
    ]));
    let c_set = extract_constraints_cell(&a, set_ty, None);
    assert_eq!(c_set.values.as_ref().map(Vec::len), Some(3));

    // `ConstraintsCell::meet` across intervals, congruences, lengths, floats, values, relations, written.
    let mut c1 = ConstraintsCell::empty_for(int_ty);
    c1.interval = Some(Interval::from_i64(0, 10));
    c1.congruence = Some(Congruence::new(Int::from(2i64), Int::zero()));
    c1.length = Some(Interval::from_i64(1, 5));
    c1.floats = Some(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        1.0,
    ))));
    c1.values = Some(vec![Int::from(2i64), Int::from(6i64)]);
    let d_rel1 = Hasher::with_domain("rel.1").finish();
    let d_rel2 = Hasher::with_domain("rel.2").finish();
    let d_wr1 = Hasher::with_domain("wr.1").finish();
    let d_wr2 = Hasher::with_domain("wr.2").finish();
    c1.relations.push(d_rel1);
    c1.written.push(d_wr1);

    let mut c2 = ConstraintsCell::empty_for(int_ty);
    c2.interval = Some(Interval::from_i64(2, 12));
    c2.congruence = Some(Congruence::new(Int::from(3i64), Int::zero()));
    c2.length = Some(Interval::from_i64(2, 8));
    c2.floats = Some(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        1.0,
    ))));
    c2.values = Some(vec![Int::from(6i64), Int::from(12i64)]);
    c2.relations.push(d_rel1);
    c2.relations.push(d_rel2);
    c2.written.push(d_wr1);
    c2.written.push(d_wr2);

    let m12 = c1.meet(&c2).ok_or("non-empty meet")?;
    assert_eq!(m12.min(), Some(&Int::from(6i64)));
    assert_eq!(m12.max(), Some(&Int::from(6i64)));
    assert_eq!(m12.values, Some(vec![Int::from(6i64)]));
    assert_eq!(m12.relations.len(), 2);
    assert_eq!(m12.written.len(), 2);

    // One-sided `Some`/`None` meet + disjoint meet returns `None` (congruence, values, float).
    assert!(c1.meet(&empty_c).is_some());
    assert!(empty_c.meet(&c1).is_some());
    let mut c_odd = ConstraintsCell::empty_for(int_ty);
    c_odd.congruence = Some(Congruence::new(Int::from(2i64), Int::one()));
    assert!(c1.meet(&c_odd).is_none());
    let mut c_disj_vals = ConstraintsCell::empty_for(int_ty);
    c_disj_vals.values = Some(vec![Int::from(99i64)]);
    assert!(c1.meet(&c_disj_vals).is_none());
    let mut c_disj_flt = ConstraintsCell::empty_for(int_ty);
    c_disj_flt.floats = Some(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        9.0,
    ))));
    assert!(c1.meet(&c_disj_flt).is_none());

    // `entails` edge combinations: `None` vs `Some` across interval, congruence (top & non-top), length, float.
    assert_eq!(c1.entails(&empty_c), EntailmentVerdict::Entailed);
    assert_eq!(empty_c.entails(&c1), EntailmentVerdict::Unknown);
    let mut c_top_cong = ConstraintsCell::empty_for(int_ty);
    c_top_cong.congruence = Some(Congruence::top());
    assert_eq!(empty_c.entails(&c_top_cong), EntailmentVerdict::Entailed);
    assert_eq!(empty_c.entails(&c_odd), EntailmentVerdict::Unknown);
    let mut c_len_wide = ConstraintsCell::empty_for(int_ty);
    c_len_wide.length = Some(Interval::from_i64(0, 10));
    assert_eq!(c1.entails(&c_len_wide), EntailmentVerdict::Entailed);
    assert_eq!(empty_c.entails(&c_len_wide), EntailmentVerdict::Unknown);
    let mut c_flt_only = ConstraintsCell::empty_for(int_ty);
    c_flt_only.floats = c1.floats;
    assert_eq!(c1.entails(&c_flt_only), EntailmentVerdict::Entailed);
    assert_eq!(empty_c.entails(&c_flt_only), EntailmentVerdict::Unknown);

    // Round-2 Finding 2 regressions: `ConstraintsCell::{meet, entails}` mutual reduction + `values`/`relations`/`written`!
    let mut c_0_10 = ConstraintsCell::empty_for(int_ty);
    c_0_10.interval = Some(Interval::from_i64(0, 10));
    let mut c_1_5 = ConstraintsCell::empty_for(int_ty);
    c_1_5.interval = Some(Interval::from_i64(1, 5));
    let mut c_val_0_10 = ConstraintsCell::empty_for(int_ty);
    c_val_0_10.values = Some(vec![Int::zero(), Int::from(10i64)]);
    // Exploit A: `int[0..=10].entails(int{0, 10})` MUST be `Unknown` (not `Entailed`).
    assert_eq!(c_0_10.entails(&c_val_0_10), EntailmentVerdict::Unknown);
    // Exploit B: `int[1..=5]` and `int{0, 10}` are 100% disjoint -> `meet == None`, `entails == Refuted`!
    assert!(c_1_5.meet(&c_val_0_10).is_none());
    assert_eq!(c_1_5.entails(&c_val_0_10), EntailmentVerdict::Refuted);
    // Exploit C: `int[1..=1]` vs `int[0 mod 2]` -> `meet == None`, `entails == Refuted`!
    let mut c_1 = ConstraintsCell::empty_for(int_ty);
    c_1.interval = Some(Interval::singleton(Int::one()));
    let mut c_even_only = ConstraintsCell::empty_for(int_ty);
    c_even_only.congruence = Some(Congruence::new(Int::from(2i64), Int::zero()));
    assert!(c_1.meet(&c_even_only).is_none());
    assert_eq!(c_1.entails(&c_even_only), EntailmentVerdict::Refuted);
    // Missing `target.relations` or `target.written` -> `Unknown` (not `Entailed`)!
    let mut c_with_rel = ConstraintsCell::empty_for(int_ty);
    c_with_rel.relations.push(d_rel1);
    assert_eq!(empty_c.entails(&c_with_rel), EntailmentVerdict::Unknown);
    let mut c_with_wr = ConstraintsCell::empty_for(int_ty);
    c_with_wr.written.push(d_wr1);
    assert_eq!(empty_c.entails(&c_with_wr), EntailmentVerdict::Unknown);
    // Positive entailment & finite-interval/congruence enumeration bounds:
    assert_eq!(c_val_0_10.entails(&c_0_10), EntailmentVerdict::Entailed);
    assert_eq!(c_val_0_10.entails(&c_val_0_10), EntailmentVerdict::Entailed);
    let mut c_val_even = ConstraintsCell::empty_for(int_ty);
    c_val_even.values = Some(vec![Int::zero(), Int::from(2i64), Int::from(4i64)]);
    assert_eq!(
        c_val_even.entails(&c_even_only),
        EntailmentVerdict::Entailed
    );
    let mut c_0_4_even = ConstraintsCell::empty_for(int_ty);
    c_0_4_even.interval = Some(Interval::from_i64(0, 4));
    c_0_4_even.congruence = Some(Congruence::new(Int::from(2i64), Int::zero()));
    assert_eq!(c_0_4_even.entails(&c_val_even), EntailmentVerdict::Entailed);
    assert_eq!(empty_c.entails(&c_val_0_10), EntailmentVerdict::Unknown);
    let mut c_unb = ConstraintsCell::empty_for(int_ty);
    c_unb.interval = Some(Interval::at_least(Int::zero()));
    assert_eq!(c_unb.entails(&c_val_0_10), EntailmentVerdict::Unknown);
    Ok(())
}

#[test]
fn introspect_shapes_queries_and_subterms_edges() -> TestRes {
    let mut a = TypeArena::new();
    let (int_ty, bool_ty, rat_ty, str_ty, unit_ty, never_ty, any_ty, bool_t) = (
        a.int_ty,
        a.bool_ty,
        a.rat_ty,
        a.str_ty,
        a.unit,
        a.never,
        a.any,
        a.bool_true,
    );
    let mut i = Interner::new();
    let span = Span::synthetic();
    let mut meta = IntrospectMeta::default();
    let (f_x, f_s, t_a, t_b) = (i.intern("x"), i.intern("s"), i.intern("a"), i.intern("b"));

    // Uncovered `shape.rs` branches: `Any`, `Bool`, `Rat`, `Union` w/o declared_members, `Fn` w/o fn_params,
    // `Inter`, `Diff`, `MuVar` fallback, invalid `TypeId`, and `local` field when `current_unit == None`.
    for (ty, expected) in [
        (any_ty, "_"),
        (bool_ty, "bool"),
        (rat_ty, "rat"),
        (TypeId(999_999), "_"),
    ] {
        assert!(matches!(
            read_type_shape(&mut a, &i, ty, &meta, None),
            IntrospectShape::Scalar { ref name, .. } if name == expected
        ));
    }
    let mu_v = a.mu_var(0);
    assert!(
        matches!(read_type_shape(&mut a, &i, mu_v, &meta, None), IntrospectShape::Scalar { ref name, .. } if name == "_")
    );
    let (aa, ab) = (a.atom(t_a), a.atom(t_b));
    let raw_u = a.union([aa, ab]);
    assert!(
        matches!(read_type_shape(&mut a, &i, raw_u, &meta, None), IntrospectShape::Union { ref members, .. } if members.len() == 2)
    );
    let raw_fn = a.func([int_ty], bool_ty);
    assert!(
        matches!(read_type_shape(&mut a, &i, raw_fn, &meta, None), IntrospectShape::Function { ref params, .. } if params.len() == 1 && params[0].name.is_none())
    );
    let r1 = a.record([(f_x, int_ty)]);
    let raw_fn2 = a.func([bool_ty], int_ty);
    let raw_inter = a.inter([raw_fn, raw_fn2]);
    let raw_diff = a.diff(raw_fn, raw_fn2);
    assert!(matches!(
        read_type_shape(&mut a, &i, raw_inter, &meta, None),
        IntrospectShape::Intersection { .. }
    ));
    assert!(matches!(
        read_type_shape(&mut a, &i, raw_diff, &meta, None),
        IntrospectShape::Intersection { .. }
    ));

    meta.declaring_units.insert(r1, "u.mod".into());
    meta.declared_fields.insert(
        r1,
        vec![FieldDesc {
            key: f_x,
            name: "x".into(),
            value_type: int_ty,
            default_digest: None,
            facet_digests: Vec::new(),
            is_local: true,
        }],
    );
    assert!(matches!(
        read_type_shape(&mut a, &i, r1, &meta, None),
        IntrospectShape::Struct { ref fields, .. } if fields.is_empty()
    ));

    // `read_level_names` with explicit metadata.
    meta.level_names
        .insert(int_ty, vec!["Outer".into(), "Inner".into()]);
    assert_eq!(
        read_level_names(&a, int_ty, &meta),
        vec!["Outer".to_owned(), "Inner".to_owned()]
    );

    // `read_callable_zir` & `read_callable_residual` error propagation on `LocalFnValue`.
    let loc = CallableOperand::LocalFnValue {
        var_name: "f".into(),
    };
    assert_eq!(
        read_callable_zir(&loc, span).expect_err("loc").code.0,
        E_INTROSPECT_DECL_REQUIRED
    );
    assert_eq!(
        read_callable_residual(&loc, EvalStage::CompileTime, span)
            .expect_err("loc")
            .code
            .0,
        E_INTROSPECT_DECL_REQUIRED
    );

    // `read_type_values` edges: `Never`, `Unit`, `BoolLit`, `FiniteSet` (ok + over cap), unbounded `IntDomain`,
    // union/tuple/record cap overflow, unknown `TypeId`, and non-enumerable `Fn`.
    assert_eq!(
        read_type_values(&mut a, &i, never_ty, 8, span).map_err(|d| format!("{d:?}"))?,
        vec![]
    );
    assert_eq!(
        read_type_values(&mut a, &i, unit_ty, 8, span).map_err(|d| format!("{d:?}"))?,
        vec![EnumValue::Unit]
    );
    assert_eq!(
        read_type_values(&mut a, &i, bool_t, 8, span).map_err(|d| format!("{d:?}"))?,
        vec![EnumValue::Bool(true)]
    );
    let fs_ty = a.int_set(FiniteSet::from_elements([
        Int::from(1i64),
        Int::from(3i64),
        Int::from(5i64),
    ]));
    assert_eq!(
        read_type_values(&mut a, &i, fs_ty, 8, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        3
    );
    assert_eq!(
        read_type_values(&mut a, &i, fs_ty, 2, span)
            .expect_err("fs cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let nonneg_ty = a.int_interval(Interval::at_least(Int::zero()));
    assert_eq!(
        read_type_values(&mut a, &i, nonneg_ty, 8, span)
            .expect_err("unb")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let iv_step1 = a.int_interval(Interval::from_i64(0, 2));
    assert_eq!(
        read_type_values(&mut a, &i, iv_step1, 8, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        3
    );
    let pay_inf = a.atom_payload(t_a, int_ty);
    assert_eq!(
        read_type_values(&mut a, &i, pay_inf, 8, span)
            .expect_err("pay")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let pay_cap = a.atom_payload(t_a, iv_step1);
    assert_eq!(
        read_type_values(&mut a, &i, pay_cap, 2, span)
            .expect_err("pay cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let u_cap = a.union([iv_step1, bool_ty]);
    assert_eq!(
        read_type_values(&mut a, &i, u_cap, 2, span)
            .expect_err("u cap2")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    assert_eq!(
        read_type_values(&mut a, &i, u_cap, 3, span)
            .expect_err("u cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let tup_child_cap = a.tuple([iv_step1, bool_ty]);
    assert_eq!(
        read_type_values(&mut a, &i, tup_child_cap, 2, span)
            .expect_err("tc cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let rec_child_cap = a.closed_record([(f_x, iv_step1)]);
    assert_eq!(
        read_type_values(&mut a, &i, rec_child_cap, 2, span)
            .expect_err("rc cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let tup_cap = a.tuple([bool_ty, bool_ty, bool_ty]);
    assert_eq!(
        read_type_values(&mut a, &i, tup_cap, 4, span)
            .expect_err("t cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    let rec_cap = a.closed_record([(f_x, bool_ty), (f_s, iv_step1)]);
    assert_eq!(
        read_type_values(&mut a, &i, rec_cap, 4, span)
            .expect_err("r cap")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    assert_eq!(
        read_type_values(&mut a, &i, TypeId(999_999), 8, span)
            .expect_err("unk")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );
    assert_eq!(
        read_type_values(&mut a, &i, raw_fn, 8, span)
            .expect_err("fn")
            .code
            .0,
        E_INTROSPECT_UNENUMERABLE
    );

    // `collect_regular_subterms` covering every compound `TypeNode` (`Record`, `Array`, `Set`, `Range`, `Diff`, `Morphism`, `Fn`, `Neg`, `Inter`, duplicate).
    let arr_t = a.array(int_ty);
    let set_t = a.set(bool_ty);
    let rng_t = a.finite_range(rat_ty);
    let neg_t = a.neg(str_ty);
    let morph_t = a.bounded_morphism(never_ty, str_ty, int_ty, true);
    let mega = a.tuple([
        r1, arr_t, set_t, rng_t, neg_t, raw_diff, raw_inter, morph_t, raw_fn, int_ty,
    ]);
    let subs = collect_regular_subterms(&mut a, mega);
    assert!(
        subs.contains(&int_ty)
            && subs.contains(&bool_ty)
            && subs.contains(&rat_ty)
            && subs.contains(&str_ty)
    );
    let _ = collect_regular_subterms(&mut a, TypeId(999_999));
    Ok(())
}

fn push_v(m: &mut ZirModule, reg: RegionId, origin: ValueOrigin, ty: ZirType) -> ValueId {
    let vid = ValueId(m.values.len() as u32);
    let _ = m.values.try_push(ValueDef {
        region: reg,
        origin,
        name: None,
    });
    m.edge_facts.push(EdgeFact::typed(ty));
    vid
}

fn push_n(
    m: &mut ZirModule,
    reg: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    ty: ZirType,
) -> (NodeId, ValueId) {
    let s = m.value_pool.len() as u32;
    m.value_pool.extend_from_slice(ins);
    let nid = NodeId(m.nodes.len() as u32);
    let out = push_v(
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
fn zir_view_all_consts_prims_and_nested_region_traversal() -> TestRes {
    let mut i = Interner::new();
    let span = Span::synthetic();
    let (s_tag, s_fld, s_port, s_err) = (
        i.intern("tag"),
        i.intern("fld"),
        i.intern("io"),
        i.intern("err"),
    );
    let mut m = ZirModule::new();
    let (r0, r_sub1, r_sub2) = (RegionId(0), RegionId(1), RegionId(2));
    for k in [RegionKind::Function, RegionKind::Lambda, RegionKind::Lambda] {
        let _ = m.regions.try_push(Region {
            kind: k,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
    }
    let consts = [
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::from(7i64)),
        ConstVal::Rat(Rat::new(Int::from(3i64), Int::from(2i64))?),
        ConstVal::F64(CanonF64::new(2.5)),
        ConstVal::F32(CanonF32::new(1.25)),
        ConstVal::Str("abc".into()),
        ConstVal::Bytes(vec![1, 2, 3]),
        ConstVal::Atom(s_tag),
    ];
    let mut prev_v = Vec::new();
    for (idx, c) in consts.into_iter().enumerate() {
        let _ = m.consts.try_push(c);
        let (_, v) = push_n(
            &mut m,
            r0,
            NodeKind::Const(ConstId(idx as u32)),
            &[],
            ZirType::Int,
        );
        prev_v.push(v);
    }
    let mut cur = prev_v[0];
    for &v in &prev_v[1..] {
        let (_, next) = push_n(
            &mut m,
            r0,
            NodeKind::Prim(PrimOp::Add),
            &[cur, v],
            ZirType::Int,
        );
        cur = next;
    }
    for op in [
        PrimOp::AtomWrap(s_tag),
        PrimOp::AtomIs(s_tag),
        PrimOp::RecordGet(s_fld),
        PrimOp::RecordWith(s_fld),
    ] {
        let (_, next) = push_n(&mut m, r0, NodeKind::Prim(op), &[cur], ZirType::Int);
        cur = next;
    }
    // Unregistered Direct Apply (falls back to `fid.0` hash + missing decl_ref).
    let (_, v_unreg) = push_n(
        &mut m,
        r0,
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(99)),
        },
        &[cur],
        ZirType::Int,
    );
    // Child regions populated so `reachable` traverses `Lambda`, `Gamma`, `Theta`, `ElseHandle` + `PortCall`!
    let (ns1, vs1) = push_n(
        &mut m,
        r_sub1,
        NodeKind::Const(ConstId(2)),
        &[],
        ZirType::Int,
    );
    if let Some(r) = m.regions.get_mut(r_sub1) {
        r.results.push(vs1);
    }
    let (ns2, vs2) = push_n(
        &mut m,
        r_sub2,
        NodeKind::Const(ConstId(3)),
        &[],
        ZirType::Int,
    );
    if let Some(r) = m.regions.get_mut(r_sub2) {
        r.results.push(vs2);
    }
    let (n_lam, v_lam) = push_n(
        &mut m,
        r0,
        NodeKind::Lambda {
            body: r_sub1,
            param_count: 0,
            result_count: 1,
        },
        &[v_unreg],
        ZirType::Unknown,
    );
    let br_s = m.region_pool.len() as u32;
    m.region_pool.push(r_sub1);
    let (_, v_gam) = push_n(
        &mut m,
        r0,
        NodeKind::Gamma {
            branches: IdSpan::new(br_s, 1),
        },
        &[v_lam],
        ZirType::Int,
    );
    let (_, v_th) = push_n(
        &mut m,
        r0,
        NodeKind::Theta { body: r_sub2 },
        &[v_gam],
        ZirType::Int,
    );
    let arm_s = m.else_arm_pool.len() as u32;
    m.else_arm_pool.push(ElseArm {
        atom: s_err,
        handler: r_sub2,
    });
    let (_, v_eh) = push_n(
        &mut m,
        r0,
        NodeKind::ElseHandle {
            body: r_sub1,
            arms: IdSpan::new(arm_s, 1),
            default_arm: Some(r_sub2),
        },
        &[v_th],
        ZirType::Int,
    );
    let (_, v_eh_none) = push_n(
        &mut m,
        r0,
        NodeKind::ElseHandle {
            body: r_sub1,
            arms: IdSpan::EMPTY,
            default_arm: None,
        },
        &[v_eh],
        ZirType::Int,
    );
    let (n_port, v_port) = push_n(
        &mut m,
        r0,
        NodeKind::PortCall {
            port: s_port,
            op: PortOp::Push,
        },
        &[v_eh_none],
        ZirType::Unit,
    );
    if let Some(r) = m.regions.get_mut(r0) {
        r.results.push(v_port);
    }

    let mut view = ZirView::build(&m, &i, Vec::new());
    assert_eq!(view.kind(n_lam), Some(ZirNodeKindView::Lambda(r_sub1)));
    assert_eq!(
        view.kind(n_port),
        Some(ZirNodeKindView::PortCall(PortOp::Push))
    );
    assert_eq!(view.kind(NodeId(9999)), None);
    let reach = view.reachable(r0);
    assert!(reach.contains(&ns1) && reach.contains(&ns2) && reach.contains(&n_port));
    assert!(view.reachable(RegionId(99)).is_empty());
    assert!(view.refs_for_region(r0).is_empty());
    assert!(view.uses(r0, ValueId(9999)).is_empty());
    assert_eq!(
        view.address(n_port, EvalStage::CompileTime, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        64
    );
    assert_eq!(
        ZirRefReadability::Readable(r0),
        ZirRefReadability::Readable(r0)
    );
    // Reverse-topological diamond ZIR module exercising DFS push, cycle/dup skip, and visited skip.
    let mut rev_m = ZirModule::new();
    let rr = RegionId(0);
    let _ = rev_m.regions.try_push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let _ = rev_m.consts.try_push(ConstVal::Int(Int::from(9i64)));
    let v0 = push_v(
        &mut rev_m,
        rr,
        ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        ZirType::Int,
    );
    let v1 = push_v(
        &mut rev_m,
        rr,
        ValueOrigin::NodeOutput {
            node: NodeId(1),
            index: 0,
        },
        ZirType::Int,
    );
    let v2 = push_v(
        &mut rev_m,
        rr,
        ValueOrigin::NodeOutput {
            node: NodeId(2),
            index: 0,
        },
        ZirType::Int,
    );
    let in0 = rev_m.value_pool.len() as u32;
    rev_m.value_pool.extend_from_slice(&[v1, v2]);
    let out0 = rev_m.value_pool.len() as u32;
    rev_m.value_pool.push(v0);
    let _ = rev_m.nodes.try_push(Node {
        region: rr,
        kind: NodeKind::Prim(PrimOp::Add),
        inputs: IdSpan::new(in0, 2),
        outputs: IdSpan::new(out0, 1),
    });
    let in1 = rev_m.value_pool.len() as u32;
    rev_m.value_pool.extend_from_slice(&[v2, v2]);
    let out1 = rev_m.value_pool.len() as u32;
    rev_m.value_pool.push(v1);
    let _ = rev_m.nodes.try_push(Node {
        region: rr,
        kind: NodeKind::Prim(PrimOp::Mul),
        inputs: IdSpan::new(in1, 2),
        outputs: IdSpan::new(out1, 1),
    });
    let out2 = rev_m.value_pool.len() as u32;
    rev_m.value_pool.push(v2);
    let _ = rev_m.nodes.try_push(Node {
        region: rr,
        kind: NodeKind::Const(ConstId(0)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(out2, 1),
    });
    rev_m.node_spans.extend([span, span, span]);
    if let Some(r) = rev_m.regions.get_mut(rr) {
        r.nodes.extend([NodeId(0), NodeId(1), NodeId(2)]);
        r.results.push(v0);
    }
    let rev_view = ZirView::build(
        &rev_m,
        &i,
        vec![DeclRefMeta {
            func_id: FuncId(999),
            unit_name: "u".into(),
            decl_name: "missing_fn".into(),
            written_pos: 0,
            shape_ty: TypeId(0),
            is_foreign_local: false,
            is_bodyless_foreign: false,
        }],
    );
    assert_eq!(
        rev_view.decl_ref(FuncId(999)).map(|r| r.zir),
        Some(ZirRefReadability::NotReadable(
            NotReadableReason::BodylessForeign
        ))
    );
    assert_eq!(
        rev_view.reachable(rr),
        vec![NodeId(2), NodeId(1), NodeId(0)]
    );
    assert_eq!(
        rev_view
            .address(NodeId(0), EvalStage::CompileTime, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        64
    );

    // ParBool node + branches in `ZirView` (`kind`, `reachable`, `address`).
    let mut pb_m = ZirModule::new();
    let _ = pb_m.consts.try_push(ConstVal::Bool(true));
    let root_pb = pb_m
        .regions
        .try_push(Region {
            kind: RegionKind::Function,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        })
        .map_err(|e| format!("{e:?}"))?;
    let b0 = pb_m
        .regions
        .try_push(Region {
            kind: RegionKind::ParBoolBranch,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        })
        .map_err(|e| format!("{e:?}"))?;
    let b1 = pb_m
        .regions
        .try_push(Region {
            kind: RegionKind::ParBoolBranch,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        })
        .map_err(|e| format!("{e:?}"))?;
    let vb0 = push_v(
        &mut pb_m,
        b0,
        ValueOrigin::NodeOutput {
            node: NodeId(0),
            index: 0,
        },
        ZirType::Bool,
    );
    let vb1 = push_v(
        &mut pb_m,
        b1,
        ValueOrigin::NodeOutput {
            node: NodeId(1),
            index: 0,
        },
        ZirType::Bool,
    );
    let vpb = push_v(
        &mut pb_m,
        root_pb,
        ValueOrigin::NodeOutput {
            node: NodeId(2),
            index: 0,
        },
        ZirType::Bool,
    );
    let o0 = pb_m.value_pool.len() as u32;
    pb_m.value_pool.push(vb0);
    let _ = pb_m.nodes.try_push(Node {
        region: b0,
        kind: NodeKind::Const(ConstId(0)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(o0, 1),
    });
    let o1 = pb_m.value_pool.len() as u32;
    pb_m.value_pool.push(vb1);
    let _ = pb_m.nodes.try_push(Node {
        region: b1,
        kind: NodeKind::Const(ConstId(0)),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(o1, 1),
    });
    let br_s = pb_m.region_pool.len() as u32;
    pb_m.region_pool.extend_from_slice(&[b0, b1]);
    let o2 = pb_m.value_pool.len() as u32;
    pb_m.value_pool.push(vpb);
    let _ = pb_m.nodes.try_push(Node {
        region: root_pb,
        kind: NodeKind::ParBool {
            op: ParBoolOp::And,
            full_scan: false,
            branches: IdSpan::new(br_s, 2),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::new(o2, 1),
    });
    pb_m.node_spans.extend([span, span, span]);
    if let Some(r) = pb_m.regions.get_mut(b0) {
        r.nodes.push(NodeId(0));
        r.results.push(vb0);
    }
    if let Some(r) = pb_m.regions.get_mut(b1) {
        r.nodes.push(NodeId(1));
        r.results.push(vb1);
    }
    if let Some(r) = pb_m.regions.get_mut(root_pb) {
        r.nodes.push(NodeId(2));
        r.results.push(vpb);
    }
    let pb_view = ZirView::build(&pb_m, &i, Vec::new());
    assert_eq!(pb_view.kind(NodeId(2)), Some(ZirNodeKindView::ParBool));
    let pb_reach = pb_view.reachable(root_pb);
    assert!(pb_reach.contains(&NodeId(0)) && pb_reach.contains(&NodeId(1)));
    assert_eq!(
        pb_view
            .address(NodeId(2), EvalStage::CompileTime, span)
            .map_err(|d| format!("{d:?}"))?
            .len(),
        64
    );
    Ok(())
}

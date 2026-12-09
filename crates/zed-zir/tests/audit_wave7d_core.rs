//! Regression tests for `zed-zir` core structural invariants:
//! signed-only machine-word RC classification, contification remap/keypath preservation,
//! power-witness validation + iterative deep cert ops, and canonical `finite_set`/`Record` checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp,
    RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath, ValueRepr,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirError,
    ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail, contify_module, plan_module_rc,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dummy_digest(tag: u8) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_u8(tag);
    h.finish()
}

fn id_cert() -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: dummy_digest(1),
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    }
}

fn emit_id_lam(
    b: &mut ModuleBuilder,
    parent: RegionId,
    param_fact: EdgeFact,
) -> Result<ValueId, ZirError> {
    let sp = Span::synthetic();
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(param_fact)])?;
    b.set_region_results(lr, &[lp[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    Ok(
        b.emit_lambda(parent, lr, 1, 1, &[], EdgeFact::typed(fn_ty), sp)?
            .1,
    )
}

#[test]
fn unsigned_high_u64_ints_remain_refcounted_in_rc_plan() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let u64_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0u64), Int::from(u64::MAX)),
    ));
    assert_eq!(u64_fact.value_repr(), ValueRepr::Mixed);
    assert!(u64_fact.needs_rc());

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("dup_u64"),
        &[ParamSpec::new(u64_fact)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let (_, pair) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[ps[0], ps[0]],
        EdgeFact::typed(tup_ty),
        sp,
    )?;
    b.set_region_results(rid, &[pair])?;
    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert!(
        plan.rc_stats().dups >= 1,
        "aliasing `[0, u64::MAX]` integer must emit Dup"
    );
    Ok(())
}

#[test]
fn contify_preserves_remaps_keypaths_and_validator_requires_remap_metadata() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        interner.intern("host"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(f0);
    b.attach_keypath(ValueKeyPath::root(
        p0[0],
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(lam_r, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, add_out) = b.emit_prim(lam_r, PrimOp::Add, &[lam_p[0], c1], int_f.clone(), sp)?;
    b.attach_keypath(ValueKeyPath::derived(
        add_out,
        lam_p[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(c1)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(lam_r, &[add_out])?;
    let (_, lam_v) = b.emit_lambda(r0, lam_r, 1, 1, &[], fn_f, sp)?;
    let (_, call_out) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, p0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r0, &call_out)?;

    let (_, r1, p1) = b.begin_function(
        interner.intern("unrelated_remap"),
        &[ParamSpec::new(map_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.attach_keypath(ValueKeyPath::root(
        p1[0],
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;
    let kf = emit_id_lam(&mut b, r1, int_f)?;
    let (_, re_out) = b.emit_reindex(
        r1,
        p1[0],
        kf,
        None,
        ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert: id_cert(),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::DropExplicit,
            may_collide: false,
            keypath: Some(ValueKeyPath::derived(
                p1[0],
                p1[0],
                LineageTransform::Preserve,
                KeyPath::from_steps(vec![KeyStep::DynamicKey(p1[1])]),
                OriginDescriptor::synthetic(),
            )),
        },
        map_f.clone(),
        sp,
    )?;
    let (_, dis_out) = b.emit_discard(
        r1,
        re_out,
        kf,
        true,
        EmptyLevelPolicy::PreserveEmpty,
        Some(ValueKeyPath::derived(
            re_out,
            re_out,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::SiteRank(1)]),
            OriginDescriptor::synthetic(),
        )),
        map_f,
        sp,
    )?;
    b.set_region_results(r1, &[dis_out])?;

    let orig = b.finish();
    validate_module(&orig)?;
    assert_eq!(orig.remaps.len(), 2);
    assert_eq!(orig.keypaths.len(), 5);

    let (rewritten, stats) = contify_module(&orig)?;
    assert_eq!(stats.lambdas_contified, 1);
    validate_module(&rewritten)?;
    assert_eq!(rewritten.remaps.len(), 2, "contify must preserve remaps");
    assert_eq!(
        rewritten.keypaths.len(),
        5,
        "contify must preserve keypaths"
    );
    assert!(rewritten.remaps.iter().any(|r| {
        matches!(r.op, ZirRemapOp::Discard { top_down: true })
            && r.empty_level_policy == EmptyLevelPolicy::PreserveEmpty
    }));

    let mut stripped = rewritten.clone();
    stripped.remaps.clear();
    assert!(matches!(
        validate_module(&stripped),
        Err(ZirError::InvalidRemap { .. })
    ));
    Ok(())
}

#[test]
fn power_witness_validation_deep_cert_ops_and_canonical_finite_set_and_records() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let sym_a = interner.intern("a");
    let sym_b = interner.intern("b");

    let bad_certs = [
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: dummy_digest(2),
            detail: ZirWitnessDetail::MonotonePower { exp: 0 },
            sub_witnesses: Vec::new(),
        },
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: dummy_digest(3),
            detail: ZirWitnessDetail::MonotonePower { exp: 2 },
            sub_witnesses: Vec::new(),
        },
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: true,
            digest: dummy_digest(4),
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        },
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::ComponentProduct,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: dummy_digest(5),
            detail: ZirWitnessDetail::ComponentProduct { groups: 0 },
            sub_witnesses: Vec::new(),
        },
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::WideningResidue,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: dummy_digest(6),
            detail: ZirWitnessDetail::Residue { output_arity: 0 },
            sub_witnesses: Vec::new(),
        },
        ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Injective,
            requires_collision_atom: false,
            digest: dummy_digest(7),
            detail: ZirWitnessDetail::PiecewiseMonotone { branch_count: 0 },
            sub_witnesses: Vec::new(),
        },
    ];
    for cert in &bad_certs {
        assert!(!cert.verify_structure(), "expected invalid cert: {cert:?}");
    }

    let even_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Injective,
        requires_collision_atom: false,
        digest: dummy_digest(8),
        detail: ZirWitnessDetail::MonotonePower { exp: 2 },
        sub_witnesses: Vec::new(),
    };
    assert!(even_cert.verify_structure());
    for (dom, expect_ok) in [
        (DomainSummary::default(), false),
        (
            DomainSummary {
                finite_set: Some(vec![Int::from(-2)]),
                ..DomainSummary::default()
            },
            true,
        ),
        (
            DomainSummary::from_interval(IntInterval::closed(Int::from(-5), Int::from(5))),
            false,
        ),
        (
            DomainSummary {
                finite_set: Some(vec![Int::from(-2), Int::from(2)]),
                ..DomainSummary::default()
            },
            false,
        ),
        (
            DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100))),
            true,
        ),
    ] {
        let mut b = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let (_, r, ps) = b.begin_function(
            interner.intern("pow"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let kf = emit_id_lam(&mut b, r, int_f.clone().with_domain(dom))?;
        let mut product = id_cert();
        product.entry = ZirCatalogEntry::ComponentProduct;
        product.detail = ZirWitnessDetail::ComponentProduct { groups: 1 };
        product.sub_witnesses.push(even_cert.clone());
        for cert in [even_cert.clone(), product] {
            let (nid, _) = b.emit_prim(r, PrimOp::Reindex, &[ps[0], kf], int_f.clone(), sp)?;
            let info = NodeRemapInfo {
                node: nid,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(cert),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::DropExplicit,
                may_collide: false,
            };
            assert_eq!(b.attach_remap(info).is_ok(), expect_ok);
        }
    }

    // 10,000-deep nested cert exercises iterative Clone, PartialEq, verify_structure, and Drop.
    let mut deep = id_cert();
    for i in 0..10_000u32 {
        deep = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: dummy_digest((i & 0xff) as u8),
            detail: ZirWitnessDetail::Tagged(SymId(i)),
            sub_witnesses: vec![deep],
        };
    }
    assert!(deep.verify_structure());
    let cloned = deep.clone();
    assert_eq!(deep, cloned);
    assert_ne!(deep, id_cert());
    drop(cloned);
    drop(deep);

    for bad_set in [
        vec![Int::from(3), Int::from(1)],
        vec![Int::from(2), Int::from(2)],
    ] {
        let mut b = ModuleBuilder::new();
        let bad_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
            finite_set: Some(bad_set),
            ..DomainSummary::default()
        });
        let (_, r, ps) = b.begin_function(
            interner.intern("bad_fs"),
            &[ParamSpec::new(bad_f)],
            true,
            sp,
        )?;
        b.set_region_results(r, &[ps[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::InvalidEdgeFact { .. })
        ));
    }
    for bad_ty in [
        ZirType::Record(vec![(sym_a, ZirType::Int), (sym_a, ZirType::Bool)]),
        ZirType::Array(Box::new(ZirType::Record(vec![
            (sym_a, ZirType::Int),
            (sym_b, ZirType::Int),
            (sym_a, ZirType::Str),
        ]))),
        ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Record(vec![
                (sym_b, ZirType::Int),
                (sym_b, ZirType::Int),
            ])),
        ),
        ZirType::Function {
            params: vec![ZirType::Record(vec![
                (sym_a, ZirType::Int),
                (sym_a, ZirType::Int),
            ])],
            results: vec![ZirType::Int],
        },
    ] {
        let mut b = ModuleBuilder::new();
        let (_, r, ps) = b.begin_function(
            interner.intern("bad_rec"),
            &[ParamSpec::new(EdgeFact::typed(bad_ty))],
            true,
            sp,
        )?;
        b.set_region_results(r, &[ps[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::InvalidEdgeFact { .. })
        ));
    }
    Ok(())
}

#[test]
fn even_power_needs_a_domain_on_the_lambda_parameter() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int = EdgeFact::typed(ZirType::Int);
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let mut builder = ModuleBuilder::new();
    let (_, body, params) = builder.begin_function(
        interner.intern("pow"),
        &[
            ParamSpec::new(int.clone()),
            ParamSpec::new(EdgeFact::typed(fn_ty)),
        ],
        true,
        span,
    )?;
    let lambda = emit_id_lam(&mut builder, body, int.clone())?;
    for key_fn in [params[1], lambda] {
        let (node, _) = builder.emit_prim(
            body,
            PrimOp::Reindex,
            &[params[0], key_fn],
            int.clone(),
            span,
        )?;
        let mut power = id_cert();
        power.entry = ZirCatalogEntry::StrictMonotone;
        power.invertibility = ZirEdgeInvertibility::Injective;
        power.detail = ZirWitnessDetail::MonotonePower { exp: 2 };
        let info = NodeRemapInfo {
            node,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(power),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::DropExplicit,
            may_collide: false,
        };
        assert!(matches!(
            builder.attach_remap(info),
            Err(ZirError::InvalidRemap { .. })
        ));
    }
    Ok(())
}

#[test]
fn component_product_requires_a_child_per_group() {
    let mut product = id_cert();
    product.entry = ZirCatalogEntry::ComponentProduct;
    product.detail = ZirWitnessDetail::ComponentProduct { groups: 1 };
    assert!(!product.verify_structure());
    product.sub_witnesses.push(id_cert());
    assert!(product.verify_structure());
    product.sub_witnesses.push(id_cert());
    assert!(!product.verify_structure());
}

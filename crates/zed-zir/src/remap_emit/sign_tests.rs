//! Negative controls for even-power coordinate proofs.
#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::{
    ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RegionKind, RemapMoveKind,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirError,
    ZirInjectivityCert, ZirRemapOp, ZirType, ZirWitnessDetail,
};

fn witness(entry: ZirCatalogEntry, detail: ZirWitnessDetail) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        detail,
        invertibility: ZirEdgeInvertibility::Injective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        sub_witnesses: Vec::new(),
    }
}

fn product(reverse: bool) -> ZirInjectivityCert {
    let mut cert = witness(
        ZirCatalogEntry::ComponentProduct,
        ZirWitnessDetail::ComponentProduct { groups: 2 },
    );
    cert.sub_witnesses = vec![
        witness(ZirCatalogEntry::Identity, ZirWitnessDetail::Identity),
        witness(
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotonePower { exp: 2 },
        ),
    ];
    if reverse {
        cert.sub_witnesses.reverse();
    }
    cert
}

#[test]
fn component_power_needs_its_own_projection_domain() -> Result<(), ZirError> {
    let sp = Span::synthetic();
    let nonnegative = DomainSummary::from_interval(IntInterval {
        lo: Some(Int::zero()),
        hi: None,
    });
    let mixed = DomainSummary::from_interval(IntInterval::closed(Int::from(-4), Int::from(4)));
    for domain in [None, Some(mixed), Some(nonnegative.clone())] {
        let accept = domain.as_ref() == Some(&nonnegative);
        let mut b = ModuleBuilder::new();
        let (_, region, ps) = b.begin_function(
            Interner::new().intern("square"),
            &[ParamSpec::new(EdgeFact::unknown())],
            true,
            sp,
        )?;
        let tuple = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
        let (body, key) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(tuple.clone()))],
        )?;
        let int = EdgeFact::typed(ZirType::Int);
        let positive = int.clone().with_domain(nonnegative.clone());
        let (_, first) = b.emit_prim(body, PrimOp::TupleGet(0), &key, positive.clone(), sp)?;
        let mut second_fact = int.clone();
        second_fact.domain = domain;
        let (_, second) = b.emit_prim(body, PrimOp::TupleGet(1), &key, second_fact, sp)?;
        let (_, two) = b.emit_const(body, ConstVal::Int(Int::from(2)), int, sp)?;
        let (_, square) = b.emit_prim(body, PrimOp::Pow, &[second, two], positive, sp)?;
        // Return order differs from input group order. A square is nonnegative even
        // when its base crosses zero.
        let (_, pair) = b.emit_prim(
            body,
            PrimOp::TupleMake,
            &[square, first],
            EdgeFact::typed(tuple.clone()),
            sp,
        )?;
        b.set_region_results(body, &[pair])?;
        let signature = ZirType::Function {
            params: vec![tuple.clone()],
            results: vec![tuple],
        };
        let (_, lambda) = b.emit_lambda(region, body, 1, 1, &[], EdgeFact::typed(signature), sp)?;
        for (cert, valid) in [(product(false), accept), (product(true), false)] {
            let (node, _) = b.emit_prim(
                region,
                PrimOp::Reindex,
                &[ps[0], lambda],
                EdgeFact::unknown(),
                sp,
            )?;
            let result = b.attach_remap(NodeRemapInfo {
                node,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(cert),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::DropExplicit,
                may_collide: false,
            });
            if valid {
                result?;
            } else {
                assert!(matches!(
                    result,
                    Err(ZirError::InvalidRemap {
                        reason: "even monotone power witness requires a one-signed key domain",
                        ..
                    })
                ));
            }
        }
    }
    Ok(())
}

#[test]
fn only_uniform_tuple_unions_share_coordinate_indices() {
    let pair = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    for (ty, arity) in [
        (ZirType::Union(vec![pair.clone(), pair.clone()]), Some(2)),
        (
            ZirType::Union(vec![pair.clone(), ZirType::Tuple(vec![])]),
            None,
        ),
        (ZirType::Union(vec![ZirType::Int, pair]), None),
        (ZirType::Union(vec![]), None),
        (ZirType::Array(Box::new(ZirType::Int)), None),
    ] {
        assert_eq!(super::tuple_arity(&ty), arity);
    }
}

#[test]
fn omitted_and_packed_groups_require_unambiguous_evidence() {
    use super::TupleEvidence;
    let int = EdgeFact::typed(ZirType::Int);
    let mut evidence = TupleEvidence::default();
    let fixed = DomainSummary::from_interval(IntInterval::closed(Int::zero(), Int::zero()));
    let bounded = DomainSummary::from_interval(IntInterval {
        lo: None,
        hi: Some(Int::zero()),
    });
    evidence.projection(0, &int.clone().with_domain(fixed));
    evidence.projection(2, &int.clone().with_domain(bounded));
    evidence.powers.insert((2, 2), true);
    assert!(evidence.proves(4, 2, None));
    assert!(!evidence.proves(4, 2, Some((0, 5))));
    evidence.projection(3, &int);
    assert!(evidence.proves(4, 2, Some((0, 2))));
    assert!(!evidence.proves(4, 2, Some((1, 2))));
    assert!(!evidence.proves(4, 2, None));
    evidence.all_bases.insert(2, true);
    assert!(evidence.proves(4, 2, None));
    evidence.all_bases.insert(2, false);
    assert!(!evidence.proves(4, 2, None));
}

#[test]
fn a_power_needs_a_lambda_with_an_integer_or_tuple_key() {
    use crate::{IdSpan, NodeId, NodeKind, RegionId, ValueId};
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let unknown = EdgeFact::unknown();
    let (_, r, ps) = b
        .begin_function(
            Interner::new().intern("remap"),
            &[ParamSpec::new(unknown.clone())],
            true,
            sp,
        )
        .expect("outer region");
    let (body, key) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(unknown.clone())])
        .expect("key parameter");
    b.set_region_results(body, &key).expect("key result");
    let (lambda, f) = b
        .emit_lambda(r, body, 1, 1, &[], unknown.clone(), sp)
        .expect("key lambda");
    let (node, _) = b
        .emit_prim(r, PrimOp::Reindex, &[ps[0], f], unknown, sp)
        .expect("reindex");
    let module = b.finish();
    let cert = product(false);
    assert!(!super::validate_power_domains(&module, node, &cert));
    assert!(super::lambda_key(&module, NodeId(u32::MAX)).is_none());
    let mut broken = module.clone();
    broken.nodes.get_mut(node).unwrap().inputs = IdSpan::new(0, 1);
    assert!(super::lambda_key(&broken, node).is_none());
    for kind in [
        NodeKind::Prim(PrimOp::TupleMake),
        NodeKind::Lambda {
            body: RegionId(u32::MAX),
            param_count: 1,
            result_count: 1,
        },
    ] {
        let mut broken = module.clone();
        broken.nodes.get_mut(lambda).unwrap().kind = kind;
        assert!(super::lambda_key(&broken, node).is_none());
    }
    for params in [vec![], vec![ValueId(u32::MAX)]] {
        let mut broken = module.clone();
        broken.regions.get_mut(body).unwrap().params = params;
        assert!(super::lambda_key(&broken, node).is_none());
    }
}

#[test]
fn invalid_or_dynamic_projections_cannot_supply_a_group_domain() {
    use crate::{ConstId, IdSpan, NodeId, NodeKind, ValueId, ValueOrigin};
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int = EdgeFact::typed(ZirType::Int);
    let (body, key) = b
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Int,
            ])))],
        )
        .expect("tuple key");
    let (_, non_int) = b
        .emit_const(
            body,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("non-integer index");
    let (literal, two) = b
        .emit_const(body, ConstVal::Int(Int::from(2)), int.clone(), sp)
        .expect("exponent");
    let (get, out_of_bounds) = b
        .emit_prim(body, PrimOp::TupleGet(2), &key, int.clone(), sp)
        .expect("out-of-bounds projection");
    let (_, dynamic) = b
        .emit_prim(body, PrimOp::ArrayGet, &[key[0], key[0]], int.clone(), sp)
        .expect("dynamic index");
    let (_, invalid) = b
        .emit_prim(body, PrimOp::ArrayGet, &[key[0], non_int], int.clone(), sp)
        .expect("non-integer index");
    let (_, square) = b
        .emit_prim(body, PrimOp::Pow, &[out_of_bounds, two], int, sp)
        .expect("power");
    b.set_region_results(body, &[square, dynamic, invalid, square, key[0]])
        .expect("shared results");
    let module = b.finish();
    let roots = module.regions.get(body).unwrap();
    assert!(!super::tuple_evidence(&module, roots, key[0], 1).proves(1, 2, Some((0, 1))));
    assert!(super::literal(&module, square).is_none());
    assert!(super::literal(&module, non_int).is_none());
    assert!(super::projection(&module, key[0], key[0]).is_none());
    assert!(super::producer(&module, ValueId(u32::MAX)).is_none());
    let mut broken = module.clone();
    broken.nodes.get_mut(get).unwrap().inputs = IdSpan::new(u32::MAX, 1);
    assert!(super::projection(&broken, out_of_bounds, key[0]).is_none());
    assert!(!super::tuple_evidence(&broken, roots, key[0], 1).proves(1, 2, None));
    broken.nodes.get_mut(literal).unwrap().kind = NodeKind::Const(ConstId(u32::MAX));
    assert!(super::literal(&broken, two).is_none());
    broken.values.get_mut(two).unwrap().origin = ValueOrigin::NodeOutput {
        node: NodeId(u32::MAX),
        index: 0,
    };
    assert!(super::producer(&broken, two).is_none());
}

//! Edge-case coverage tests for `zed_check::witness` (`cert`, `diag`,
//! `extract`, `algebra`, `piecewise_ast`, and `type_to_key_domain`).

use zed_check::witness::{
    InjectivityCertificate, KeyMapCheckResult, LambdaCheckInputs, WitnessContext,
    build_collision_diag, build_refusal_diag, catalog_entry_name, check_key_lambda,
    check_key_map_expr, format_witness_val, hash_witness_certificate, type_to_key_domain,
};
use zed_domains::{
    CatalogEntry, CollisionCounterexample, Congruence, DomainRefusal, EdgeInvertibility,
    FacetProofGrade, INJECTIVITY_CATALOG_VERSION, InjectivityRefusal, InjectivityWitness,
    IntDomain, Interval, KeyDomain, WitnessDetail, WitnessVal,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

#[test]
fn hash_certificate_covers_every_witness_detail_and_differs() {
    let details = vec![
        WitnessDetail::Identity,
        WitnessDetail::Tagged { tag_id: 7 },
        WitnessDetail::Permutation {
            order: vec![1, 0, 2],
        },
        WitnessDetail::ComponentProduct { groups: 3 },
        WitnessDetail::Residue { output_arity: 4 },
        WitnessDetail::MonotoneIntAffine {
            slope: Int::from(3),
            offset: Int::from(-5),
        },
        WitnessDetail::MonotoneRatAffine {
            slope: Rat::new(Int::from(3), Int::from(2)).unwrap(),
            offset: Rat::from_int(Int::from(-1)),
        },
        WitnessDetail::MonotonePower { exp: 5 },
        WitnessDetail::PiecewiseMonotone { branch_count: 4 },
        WitnessDetail::ContiguousMod {
            modulus: Int::from(16),
        },
        WitnessDetail::EuclideanStride {
            stride: Int::from(64),
        },
        WitnessDetail::EuclideanUnpack {
            divisor: Int::from(8),
        },
        WitnessDetail::AffineRank { rank: 3, rows: 4 },
        WitnessDetail::VerifiedCall {
            target_id: 42,
            grade: FacetProofGrade::CheckedExhaustive,
        },
        WitnessDetail::UniqueField {
            field_id: 9,
            grade: FacetProofGrade::Axiom,
            transactional: true,
        },
    ];
    let mut digests = Vec::new();
    for detail in details {
        let w = InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::Identity,
            invertibility: EdgeInvertibility::Injective,
            requires_collision_atom: false,
            sub_witnesses: Vec::new(),
            detail,
        };
        let cert = InjectivityCertificate::from_witness(w.clone());
        assert!(cert.verify_digest());
        assert_eq!(cert.digest, hash_witness_certificate(&w));
        digests.push(cert.digest);
    }
    // Every single WitnessDetail variant produces a distinct BLAKE3 digest.
    for i in 0..digests.len() {
        for j in (i + 1)..digests.len() {
            assert_ne!(digests[i], digests[j]);
        }
    }

    // Exercise every FacetProofGrade and EdgeInvertibility tag in cert hashing.
    let grades = [
        FacetProofGrade::Axiom,
        FacetProofGrade::CheckedExhaustive,
        FacetProofGrade::Proved,
        FacetProofGrade::Bounded,
        FacetProofGrade::Obligated,
        FacetProofGrade::Assumed,
        FacetProofGrade::Unknown,
    ];
    let invs = [
        EdgeInvertibility::Bijective,
        EdgeInvertibility::Injective,
        EdgeInvertibility::FinitelyInvertible,
        EdgeInvertibility::Backlinked,
    ];
    for &g in &grades {
        for &inv in &invs {
            let w = InjectivityWitness {
                catalog_version: INJECTIVITY_CATALOG_VERSION,
                entry: CatalogEntry::VerifiedFacet,
                invertibility: inv,
                requires_collision_atom: true,
                sub_witnesses: vec![InjectivityWitness {
                    catalog_version: INJECTIVITY_CATALOG_VERSION,
                    entry: CatalogEntry::Identity,
                    invertibility: EdgeInvertibility::Bijective,
                    requires_collision_atom: false,
                    sub_witnesses: Vec::new(),
                    detail: WitnessDetail::Identity,
                }],
                detail: WitnessDetail::VerifiedCall {
                    target_id: 1,
                    grade: g,
                },
            };
            assert!(InjectivityCertificate::from_witness(w).verify_digest());
        }
    }
}

#[test]
fn diag_formatting_all_entries_vals_and_spans() {
    let mut interner = Interner::new();
    let tag_sym = interner.intern("user");

    let all_entries = [
        CatalogEntry::Identity,
        CatalogEntry::TuplePermute,
        CatalogEntry::ComponentProduct,
        CatalogEntry::WideningResidue,
        CatalogEntry::StrictMonotone,
        CatalogEntry::ContiguousMod,
        CatalogEntry::EuclideanPackUnpack,
        CatalogEntry::FullColumnRankAffine,
        CatalogEntry::VerifiedFacet,
    ];
    for e in all_entries {
        assert!(!catalog_entry_name(e).is_empty());
    }

    assert_eq!(
        format_witness_val(&WitnessVal::Int(Int::from(-7)), &interner),
        "-7"
    );
    assert_eq!(
        format_witness_val(
            &WitnessVal::Rat(Rat::new(Int::one(), Int::from(2)).unwrap()),
            &interner
        ),
        "1/2r"
    );
    assert_eq!(
        format_witness_val(&WitnessVal::OpaqueIdx(3), &interner),
        "k3"
    );
    assert_eq!(
        format_witness_val(&WitnessVal::OpaqueVal, &interner),
        "<opaque>"
    );
    assert_eq!(
        format_witness_val(
            &WitnessVal::Tag {
                tag_id: tag_sym.0,
                payload: Box::new(WitnessVal::Tuple(Vec::new())),
            },
            &interner
        ),
        "#user"
    );
    assert_eq!(
        format_witness_val(
            &WitnessVal::Tag {
                tag_id: tag_sym.0,
                payload: Box::new(WitnessVal::Tuple(vec![
                    WitnessVal::Int(Int::from(1)),
                    WitnessVal::Int(Int::from(2)),
                ])),
            },
            &interner
        ),
        "#user((1, 2))"
    );

    let col = CollisionCounterexample {
        first_key: WitnessVal::Int(Int::zero()),
        second_key: WitnessVal::Int(Int::one()),
        shared_output: WitnessVal::Int(Int::from(5)),
        nearest_entry: CatalogEntry::Identity,
        reason: "constant".to_string(),
    };
    let d_no_src = build_collision_diag(Span::synthetic(), &col, &interner, None);
    assert!(d_no_src.repairs.is_empty());
    assert!(d_no_src.notes.iter().any(|n| n.contains("source slice")));

    let d_syn = build_collision_diag(Span::synthetic(), &col, &interner, Some("k -> 5"));
    assert!(d_syn.repairs.is_empty());

    let empty_span = Span::new(FileId(0), BytePos(2), BytePos(2));
    let d_empty = build_collision_diag(empty_span, &col, &interner, Some("k -> 5"));
    assert!(d_empty.repairs.is_empty());

    let oob_span = Span::new(FileId(0), BytePos(0), BytePos(999));
    let d_oob = build_collision_diag(oob_span, &col, &interner, Some("k -> 5"));
    assert!(d_oob.repairs.is_empty());

    let refusal = InjectivityRefusal {
        nearest_entry: CatalogEntry::FullColumnRankAffine,
        domain_refusal: Some(DomainRefusal::coupled_dense_system("3-var dense")),
        reason: "dense core".to_string(),
        repair_hint: "decompose",
    };
    let rd = build_refusal_diag(
        Span::new(FileId(0), BytePos(0), BytePos(4)),
        &refusal,
        Some("expr"),
    );
    assert_eq!(rd.derivation.len(), 3);
    assert_eq!(rd.repairs.len(), 2);
}

#[test]
fn type_to_key_domain_covers_every_type_node() {
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let a1 = interner.intern("a");
    let a2 = interner.intern("b");

    let never = arena.intern(TypeNode::Never);
    let unit = arena.intern(TypeNode::Unit);
    let b_lit = arena.intern(TypeNode::BoolLit(true));
    let atom1 = arena.intern(TypeNode::Atom(a1));
    let atom2 = arena.intern(TypeNode::Atom(a2));
    let b_ty = arena.intern(TypeNode::Bool);
    let r1 = arena.intern(TypeNode::Int(
        IntDomain::reduce(Interval::from_i64(0, 5), Congruence::top(), None).unwrap(),
    ));
    let r2 = arena.intern(TypeNode::Int(
        IntDomain::reduce(Interval::from_i64(6, 10), Congruence::top(), None).unwrap(),
    ));
    let rat = arena.intern(TypeNode::Rat);
    let str_ty = arena.intern(TypeNode::Utf8String);
    let tup = arena.intern(TypeNode::Tuple(vec![r1, b_ty].into()));
    let u_int = arena.intern(TypeNode::Union(vec![r1, r2].into()));
    let u_fin = arena.intern(TypeNode::Union(vec![atom1, atom2, b_ty].into()));
    let u_mix = arena.intern(TypeNode::Union(vec![atom1, str_ty].into()));
    let diff = arena.intern(TypeNode::Diff(r1, r2));
    let inter_int = arena.intern(TypeNode::Inter(vec![str_ty, r1].into()));
    let inter_other = arena.intern(TypeNode::Inter(vec![str_ty, rat].into()));

    assert_eq!(type_to_key_domain(&arena, never), KeyDomain::Finite(0));
    assert_eq!(type_to_key_domain(&arena, unit), KeyDomain::Finite(1));
    assert_eq!(type_to_key_domain(&arena, b_lit), KeyDomain::Finite(1));
    assert_eq!(type_to_key_domain(&arena, atom1), KeyDomain::Finite(1));
    assert_eq!(type_to_key_domain(&arena, b_ty), KeyDomain::Finite(2));
    assert_eq!(
        type_to_key_domain(&arena, rat),
        KeyDomain::Rat { singleton: None }
    );
    assert_eq!(type_to_key_domain(&arena, str_ty), KeyDomain::Unbounded);
    assert!(matches!(type_to_key_domain(&arena, tup), KeyDomain::Tuple(v) if v.len() == 2));
    assert!(matches!(
        type_to_key_domain(&arena, u_int),
        KeyDomain::Int(_)
    ));
    assert_eq!(type_to_key_domain(&arena, u_fin), KeyDomain::Finite(4));
    assert_eq!(type_to_key_domain(&arena, u_mix), KeyDomain::Unbounded);
    assert!(matches!(
        type_to_key_domain(&arena, diff),
        KeyDomain::Int(_)
    ));
    assert!(matches!(
        type_to_key_domain(&arena, inter_int),
        KeyDomain::Int(_)
    ));
    assert_eq!(
        type_to_key_domain(&arena, inter_other),
        KeyDomain::Unbounded
    );
}

#[test]
fn extractor_algebra_blocks_piecewise_and_non_lambda_edges() {
    let src = r#"
not_lam() = 123;
neg_and_cancel() = k -> (k + 1) - 1;
zero_scale() = k -> 0 * k + 5;
rat_ops() = k -> -(k * 2r - 0.5r) + 0r * k;
block_shadow() = k -> {
    x = k;
    x = x * 2 + 1;
    1 + 2;
    x
};
pw_flipped() = k -> if 0 > k { -2 * k } else if 0 <= k { 2 * k + 1 } else { 0 };
pw_gt_le() = k -> if k <= 0 { 2 * k } else if 0 < k { 2 * k + 1 } else { 0 };
pw_no_else() = k -> if k < 0 { k };
tag_empty() = k -> #empty();
tag_multi() = k -> #pair(k[0], k[1]);
opaque_call() = k -> unknown_fn(k);
opaque_index() = k -> unknown_arr[k];
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut arena = TypeArena::new();
    let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));
    let rat_ty = arena.intern(TypeNode::Rat);
    let pair_ty = arena.intern(TypeNode::Tuple(vec![int_ty, int_ty].into()));

    let find_body = |name: &str| {
        parsed
            .top_decls
            .iter()
            .find_map(|&d| match parsed.arena.decl(d) {
                Some(Decl::Function { name: n, body, .. })
                    if interner.resolve(*n) == Some(name) =>
                {
                    Some(*body)
                }
                _ => None,
            })
            .unwrap()
    };

    let run = |name: &str, ty| {
        check_key_lambda(
            LambdaCheckInputs {
                ast: &parsed.arena,
                resolved: &resolved,
                interner: &interner,
                arena: &arena,
                injective_fns: FastHashMap::default(),
                unique_fields: FastHashMap::default(),
                source: Some(src),
            },
            find_body(name),
            ty,
        )
    };

    assert!(matches!(
        run("not_lam", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("neg_and_cancel", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("zero_scale", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("rat_ops", rat_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("block_shadow", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("pw_flipped", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("pw_gt_le", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("pw_no_else", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("tag_empty", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("tag_multi", pair_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("opaque_call", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("opaque_index", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));

    // Direct check_key_map_expr with 2 separate key_params (exercises multi-param coord domains).
    let src2 = "f(a: int, b: int) = (b, a);";
    let parsed2 = parse_module(FileId(0), src2, &mut interner);
    let resolved2 = resolve_unit(
        &parsed2.arena,
        &parsed2.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    assert!(matches!(
        parsed2.arena.decl(parsed2.top_decls[0]),
        Some(Decl::Function { .. })
    ));
    if let Some(Decl::Function { params, body, .. }) = parsed2.arena.decl(parsed2.top_decls[0]) {
        let ctx = WitnessContext {
            ast: &parsed2.arena,
            resolved: &resolved2,
            interner: &interner,
            arena: &arena,
            key_params: vec![
                (params[0].name, None, int_ty),
                (params[1].name, None, int_ty),
            ],
            value_param: None,
            injective_fns: FastHashMap::default(),
            unique_fields: FastHashMap::default(),
        };
        let res2 = check_key_map_expr(&ctx, *body, Span::synthetic(), None);
        assert!(matches!(res2, KeyMapCheckResult::Certified(_)));
    }
}

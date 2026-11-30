//! End-to-end surface Zed tests for the fixed 9-entry injectivity witness
//! catalog, BLAKE3 `InjectivityCertificate` verification, `@injective`
//! annotation collection, and 4-part collision/refusal diagnostics (`R3-02a`).

use zed_check::witness::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, InjectivityCertificate, KeyMapCheckResult,
    LambdaCheckInputs, UniqueFieldInfo, check_key_lambda, collect_injective_annots,
};
use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    IntDomain, Interval, WitnessDetail,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId, TypeNode};

fn check_fn_body_lambda(
    src: &str,
    fn_name: &str,
    build_key_ty: impl FnOnce(&mut TypeArena, &mut Interner) -> TypeId,
    unique_fields_fn: impl FnOnce(
        &mut TypeArena,
        &mut Interner,
        TypeId,
    ) -> FastHashMap<(TypeId, zed_intern::SymId), UniqueFieldInfo>,
) -> KeyMapCheckResult {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let injective_fns =
        collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);

    let target_sym = interner.intern(fn_name);
    let mut body_id: Option<ExprId> = None;
    for &decl_id in &parsed.top_decls {
        let mut cur = decl_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(cur)
            && *name == target_sym
        {
            body_id = Some(*body);
            break;
        }
    }
    assert!(body_id.is_some(), "target function `{fn_name}` not found");
    let lambda_expr = body_id.unwrap_or(ExprId(0));

    let mut arena = TypeArena::new();
    let key_ty = build_key_ty(&mut arena, &mut interner);
    let unique_fields = unique_fields_fn(&mut arena, &mut interner, key_ty);
    check_key_lambda(
        LambdaCheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            arena: &arena,
            injective_fns,
            unique_fields,
            source: Some(src),
        },
        lambda_expr,
        key_ty,
    )
}

fn int_range_ty(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    let dom = IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    arena.intern(TypeNode::Int(dom))
}

fn expect_certified(res: KeyMapCheckResult) -> Result<InjectivityCertificate, String> {
    match res {
        KeyMapCheckResult::Certified(c) => Ok(c),
        other => Err(format!("expected Certified, got {other:?}")),
    }
}

fn no_uniques(
    _: &mut TypeArena,
    _: &mut Interner,
    _: TypeId,
) -> FastHashMap<(TypeId, zed_intern::SymId), UniqueFieldInfo> {
    FastHashMap::default()
}

#[test]
fn surface_entries_1_to_4_identity_tuple_product_and_widening() -> Result<(), String> {
    // Entry 1: identity & tagged injection & constant collision with verified repair.
    let cert = expect_certified(check_fn_body_lambda(
        "f() = k -> k;",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    ))?;
    assert!(cert.verify_digest());
    assert_eq!(cert.catalog_version, INJECTIVITY_CATALOG_VERSION);
    assert_eq!(cert.witness.entry, CatalogEntry::Identity);
    assert_eq!(cert.witness.invertibility, EdgeInvertibility::Bijective);

    let res_tag = check_fn_body_lambda(
        "f() = k -> #user(k);",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_tag,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && matches!(c.witness.detail, WitnessDetail::Tagged { .. })
    ));

    let const_src = "f() = k -> 42;";
    let const_res = check_fn_body_lambda(
        const_src,
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    let KeyMapCheckResult::Collision {
        counterexample,
        diag,
    } = const_res
    else {
        return Err(format!("expected Collision, got {const_res:?}"));
    };
    assert_ne!(counterexample.first_key, counterexample.second_key);
    assert_eq!(diag.code.as_str(), E_REMAP_COLLISION);
    assert!(!diag.derivation.is_empty());
    assert_eq!(diag.repairs.len(), 2);
    let patched = diag.repairs[0]
        .apply(const_src, FileId(0))
        .expect("repair must apply");
    assert!(patched.contains(", k)"));

    // Entry 2: tuple swap via k[1], k[0]
    let res_swap = check_fn_body_lambda(
        "f() = k -> (k[1], k[0]);",
        "f",
        |a, _| {
            let i = a.intern(TypeNode::Int(IntDomain::top()));
            a.intern(TypeNode::Tuple(vec![i, i].into()))
        },
        no_uniques,
    );
    assert!(matches!(
        res_swap,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && c.witness.entry == CatalogEntry::TuplePermute
                && c.witness.invertibility == EdgeInvertibility::Bijective
    ));

    // Entry 3: componentwise product (k[0] mod 10, 2 * k[1] + 1)
    let res_prod = check_fn_body_lambda(
        "f() = k -> (k[0] mod 10, 2 * k[1] + 1);",
        "f",
        |a, _| {
            let i0 = int_range_ty(a, 0, 9);
            let i1 = a.intern(TypeNode::Int(IntDomain::top()));
            a.intern(TypeNode::Tuple(vec![i0, i1].into()))
        },
        no_uniques,
    );
    assert!(matches!(
        res_prod,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && c.witness.entry == CatalogEntry::ComponentProduct
    ));

    // Entry 4: value-dependent widening (k, v) -> (v, k) -> Backlinked, vs (k, v) -> v -> Refused.
    let res_widen = check_fn_body_lambda(
        "f() = (k, v) -> (v, k);",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_widen,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && c.witness.entry == CatalogEntry::WideningResidue
                && c.witness.invertibility == EdgeInvertibility::Backlinked
    ));

    let ref_res = check_fn_body_lambda(
        "f() = (k, v) -> v;",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    let KeyMapCheckResult::Refused { diag: rdiag, .. } = ref_res else {
        return Err(format!("expected Refused, got {ref_res:?}"));
    };
    assert_eq!(rdiag.code.as_str(), E_REMAP_UNPROVED_INJECTIVE);
    assert!(!rdiag.derivation.is_empty());
    assert_eq!(rdiag.repairs.len(), 2);
    Ok(())
}

#[test]
fn surface_entries_5_to_8_monotone_piecewise_mod_pack_and_affine() {
    // Entry 5: affine int, rational, odd power, local block binding, and piecewise if-chain.
    let res_lin = check_fn_body_lambda(
        "f() = k -> { t = 3 * k; t - 7 };",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_lin,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && c.witness.entry == CatalogEntry::StrictMonotone
    ));

    let res_rat = check_fn_body_lambda(
        "f() = k -> 2.5r * k + 1r;",
        "f",
        |a, _| a.intern(TypeNode::Rat),
        no_uniques,
    );
    assert!(matches!(
        res_rat,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && matches!(c.witness.detail, WitnessDetail::MonotoneRatAffine { .. })
    ));

    let res_pow = check_fn_body_lambda(
        "f() = k -> k ^ 3;",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_pow,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && c.witness.detail == WitnessDetail::MonotonePower { exp: 3 }
    ));

    let res_pw = check_fn_body_lambda(
        "f() = k -> if k < 0 { -2 * k } else { 2 * k + 1 };",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_pw,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && c.witness.detail == WitnessDetail::PiecewiseMonotone { branch_count: 2 }
    ));

    let res_pw_col = check_fn_body_lambda(
        "f() = k -> if k < 0 { -k } else { k };",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(res_pw_col, KeyMapCheckResult::Collision { .. }));

    // Entry 6: contiguous mod vs wrap-around collision.
    let res_mod_ok = check_fn_body_lambda(
        "f() = k -> k mod 10;",
        "f",
        |a, _| int_range_ty(a, 0, 9),
        no_uniques,
    );
    assert!(matches!(
        res_mod_ok,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && c.witness.entry == CatalogEntry::ContiguousMod
    ));
    assert!(matches!(
        check_fn_body_lambda(
            "f() = k -> k mod 10;",
            "f",
            |a, _| int_range_ty(a, 0, 10),
            no_uniques,
        ),
        KeyMapCheckResult::Collision { .. }
    ));

    // Entry 7: Euclidean pack & unpack.
    let res_pack = check_fn_body_lambda(
        "f() = k -> k[0] * 16 + k[1];",
        "f",
        |a, _| {
            let i0 = a.intern(TypeNode::Int(IntDomain::top()));
            let i1 = int_range_ty(a, 0, 15);
            a.intern(TypeNode::Tuple(vec![i0, i1].into()))
        },
        no_uniques,
    );
    assert!(matches!(
        res_pack,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest() && c.witness.entry == CatalogEntry::EuclideanPackUnpack
    ));

    let res_unpack = check_fn_body_lambda(
        "f() = k -> (k div 8, k mod 8);",
        "f",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    );
    assert!(matches!(
        res_unpack,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && c.witness.entry == CatalogEntry::EuclideanPackUnpack
                && c.witness.invertibility == EdgeInvertibility::Bijective
    ));

    // Entry 8: Hadamard shear vs singular 2x2.
    let res_aff = check_fn_body_lambda(
        "f() = k -> (k[0] + k[1], k[0] - k[1]);",
        "f",
        |a, _| {
            let i = a.intern(TypeNode::Int(IntDomain::top()));
            a.intern(TypeNode::Tuple(vec![i, i].into()))
        },
        no_uniques,
    );
    assert!(matches!(
        res_aff,
        KeyMapCheckResult::Certified(c)
            if c.verify_digest()
                && c.witness.detail == WitnessDetail::AffineRank { rank: 2, rows: 2 }
    ));

    assert!(matches!(
        check_fn_body_lambda(
            "f() = k -> (k[0] + k[1], 2 * k[0] + 2 * k[1]);",
            "f",
            |a, _| {
                let i = a.intern(TypeNode::Int(IntDomain::top()));
                a.intern(TypeNode::Tuple(vec![i, i].into()))
            },
            no_uniques,
        ),
        KeyMapCheckResult::Collision { .. }
    ));
}

#[test]
fn surface_entry9_annotations_unique_fields_and_cert_tamper_detection() -> Result<(), String> {
    let src = r#"
@injective
enc(x: int) -> int = x + 1;

@bijective
flip(x: int) -> int = -x;

@assume(#injective)
weak(x: int) -> int = x;

use_enc() = k -> enc(k);
use_flip() = k -> flip(k);
use_weak() = k -> weak(k);
"#;

    let c_enc = expect_certified(check_fn_body_lambda(
        src,
        "use_enc",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    ))?;
    assert!(c_enc.verify_digest());
    assert_eq!(c_enc.witness.entry, CatalogEntry::VerifiedFacet);
    assert_eq!(c_enc.witness.invertibility, EdgeInvertibility::Injective);

    let c_flip = expect_certified(check_fn_body_lambda(
        src,
        "use_flip",
        |a, _| a.intern(TypeNode::Int(IntDomain::top())),
        no_uniques,
    ))?;
    assert!(c_flip.verify_digest());
    assert_eq!(c_flip.witness.invertibility, EdgeInvertibility::Bijective);
    assert_ne!(c_enc.digest, c_flip.digest);

    // @assume(#injective) is below proof grade -> Refused!
    assert!(matches!(
        check_fn_body_lambda(
            src,
            "use_weak",
            |a, _| a.intern(TypeNode::Int(IntDomain::top())),
            no_uniques,
        ),
        KeyMapCheckResult::Refused { .. }
    ));

    // Unique field projection (proved & #transactional).
    let c_tx = expect_certified(check_fn_body_lambda(
        "f() = row -> row.email;",
        "f",
        |a, _| a.intern(TypeNode::Utf8String),
        |_, interner, key_ty| {
            let mut map = FastHashMap::default();
            let field = interner.intern("email");
            map.insert(
                (key_ty, field),
                UniqueFieldInfo {
                    field,
                    grade: FacetProofGrade::Unknown,
                    transactional: true,
                },
            );
            map
        },
    ))?;
    assert!(c_tx.verify_digest());
    assert!(c_tx.witness.requires_collision_atom);

    // Tamper detection on InjectivityCertificate.
    let mut tampered_ver: InjectivityCertificate = c_enc.clone();
    tampered_ver.catalog_version = 999;
    assert!(!tampered_ver.verify_digest());

    let mut tampered_detail = c_enc.clone();
    tampered_detail.witness.requires_collision_atom = true;
    assert!(!tampered_detail.verify_digest());
    Ok(())
}

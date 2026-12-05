//! End-to-end surface Zed tests for Catalog Entry 10 (`BitSwizzleAffine`)
//! AST extraction, BLAKE3 certificate hashing, `is_affine` guard propagation,
//! `.rekey` / `reindex` ZIR + `KernelOracle` parity, and negative controls.

use std::error::Error;

use zed_check::witness::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, KeyMapCheckResult, LambdaCheckInputs,
    catalog_entry_name, check_key_lambda, collect_injective_annots,
};
use zed_check::{
    Monotonicity, canonicalize_key_expr, check_module_source, classify_witness_monotonicity,
    elaborate_module_source, lower_cert_to_zir, standard_prelude_with_collections,
};
use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, IntDomain, Interval,
    KeyDomain, KeyExpr, WitnessDetail, WitnessVal, verify_gf2_inverse,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeId, TypeNode};
use zed_zir::{ZirCatalogEntry, ZirWitnessDetail, validate_module};

type TestRes = Result<(), Box<dyn Error>>;

fn check_lambda(
    src: &str,
    key_ty_fn: impl FnOnce(&mut TypeArena) -> TypeId,
) -> Result<KeyMapCheckResult, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let injective_fns =
        collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    let f_sym = interner.intern("f");
    let mut body_id: Option<ExprId> = None;
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did)
            && *name == f_sym
        {
            body_id = Some(*body);
            break;
        }
    }
    let lambda_expr = body_id.ok_or("function f not found")?;
    let mut arena = TypeArena::new();
    let key_ty = key_ty_fn(&mut arena);
    Ok(check_key_lambda(
        LambdaCheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            arena: &arena,
            injective_fns,
            unique_fields: FastHashMap::default(),
            source: Some(src),
        },
        lambda_expr,
        key_ty,
    ))
}

fn int_range_ty(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    let dom = IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    arena.intern(TypeNode::Int(dom))
}

#[test]
fn surface_swizzle_extraction_cert_hashing_and_is_affine_guard() -> TestRes {
    assert!(!catalog_entry_name(CatalogEntry::BitSwizzleAffine).is_empty());

    // 1. Bounded Swizzle(3, 0, 3): `bitXor(k, bitAnd(shr(k, 3), 7))` on int[0..=63].
    let res = check_lambda("f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));", |a| {
        int_range_ty(a, 0, 63)
    })?;
    let KeyMapCheckResult::Certified(cert) = res else {
        return Err(format!("expected Certified for Swizzle(3, 0, 3), got {res:?}").into());
    };
    assert!(cert.verify_digest());
    assert_eq!(cert.catalog_version, INJECTIVITY_CATALOG_VERSION);
    assert_eq!(cert.witness.entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(cert.witness.invertibility, EdgeInvertibility::Bijective);
    assert!(!cert.is_affine(), "non-diagonal swizzle must be non-affine");
    assert_eq!(
        classify_witness_monotonicity(&cert.witness, &KeyDomain::Int(IntDomain::top())),
        Monotonicity::NonMonotone
    );
    let WitnessDetail::BitSwizzle {
        width_bits,
        basis_masks,
        inverse_masks,
        outer_affine,
    } = &cert.witness.detail
    else {
        return Err("expected BitSwizzle detail".into());
    };
    assert_eq!(*width_bits, 6);
    assert_eq!(basis_masks, &vec![1, 2, 4, 9, 18, 36]);
    assert!(outer_affine.is_none());
    assert!(verify_gf2_inverse(6, basis_masks, inverse_masks));

    let dummy_interner = Interner::new();
    let swiz_ke = KeyExpr::BitSwizzle {
        coord: 0,
        width_bits: 6,
        basis_masks: basis_masks.clone(),
        outer_affine: None,
    };
    assert!(canonicalize_key_expr(&swiz_ke, "k", &dummy_interner).is_none());

    let zcert = lower_cert_to_zir(&cert);
    assert_eq!(zcert.entry, ZirCatalogEntry::BitSwizzleAffine);
    assert!(zcert.verify_structure());
    assert!(zcert.is_layout_preserving_bijection());
    assert!(!zcert.is_affine());

    // 2. Unbounded `int` with masked Swizzle(3, 0, 3) lifts to two-level (stride = 64).
    let res_unb = check_lambda("f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));", |a| a.int_ty)?;
    let KeyMapCheckResult::Certified(cert_unb) = res_unb else {
        return Err(format!("expected Certified on unbounded int, got {res_unb:?}").into());
    };
    assert_eq!(cert_unb.witness.entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(cert_unb.witness.invertibility, EdgeInvertibility::Bijective);
    assert!(!cert_unb.is_affine());

    // 3. Bounded `bitXor(k, shr(k, 3))` without explicit mask on int[0..=63].
    let res_nomask = check_lambda("f() = k -> bitXor(k, shr(k, 3));", |a| {
        int_range_ty(a, 0, 63)
    })?;
    assert!(matches!(
        res_nomask,
        KeyMapCheckResult::Certified(c) if c.witness.entry == CatalogEntry::BitSwizzleAffine
    ));

    // 4. Two-level affine + XOR with explicit block locals, `div`/`mod`, `+`/`-` offsets.
    let res_two = check_lambda(
        "f() = k -> { local lo = k mod 64; local hi = k div 64; 128 * hi + 16 + bitXor(lo, bitAnd(shr(lo, 3), 7)) - 4 };",
        |a| a.int_ty,
    )?;
    let KeyMapCheckResult::Certified(cert_two) = res_two else {
        return Err(format!("expected Certified for two-level affine+XOR, got {res_two:?}").into());
    };
    assert_eq!(cert_two.witness.entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(cert_two.witness.invertibility, EdgeInvertibility::Injective);
    assert!(!cert_two.is_affine());

    // 5. Bit-swap via `bitOr`, `shl`, `shr`, `bitAnd` on int[0..=3]: swaps bit 0 and bit 1.
    let res_swap = check_lambda(
        "f() = k -> bitOr(shl(bitAnd(k, 1), 1), bitAnd(shr(k, 1), 1));",
        |a| int_range_ty(a, 0, 3),
    )?;
    let KeyMapCheckResult::Certified(cert_swap) = res_swap else {
        return Err(format!("expected Certified for 2-bit swap, got {res_swap:?}").into());
    };
    assert_eq!(cert_swap.witness.entry, CatalogEntry::BitSwizzleAffine);
    assert!(!cert_swap.is_affine());
    Ok(())
}

#[test]
fn surface_rekey_with_bit_swizzle_zir_and_kernel_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local m = Map((0, 100), (8, 200), (9, 300), (63, 400));
    local sw = m.rekey(k -> bitXor(k, bitAnd(shr(k, 3), 7)));
    local af = m.rekey(k -> k + 1);
    local a = sw[0] else #notFound -> 0;
    local b = sw[9] else #notFound -> 0;
    local c = sw[8] else #notFound -> 0;
    local d = sw[56] else #notFound -> 0;
    local e = af[1] else #notFound -> 0;
    local x = bitOr(shl(bitAnd(a + 1, 1), 1), bitAnd(shr(a + 2, 1), 1));
    a + b + c + d + e + x
};
"#;
    let mut interner = Interner::new();
    let (parsed, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);

    let mut saw_affine = false;
    let mut saw_non_affine = false;
    for idx in 0..parsed.arena.expr_count() {
        if let Some(plan) = typed.remap_plan(ExprId(idx as u32)) {
            if plan.is_affine() {
                saw_affine = true;
            } else {
                saw_non_affine = true;
            }
        }
    }
    assert!(saw_affine, "expected affine RemapPlan for k + 1");
    assert!(saw_non_affine, "expected non-affine RemapPlan for Entry 10");

    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    validate_module(&elab.module)?;
    let swiz_remap = elab
        .module
        .remaps
        .iter()
        .find(|r| {
            r.cert
                .as_ref()
                .is_some_and(|c| c.entry == ZirCatalogEntry::BitSwizzleAffine)
        })
        .ok_or("ZIR module must carry Entry 10 BitSwizzleAffine certificate")?;
    assert!(swiz_remap.is_layout_bijection());
    assert!(
        !swiz_remap.is_affine_layout_bijection(),
        "stride-stepping affine guard must reject Entry 10 XOR swizzle"
    );
    assert!(matches!(
        swiz_remap.cert.as_ref().map(|c| &c.detail),
        Some(ZirWitnessDetail::BitSwizzle { width_bits: 6, .. })
    ));

    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main")?;
    assert_eq!(val, Value::Int(Int::from(1103)));
    Ok(())
}

#[test]
fn surface_swizzle_negative_controls_collision_refusal_and_shadowed_bitxor() -> TestRes {
    let col_res = check_lambda("f() = k -> bitXor(k, bitAnd(k, 1));", |a| {
        int_range_ty(a, 0, 7)
    })?;
    let KeyMapCheckResult::Collision {
        counterexample,
        diag,
    } = col_res
    else {
        return Err(
            format!("expected Collision for rank-deficient bitXor, got {col_res:?}").into(),
        );
    };
    assert_eq!(diag.code, E_REMAP_COLLISION);
    assert_eq!(counterexample.nearest_entry, CatalogEntry::BitSwizzleAffine);
    assert_eq!(counterexample.first_key, WitnessVal::Int(Int::zero()));
    assert_eq!(counterexample.second_key, WitnessVal::Int(Int::one()));
    assert_eq!(counterexample.shared_output, WitnessVal::Int(Int::zero()));

    let ref_res = check_lambda("f() = k -> bitXor(k, shr(k, 3));", |a| a.int_ty)?;
    assert!(matches!(
        ref_res,
        KeyMapCheckResult::Refused { diag, .. } if diag.code == E_REMAP_UNPROVED_INJECTIVE
    ));

    let shadowed_src = r#"
bitXor(a: int, b: int) -> int = 0;
f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));
"#;
    let shadowed_res = check_lambda(shadowed_src, |a| int_range_ty(a, 0, 63))?;
    assert!(
        !matches!(shadowed_res, KeyMapCheckResult::Certified(_)),
        "user-defined shadowed bitXor must never be certified as primitive Entry 10 swizzle"
    );

    let bad_or = check_lambda("f() = k -> bitOr(k, shr(k, 1));", |a| int_range_ty(a, 0, 7))?;
    assert!(matches!(bad_or, KeyMapCheckResult::Refused { .. }));

    let bad_stride = check_lambda(
        "f() = k -> 32 * shr(k, 6) + bitXor(bitAnd(k, 63), bitAnd(shr(bitAnd(k, 63), 3), 7));",
        |a| a.int_ty,
    )?;
    assert!(matches!(
        bad_stride,
        KeyMapCheckResult::Collision { diag, .. } if diag.code == E_REMAP_COLLISION
    ));
    Ok(())
}

#[test]
fn surface_swizzle_extractor_edge_cases() -> TestRes {
    // Nested block shadowing restores outer binding; disjoint `+` equals `bitOr`.
    let nested = check_lambda(
        "f() = k -> { local x = bitAnd(k, 1); local y = { local x = bitAnd(shr(k, 1), 1); x }; shl(x, 1) + y };",
        |a| int_range_ty(a, 0, 3),
    )?;
    assert!(matches!(
        nested,
        KeyMapCheckResult::Certified(c) if c.witness.entry == CatalogEntry::BitSwizzleAffine
    ));

    // Bounded domain excess bits fall through to unbounded `minimal_modified_width`.
    let fallthrough = check_lambda("f() = k -> bitXor(k, shl(bitAnd(k, 1), 4));", |a| {
        int_range_ty(a, 0, 7)
    })?;
    assert!(matches!(
        fallthrough,
        KeyMapCheckResult::Certified(c) if c.witness.entry == CatalogEntry::BitSwizzleAffine
    ));

    // Zero-upper-bound domain `int[0..=0]` and chained `shr(shr(k, 1), 2)`.
    let zero_dom = check_lambda("f() = k -> bitXor(k, bitAnd(shr(shr(k, 1), 2), 0));", |a| {
        int_range_ty(a, 0, 0)
    })?;
    assert!(matches!(zero_dom, KeyMapCheckResult::Certified(_)));

    // Negative lower bound and non-int key domains fall through `bounded_u64_domain_width`.
    let neg_dom = check_lambda("f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));", |a| {
        int_range_ty(a, -4, 4)
    })?;
    assert!(matches!(
        neg_dom,
        KeyMapCheckResult::Certified(c) if c.witness.entry == CatalogEntry::BitSwizzleAffine
    ));
    let bool_dom = check_lambda("f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));", |a| a.bool_ty)?;
    assert!(matches!(bool_dom, KeyMapCheckResult::Refused { .. }));

    let unit_block = check_lambda("f() = k -> { bitXor(k, k); };", |a| a.int_ty)?;
    assert!(matches!(unit_block, KeyMapCheckResult::Collision { .. }));

    // Item 3 surface check: padded two-level diagonal identity MUST report `is_affine() == false`
    // in both `InjectivityCertificate` and lowered `ZirInjectivityCert`.
    let padded_diag = check_lambda("f() = k -> 32 * shr(k, 3) + bitAnd(k, 7);", |a| a.int_ty)?;
    let KeyMapCheckResult::Certified(pad_cert) = padded_diag else {
        return Err(format!("expected Certified for padded diagonal, got {padded_diag:?}").into());
    };
    assert_eq!(pad_cert.witness.entry, CatalogEntry::BitSwizzleAffine);
    assert!(!pad_cert.is_affine());
    assert!(pad_cert.verify_digest());
    let pad_zcert = lower_cert_to_zir(&pad_cert);
    assert!(pad_zcert.verify_structure());
    assert!(!pad_zcert.is_affine());

    // Item 5 hardening: `Resolution::Error` (duplicate/ambiguous `bitXor`) MUST NOT certify.
    let ambig_src = r#"
bitXor(a: int, b: int) -> int = 0;
bitXor(a: int, b: int) -> int = 1;
f() = k -> bitXor(k, bitAnd(shr(k, 3), 7));
"#;
    let ambig_res = check_lambda(ambig_src, |a| int_range_ty(a, 0, 63))?;
    assert!(
        !matches!(ambig_res, KeyMapCheckResult::Certified(_)),
        "ambiguous/error resolution for bitXor must not be certified as primitive Entry 10"
    );

    // Refusal edge cases across `swizzle.rs` and `swizzle_ops.rs` (incl. Round-1 soundness regressions).
    let refusals: &[&str] = &[
        "f() = k -> bitXor(k, 1);",
        "f() = k -> bitXor(k, bitAnd(bitXor(shr(k, 1), shr(k, 63)), 2));",
        "f() = k -> bitXor(k, bitAnd(shr(shr(shr(shr(shr(k, 60), 60), 60), 60), 60), 1));",
        "f() = k -> shl(shr(k, 1), 1);",
        "f() = k -> bitXor(k, bitAnd(shr(shl(k, 5), 5), 1152921504606846976));",
        "f() = k -> bitOr(shr(k, 62), bitAnd(k, 4));",
        "f() = k -> shr(k, 62) + bitAnd(k, 4);",
        "f() = k -> bitAnd(shr(k, 3), 18446744073709551615);",
        "f() = k -> bitAnd(k, 340282366920938463463374607431768211455);",
        "f() = k -> bitOr(k, k);",
        "f() = k -> shr(k, 64);",
        "f() = k -> shl(k, 64);",
        "f() = k -> shl(k, 1);",
        "f() = k -> shl(bitAnd(k, 18446744073709551615), 1);",
        "f() = k -> bitXor(k, bitAnd(shr(k, 3), 7)) + 1;",
        "f() = k -> bitXor(k, bitAnd(shr(k, 3), 7)) * 3;",
        "f() = k -> 64 * shr(k, 6) + 1 - 1;",
        "f() = k -> 64 * shr(k, 6) + bitXor(k, shr(k, 3));",
        "f() = k -> 8 * shr(k, 3) + bitAnd(k, 15);",
        "f() = k -> bitXor(k, k div 3);",
        "f() = k -> { bitXor(k, k); bitXor(k, bitAnd(shr(k, 3), 7)) };",
        "f() = k -> { local a, b = (k, k); bitXor(a, b) };",
        "f() = k -> { _ = k; bitXor(k, bitAnd(shr(k, 3), 7)) };",
        "f() = k -> bitXor(k);",
        "f() = k -> bitXor(k, unknown_var);",
        "f() = k -> bitXor(k, if true { 1 } else { 0 });",
        "f() = k -> 64 * shr(k, 6) + 8 * shr(k, 3);",
    ];
    for src in refusals {
        let res = check_lambda(src, |a| a.int_ty)?;
        assert!(
            matches!(res, KeyMapCheckResult::Refused { .. }),
            "expected Refused for `{src}`, got {res:?}"
        );
    }

    // Shift-overflow collision on bounded `int[0..=1]` (`f(0) == f(1) == 0` under
    // arbitrary-precision integers) must be refused rather than certified bijective.
    let overflow_collision = check_lambda(
        "f() = k -> bitXor(k, bitAnd(shr(shr(shl(shl(k, 63), 1), 63), 1), 1));",
        |a| int_range_ty(a, 0, 1),
    )?;
    assert!(
        matches!(
            overflow_collision,
            KeyMapCheckResult::Refused { ref diag, .. } if diag.code == E_REMAP_UNPROVED_INJECTIVE
        ),
        "shift-overflow collision on int[0..=1] must never certify, got {overflow_collision:?}"
    );
    let mut i_ov = Interner::new();
    let (_, _, ov_typed) = check_module_source(
        FileId(0),
        "f() = Map((0, 10), (1, 20)).rekey(k -> bitXor(k, bitAnd(shr(shr(shl(shl(k, 63), 1), 63), 1), 1)));\n",
        &mut i_ov,
    );
    assert!(
        ov_typed.has_errors(),
        "rekey with shift-overflow collision must fail static injectivity check"
    );

    // Parenthesized swizzle positive control on bounded and unbounded domains.
    let paren_bounded = check_lambda(
        "f() = k -> (bitXor((k), (bitAnd((shr((k), 3)), 7))));",
        |a| int_range_ty(a, 0, 63),
    )?;
    assert!(matches!(
        paren_bounded,
        KeyMapCheckResult::Certified(c)
            if c.witness.entry == CatalogEntry::BitSwizzleAffine
                && c.witness.invertibility == EdgeInvertibility::Bijective
    ));
    let paren_unb = check_lambda(
        "f() = k -> (bitXor((k), (bitAnd((shr((k), 3)), 7))));",
        |a| a.int_ty,
    )?;
    assert!(matches!(
        paren_unb,
        KeyMapCheckResult::Certified(c)
            if c.witness.entry == CatalogEntry::BitSwizzleAffine
                && c.witness.invertibility == EdgeInvertibility::Bijective
    ));
    Ok(())
}

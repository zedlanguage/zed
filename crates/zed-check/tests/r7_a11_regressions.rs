//! Targeted regressions for `zed-check` algebraic theories (reject
//! self-asserted `Axiom` law proofs & hash `law_proofs` into
//! `ModelConformanceKey`) and store schema migrations (reject
//! `RebuildPrimaryKey` matching the runtime migration runner).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    E_STORE_MIGRATION_BREAKING, MigrationMode, MigrationPlan, MigrationStep,
    MigrationTransformKind, StoreBackendKind, StoreColumnSpec, StoreFieldType,
    VersionedStoreSchema, check_schema_migration,
};
use zed_check::theories::{
    ArrowRequirement, CarrierAxiomStatus, ModelDecl, ModelLawProof, ModelOpImpl, TheoryError,
    TheoryEvidenceGrade, TheoryRegistry, semigroup_theory,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn dig(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn semigroup_model(
    interner: &mut Interner,
    arena: &TypeArena,
    grade: TheoryEvidenceGrade,
    is_refuted: bool,
) -> ModelDecl {
    let combine = interner.intern("combine");
    let combine_assoc = interner.intern("combine_assoc");
    ModelDecl {
        name: interner.intern("IntSemi"),
        carrier_ty: arena.int_ty,
        carrier_name: interner.intern("int"),
        carrier_axioms: vec![CarrierAxiomStatus::Valid],
        impl_digest: dig("impl.int.semi.fixed"),
        ops: vec![ModelOpImpl {
            name: combine,
            arrows: vec![ArrowRequirement {
                param_types: vec![arena.int_ty, arena.int_ty],
                guard: None,
                ret_type: arena.int_ty,
                is_failure_arrow: false,
            }],
            via_ufcs: false,
            impl_digest: dig("op.combine"),
            span: sp(),
        }],
        erased_preds: Vec::new(),
        law_proofs: vec![ModelLawProof {
            law_name: combine_assoc,
            grade,
            waiver_reason: None,
            is_refuted,
            counterexample: is_refuted.then(|| "a=1,b=2,c=3".to_owned()),
            witness_digest: dig("wit.assoc"),
            span: sp(),
        }],
        span: sp(),
    }
}

#[test]
fn model_self_asserting_axiom_grade_is_rejected() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp()),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let axiom_model = semigroup_model(&mut interner, &arena, TheoryEvidenceGrade::Axiom, false);
    let errs = reg
        .check_model_conformance(sg, &axiom_model, &arena, &interner)
        .err()
        .ok_or("expected Axiom model proof rejection")?;
    assert!(matches!(errs.as_slice(), [TheoryError::UnprovedLaw { .. }]));

    let proved_model = semigroup_model(&mut interner, &arena, TheoryEvidenceGrade::Proved, false);
    let rep = reg
        .check_model_conformance(sg, &proved_model, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(rep.min_law_grade, TheoryEvidenceGrade::Proved);
    Ok(())
}

#[test]
fn model_conformance_cache_key_includes_law_proofs() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp()),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let good = semigroup_model(&mut interner, &arena, TheoryEvidenceGrade::Proved, false);
    let first = reg
        .check_model_conformance(sg, &good, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(!first.cache_hit);

    let second = reg
        .check_model_conformance(sg, &good, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(second.cache_hit);

    // Same `impl_digest`, but one law proof is now refuted -> MUST miss cache and return `Err`!
    let refuted = semigroup_model(&mut interner, &arena, TheoryEvidenceGrade::Proved, true);
    assert_eq!(refuted.impl_digest, good.impl_digest);
    let errs = reg
        .check_model_conformance(sg, &refuted, &arena, &interner)
        .err()
        .ok_or("expected cache miss and rejection on refuted law proof")?;
    assert!(matches!(errs.as_slice(), [TheoryError::UnprovedLaw { .. }]));
    Ok(())
}

#[test]
fn store_schema_rebuild_primary_key_is_rejected_matching_runtime() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let id = interner.intern("id");
    let email = interner.intern("email");
    let name = interner.intern("users");

    let v1 = VersionedStoreSchema {
        name,
        version: 1,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/users.sql".to_owned(),
        columns: vec![
            StoreColumnSpec::new(id, StoreFieldType::Int64, sp()).primary_key(),
            StoreColumnSpec::new(
                email,
                StoreFieldType::Utf8String { max_len: Some(120) },
                sp(),
            ),
        ],
        unique_indexes: Vec::new(),
        span: sp(),
    };
    let v2 = VersionedStoreSchema {
        name,
        version: 2,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/users.sql".to_owned(),
        columns: vec![
            StoreColumnSpec::new(id, StoreFieldType::Int64, sp()),
            StoreColumnSpec::new(
                email,
                StoreFieldType::Utf8String { max_len: Some(120) },
                sp(),
            )
            .primary_key(),
        ],
        unique_indexes: Vec::new(),
        span: sp(),
    };
    let plan = MigrationPlan {
        from_version: 1,
        to_version: 2,
        mode: MigrationMode::StrictLossless,
        steps: vec![MigrationStep {
            kind: MigrationTransformKind::RebuildPrimaryKey {
                transform_name: interner.intern("rekey_email"),
                injective: true,
            },
            span: sp(),
        }],
        span: sp(),
    };
    let errs = check_schema_migration(&v1, &v2, &plan, &arena, &interner)
        .err()
        .ok_or("expected RebuildPrimaryKey rejection")?;
    assert_eq!(errs.len(), 1);
    assert_eq!(errs[0].code, E_STORE_MIGRATION_BREAKING);
    Ok(())
}

//! Exhaustive `lower_cert_to_zir` witness-detail / proof-grade coverage and
//! punned-remap elaboration test (`R3-02a`).

use std::error::Error;

use zed_check::{
    InjectivityCertificate, LevelNameSource, elaborate_module_source, lower_cert_to_zir,
    propagate_level_names,
};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    InjectivityWitness, WitnessDetail,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{Int, Rat};
use zed_span::FileId;
use zed_zir::ZirWitnessDetail;

type TestRes = Result<(), Box<dyn Error>>;

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn lower_cert_to_zir_covers_all_15_witness_details_catalog_entries_and_grades() -> TestRes {
    let leaf = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::Identity,
        invertibility: EdgeInvertibility::Bijective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::Identity,
    };
    let cases = vec![
        (
            CatalogEntry::Identity,
            EdgeInvertibility::Bijective,
            WitnessDetail::Identity,
            vec![],
        ),
        (
            CatalogEntry::Identity,
            EdgeInvertibility::Injective,
            WitnessDetail::Tagged { tag_id: 1 },
            vec![leaf.clone()],
        ),
        (
            CatalogEntry::TuplePermute,
            EdgeInvertibility::Bijective,
            WitnessDetail::Permutation { order: vec![1, 0] },
            vec![],
        ),
        (
            CatalogEntry::ComponentProduct,
            EdgeInvertibility::Injective,
            WitnessDetail::ComponentProduct { groups: 2 },
            vec![leaf.clone(), leaf],
        ),
        (
            CatalogEntry::WideningResidue,
            EdgeInvertibility::Backlinked,
            WitnessDetail::Residue { output_arity: 2 },
            vec![],
        ),
        (
            CatalogEntry::StrictMonotone,
            EdgeInvertibility::Bijective,
            WitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::from(1),
            },
            vec![],
        ),
        (
            CatalogEntry::StrictMonotone,
            EdgeInvertibility::Bijective,
            WitnessDetail::MonotoneRatAffine {
                slope: Rat::one(),
                offset: Rat::zero(),
            },
            vec![],
        ),
        (
            CatalogEntry::StrictMonotone,
            EdgeInvertibility::Injective,
            WitnessDetail::MonotonePower { exp: 3 },
            vec![],
        ),
        (
            CatalogEntry::StrictMonotone,
            EdgeInvertibility::Injective,
            WitnessDetail::PiecewiseMonotone { branch_count: 2 },
            vec![],
        ),
        (
            CatalogEntry::ContiguousMod,
            EdgeInvertibility::Bijective,
            WitnessDetail::ContiguousMod {
                modulus: Int::from(4),
            },
            vec![],
        ),
        (
            CatalogEntry::EuclideanPackUnpack,
            EdgeInvertibility::Bijective,
            WitnessDetail::EuclideanStride {
                stride: Int::from(8),
            },
            vec![],
        ),
        (
            CatalogEntry::EuclideanPackUnpack,
            EdgeInvertibility::Bijective,
            WitnessDetail::EuclideanUnpack {
                divisor: Int::from(8),
            },
            vec![],
        ),
        (
            CatalogEntry::FullColumnRankAffine,
            EdgeInvertibility::Injective,
            WitnessDetail::AffineRank { rank: 2, rows: 2 },
            vec![],
        ),
        (
            CatalogEntry::VerifiedFacet,
            EdgeInvertibility::Bijective,
            WitnessDetail::VerifiedCall {
                target_id: 3,
                grade: FacetProofGrade::CheckedExhaustive,
            },
            vec![],
        ),
        (
            CatalogEntry::VerifiedFacet,
            EdgeInvertibility::FinitelyInvertible,
            WitnessDetail::UniqueField {
                field_id: 2,
                grade: FacetProofGrade::Proved,
                transactional: true,
            },
            vec![],
        ),
    ];
    for (entry, inv, detail, subs) in cases {
        let cert = InjectivityCertificate::from_witness(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry,
            invertibility: inv,
            requires_collision_atom: false,
            sub_witnesses: subs,
            detail,
        });
        let zir = lower_cert_to_zir(&cert);
        assert!(zir.verify_structure());
    }
    for grade in [
        FacetProofGrade::Axiom,
        FacetProofGrade::CheckedExhaustive,
        FacetProofGrade::Proved,
        FacetProofGrade::Bounded,
        FacetProofGrade::Obligated,
        FacetProofGrade::Assumed,
        FacetProofGrade::Unknown,
    ] {
        let cert = InjectivityCertificate::from_witness(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::VerifiedFacet,
            invertibility: EdgeInvertibility::Injective,
            requires_collision_atom: false,
            sub_witnesses: Vec::new(),
            detail: WitnessDetail::VerifiedCall {
                target_id: 1,
                grade,
            },
        });
        let zir = lower_cert_to_zir(&cert);
        assert!(matches!(zir.detail, ZirWitnessDetail::VerifiedCall { .. }));
    }

    // Exercise `elaborate_module_source` with a punned remap arg (`m.group(f:)`) and `@injective` fn.
    let mut interner = Interner::new();
    let src = r#"
@injective
inc(k: int) -> int = k + 1;
main() -> int = {
    local f = (v: int) -> v mod 2;
    local m = Map((1, 10), (2, 11));
    local g = m.group(f:);
    local r = m.rekey(inc);
    local a = r[2] else #notFound -> 0;
    local b = (g[0] else #notFound -> Map()).count;
    a + b
};
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert_eq!(elab.kernel.eval_entry(&mut interner)?, Some(int_v(11)));
    assert_eq!(
        propagate_level_names(&[LevelNameSource::Explicit("_".to_string())]),
        vec!["_"]
    );
    Ok(())
}

//! Regression tests verifying that [`FiniteLattice`] constructors reject
//! duplicate element names (`new`, `flat`, and `chain`).

#![forbid(unsafe_code)]

use zed_types::facet::{FacetError, FiniteLattice};

#[test]
fn finite_lattice_constructors_reject_duplicate_element_names() {
    let dup_new = FiniteLattice::new(
        vec!["low".to_owned(), "low".to_owned()],
        1,
        vec![true, true, false, true],
        vec![0, 1, 1, 1],
        None,
        None,
        None,
    );
    assert!(
        matches!(
            dup_new,
            Err(FacetError::MalformedLatticeTable { ref detail })
                if detail.contains("duplicate lattice element name `low`")
        ),
        "expected duplicate-name error from FiniteLattice::new, got {dup_new:?}"
    );

    let dup_flat_atoms = FiniteLattice::flat(vec!["even".to_owned(), "even".to_owned()], "top");
    assert!(
        matches!(
            dup_flat_atoms,
            Err(FacetError::MalformedLatticeTable { ref detail })
                if detail.contains("duplicate lattice element name `even`")
        ),
        "expected duplicate-atom error from FiniteLattice::flat, got {dup_flat_atoms:?}"
    );

    let dup_flat_top = FiniteLattice::flat(vec!["even".to_owned(), "top".to_owned()], "top");
    assert!(
        matches!(
            dup_flat_top,
            Err(FacetError::MalformedLatticeTable { ref detail })
                if detail.contains("duplicate lattice element name `top`")
        ),
        "expected atom-vs-top collision error from FiniteLattice::flat, got {dup_flat_top:?}"
    );

    let dup_chain =
        FiniteLattice::chain(vec!["bot".to_owned(), "mid".to_owned(), "bot".to_owned()]);
    assert!(
        matches!(
            dup_chain,
            Err(FacetError::MalformedLatticeTable { ref detail })
                if detail.contains("duplicate lattice element name `bot`")
        ),
        "expected duplicate-name error from FiniteLattice::chain, got {dup_chain:?}"
    );

    // Distinct element names continue to construct and pass 9-law verification.
    let ok_flat = FiniteLattice::flat(vec!["even".to_owned(), "odd".to_owned()], "top");
    assert!(ok_flat.is_ok_and(|lat| lat.verify_laws().is_ok()));
    let ok_chain = FiniteLattice::chain(vec!["bot".to_owned(), "mid".to_owned(), "top".to_owned()]);
    assert!(ok_chain.is_ok_and(|lat| lat.verify_laws().is_ok()));
}

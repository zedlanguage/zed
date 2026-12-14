//! Adversarial regression tests for `crates/zed-types`:
//! - Bug #1: `FiniteLattice::{new, flat, chain}` must reject duplicate `elem_names`
//!   in `O(n)` time so name-to-index bijection is never broken.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_types::{FacetError, FiniteLattice};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn finite_lattice_new_rejects_duplicate_elem_names() -> TestRes {
    let err = FiniteLattice::new(
        vec!["a".to_owned(), "a".to_owned()],
        1,
        vec![true, true, false, true],
        vec![0, 1, 1, 1],
        None,
        None,
        None,
    )
    .expect_err("duplicate elem_names in FiniteLattice::new must be rejected");
    match err {
        FacetError::MalformedLatticeTable { detail } => {
            assert!(
                detail.contains("duplicate lattice element name `a`"),
                "unexpected detail: {detail}"
            );
        }
        other => return Err(format!("expected MalformedLatticeTable, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn finite_lattice_flat_rejects_duplicate_atom_or_top_names() -> TestRes {
    let dup_atoms = FiniteLattice::flat(vec!["x".to_owned(), "x".to_owned()], "top")
        .expect_err("duplicate atoms in FiniteLattice::flat must be rejected");
    assert!(
        matches!(dup_atoms, FacetError::MalformedLatticeTable { ref detail } if detail.contains("`x`")),
        "unexpected error: {dup_atoms:?}"
    );

    let atom_collides_top = FiniteLattice::flat(vec!["top".to_owned()], "top")
        .expect_err("atom colliding with top_name in FiniteLattice::flat must be rejected");
    assert!(
        matches!(
            atom_collides_top,
            FacetError::MalformedLatticeTable { ref detail } if detail.contains("`top`")
        ),
        "unexpected error: {atom_collides_top:?}"
    );

    let ok = FiniteLattice::flat(vec!["a".to_owned(), "b".to_owned()], "top")?;
    assert_eq!(ok.elem_index("a"), Some(0));
    assert_eq!(ok.elem_index("b"), Some(1));
    assert_eq!(ok.elem_index("top"), Some(2));
    Ok(())
}

#[test]
fn finite_lattice_chain_rejects_duplicate_names() -> TestRes {
    let err = FiniteLattice::chain(vec!["lo".to_owned(), "mid".to_owned(), "lo".to_owned()])
        .expect_err("duplicate names in FiniteLattice::chain must be rejected");
    assert!(
        matches!(err, FacetError::MalformedLatticeTable { ref detail } if detail.contains("`lo`")),
        "unexpected error: {err:?}"
    );

    let ok = FiniteLattice::chain(vec!["lo".to_owned(), "mid".to_owned(), "hi".to_owned()])?;
    assert_eq!(ok.len(), 3);
    assert_eq!(ok.elem_index("hi"), Some(2));
    Ok(())
}

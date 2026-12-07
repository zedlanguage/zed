//! Regression tests ensuring open `MuVar` and non-contractive/un-unfolded `Mu`
//! nodes fail closed in DNF normalization & subtyping, and keep the value stack
//! aligned in `atoms.rs`.

#![forbid(unsafe_code)]

use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::{
    EmptyEngine, TypeArena, TypeNode, TypeRefusalKind, atom_tags, extract_atoms, is_disjoint,
    is_empty, is_equiv, is_subtype, normalize_dnf, without_atom_tag, without_atoms,
};

#[test]
fn open_mu_var_is_refused() {
    let mut a = TypeArena::new();
    let x0 = a.mu_var(0);
    let err = is_subtype(&a, a.int_ty, x0).err();
    assert!(matches!(
        err,
        Some(ref r) if r.kind == TypeRefusalKind::RecursiveBudgetExceeded
    ));
    assert!(is_subtype(&a, a.str_ty, x0).is_err());
    assert!(normalize_dnf(&a, x0).is_err());
}

#[test]
fn non_contractive_raw_mu_is_refused() {
    let mut a = TypeArena::new();
    let x0 = a.mu_var(0);
    let raw = a.intern(TypeNode::Mu {
        name: None,
        body: x0,
    });
    assert!(a.unfolded_mu(raw).is_none());
    assert!(is_subtype(&a, a.int_ty, raw).is_err());
    assert!(normalize_dnf(&a, raw).is_err());
}

#[test]
fn closed_mu_still_decides() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut a = TypeArena::new();
    let nil = a.atom(interner.intern("nil"));
    let cons = interner.intern("cons");
    let x0 = a.mu_var(0);
    let pair = a.tuple([a.int_ty, x0]);
    let step = a.atom_payload(cons, pair);
    let body = a.union([nil, step]);
    let list = a.mu(Some(interner.intern("List")), body)?;
    assert!(is_subtype(&a, list, list)?);
    assert!(!is_subtype(&a, a.int_ty, list)?);
    Ok(())
}

#[test]
fn without_atoms_stack_aligned_with_open_mu_var_and_raw_mu() {
    let mut interner = Interner::new();
    let tag = interner.intern("tag");
    let mut a = TypeArena::new();
    let x_int = a.int_interval(Interval::from_i64(0, 10));
    let tag_ty = a.atom(tag);
    let x = a.union([x_int, tag_ty]);
    let y = a.int_interval(Interval::from_i64(5, 20));
    let x0 = a.mu_var(0);
    let u = a.intern(TypeNode::Union(vec![y, x0].into()));
    let t = a.intern(TypeNode::Inter(vec![x, u].into()));
    let got = without_atoms(&mut a, t);
    assert_ne!(got, a.union([x_int, y]));
    let na = a.neg(a.any_atom);
    let s = a.inter([x0, na]);
    let inner = a.union([y, s]);
    assert_eq!(got, a.inter([x_int, inner]));

    // Raw un-unfolded `Mu` containing `Carrier::Atom` must also stay stack-aligned via `filter_opaque`.
    let raw_body = a.intern(TypeNode::Union(vec![x0, tag_ty].into()));
    let raw_mu = a.intern(TypeNode::Mu {
        name: None,
        body: raw_body,
    });
    assert!(a.unfolded_mu(raw_mu).is_none());
    let u2 = a.intern(TypeNode::Union(vec![y, raw_mu].into()));
    let t2 = a.intern(TypeNode::Inter(vec![x, u2].into()));
    let got2 = without_atoms(&mut a, t2);
    let s2 = a.inter([raw_mu, na]);
    let inner2 = a.union([y, s2]);
    assert_eq!(got2, a.inter([x_int, inner2]));

    // KeepAll (`extract_atoms`) and StripTag (`without_atom_tag`) on open `MuVar` and raw `Mu`.
    let kept_var = extract_atoms(&mut a, t);
    let var_atom = a.inter([x0, a.any_atom]);
    assert_eq!(kept_var, a.inter([tag_ty, var_atom]));

    let kept_raw = extract_atoms(&mut a, t2);
    let raw_atom = a.inter([raw_mu, a.any_atom]);
    assert_eq!(kept_raw, a.inter([tag_ty, raw_atom]));

    let bare_tag = a.atom(tag);
    let pay_tag = a.atom_any_payload(tag);
    let both_tag = a.union([bare_tag, pay_tag]);
    let strip_var = without_atom_tag(&mut a, t, tag);
    let var_no_tag = a.diff(x0, both_tag);
    let u_no_tag = a.union([y, var_no_tag]);
    assert_eq!(strip_var, a.inter([x_int, u_no_tag]));

    let strip_raw = without_atom_tag(&mut a, t2, tag);
    let raw_no_tag = a.diff(raw_mu, both_tag);
    let u2_no_tag = a.union([y, raw_no_tag]);
    assert_eq!(strip_raw, a.inter([x_int, u2_no_tag]));

    // Closed Mu with atoms unfolds through `schedule_compound`; raw Mu is opaque in `atom_tags`.
    assert!(atom_tags(&a, raw_mu).is_empty());
    let pair_ty = a.tuple([a.int_ty, x0]);
    let closed_body = a.union([tag_ty, pair_ty]);
    if let Ok(closed_mu) = a.mu(None, closed_body) {
        let stripped_closed = without_atoms(&mut a, closed_mu);
        assert_ne!(stripped_closed, closed_mu);
        assert_eq!(atom_tags(&a, closed_mu), vec![tag]);
    }
}

fn assert_refused<T>(res: Result<T, zed_types::TypeRefusal>) {
    assert!(matches!(
        res,
        Err(ref r) if r.kind == TypeRefusalKind::RecursiveBudgetExceeded
    ));
}

#[test]
fn nested_raw_mu_and_open_mu_var_cannot_bypass_any_fast_path() {
    let mut a = TypeArena::new();
    let x0 = a.mu_var(0);
    let raw = a.intern(TypeNode::Mu {
        name: None,
        body: x0,
    });
    let neg_raw = a.neg(raw);
    let u = a.intern(TypeNode::Union(vec![a.int_ty, raw].into()));
    let arr_raw = a.array(raw);

    // Subtyping fast paths (`full_carriers`, `sub == sup`, `never`, `any`, `carriers`).
    assert_refused(is_subtype(&a, a.int_ty, neg_raw));
    assert_refused(normalize_dnf(&a, neg_raw));
    assert_refused(is_empty(&a, neg_raw));
    assert_refused(is_subtype(&a, a.int_ty, u));
    assert_refused(is_subtype(&a, u, u));
    assert_refused(is_subtype(&a, a.never, u));
    assert_refused(is_subtype(&a, u, a.any));
    assert_refused(is_empty(&a, u));
    assert_refused(is_empty(&a, arr_raw));

    // Equivalence & disjointness fast paths (`a == b`, `never`, disjoint carriers).
    assert_refused(is_equiv(&a, x0, x0));
    assert_refused(is_equiv(&a, raw, raw));
    assert_refused(is_disjoint(&a, a.int_ty, raw));
    assert_refused(is_disjoint(&a, raw, raw));
    assert_refused(is_disjoint(&a, a.never, x0));

    // `is_conj_diff_empty` fast paths (`pos == neg`, `never` in `pos`, `any` in `neg`).
    let mut eng = EmptyEngine::new(&a);
    assert_refused(eng.is_conj_diff_empty(vec![x0], vec![x0]));
    assert_refused(eng.is_conj_diff_empty(vec![a.never, raw], vec![]));
    assert_refused(eng.is_conj_diff_empty(vec![a.int_ty], vec![a.any, raw]));
}

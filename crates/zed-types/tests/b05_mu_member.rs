//! Regression tests for public `mu_group_member` and `mu_group_len` accessors.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_types::TypeArena;

#[test]
fn mu_group_member_and_len_distinguish_same_hint_members() -> Result<(), Box<dyn std::error::Error>>
{
    let mut interner = Interner::new();
    let hint = interner.intern("Node");
    let ta = interner.intern("a");
    let tb = interner.intern("b");
    let mut a = TypeArena::new();
    let x0 = a.mu_var(0);
    let x1 = a.mu_var(1);
    let d0 = a.atom_payload(ta, x1);
    let d1 = a.atom_payload(tb, x0);
    let nil = a.atom(interner.intern("nil"));
    let b0 = a.union([nil, d0]);
    let b1 = a.union([nil, d1]);

    let members = a.mu_group(&[(Some(hint), b0), (Some(hint), b1)])?;
    let (m0, m1) = (members[0], members[1]);
    assert_ne!(m0, m1);
    assert_eq!(a.get(m0), a.get(m1));
    let Some((g0, i0)) = a.mu_group_member(m0) else {
        return Err("missing group metadata for member 0".into());
    };
    let Some((g1, i1)) = a.mu_group_member(m1) else {
        return Err("missing group metadata for member 1".into());
    };
    assert_eq!((g0, i0), (g1, 0));
    assert_eq!(i1, 1);
    assert_eq!(a.mu_group_len(g0), Some(2));
    assert_eq!(a.mu_group_len(g0 + 99), None);
    Ok(())
}

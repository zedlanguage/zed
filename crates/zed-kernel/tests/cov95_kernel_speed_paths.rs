//! Targeted coverage tests for kernel scalar fast paths, bitwise BigInt, and trampolines.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, KernelError, MemoryPorts, Prim, Term, TermArena, TermId, Value,
    eval_with_ports,
};
use zed_num::{Int, Rat};

fn run_term(arena: &TermArena, root: TermId, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    eval_with_ports(
        arena,
        root,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
}

#[test]
fn cov_kernel_bigint_bitwise_ne_is_atom_and_carriers() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // BigInt (> i64::MAX) bitwise BitAnd / BitOr / BitXor / BitNot fallback paths.
    let big_a = Int::from_bigint(Int::from(i64::MAX).as_bigint() + 100u32);
    let big_b = Int::from_bigint(Int::from(i64::MAX).as_bigint() + 55u32);
    let ta = arena.alloc(Term::Lit(Value::Int(big_a.clone())));
    let tb = arena.alloc(Term::Lit(Value::Int(big_b.clone())));
    let t_and = arena.alloc(Term::Prim {
        prim: Prim::BitAnd,
        args: vec![ta, tb],
    });
    let t_or = arena.alloc(Term::Prim {
        prim: Prim::BitOr,
        args: vec![ta, tb],
    });
    let t_xor = arena.alloc(Term::Prim {
        prim: Prim::BitXor,
        args: vec![ta, tb],
    });
    let t_not = arena.alloc(Term::Prim {
        prim: Prim::BitNot,
        args: vec![ta],
    });
    assert_eq!(
        run_term(&arena, t_and, atoms).expect("big and"),
        Value::Int(Int::from_bigint(big_a.as_bigint() & big_b.as_bigint()))
    );
    assert_eq!(
        run_term(&arena, t_or, atoms).expect("big or"),
        Value::Int(Int::from_bigint(big_a.as_bigint() | big_b.as_bigint()))
    );
    assert_eq!(
        run_term(&arena, t_xor, atoms).expect("big xor"),
        Value::Int(Int::from_bigint(big_a.as_bigint() ^ big_b.as_bigint()))
    );
    assert!(matches!(
        run_term(&arena, t_not, atoms).expect("big not"),
        Value::Int(_)
    ));

    // Prim::Ne non-lazy fast path (!eq).
    let t1 = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let t2 = arena.alloc(Term::Lit(Value::Int(Int::from(9))));
    let t_ne1 = arena.alloc(Term::Prim {
        prim: Prim::Ne,
        args: vec![t1, t2],
    });
    let t_ne2 = arena.alloc(Term::Prim {
        prim: Prim::Ne,
        args: vec![t1, t1],
    });
    assert_eq!(
        run_term(&arena, t_ne1, atoms).expect("ne true"),
        Value::Bool(true)
    );
    assert_eq!(
        run_term(&arena, t_ne2, atoms).expect("ne false"),
        Value::Bool(false)
    );

    // Prim::IsAtom: match, mismatch, and type mismatch.
    let tag_sym = interner.intern("my_tag");
    let other_sym = interner.intern("other_tag");
    let t_atom = arena.alloc(Term::Lit(Value::atom(tag_sym)));
    let t_tag_ok = arena.alloc(Term::Lit(Value::atom(tag_sym)));
    let t_tag_no = arena.alloc(Term::Lit(Value::atom(other_sym)));
    let has_ok = arena.alloc(Term::Prim {
        prim: Prim::IsAtom,
        args: vec![t_atom, t_tag_ok],
    });
    let has_no = arena.alloc(Term::Prim {
        prim: Prim::IsAtom,
        args: vec![t1, t_tag_no],
    });
    let has_err = arena.alloc(Term::Prim {
        prim: Prim::IsAtom,
        args: vec![t_atom, t1],
    });
    assert_eq!(
        run_term(&arena, has_ok, atoms).expect("tag ok"),
        Value::Bool(true)
    );
    assert_eq!(
        run_term(&arena, has_no, atoms).expect("tag no"),
        Value::Bool(false)
    );
    assert!(matches!(
        run_term(&arena, has_err, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::IsAtom })
    ));

    // Orderable carriers: Bytes, empty Tuple, Tuple([Rat]), and type mismatch.
    let b1 = arena.alloc(Term::Lit(Value::Bytes(vec![1, 2])));
    let b2 = arena.alloc(Term::Lit(Value::Bytes(vec![1, 3])));
    let b_lt = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![b1, b2],
    });
    assert_eq!(
        run_term(&arena, b_lt, atoms).expect("bytes lt"),
        Value::Bool(true)
    );

    let e_tup = arena.alloc(Term::Lit(Value::Tuple(vec![])));
    let e_le = arena.alloc(Term::Prim {
        prim: Prim::Le,
        args: vec![e_tup, e_tup],
    });
    assert_eq!(
        run_term(&arena, e_le, atoms).expect("empty tuple le"),
        Value::Bool(true)
    );

    let r1 = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Rat(
        Rat::new(Int::from(1), Int::from(2)).expect("rat"),
    )])));
    let r2 = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Rat(
        Rat::new(Int::from(3), Int::from(4)).expect("rat"),
    )])));
    let r_lt = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![r1, r2],
    });
    assert_eq!(
        run_term(&arena, r_lt, atoms).expect("rat tuple lt"),
        Value::Bool(true)
    );

    // Type mismatches on fast unary/binary paths + invalid TermId + unbound var.
    let bad_neg = arena.alloc(Term::Prim {
        prim: Prim::Neg,
        args: vec![b1],
    });
    assert!(matches!(
        run_term(&arena, bad_neg, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Neg })
    ));
    let bad_add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t1, b1],
    });
    assert!(matches!(
        run_term(&arena, bad_add, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    let unbound = arena.alloc(Term::Var(interner.intern("missing_var")));
    assert!(matches!(
        run_term(&arena, unbound, atoms),
        Err(KernelError::UnboundVar(_))
    ));
    assert!(matches!(
        run_term(&arena, TermId(99999), atoms),
        Err(KernelError::InvalidTerm(_))
    ));
}

#[test]
fn cov_kernel_trampoline_empty_and_false_predicates() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(0)), Value::Int(Int::from(10)));
    fam.insert(Value::Int(Int::from(1)), Value::Int(Int::from(20)));
    let t_fam = arena.alloc(Term::Lit(Value::Family(fam)));

    // Predicate `|x| false` for Any/Find/All trampoline termination branches.
    let px = interner.intern("x");
    let t_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let pred_false = arena.alloc(Term::Lambda {
        params: vec![px],
        body: t_false,
    });
    let t_any = arena.alloc(Term::Prim {
        prim: Prim::Any,
        args: vec![t_fam, pred_false],
    });
    let t_find = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![t_fam, pred_false],
    });
    let t_all = arena.alloc(Term::Prim {
        prim: Prim::All,
        args: vec![t_fam, pred_false],
    });
    assert_eq!(
        run_term(&arena, t_any, atoms).expect("any false"),
        Value::Bool(false)
    );
    assert_eq!(
        run_term(&arena, t_find, atoms).expect("find none"),
        Value::atom(atoms.none)
    );
    assert_eq!(
        run_term(&arena, t_all, atoms).expect("all false"),
        Value::Bool(false)
    );

    // Index with atom key propagates the atom.
    let err_atom = arena.alloc(Term::Lit(Value::atom(atoms.none)));
    let t_idx_atom = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![t_fam, err_atom],
    });
    assert_eq!(
        run_term(&arena, t_idx_atom, atoms).expect("idx atom"),
        Value::atom(atoms.out_of_bounds)
    );
}

#[test]
fn cov_kernel_lazy_ne_and_range_at_atom() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // Lazy range compared with Prim::Ne hits !eq on materialized lazy path.
    let t_rng = arena.alloc(Term::Lit(Value::Range(zed_kernel::IntRange::half_open(
        Int::from(0),
        Int::from(3),
    ))));
    let t_two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let t_lazy = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![t_rng, t_two],
    });
    let t_empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let t_ne = arena.alloc(Term::Prim {
        prim: Prim::Ne,
        args: vec![t_lazy, t_empty],
    });
    assert_eq!(
        run_term(&arena, t_ne, atoms).expect("lazy ne"),
        Value::Bool(true)
    );

    // Prim::At on Value::Range via var-index fast path with atom key propagates the atom.
    let v_rng = interner.intern("r");
    let t_vr = arena.alloc(Term::Var(v_rng));
    let t_atom = arena.alloc(Term::Lit(Value::atom(atoms.none)));
    let t_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![t_vr, t_atom],
    });
    let t_let = arena.alloc(Term::Let {
        name: v_rng,
        value: t_rng,
        body: t_at,
    });
    assert_eq!(
        run_term(&arena, t_let, atoms).expect("range at atom"),
        Value::atom(atoms.none)
    );

    // Uncomparable values (two closures) hit TypeMismatch on Prim::Eq
    let vx = interner.intern("x");
    let t_vx = arena.alloc(Term::Var(vx));
    let t_id = arena.alloc(Term::Lambda {
        params: vec![vx],
        body: t_vx,
    });
    let t_eq_clo = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![t_id, t_id],
    });
    assert!(matches!(
        run_term(&arena, t_eq_clo, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Eq })
    ));
    // Lazy seq vs closure hits TypeMismatch after materialize_finite_lazy_deep
    let t_eq_lazy_clo = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![t_lazy, t_id],
    });
    assert!(matches!(
        run_term(&arena, t_eq_lazy_clo, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Eq })
    ));
    // Wrong arity (1 arg) on Prim::Eq hits eval_prim_after_args TypeMismatch branch
    let t_eq_1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![t_two],
    });
    assert!(matches!(
        run_term(&arena, t_eq_1, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Eq })
    ));
}

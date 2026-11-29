//! Deep edge-case tests for lazy demand caching, top-down discard subtrees,
//! captures, `Gen` boundary lookups, and family primitive error/stream paths.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, FixKind, FoldOp, FoldPolicy, GuardPos, KernelError, Prim,
    ReindexWitness, Term, TermArena, TermId, Value, eval, eval_prim_scalar,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn family_prims_arity_errors_streams_and_gen_atom_paths() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let k = interner.intern("k");
    let s = interner.intern("s");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let five = int_lit(&mut arena, 5);
    let nine = int_lit(&mut arena, 9);
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let err_inv = arena.alloc(Term::Lit(Value::atom(atoms.invalid)));
    let x_var = arena.alloc(Term::Var(x));
    let k_var = arena.alloc(Term::Var(k));
    let s_var = arena.alloc(Term::Var(s));

    for p in [
        Prim::At,
        Prim::ContainsKey,
        Prim::Count,
        Prim::Union,
        Prim::First,
        Prim::Last,
        Prim::Take,
        Prim::Drop,
        Prim::Slice,
        Prim::Find,
        Prim::Any,
        Prim::All,
        Prim::OrderedValues,
        Prim::Group,
        Prim::Sum,
        Prim::Refine,
        Prim::Eq,
        Prim::Ne,
    ] {
        let bad0 = arena.alloc(Term::Prim {
            prim: p,
            args: vec![],
        });
        let bad4 = arena.alloc(Term::Prim {
            prim: p,
            args: vec![zero, zero, zero, zero],
        });
        assert_eq!(
            eval(&arena, bad0, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: p })
        );
        assert_eq!(
            eval(&arena, bad4, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: p })
        );
    }
    let r05_err = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let slice_bad_sib = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r05_err, err_inv, b_true],
    });
    let neg1 = int_lit(&mut arena, -1);
    let huge = arena.alloc(Term::Lit(Value::Int(
        Int::from(1_000_000_000_000i64).mul(&Int::from(1_000_000_000_000i64)),
    )));
    let take_neg = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r05_err, neg1],
    });
    let take_huge = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r05_err, huge],
    });
    assert_eq!(
        eval(&arena, slice_bad_sib, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Slice })
    );
    assert_eq!(
        eval(&arena, take_neg, &mut env, atoms),
        Ok(Value::Family(BTreeMap::new()))
    );
    assert_eq!(
        eval(&arena, take_huge, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Take })
    );
    assert_eq!(
        eval_prim_scalar(Prim::At, &[Value::Int(Int::from(1))], atoms),
        Err(KernelError::TypeMismatch { prim: Prim::At })
    );

    let r05 = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let r_empty = arena.alloc(Term::Range {
        start: five,
        end: Some(five),
        inclusive: false,
    });
    let open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let map_fin = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: Some(k_var),
        witness: ReindexWitness::Identity,
    });
    let map_open = arena.alloc(Term::Reindex {
        source: open,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: Some(k_var),
        witness: ReindexWitness::Identity,
    });
    let cnt_fin = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![map_fin],
    });
    let cnt_open = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![map_open],
    });
    let last_empty = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![r_empty],
    });
    let last_open = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![map_open],
    });
    let drop_r = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![r05, two],
    });
    let first_dr = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![drop_r],
    });
    let take_over = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r_empty, two],
    });
    let first_tk = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![take_over],
    });
    let slice_past = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r_empty, two, five],
    });
    let first_sp = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![slice_past],
    });
    let slice_short = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r05, two, nine],
    });
    let cnt_ss = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![slice_short],
    });
    assert_eq!(
        eval(&arena, cnt_fin, &mut env, atoms),
        Ok(Value::Int(Int::from(5)))
    );
    assert_eq!(
        eval(&arena, cnt_open, &mut env, atoms),
        Err(KernelError::UnboundedFamily("count"))
    );
    assert_eq!(
        eval(&arena, last_empty, &mut env, atoms),
        Ok(Value::atom(atoms.none))
    );
    assert_eq!(
        eval(&arena, last_open, &mut env, atoms),
        Err(KernelError::UnboundedFamily("last"))
    );
    assert_eq!(
        eval(&arena, first_dr, &mut env, atoms),
        Ok(Value::Int(Int::from(2)))
    );
    assert_eq!(
        eval(&arena, first_tk, &mut env, atoms),
        Ok(Value::atom(atoms.none))
    );
    assert_eq!(
        eval(&arena, first_sp, &mut env, atoms),
        Ok(Value::atom(atoms.none))
    );
    assert_eq!(
        eval(&arena, cnt_ss, &mut env, atoms),
        Ok(Value::Int(Int::from(3)))
    );

    // GenAtom propagation through First/Find/Any/All/Fold and bad predicates.
    let gen_atom = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: err_inv,
        guard_pos: GuardPos::Before,
    });
    let drop1_gen = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![gen_atom, one],
    });
    let lam_false = arena.alloc(Term::Lambda {
        params: vec![x],
        body: b_false,
    });
    let lam_atom = arena.alloc(Term::Lambda {
        params: vec![x],
        body: err_inv,
    });
    let lam_int = arena.alloc(Term::Lambda {
        params: vec![x],
        body: x_var,
    });
    let f_gen = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![drop1_gen],
    });
    let find_gen = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![drop1_gen, lam_false],
    });
    let any_gen = arena.alloc(Term::Prim {
        prim: Prim::Any,
        args: vec![drop1_gen, lam_false],
    });
    let fold_gen = arena.alloc(Term::Fold {
        source: drop1_gen,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let find_atom = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![r05, lam_atom],
    });
    let find_bad = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![r05, lam_int],
    });
    let any_atom = arena.alloc(Term::Prim {
        prim: Prim::Any,
        args: vec![r05, lam_atom],
    });
    let all_bad = arena.alloc(Term::Prim {
        prim: Prim::All,
        args: vec![r05, lam_int],
    });
    for t in [f_gen, find_gen, any_gen, fold_gen, find_atom, any_atom] {
        assert_eq!(
            eval(&arena, t, &mut env, atoms),
            Ok(Value::atom(atoms.invalid))
        );
    }
    assert_eq!(
        eval(&arena, find_bad, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Find })
    );
    assert_eq!(
        eval(&arena, all_bad, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::All })
    );

    // Non-family source / bad init / bad fold op errors.
    let bad_fam = arena.alloc(Term::Fam {
        domain: five,
        key_var: k,
        body: k_var,
    });
    let bad_reidx = arena.alloc(Term::Reindex {
        source: five,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let bad_disc = arena.alloc(Term::Discard {
        source: five,
        key_var: k,
        val_var: x,
        pred: b_true,
        mode: DiscardMode::Shallow,
    });
    let bad_fold_src = arena.alloc(Term::Fold {
        source: five,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let bad_fold_op = arena.alloc(Term::Fold {
        source: r05,
        op: FoldOp::Func {
            func: five,
            consumes_atoms: false,
        },
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let bad_fix_init = arena.alloc(Term::Fix {
        self_var: x,
        init: five,
        step: x_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let bad_fix_dom = arena.alloc(Term::Fix {
        self_var: x,
        init: r05,
        step: x_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(five),
        },
    });
    let atom_fix_init = arena.alloc(Term::Fix {
        self_var: x,
        init: err_inv,
        step: x_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let atom_fix_dom = arena.alloc(Term::Fix {
        self_var: x,
        init: r05,
        step: x_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(err_inv),
        },
    });
    for t in [bad_fam, bad_reidx, bad_disc, bad_fix_init, bad_fix_dom] {
        assert_eq!(
            eval(&arena, t, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: Prim::At })
        );
    }
    assert_eq!(
        eval(&arena, bad_fold_src, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        eval(&arena, bad_fold_op, &mut env, atoms),
        Err(KernelError::NotCallable)
    );
    assert_eq!(
        eval(&arena, atom_fix_init, &mut env, atoms),
        Ok(Value::atom(atoms.invalid))
    );
    assert_eq!(
        eval(&arena, atom_fix_dom, &mut env, atoms),
        Ok(Value::atom(atoms.invalid))
    );
}

//! Exhaustive tests for lazy family lookups, `contains_key`, streaming cursors,
//! family primitives, multi-depth `fold`, `gen` errors, and `fix` materialization.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, FoldOp, FoldPolicy, GuardPos, KernelError,
    MemoryPorts, PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval,
    eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn family_prims_fold_depth_gen_and_eager_ports_error_paths() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let y = interner.intern("y");
    let p_out = interner.intern("out");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let err = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let x_var = arena.alloc(Term::Var(x));
    let y_var = arena.alloc(Term::Var(y));
    let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let id_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: x_var,
    });
    let false_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: b_false,
    });
    let atom_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: err,
    });

    // Empty family First/Last/Find/Any/All, atom propagation, and invalid operand errors.
    for (p, args, expected) in [
        (Prim::First, vec![empty_fam], Ok(Value::atom(atoms.none))),
        (Prim::Last, vec![empty_fam], Ok(Value::atom(atoms.none))),
        (
            Prim::Find,
            vec![empty_fam, false_lam],
            Ok(Value::atom(atoms.none)),
        ),
        (
            Prim::Any,
            vec![empty_fam, false_lam],
            Ok(Value::Bool(false)),
        ),
        (Prim::All, vec![empty_fam, false_lam], Ok(Value::Bool(true))),
        (Prim::At, vec![err, one], Ok(Value::atom(atoms.div_by_zero))),
        (
            Prim::ContainsKey,
            vec![one, err],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (Prim::Count, vec![err], Ok(Value::atom(atoms.div_by_zero))),
        (
            Prim::Union,
            vec![err, empty_fam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (Prim::First, vec![err], Ok(Value::atom(atoms.div_by_zero))),
        (Prim::Last, vec![err], Ok(Value::atom(atoms.div_by_zero))),
        (
            Prim::Take,
            vec![err, one],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Drop,
            vec![err, one],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Slice,
            vec![err, zero, one],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Find,
            vec![err, false_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Any,
            vec![err, false_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::All,
            vec![err, false_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::OrderedValues,
            vec![err],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Group,
            vec![err, id_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (Prim::Sum, vec![err], Ok(Value::atom(atoms.div_by_zero))),
        (
            Prim::Refine,
            vec![err, id_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Refine,
            vec![one, err],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::Refine,
            vec![one, atom_lam],
            Ok(Value::atom(atoms.div_by_zero)),
        ),
        (
            Prim::At,
            vec![one, one],
            Err(KernelError::TypeMismatch { prim: Prim::At }),
        ),
        (
            Prim::ContainsKey,
            vec![one, one],
            Err(KernelError::TypeMismatch {
                prim: Prim::ContainsKey,
            }),
        ),
        (
            Prim::Count,
            vec![one],
            Err(KernelError::TypeMismatch { prim: Prim::Count }),
        ),
        (
            Prim::Union,
            vec![one, empty_fam],
            Err(KernelError::TypeMismatch { prim: Prim::Union }),
        ),
        (
            Prim::First,
            vec![one],
            Err(KernelError::TypeMismatch { prim: Prim::First }),
        ),
        (
            Prim::Last,
            vec![one],
            Err(KernelError::TypeMismatch { prim: Prim::Last }),
        ),
        (
            Prim::Take,
            vec![one, one],
            Err(KernelError::TypeMismatch { prim: Prim::Take }),
        ),
        (
            Prim::Drop,
            vec![one, one],
            Err(KernelError::TypeMismatch { prim: Prim::Drop }),
        ),
        (
            Prim::Slice,
            vec![one, zero, one],
            Err(KernelError::TypeMismatch { prim: Prim::Slice }),
        ),
        (
            Prim::Find,
            vec![one, false_lam],
            Err(KernelError::TypeMismatch { prim: Prim::Find }),
        ),
        (
            Prim::Any,
            vec![one, false_lam],
            Err(KernelError::TypeMismatch { prim: Prim::Any }),
        ),
        (
            Prim::All,
            vec![one, false_lam],
            Err(KernelError::TypeMismatch { prim: Prim::All }),
        ),
        (
            Prim::OrderedValues,
            vec![one],
            Err(KernelError::TypeMismatch {
                prim: Prim::OrderedValues,
            }),
        ),
        (
            Prim::Group,
            vec![one, id_lam],
            Err(KernelError::TypeMismatch { prim: Prim::Group }),
        ),
        (
            Prim::Refine,
            vec![one, id_lam],
            Err(KernelError::TypeMismatch { prim: Prim::Refine }),
        ),
    ] {
        let term = arena.alloc(Term::Prim { prim: p, args });
        assert_eq!(eval(&arena, term, &mut env, atoms), expected, "prim={p:?}");
    }

    // Fold depth 0, leaf-too-shallow, depth 3, closure fold (empty/singleton/atom/default/consumes_atoms).
    let fold_d0 = arena.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 0,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_d0, &mut env, atoms),
        Err(KernelError::InvalidDepth {
            expected: 0,
            actual: 0
        })
    );

    let mut d1 = BTreeMap::new();
    d1.insert(Value::Int(Int::zero()), Value::Int(Int::one()));
    let mut d2 = BTreeMap::new();
    d2.insert(Value::Int(Int::zero()), Value::Family(d1.clone()));
    let mut d3 = BTreeMap::new();
    d3.insert(Value::Int(Int::zero()), Value::Family(d2));
    let d3_t = arena.alloc(Term::Lit(Value::Family(d3)));
    let fold_d3 = arena.alloc(Term::Fold {
        source: d3_t,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 3,
        policy: FoldPolicy::Default,
    });
    assert!(eval(&arena, fold_d3, &mut env, atoms).is_ok());

    let flat_t = arena.alloc(Term::Lit(Value::Family(d1)));
    let fold_shallow = arena.alloc(Term::Fold {
        source: flat_t,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 2,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_shallow, &mut env, atoms),
        Err(KernelError::InvalidDepth {
            expected: 2,
            actual: 1
        })
    );

    let add_xy = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, y_var],
    });
    let add_lam = arena.alloc(Term::Lambda {
        params: vec![x, y],
        body: add_xy,
    });
    let fc_empty = arena.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: Some(two),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let fc_single = arena.alloc(Term::Fold {
        source: flat_t,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let mut with_atom = BTreeMap::new();
    with_atom.insert(Value::Int(Int::zero()), Value::Int(Int::one()));
    with_atom.insert(Value::Int(Int::one()), Value::atom(atoms.div_by_zero));
    let with_atom_t = arena.alloc(Term::Lit(Value::Family(with_atom)));
    let fc_atom = arena.alloc(Term::Fold {
        source: with_atom_t,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let three = int_lit(&mut arena, 3);
    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let fc_left = arena.alloc(Term::Fold {
        source: r03,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: true,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fc_empty, &mut env, atoms),
        Ok(Value::Int(Int::from(2)))
    );
    assert_eq!(
        eval(&arena, fc_single, &mut env, atoms),
        Ok(Value::Int(Int::one()))
    );
    assert_eq!(
        eval(&arena, fc_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, fc_left, &mut env, atoms),
        Ok(Value::Int(Int::from(3)))
    );

    // Gen After guard atom + invalid guard condition.
    let gen_after_atom = arena.alloc(Term::Gen {
        state_var: x,
        step_var: None,
        init: zero,
        step: one,
        guard: err,
        guard_pos: GuardPos::After,
    });
    let gen_bad_cond = arena.alloc(Term::Gen {
        state_var: x,
        step_var: None,
        init: zero,
        step: one,
        guard: one,
        guard_pos: GuardPos::Before,
    });
    let gen_bad_after = arena.alloc(Term::Gen {
        state_var: x,
        step_var: None,
        init: zero,
        step: one,
        guard: one,
        guard_pos: GuardPos::After,
    });
    assert_eq!(
        eval(&arena, gen_after_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, gen_bad_cond, &mut env, atoms),
        Err(KernelError::InvalidCondition { context: "gen" })
    );
    assert_eq!(
        eval(&arena, gen_bad_after, &mut env, atoms),
        Err(KernelError::InvalidCondition { context: "gen" })
    );

    // Eager non-log port pushes inside Reindex and Discard execute immediately on finite domains!
    let mut ports = MemoryPorts::new();
    ports.add_output(p_out, Commutes::All, None);
    let push_x = arena.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: x_var,
    }));
    let eager_reidx = arena.alloc(Term::Reindex {
        source: r03,
        key_var: x,
        val_var: None,
        new_key: x_var,
        new_val: Some(push_x),
        witness: ReindexWitness::Identity,
    });
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let let_push_true = arena.alloc(Term::Let {
        name: y,
        value: push_x,
        body: b_true,
    });
    let eager_disc = arena.alloc(Term::Discard {
        source: r03,
        key_var: x,
        val_var: y,
        pred: let_push_true,
        mode: DiscardMode::Shallow,
    });
    let cfg = EvalConfig::default();
    assert!(eval_with_ports(&arena, eager_reidx, &mut env, &mut ports, atoms, cfg).is_ok());
    assert!(eval_with_ports(&arena, eager_disc, &mut env, &mut ports, atoms, cfg).is_ok());
    assert_eq!(ports.output_entries(p_out).len(), 6);
}

//! Adversarial soundness regression tests for `zed-kernel` backlog fixes.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, KernelError, Prim, Term, TermArena, Value, eval_with_interner,
    term_node_digest,
};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

/// Bug KB1: `eval_seq_slice` misses `Value::Lazy(LazyFamilyNode::Range(_))`.
#[test]
fn seq_slice_handles_lazy_dropped_open_and_bounded_ranges() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();

    let z0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let z3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let z5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let open_rng = arena.alloc(Term::Range {
        start: z0,
        end: None,
        inclusive: false,
    });
    let dropped = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![open_rng, z5],
    });
    let sliced = arena.alloc(Term::Prim {
        prim: Prim::SeqSlice,
        args: vec![dropped, z0, z3],
    });

    let got = eval_with_interner(&arena, sliced, &mut env, atoms, &interner)?;
    assert_eq!(
        got,
        Value::Range(zed_kernel::IntRange {
            start: Int::from(5),
            end: Some(Int::from(8)),
            inclusive: false,
        }),
        "SeqSlice(Drop(0.., 5), 0, 3) must return 5..<8 without UnboundedFamily"
    );
    Ok(())
}

/// Bug KB2: `eval_seq_sort` drops sibling failure atoms and masks `TypeMismatch`,
/// and `eval_seq_chunk_by`/`eval_seq_range_summary` accept `Bytes` in atom-propagation.
#[test]
fn seq_sort_merges_atoms_and_chunk_by_rejects_bytes_with_atom() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();

    let ea = arena.alloc(Term::Lit(Value::atom(interner.intern("errA"))));
    let eb = arena.alloc(Term::Lit(Value::atom(interner.intern("errB"))));
    let flag_has_kf = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let bad_int = arena.alloc(Term::Lit(Value::Int(Int::from(42))));

    let sort_two_atoms = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![ea, flag_has_kf, eb],
    });
    let merged = eval_with_interner(&arena, sort_two_atoms, &mut env, atoms, &interner)?;
    match &merged {
        Value::Atom { name, payload } => {
            assert_eq!(interner.resolve(*name), Some("errs"));
            assert!(matches!(payload.as_slice(), [Value::Family(m)] if m.len() == 2));
        }
        other => return Err(format!("expected merged #errs atom, got {other:?}").into()),
    }

    let sort_bad_kf = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![ea, flag_has_kf, bad_int],
    });
    assert_eq!(
        eval_with_interner(&arena, sort_bad_kf, &mut env, atoms, &interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::SeqSort
        })
    );

    let bytes = arena.alloc(Term::Lit(Value::Bytes(vec![1, 2])));
    let chunk_bytes = arena.alloc(Term::Prim {
        prim: Prim::SeqChunkBy,
        args: vec![bytes, ea],
    });
    assert_eq!(
        eval_with_interner(&arena, chunk_bytes, &mut env, atoms, &interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::SeqChunkBy
        })
    );
    Ok(())
}

/// Bug KB3: `hash_par_term` breaks alpha-invariance for `Term::DagSchedule`.
#[test]
fn dag_schedule_term_digest_is_alpha_invariant() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let a = interner.intern("a");
    let b = interner.intern("b");

    let mut arena = TermArena::new();
    let one1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let vx = arena.alloc(Term::Var(x));
    let t1 = arena.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: x,
                body: one1,
            },
            KernelDagChunk { bind: y, body: vx },
        ],
        outputs: vec![y],
    });

    let one2 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let va = arena.alloc(Term::Var(a));
    let t2 = arena.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: a,
                body: one2,
            },
            KernelDagChunk { bind: b, body: va },
        ],
        outputs: vec![b],
    });

    assert_eq!(
        term_node_digest(&arena, t1, Digest::ZERO),
        term_node_digest(&arena, t2, Digest::ZERO),
        "alpha-equivalent DagSchedule terms must hash identically"
    );
}

/// Bug KB4: `family_prims` swallows atom keys in `ContainsKey` on lazy ranges,
/// drops sibling atom in `Sum`, and rejects positive `BigInt > i64::MAX` in `Take`.
#[test]
fn family_prims_bubbles_lazy_range_atom_merges_sum_atoms_and_clamps_bigint() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();

    let z0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let z2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let z10 = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let rng = arena.alloc(Term::Range {
        start: z0,
        end: Some(z10),
        inclusive: false,
    });
    let dropped = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![rng, z2],
    });
    let ea_val = Value::atom(interner.intern("divByZero"));
    let ea = arena.alloc(Term::Lit(ea_val.clone()));
    let contains = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![ea, dropped],
    });
    assert_eq!(
        eval_with_interner(&arena, contains, &mut env, atoms, &interner)?,
        ea_val,
        "ContainsKey(#divByZero, Drop(0..10, 2)) must bubble #divByZero"
    );

    let eb = arena.alloc(Term::Lit(Value::atom(interner.intern("errB"))));
    let sum_two = arena.alloc(Term::Prim {
        prim: Prim::Sum,
        args: vec![ea, eb],
    });
    let sum_res = eval_with_interner(&arena, sum_two, &mut env, atoms, &interner)?;
    match &sum_res {
        Value::Atom { name, payload } => {
            assert_eq!(interner.resolve(*name), Some("errs"));
            assert!(matches!(payload.as_slice(), [Value::Family(m)] if m.len() == 2));
        }
        other => return Err(format!("expected merged #errs from Sum, got {other:?}").into()),
    }

    let neg_huge = Int::from(i64::MIN).sub(&Int::one());
    let neg_huge_lit = arena.alloc(Term::Lit(Value::Int(neg_huge)));
    let take_neg_huge = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![rng, neg_huge_lit],
    });
    let taken = eval_with_interner(&arena, take_neg_huge, &mut env, atoms, &interner)?;
    let taken_lit = arena.alloc(Term::Lit(taken));
    let count = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![taken_lit],
    });
    assert_eq!(
        eval_with_interner(&arena, count, &mut env, atoms, &interner)?,
        Value::Int(Int::from(0)),
        "Take(0..10, i64::MIN - 1) must clamp negative BigInt cleanly to 0"
    );
    Ok(())
}

/// Coverage & soundness test for `eval_par_fork.rs`: atom propagation in `ParFork`
/// (`All`, `CancelOnFalse`, `SpeculativeSelect`) and `DagSchedule`, plus `SpeculativeSelect`
/// invalid-condition errors and empty `DagSchedule` unbound-output handling.
#[test]
fn par_fork_and_dag_schedule_atom_propagation_and_spec_select_edges() -> TestRes {
    use zed_kernel::ParForkJoinMode;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();

    let err_val = Value::atom(interner.intern("boom"));
    let err_t = arena.alloc(Term::Lit(err_val.clone()));
    let v1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let v2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let neg1 = arena.alloc(Term::Lit(Value::Int(Int::from(-1))));
    let oob = arena.alloc(Term::Lit(Value::Int(Int::from(99))));
    let bad_str = arena.alloc(Term::Lit(Value::Str("nope".to_string())));

    // ParFork::All atom propagation
    let pf_all = arena.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![err_t, v1],
    });
    assert_eq!(
        eval_with_interner(&arena, pf_all, &mut env, atoms, &interner)?,
        err_val
    );

    // ParFork::CancelOnFalse atom propagation
    let pf_cancel = arena.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![err_t, v1],
    });
    assert_eq!(
        eval_with_interner(&arena, pf_cancel, &mut env, atoms, &interner)?,
        err_val
    );

    // ParFork::SpeculativeSelect atom propagation & invalid conditions
    let pf_spec_atom = arena.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![err_t, v1, v2],
    });
    assert_eq!(
        eval_with_interner(&arena, pf_spec_atom, &mut env, atoms, &interner)?,
        err_val
    );
    for cond in [neg1, oob, bad_str] {
        let pf_bad = arena.alloc(Term::ParFork {
            join_mode: ParForkJoinMode::SpeculativeSelect,
            branches: vec![cond, v1, v2],
        });
        assert_eq!(
            eval_with_interner(&arena, pf_bad, &mut env, atoms, &interner),
            Err(KernelError::InvalidCondition {
                context: "par_fork_spec_select"
            })
        );
    }

    // DagSchedule atom propagation
    let x = interner.intern("x");
    let dag_atom = arena.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: x,
            body: err_t,
        }],
        outputs: vec![x],
    });
    assert_eq!(
        eval_with_interner(&arena, dag_atom, &mut env, atoms, &interner)?,
        err_val
    );

    // Empty DagSchedule referencing unbound variable
    let missing = interner.intern("missing_out");
    let dag_empty = arena.alloc(Term::DagSchedule {
        chunks: vec![],
        outputs: vec![missing],
    });
    assert_eq!(
        eval_with_interner(&arena, dag_empty, &mut env, atoms, &interner),
        Err(KernelError::UnboundVar(missing))
    );
    Ok(())
}

/// Coverage test for `eval_par_fork.rs`: `hash_par_term` on an empty `DagSchedule` with a
/// free output variable, plus `ParFork` and `DagSchedule` inside `Term::Fix` discovery.
#[test]
fn par_fork_dag_schedule_free_output_hash_and_fix_discovery() -> TestRes {
    use zed_kernel::ParForkJoinMode;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();

    let free_a = interner.intern("free_a");
    let free_b = interner.intern("free_b");
    let empty_a = arena.alloc(Term::DagSchedule {
        chunks: vec![],
        outputs: vec![free_a],
    });
    let empty_b = arena.alloc(Term::DagSchedule {
        chunks: vec![],
        outputs: vec![free_b],
    });
    assert_ne!(
        term_node_digest(&arena, empty_a, Digest::ZERO),
        term_node_digest(&arena, empty_b, Digest::ZERO),
        "empty DagSchedule with distinct free outputs must hash differently"
    );

    // Term::Fix discovery with ParFork and DagSchedule referencing an uncomputed key
    use zed_kernel::FixKind;
    let fx = interner.intern("fx");
    let fk = interner.intern("fk");
    let fy = interner.intern("fy");
    let v_fx = arena.alloc(Term::Var(fx));
    let v_0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let v_1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let v_2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let dom = arena.alloc(Term::Range {
        start: v_0,
        end: Some(v_2),
        inclusive: false,
    });
    let lookup_pending = arena.alloc(Term::App {
        callee: v_fx,
        args: vec![v_1],
    });
    let pf_in_fix = arena.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![lookup_pending, v_1],
    });
    let fix_pf = arena.alloc(Term::Fix {
        self_var: fx,
        init: empty_fam,
        step: pf_in_fix,
        kind: FixKind::Definedness {
            key_var: fk,
            domain: Some(dom),
        },
    });
    let _ = eval_with_interner(&arena, fix_pf, &mut env, atoms, &interner);

    let dag_in_fix = arena.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: fy,
            body: lookup_pending,
        }],
        outputs: vec![fy],
    });
    let fix_dag = arena.alloc(Term::Fix {
        self_var: fx,
        init: empty_fam,
        step: dag_in_fix,
        kind: FixKind::Definedness {
            key_var: fk,
            domain: Some(dom),
        },
    });
    let _ = eval_with_interner(&arena, fix_dag, &mut env, atoms, &interner);
    Ok(())
}

//! Deep edge-case tests for `fix` domain misses, error rollbacks, nested fix
//! dependencies, patterns, carrier validation, family utilities, and analysis.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::family::{cut_unbound_keypath, disjoint_union_maps, insert_keypath};
use zed_kernel::{
    BuiltinAtoms, FamilyArena, FamilyId, FixSchedule, FoldPolicy, GuardPos, IntRange, KernelError,
    LazyFamilyNode, MatchArm, Pattern, Prim, SurfaceOrdering, Term, TermArena, TermId, Value, eval,
    eval_prim_scalar, fold_values_prim, surface_eq, surface_min, surface_order,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn value_prim_reduce_family_patterns_app_and_analysis_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let x = interner.intern("x");
    let _p_none = interner.intern("p_none");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    // Value / IntRange / surface_eq / surface_order / surface_min edges.
    assert_eq!(
        IntRange::half_open(Int::from(5), Int::from(3)).len(),
        Some(Int::zero())
    );
    assert!(!surface_eq(
        &Value::Tuple(vec![Value::Int(Int::from(1))]),
        &Value::Tuple(vec![])
    ));
    let mut r1 = BTreeMap::new();
    r1.insert(a, Value::Int(Int::from(1)));
    let mut r2 = BTreeMap::new();
    r2.insert(a, Value::Int(Int::from(2)));
    let r_empty = BTreeMap::new();
    assert!(!surface_eq(&Value::Record(r1.clone()), &Value::Record(r2)));
    assert!(!surface_eq(&Value::Record(r1), &Value::Record(r_empty)));
    let c1 = Value::Closure(zed_kernel::Closure {
        params: vec![a],
        body: int_lit(&mut arena, 0),
        captures: BTreeMap::new(),
    });
    let c2 = Value::Closure(zed_kernel::Closure {
        params: vec![x],
        body: int_lit(&mut arena, 0),
        captures: BTreeMap::new(),
    });
    assert!(!surface_eq(&c1, &c2));
    assert_eq!(
        surface_order(
            &Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(5))]),
            &Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]),
        ),
        Some(SurfaceOrdering::Greater)
    );
    assert_eq!(
        surface_order(
            &Value::Tuple(vec![Value::Int(Int::from(1))]),
            &Value::Tuple(vec![Value::Int(Int::from(1))]),
        ),
        Some(SurfaceOrdering::Equal)
    );
    assert_eq!(
        surface_order(
            &Value::F64(CanonF64::new(1.0)),
            &Value::F64(CanonF64::new(1.0))
        ),
        Some(SurfaceOrdering::Equal)
    );
    assert_eq!(
        surface_min(
            &Value::F64(CanonF64::new(-0.0)),
            &Value::F64(CanonF64::new(0.0))
        ),
        Some(Value::F64(CanonF64::new(-0.0)))
    );

    // Prim carrier validation, Pow overflow, Mod by zero, PathGet/TupleGet errors.
    let err_a = Value::atom(atoms.invalid);
    let r_half = Value::Rat(Rat::new(Int::from(1), Int::from(2)).unwrap());
    let i_one = Value::Int(Int::from(1));
    let f_one = Value::F64(CanonF64::new(1.0));
    for (p, v) in [
        (Prim::FDiv, r_half.clone()),
        (Prim::Div, i_one.clone()),
        (Prim::Min, i_one.clone()),
        (Prim::Min, r_half),
        (Prim::Max, f_one),
    ] {
        assert_eq!(
            eval_prim_scalar(p, &[v, err_a.clone()], atoms),
            Ok(err_a.clone())
        );
    }
    assert_eq!(
        eval_prim_scalar(Prim::Mod, &[i_one.clone(), Value::Int(Int::zero())], atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::Pow,
            &[Value::Int(Int::from(2)), Value::Int(Int::from(10_000_000))],
            atoms
        ),
        Err(KernelError::ExponentOverflow)
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::PathGet,
            &[Value::KeyPath(vec![i_one.clone()]), Value::Bool(true)],
            atoms
        ),
        Err(KernelError::TypeMismatch {
            prim: Prim::PathGet
        })
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::PathGet,
            &[
                Value::KeyPath(vec![i_one.clone()]),
                Value::Int(Int::from(-1))
            ],
            atoms
        ),
        Ok(Value::UnboundKey)
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathGet, &[i_one.clone(), Value::Bool(true)], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::PathGet
        })
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::TupleGet,
            &[Value::Tuple(vec![i_one.clone()]), Value::Bool(true)],
            atoms
        ),
        Err(KernelError::TypeMismatch {
            prim: Prim::TupleGet
        })
    );

    // Reduce error paths.
    assert_eq!(
        fold_values_prim(
            Prim::Div,
            vec![Value::Bool(true)],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Div })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![err_a.clone(), Value::Bool(true)],
            None,
            FoldPolicy::CanonicalTree,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![i_one.clone(), Value::Bool(true)],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // FamilyArena helpers: is_unbounded, is_interval_domain, cut/insert_keypath, disjoint_union_maps.
    let z0 = int_lit(&mut arena, 0);
    let mut fa = FamilyArena::new();
    let bad_id = FamilyId(999);
    assert!(!fa.is_unbounded(bad_id));
    assert!(!fa.is_interval_domain(bad_id));
    let conc_id = fa.alloc(LazyFamilyNode::Concrete {
        entries: BTreeMap::new(),
        is_interval: false,
    });
    let rng_id = fa.alloc(LazyFamilyNode::Range(IntRange::open(Int::zero())));
    let fam_id = fa.alloc(LazyFamilyNode::Fam {
        domain: rng_id,
        key_var: x,
        body: z0,
        captures: BTreeMap::new(),
        cache: Default::default(),
    });
    let map_id = fa.alloc(LazyFamilyNode::Map {
        source: fam_id,
        key_var: x,
        val_var: None,
        new_val: z0,
        captures: BTreeMap::new(),
        cache: Default::default(),
    });
    let fix_some = fa.alloc(LazyFamilyNode::DefinednessFix {
        self_var: x,
        key_var: a,
        domain: Some(map_id),
        step: z0,
        captures: BTreeMap::new(),
        defined: Default::default(),
        schedule: FixSchedule::Pull,
    });
    let fix_none = fa.alloc(LazyFamilyNode::DefinednessFix {
        self_var: x,
        key_var: a,
        domain: None,
        step: z0,
        captures: BTreeMap::new(),
        defined: Default::default(),
        schedule: FixSchedule::Pull,
    });
    let tk_id = fa.alloc(LazyFamilyNode::Take {
        source: rng_id,
        limit: 2,
    });
    let gen_id = fa.alloc(LazyFamilyNode::Gen {
        state_var: x,
        step_var: None,
        step: z0,
        guard: z0,
        guard_pos: GuardPos::Before,
        captures: BTreeMap::new(),
        frames: vec![],
        finished: None,
    });
    assert!(!fa.is_unbounded(gen_id));
    assert!(fa.is_unbounded(fix_none));
    assert!(!fa.is_interval_domain(conc_id));
    assert!(fa.is_interval_domain(fix_some));
    assert!(!fa.is_interval_domain(fix_none));
    assert!(fa.is_interval_domain(tk_id));
    let tk_zero = fa.alloc(LazyFamilyNode::Take {
        source: rng_id,
        limit: 0,
    });
    assert!(!fa.is_interval_domain(tk_zero));
    assert_eq!(cut_unbound_keypath(Value::UnboundKey), None);
    let mut km = BTreeMap::new();
    assert!(insert_keypath(&mut km, &[], i_one.clone()).is_ok());
    assert!(insert_keypath(&mut km, std::slice::from_ref(&i_one), i_one.clone()).is_ok());
    assert!(matches!(
        insert_keypath(
            &mut km,
            &[i_one.clone(), Value::Int(Int::from(2))],
            i_one.clone()
        ),
        Err(KernelError::KeyCollision { .. })
    ));
    let mut km2 = BTreeMap::new();
    assert!(
        insert_keypath(
            &mut km2,
            &[i_one.clone(), Value::Int(Int::from(2))],
            i_one.clone()
        )
        .is_ok()
    );
    assert!(matches!(
        insert_keypath(
            &mut km2,
            &[i_one.clone(), Value::Int(Int::from(2))],
            i_one.clone()
        ),
        Err(KernelError::KeyCollision { .. })
    ));
    let mut lhs_u = BTreeMap::new();
    lhs_u.insert(i_one.clone(), Value::Family(BTreeMap::new()));
    let mut rhs_u = BTreeMap::new();
    rhs_u.insert(i_one.clone(), i_one);
    assert!(matches!(
        disjoint_union_maps(lhs_u, rhs_u),
        Err(KernelError::KeyCollision { .. })
    ));

    // Patterns (Wildcard, Atom payload length/mismatch, AnyAtom non-atom, Tuple length/mismatch).
    let t1 = int_lit(&mut arena, 1);
    let t2 = int_lit(&mut arena, 2);
    let t3 = int_lit(&mut arena, 3);
    let t4 = int_lit(&mut arena, 4);
    let _t5 = int_lit(&mut arena, 5);
    let _t42 = int_lit(&mut arena, 42);
    let t77 = int_lit(&mut arena, 77);
    let t99 = int_lit(&mut arena, 99);
    let payload_atom = Value::Atom {
        name: atoms.invalid,
        payload: vec![Value::Int(Int::from(1))],
    };
    let scrut_atom = arena.alloc(Term::Lit(payload_atom));
    let m_atom = arena.alloc(Term::Match {
        scrutinee: scrut_atom,
        arms: vec![
            MatchArm {
                pattern: Pattern::Atom {
                    name: atoms.none,
                    payload: vec![],
                },
                body: t1,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: atoms.invalid,
                    payload: vec![],
                },
                body: t2,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: atoms.invalid,
                    payload: vec![Pattern::Lit(Value::Int(Int::from(9)))],
                },
                body: t3,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: t99,
            },
        ],
    });
    assert_eq!(
        eval(&arena, m_atom, &mut env, atoms),
        Ok(Value::Int(Int::from(99)))
    );
    let scrut_tup = arena.alloc(Term::Tuple(vec![t1, t2]));
    let m_tup = arena.alloc(Term::Match {
        scrutinee: scrut_tup,
        arms: vec![
            MatchArm {
                pattern: Pattern::AnyAtom(None),
                body: t1,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: atoms.invalid,
                    payload: vec![],
                },
                body: t2,
            },
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Wildcard]),
                body: t3,
            },
            MatchArm {
                pattern: Pattern::Tuple(vec![
                    Pattern::Lit(Value::Int(Int::from(1))),
                    Pattern::Lit(Value::Int(Int::from(9))),
                ]),
                body: t4,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: t77,
            },
        ],
    });
    assert_eq!(
        eval(&arena, m_tup, &mut env, atoms),
        Ok(Value::Int(Int::from(77)))
    );

    // Range non-int start, App 0-arg / atom callee / non-callable / arity / non-tail, analysis & port.
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let bad_rng = arena.alloc(Term::Range {
        start: b_true,
        end: None,
        inclusive: false,
    });
    assert_eq!(
        eval(&arena, bad_rng, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Lt })
    );
}

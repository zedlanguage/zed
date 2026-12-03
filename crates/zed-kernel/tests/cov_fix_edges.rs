//! Deep edge-case tests for `fix` domain misses, error rollbacks, nested fix
//! dependencies, patterns, carrier validation, family utilities, and analysis.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, FixKind, FoldOp, FoldPolicy, GuardPos, KernelError,
    MemoryPorts, PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval,
    eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn fix_domain_misses_error_rollback_unbounded_and_nested_deps() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let g = interner.intern("g");
    let k = interner.intern("k");
    let x = interner.intern("x");
    let p_all = interner.intern("p_all");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let neg1 = int_lit(&mut arena, -1);
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let f_var = arena.alloc(Term::Var(f));
    let k_var = arena.alloc(Term::Var(k));
    let x_var = arena.alloc(Term::Var(x));

    // Active fix domain miss: keyed domain -> #notFound, interval domain -> #outOfBounds.
    let mut str_dom_map = BTreeMap::new();
    str_dom_map.insert(Value::Str("a".into()), Value::Int(Int::from(1)));
    let str_dom = arena.alloc(Term::Lit(Value::Family(str_dom_map)));
    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let str_a = arena.alloc(Term::Lit(Value::Str("a".into())));
    let str_miss = arena.alloc(Term::Lit(Value::Str("missing".into())));
    let miss_str_step = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, str_miss],
    });
    let fix_keyed = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: miss_str_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(str_dom),
        },
    });
    let at_a = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_keyed, str_a],
    });
    assert_eq!(
        eval(&arena, at_a, &mut env, atoms),
        Ok(Value::atom(atoms.not_found))
    );

    let r02 = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let read_neg1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, neg1],
    });
    let fix_range_seed = arena.alloc(Term::Fix {
        self_var: f,
        init: r02,
        step: read_neg1,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let _ = eval(&arena, fix_range_seed, &mut env, atoms).unwrap();

    let mut seed0 = BTreeMap::new();
    seed0.insert(Value::Int(Int::from(0)), Value::Int(Int::from(10)));
    let seed0_t = arena.alloc(Term::Lit(Value::Family(seed0)));
    let lazy_seed = arena.alloc(Term::Reindex {
        source: seed0_t,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: Some(k_var),
        witness: ReindexWitness::Identity,
    });
    let fix_oob = arena.alloc(Term::Fix {
        self_var: f,
        init: lazy_seed,
        step: read_neg1,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_oob = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_oob, one],
    });
    assert_eq!(
        eval(&arena, at_oob, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    // Unbounded fix materialization errors (domain: None and domain: Some(0..)).
    let open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let fix_no_dom = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: k_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let fix_open_dom = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: k_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(open),
        },
    });
    assert_eq!(
        eval(&arena, fix_no_dom, &mut env, atoms),
        Err(KernelError::UnboundedFamily("materialize"))
    );
    assert_eq!(
        eval(&arena, fix_open_dom, &mut env, atoms),
        Err(KernelError::UnboundedFamily("materialize"))
    );
    let first_no_dom = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![fix_no_dom],
    });
    let first_open_dom = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![fix_open_dom],
    });
    let has_no_dom = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, fix_no_dom],
    });
    assert_eq!(
        eval(&arena, has_no_dom, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, first_no_dom, &mut env, atoms),
        Err(KernelError::UnboundedFamily("fix"))
    );
    assert_eq!(
        eval(&arena, first_open_dom, &mut env, atoms),
        Err(KernelError::UnboundedFamily("fix"))
    );

    // Error rollback of buffered port push inside fix + capacity #full on commit_single.
    let mut ports = MemoryPorts::new();
    ports.add_output(p_all, Commutes::All, Some(1));
    let push_t = arena.alloc(Term::Port(PortOp::Push {
        port: p_all,
        key: None,
        value: one,
    }));
    let bad_add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![one, b_true],
    });
    let bad_step = arena.alloc(Term::Let {
        name: x,
        value: push_t,
        body: bad_add,
    });
    let fix_err = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: bad_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_err = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_err, zero],
    });
    assert_eq!(
        eval_with_ports(
            &arena,
            at_err,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert!(ports.output_entries(p_all).is_empty());
    let two_pushes = arena.alloc(Term::Let {
        name: x,
        value: push_t,
        body: push_t,
    });
    let fix_cap = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: two_pushes,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_cap = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_cap, zero],
    });
    assert_eq!(
        eval_with_ports(
            &arena,
            at_cap,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Ok(Value::atom(atoms.full))
    );
    assert_eq!(ports.output_entries(p_all).len(), 1);
    let r01_port = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: false,
    });
    let reidx_all_ok = arena.alloc(Term::Reindex {
        source: r01_port,
        key_var: x,
        val_var: None,
        new_key: x_var,
        new_val: Some(push_t),
        witness: ReindexWitness::Identity,
    });
    assert_eq!(
        eval_with_ports(
            &arena,
            reidx_all_ok,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Ok(Value::Family(BTreeMap::from([(
            Value::Int(Int::from(0)),
            Value::atom(atoms.full)
        )])))
    );

    // Nested fix reading undefined outer fix key -> UndefinedCycle (dep_fix != fix_id),
    // and UndefinedDep propagating through Find/Any/Group/Refine/LatticeFix.
    let k_minus1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![k_var, one],
    });
    let read_outer_dep = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, k_minus1],
    });
    let inner_fix = arena.alloc(Term::Fix {
        self_var: g,
        init: empty,
        step: read_outer_dep,
        kind: FixKind::Definedness {
            key_var: x,
            domain: Some(r02),
        },
    });
    let call_inner = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_fix, zero],
    });
    let outer_nested = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: call_inner,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_nested = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_nested, one],
    });
    assert_eq!(
        eval(&arena, at_nested, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    let r01 = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: false,
    });
    let dep_eq0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![read_outer_dep, zero],
    });
    let lam_dep_bool = arena.alloc(Term::Lambda {
        params: vec![x],
        body: dep_eq0,
    });
    let lam_dep_val = arena.alloc(Term::Lambda {
        params: vec![x],
        body: read_outer_dep,
    });
    let g_var = arena.alloc(Term::Var(g));
    let join_max = arena.alloc(Term::Prim {
        prim: Prim::Max,
        args: vec![x_var, g_var],
    });
    let join_lam = arena.alloc(Term::Lambda {
        params: vec![x, g],
        body: join_max,
    });
    let join_dep = arena.alloc(Term::Lambda {
        params: vec![x, g],
        body: read_outer_dep,
    });
    let mut seed_zero = BTreeMap::new();
    seed_zero.insert(Value::Int(Int::from(0)), Value::Int(Int::from(0)));
    let seed_zero_t = arena.alloc(Term::Lit(Value::Family(seed_zero)));
    let step_find = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![r01, lam_dep_bool],
    });
    let step_any = arena.alloc(Term::Prim {
        prim: Prim::Any,
        args: vec![r01, lam_dep_bool],
    });
    let step_grp = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![r01, lam_dep_val],
    });
    let step_ref = arena.alloc(Term::Prim {
        prim: Prim::Refine,
        args: vec![zero, lam_dep_bool],
    });
    let step_lat1 = arena.alloc(Term::Fix {
        self_var: g,
        init: zero,
        step: read_outer_dep,
        kind: FixKind::Lattice { join: join_lam },
    });
    let step_lat2 = arena.alloc(Term::Fix {
        self_var: g,
        init: zero,
        step: zero,
        kind: FixKind::Lattice { join: join_dep },
    });
    let three = int_lit(&mut arena, 3);
    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let k_eq1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, one],
    });
    let expected_grp = Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Family(BTreeMap::from([(
            Value::Int(Int::from(0)),
            Value::Int(Int::from(0)),
        )])),
    )]));
    let expected_steps = [
        (step_find, Value::Int(Int::from(0))),
        (step_any, Value::Bool(true)),
        (step_grp, expected_grp),
        (step_ref, Value::Int(Int::from(0))),
        (step_lat1, Value::Int(Int::from(0))),
        (step_lat2, Value::Int(Int::from(0))),
    ];
    for (step_t, expected_val) in expected_steps {
        // Key 1 resolves to 0; key 2 suspends on key 1 inside Find/Any/Group/Refine/LatticeFix!
        let gated = arena.alloc(Term::If {
            cond: k_eq1,
            then_br: zero,
            else_br: step_t,
        });
        let fx = arena.alloc(Term::Fix {
            self_var: f,
            init: seed_zero_t,
            step: gated,
            kind: FixKind::Definedness {
                key_var: k,
                domain: Some(r03),
            },
        });
        let q = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![fx, two],
        });
        assert_eq!(eval(&arena, q, &mut env, atoms), Ok(expected_val));
    }

    // Acyclic active-fix reads inside Fam / Gen / Fold propagate UndefinedDep and converge;
    // truly cyclic reads (f[k] depending on itself) report UndefinedCycle.
    let fam_dep = arena.alloc(Term::Fam {
        domain: r01,
        key_var: x,
        body: read_outer_dep,
    });
    let fam_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fam_dep, zero],
    });
    let gen_dep = arena.alloc(Term::Gen {
        state_var: x,
        step_var: None,
        init: zero,
        step: read_outer_dep,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    let gen_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_dep, zero],
    });
    let lam_fold = arena.alloc(Term::Lambda {
        params: vec![x, g],
        body: read_outer_dep,
    });
    let fold_dep = arena.alloc(Term::Fold {
        source: r02,
        op: FoldOp::Func {
            func: lam_fold,
            consumes_atoms: false,
        },
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    for ok_dep in [fam_at0, gen_at0, fold_dep] {
        let fx = arena.alloc(Term::Fix {
            self_var: f,
            init: empty,
            step: ok_dep,
            kind: FixKind::Definedness {
                key_var: k,
                domain: Some(r02),
            },
        });
        let q = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![fx, one],
        });
        assert_eq!(
            eval(&arena, q, &mut env, atoms),
            Ok(Value::atom(atoms.out_of_bounds))
        );
    }

    let self_cycle = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, k_var],
    });
    let fam_cycle = arena.alloc(Term::Fam {
        domain: r01,
        key_var: x,
        body: self_cycle,
    });
    let fam_cycle_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fam_cycle, zero],
    });
    let fx_cycle = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: fam_cycle_at0,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let q_cycle = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fx_cycle, one],
    });
    assert!(matches!(
        eval(&arena, q_cycle, &mut env, atoms),
        Err(KernelError::UndefinedCycle { .. })
    ));
}

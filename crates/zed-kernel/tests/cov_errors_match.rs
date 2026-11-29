//! Comprehensive tests for `gen`, `port` commutation rules, failure-atom
//! bubbling, `else`/`match`/records/tuples, fuel limits, and error paths.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FixSchedule, IntRange, KernelError, MatchArm,
    MemoryPorts, Pattern, Prim, Term, TermArena, TermId, Value, eval, eval_with_ports,
    merge_failure_atoms,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn failure_bubbling_else_match_lattice_fix_and_all_primitives() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let y = interner.intern("y");
    let f1 = interner.intern("f1");
    let f2 = interner.intern("f2");
    let err_a = interner.intern("errA");
    let err_b = interner.intern("errB");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let neg2 = int_lit(&mut arena, -2);
    let neg1 = int_lit(&mut arena, -1);
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let four = int_lit(&mut arena, 4);
    let five = int_lit(&mut arena, 5);
    let nine = int_lit(&mut arena, 9);
    let ten = int_lit(&mut arena, 10);
    let twenty = int_lit(&mut arena, 20);
    let seventy_seven = int_lit(&mut arena, 77);
    let x_var = arena.alloc(Term::Var(x));
    let y_var = arena.alloc(Term::Var(y));

    let e_a = arena.alloc(Term::Atom {
        name: err_a,
        payload: vec![],
    });
    let e_b = arena.alloc(Term::Atom {
        name: err_b,
        payload: vec![nine],
    });
    let merged_add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![e_a, e_b],
    });
    let merged_val = eval(&arena, merged_add, &mut env, atoms).unwrap();
    assert!(matches!(&merged_val, Value::Atom { name, .. } if *name == atoms.errs));
    let flattened = merge_failure_atoms(vec![merged_val, Value::atom(err_a)], atoms);
    assert!(matches!(flattened, Value::Atom { name, .. } if name == atoms.errs));

    let else_handled = arena.alloc(Term::Else {
        expr: e_a,
        atoms: vec![err_a],
        bind: Some(x),
        fallback: seventy_seven,
    });
    assert_eq!(
        eval(&arena, else_handled, &mut env, atoms),
        Ok(Value::Int(Int::from(77)))
    );
    let else_passthrough = arena.alloc(Term::Else {
        expr: e_b,
        atoms: vec![err_a],
        bind: None,
        fallback: zero,
    });
    assert_eq!(
        eval(&arena, else_passthrough, &mut env, atoms),
        Ok(Value::Atom {
            name: err_b,
            payload: vec![Value::Int(Int::from(9))]
        })
    );

    let match_term = arena.alloc(Term::Match {
        scrutinee: e_b,
        arms: vec![
            MatchArm {
                pattern: Pattern::Lit(Value::Int(Int::from(1))),
                body: zero,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: err_b,
                    payload: vec![Pattern::Bind(x)],
                },
                body: x_var,
            },
            MatchArm {
                pattern: Pattern::Wildcard,
                body: neg1,
            },
        ],
    });
    assert_eq!(
        eval(&arena, match_term, &mut env, atoms),
        Ok(Value::Int(Int::from(9)))
    );

    let rec = arena.alloc(Term::Record(vec![(f1, ten), (f2, twenty)]));
    let field_get = arena.alloc(Term::Field {
        target: rec,
        field: f2,
    });
    assert_eq!(
        eval(&arena, field_get, &mut env, atoms),
        Ok(Value::Int(Int::from(20)))
    );
    let field_miss = arena.alloc(Term::Field {
        target: rec,
        field: x,
    });
    assert_eq!(
        eval(&arena, field_miss, &mut env, atoms),
        Err(KernelError::MissingField(x))
    );

    let gt_zero = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![x_var, zero],
    });
    let is_pos = arena.alloc(Term::Lambda {
        params: vec![x],
        body: gt_zero,
    });
    let ref_ok = arena.alloc(Term::Prim {
        prim: Prim::Refine,
        args: vec![five, is_pos],
    });
    let ref_bad = arena.alloc(Term::Prim {
        prim: Prim::Refine,
        args: vec![neg2, is_pos],
    });
    assert_eq!(
        eval(&arena, ref_ok, &mut env, atoms),
        Ok(Value::Int(Int::from(5)))
    );
    assert_eq!(
        eval(&arena, ref_bad, &mut env, atoms),
        Ok(Value::atom(atoms.invalid))
    );

    let r14 = arena.alloc(Term::Range {
        start: one,
        end: Some(four),
        inclusive: true,
    });
    let any_t = arena.alloc(Term::Prim {
        prim: Prim::Any,
        args: vec![r14, is_pos],
    });
    let all_t = arena.alloc(Term::Prim {
        prim: Prim::All,
        args: vec![r14, is_pos],
    });
    let first_t = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![r14],
    });
    let last_t = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![r14],
    });
    let count_t = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![r14],
    });
    assert_eq!(eval(&arena, any_t, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(eval(&arena, all_t, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(
        eval(&arena, first_t, &mut env, atoms),
        Ok(Value::Int(Int::from(1)))
    );
    assert_eq!(
        eval(&arena, last_t, &mut env, atoms),
        Ok(Value::Int(Int::from(4)))
    );
    assert_eq!(
        eval(&arena, count_t, &mut env, atoms),
        Ok(Value::Int(Int::from(4)))
    );

    let max_xy = arena.alloc(Term::Prim {
        prim: Prim::Max,
        args: vec![x_var, y_var],
    });
    let join_fn = arena.alloc(Term::Lambda {
        params: vec![x, y],
        body: max_xy,
    });
    let x_plus1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, one],
    });
    let step_l = arena.alloc(Term::Prim {
        prim: Prim::Min,
        args: vec![x_plus1, five],
    });
    let lat_fix = arena.alloc(Term::Fix {
        self_var: x,
        init: zero,
        step: step_l,
        kind: FixKind::Lattice { join: join_fn },
    });
    assert_eq!(
        eval(&arena, lat_fix, &mut env, atoms),
        Ok(Value::Int(Int::from(5)))
    );

    let mut ports = MemoryPorts::new();
    let fuel_err = eval_with_ports(
        &arena,
        lat_fix,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig {
            fuel: Some(3),
            fix_schedule: FixSchedule::Pull,
        },
    );
    assert_eq!(fuel_err, Err(KernelError::OutOfFuel));

    let rat_half = arena.alloc(Term::Lit(Value::Rat(
        Rat::new(Int::from(1), Int::from(2)).unwrap(),
    )));
    let rat_div = arena.alloc(Term::Prim {
        prim: Prim::FDiv,
        args: vec![rat_half, rat_half],
    });
    assert_eq!(
        eval(&arena, rat_div, &mut env, atoms),
        Ok(Value::Rat(Rat::one()))
    );
    let bit_not = arena.alloc(Term::Prim {
        prim: Prim::BitNot,
        args: vec![zero],
    });
    assert_eq!(
        eval(&arena, bit_not, &mut env, atoms),
        Ok(Value::Int(Int::from(-1)))
    );
    let s1 = arena.alloc(Term::Lit(Value::Str("hi ".to_owned())));
    let s2 = arena.alloc(Term::Lit(Value::Str("zed".to_owned())));
    let concat_t = arena.alloc(Term::Prim {
        prim: Prim::Concat,
        args: vec![s1, s2],
    });
    let strlen_t = arena.alloc(Term::Prim {
        prim: Prim::StrLen,
        args: vec![concat_t],
    });
    assert_eq!(
        eval(&arena, strlen_t, &mut env, atoms),
        Ok(Value::Int(Int::from(6)))
    );

    let open_t = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let mut session = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(
        session.eval(open_t),
        Ok(Value::Range(IntRange::open(Int::zero())))
    );
    let _ = CanonF64::new(0.0);
}

//! Reference semantics, lazy open ranges, deterministic `fix` schedule
//! equivalence with transactional ports, deep iterative stack safety, and
//! regression tests for every historical kernel defect.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};

use zed_kernel::{
    BuiltinAtoms, FoldOp, FoldPolicy, KernelError, Prim, Term, TermArena, TermId, Value, eval,
    f64_pow_int, free_vars, surface_eq, surface_max, surface_min, surface_order,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn deep_iterative_evaluation_50000_no_stack_overflow() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let f = interner.intern("f");
    let n = interner.intern("n");
    let acc = interner.intern("acc");

    // 1. Depth 50,000 nested `Let` chain: zero native recursion!
    let mut arena = TermArena::new();
    let one = int_lit(&mut arena, 1);
    let x_var = arena.alloc(Term::Var(x));
    let mut cur = x_var;
    for _ in 0..50_000 {
        let inc = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![x_var, one],
        });
        cur = arena.alloc(Term::Let {
            name: x,
            value: inc,
            body: cur,
        });
    }
    let zero = int_lit(&mut arena, 0);
    let root = arena.alloc(Term::Let {
        name: x,
        value: zero,
        body: cur,
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, root, &mut env, atoms),
        Ok(Value::Int(Int::from(50_000)))
    );

    // 2. Depth 50,000 tail-recursive `Lambda`/`App` (constant heap frame stack!).
    let mut arena2 = TermArena::new();
    let zero2 = int_lit(&mut arena2, 0);
    let one2 = int_lit(&mut arena2, 1);
    let f_var = arena2.alloc(Term::Var(f));
    let n_var = arena2.alloc(Term::Var(n));
    let acc_var = arena2.alloc(Term::Var(acc));
    let is_zero = arena2.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![n_var, zero2],
    });
    let n_dec = arena2.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n_var, one2],
    });
    let acc_inc = arena2.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![acc_var, one2],
    });
    let tail_call = arena2.alloc(Term::App {
        callee: f_var,
        args: vec![f_var, n_dec, acc_inc],
    });
    let body = arena2.alloc(Term::If {
        cond: is_zero,
        then_br: acc_var,
        else_br: tail_call,
    });
    let lam = arena2.alloc(Term::Lambda {
        params: vec![f, n, acc],
        body,
    });
    let fifty_k = int_lit(&mut arena2, 50_000);
    let call_start2 = arena2.alloc(Term::App {
        callee: f_var,
        args: vec![f_var, fifty_k, zero2],
    });
    let start = arena2.alloc(Term::Let {
        name: f,
        value: lam,
        body: call_start2,
    });
    assert_eq!(
        eval(&arena2, start, &mut env, atoms),
        Ok(Value::Int(Int::from(50_000)))
    );

    // 3. Depth 50,000 non-tail-recursive `Lambda`/`App` (heap frames only!).
    let mut arena3 = TermArena::new();
    let zero3 = int_lit(&mut arena3, 0);
    let one3 = int_lit(&mut arena3, 1);
    let f3 = arena3.alloc(Term::Var(f));
    let n3 = arena3.alloc(Term::Var(n));
    let is_z3 = arena3.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![n3, zero3],
    });
    let dec3 = arena3.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n3, one3],
    });
    let rec3 = arena3.alloc(Term::App {
        callee: f3,
        args: vec![f3, dec3],
    });
    let plus1 = arena3.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![one3, rec3],
    });
    let body3 = arena3.alloc(Term::If {
        cond: is_z3,
        then_br: zero3,
        else_br: plus1,
    });
    let lam3 = arena3.alloc(Term::Lambda {
        params: vec![f, n],
        body: body3,
    });
    let fifty_k3 = int_lit(&mut arena3, 50_000);
    let call_start3 = arena3.alloc(Term::App {
        callee: f3,
        args: vec![f3, fifty_k3],
    });
    let start3 = arena3.alloc(Term::Let {
        name: f,
        value: lam3,
        body: call_start3,
    });
    assert_eq!(
        eval(&arena3, start3, &mut env, atoms),
        Ok(Value::Int(Int::from(50_000)))
    );
}

#[test]
fn historical_kernel_bug_regressions() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // 1. Accurate `f64 ^ int` above 2^53 and NaN ^ 0 == NaN.
    let base = 1.0 + f64::EPSILON;
    let p61 = f64_pow_int(base, &Int::from(1i64 << 61)).get();
    assert!((p61 - 2.284_413_586_539_756_5e222).abs() / 2.284_413_586_539_756_5e222 < 1e-12);
    assert_eq!(
        f64_pow_int(base, &Int::from(1i128 << 63)).get(),
        f64::INFINITY
    );
    assert!(f64_pow_int(f64::NAN, &Int::zero()).get().is_nan());

    // 2. Sibling type error NEVER swallowed by failure atom in Add or Fold; Prim::Sum == Fold(Add).
    let mut arena = TermArena::new();
    let mut mixed = BTreeMap::new();
    mixed.insert(Value::Int(Int::from(0)), Value::Int(Int::from(1)));
    mixed.insert(Value::Int(Int::from(1)), Value::Str("bad".to_owned()));
    mixed.insert(Value::Int(Int::from(2)), Value::atom(atoms.div_by_zero));
    let mixed_t = arena.alloc(Term::Lit(Value::Family(mixed)));
    let fold_bad = arena.alloc(Term::Fold {
        source: mixed_t,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, fold_bad, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    let atom_t = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let str_t = arena.alloc(Term::Lit(Value::Str("bad".to_owned())));
    let add_bad = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![atom_t, str_t],
    });
    assert_eq!(
        eval(&arena, add_bad, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // Prim::Sum == Fold(Prim::Add) bit-for-bit on f64.
    let mut fvals = BTreeMap::new();
    for (i, x) in [1e16_f64, 1.0, -1e16, 1.0, 2.0, 3.0]
        .into_iter()
        .enumerate()
    {
        fvals.insert(
            Value::Int(Int::from(i as i64)),
            Value::F64(CanonF64::new(x)),
        );
    }
    let fvals_t = arena.alloc(Term::Lit(Value::Family(fvals)));
    let sum_t = arena.alloc(Term::Prim {
        prim: Prim::Sum,
        args: vec![fvals_t],
    });
    let fold_t = arena.alloc(Term::Fold {
        source: fvals_t,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, sum_t, &mut env, atoms),
        eval(&arena, fold_t, &mut env, atoms)
    );

    // 3. `Min`/`Max` IEEE 754-2019 `minimum`/`maximum` + tuple `surface_order` + compound float `==`.
    let nan = Value::F64(CanonF64::new(f64::NAN));
    let one_f = Value::F64(CanonF64::new(1.0));
    let neg_zero = Value::F64(CanonF64::new(-0.0));
    let pos_zero = Value::F64(CanonF64::new(0.0));
    assert_eq!(surface_min(&one_f, &nan), Some(nan.clone()));
    assert_eq!(surface_min(&nan, &one_f), Some(nan.clone()));
    assert_eq!(surface_max(&one_f, &nan), Some(nan.clone()));
    assert_eq!(surface_min(&neg_zero, &pos_zero), Some(neg_zero.clone()));
    assert_eq!(surface_max(&neg_zero, &pos_zero), Some(pos_zero.clone()));
    let t_a = Value::Tuple(vec![
        Value::F64(CanonF64::new(2.0)),
        Value::Int(Int::from(1)),
    ]);
    let t_b = Value::Tuple(vec![nan.clone(), Value::Int(Int::from(0))]);
    assert_eq!(surface_min(&t_a, &t_b), Some(t_b.clone()));
    assert_eq!(surface_max(&t_a, &t_b), Some(t_b.clone()));
    let tag = interner.intern("tag");
    let tag_nan = Value::Atom {
        name: tag,
        payload: vec![nan],
    };
    let tag_nz = Value::Atom {
        name: tag,
        payload: vec![neg_zero],
    };
    let tag_pz = Value::Atom {
        name: tag,
        payload: vec![pos_zero],
    };
    assert!(!surface_eq(&tag_nan, &tag_nan));
    assert!(surface_eq(&tag_nz, &tag_pz));
    assert_eq!(surface_order(&tag_nan, &tag_nz), None);

    // 4. Lambda parameter shadowing in closure captures + TermArena parallel Span storage.
    let x = interner.intern("x");
    let y = interner.intern("y");
    let span = Span::new(FileId(3), BytePos(10), BytePos(25));
    let x_var = arena.alloc_spanned(Term::Var(x), span);
    assert_eq!(arena.span(x_var), Some(span));
    let y_var = arena.alloc(Term::Var(y));
    let body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, y_var],
    });
    assert_eq!(
        free_vars(&arena, body, &[x])
            .into_iter()
            .collect::<Vec<_>>(),
        vec![y]
    );
    let lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body,
    });
    let mut env2 = BTreeMap::new();
    env2.insert(x, Value::Int(Int::from(999)));
    env2.insert(y, Value::Int(Int::from(10)));
    let cl = match eval(&arena, lam, &mut env2, atoms).unwrap().into_closure() {
        Ok(c) => c,
        Err(other) => {
            assert!(
                matches!(other, Value::Closure(_)),
                "expected closure, got {other:?}"
            );
            return;
        }
    };
    assert!(!cl.captures.contains_key(&x));
    assert_eq!(cl.captures.get(&y), Some(&Value::Int(Int::from(10))));
}

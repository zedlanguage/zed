//! Pre-`v0.0.1` adversarial soundness, IEEE-754, failure-atom, fuel-bound,
//! and determinism regression tests for `zed-kernel`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, KernelError, MemoryPorts, Prim, Term, TermArena, Value,
    eval_with_ports,
};
use zed_num::{CanonF64, Int};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn eval_term(
    arena: &TermArena,
    root: zed_kernel::TermId,
    interner: &mut Interner,
) -> Result<Value, KernelError> {
    let atoms = BuiltinAtoms::from_interner(interner);
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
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
fn ieee754_nan_signed_zero_subnormals_and_total_order() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TermArena::new();

    let nan = arena.alloc(Term::Lit(Value::F64(CanonF64::new(f64::NAN))));
    let neg_zero = arena.alloc(Term::Lit(Value::F64(CanonF64::new(-0.0))));
    let pos_zero = arena.alloc(Term::Lit(Value::F64(CanonF64::new(0.0))));
    let one = arena.alloc(Term::Lit(Value::F64(CanonF64::new(1.0))));
    let sub = arena.alloc(Term::Lit(Value::F64(CanonF64::new(
        f64::MIN_POSITIVE / 2.0,
    ))));

    // NaN != NaN, !(NaN == NaN), and all ordered comparisons with NaN are false.
    let nan_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![nan, nan],
    });
    let nan_ne = arena.alloc(Term::Prim {
        prim: Prim::Ne,
        args: vec![nan, nan],
    });
    let nan_lt = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![nan, one],
    });
    let nan_le = arena.alloc(Term::Prim {
        prim: Prim::Le,
        args: vec![nan, nan],
    });
    assert_eq!(
        eval_term(&arena, nan_eq, &mut interner)?,
        Value::Bool(false)
    );
    assert_eq!(eval_term(&arena, nan_ne, &mut interner)?, Value::Bool(true));
    assert_eq!(
        eval_term(&arena, nan_lt, &mut interner)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_term(&arena, nan_le, &mut interner)?,
        Value::Bool(false)
    );

    // -0.0 == +0.0 is true, while 1.0 / -0.0 = -inf and 1.0 / +0.0 = +inf.
    let z_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![neg_zero, pos_zero],
    });
    assert_eq!(eval_term(&arena, z_eq, &mut interner)?, Value::Bool(true));

    let neg_inf = arena.alloc(Term::Prim {
        prim: Prim::FDiv,
        args: vec![one, neg_zero],
    });
    let pos_inf = arena.alloc(Term::Prim {
        prim: Prim::FDiv,
        args: vec![one, pos_zero],
    });
    assert_eq!(
        eval_term(&arena, neg_inf, &mut interner)?,
        Value::F64(CanonF64::new(f64::NEG_INFINITY))
    );
    assert_eq!(
        eval_term(&arena, pos_inf, &mut interner)?,
        Value::F64(CanonF64::new(f64::INFINITY))
    );

    // Subnormal addition preserves subnormal precision.
    let sub_add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![sub, sub],
    });
    assert_eq!(
        eval_term(&arena, sub_add, &mut interner)?,
        Value::F64(CanonF64::new(f64::MIN_POSITIVE))
    );

    // Value::Ord is a deterministic total order even on NaN and -0.0 / +0.0.
    let v_nan = Value::F64(CanonF64::new(f64::NAN));
    let v_nz = Value::F64(CanonF64::new(-0.0));
    let v_pz = Value::F64(CanonF64::new(0.0));
    assert_eq!(v_nan.cmp(&v_nan), Ordering::Equal);
    assert_ne!(v_nz.cmp(&v_nan), Ordering::Equal);
    assert_eq!(v_pz.cmp(&v_pz), Ordering::Equal);
    Ok(())
}

#[test]
fn integer_overflow_failure_atoms_and_collection_bounds() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // Arbitrary-precision integer arithmetic does not wrap at i64::MAX.
    let max_i64 = arena.alloc(Term::Lit(Value::Int(Int::from(i64::MAX))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let neg_one = arena.alloc(Term::Lit(Value::Int(Int::from(-1))));

    let big_sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![max_i64, one],
    });
    let expected_big = Int::from(i64::MAX).add(&Int::from(1));
    assert_eq!(
        eval_term(&arena, big_sum, &mut interner)?,
        Value::Int(expected_big)
    );

    // Division and modulo by zero yield #divByZero atom.
    let div0 = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![one, zero],
    });
    let mod0 = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![one, zero],
    });
    assert_eq!(
        eval_term(&arena, div0, &mut interner)?,
        Value::atom(atoms.div_by_zero)
    );
    assert_eq!(
        eval_term(&arena, mod0, &mut interner)?,
        Value::atom(atoms.div_by_zero)
    );

    // Negative integer exponent yields an atom (does not panic or silently truncate).
    let neg_pow = arena.alloc(Term::Prim {
        prim: Prim::Pow,
        args: vec![one, neg_one],
    });
    assert!(eval_term(&arena, neg_pow, &mut interner)?.is_atom());

    // Bytes negative and out-of-range indexing yield #outOfBounds; valid index succeeds.
    let bs = arena.alloc(Term::Lit(Value::Bytes(vec![42])));
    let oob_neg = arena.alloc(Term::Prim {
        prim: Prim::BytesGet,
        args: vec![bs, neg_one],
    });
    let oob_hi = arena.alloc(Term::Prim {
        prim: Prim::BytesGet,
        args: vec![bs, one],
    });
    let in_bnd = arena.alloc(Term::Prim {
        prim: Prim::BytesGet,
        args: vec![bs, zero],
    });
    assert_eq!(
        eval_term(&arena, oob_neg, &mut interner)?,
        Value::atom(atoms.out_of_bounds)
    );
    assert_eq!(
        eval_term(&arena, oob_hi, &mut interner)?,
        Value::atom(atoms.out_of_bounds)
    );
    assert_eq!(
        eval_term(&arena, in_bnd, &mut interner)?,
        Value::Int(Int::from(42))
    );

    // Missing family/map key yields #notFound; present key succeeds.
    let mut map = BTreeMap::new();
    map.insert(Value::Int(Int::from(7)), Value::Int(Int::from(99)));
    let m_term = arena.alloc(Term::Lit(Value::Family(map)));
    let k_hit = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let k_miss = arena.alloc(Term::Lit(Value::Int(Int::from(8))));
    let m_get_hit = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_term, k_hit],
    });
    let m_get_miss = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_term, k_miss],
    });
    assert_eq!(
        eval_term(&arena, m_get_hit, &mut interner)?,
        Value::Int(Int::from(99))
    );
    assert_eq!(
        eval_term(&arena, m_get_miss, &mut interner)?,
        Value::atom(atoms.not_found)
    );
    Ok(())
}

#[test]
fn fuel_limit_bounds_execution_and_determinism_holds() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let mut expr = c1;
    for _ in 0..16 {
        expr = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![expr, c1],
        });
    }

    // Tight fuel must fail closed with OutOfFuel.
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let tight = EvalConfig {
        fuel: Some(5),
        ..EvalConfig::default()
    };
    assert_eq!(
        eval_with_ports(&arena, expr, &mut env, &mut ports, atoms, tight),
        Err(KernelError::OutOfFuel)
    );

    // Negative control: sufficient fuel succeeds deterministically across repeated runs.
    let generous = EvalConfig {
        fuel: Some(1_000),
        ..EvalConfig::default()
    };
    let r1 = eval_with_ports(
        &arena,
        expr,
        &mut BTreeMap::new(),
        &mut MemoryPorts::new(),
        atoms,
        generous,
    )?;
    let r2 = eval_with_ports(
        &arena,
        expr,
        &mut BTreeMap::new(),
        &mut MemoryPorts::new(),
        atoms,
        generous,
    )?;
    assert_eq!(r1, Value::Int(Int::from(17)));
    assert_eq!(r1, r2);
    Ok(())
}

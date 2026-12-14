//! Adversarial regression tests for `zed-kernel` equality, ordering, and keypath sharding.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Closure, Prim, Term, TermArena, Value, eval_with_interner, ieee_order,
    surface_min, surface_order, try_surface_eq,
};
use zed_num::{CanonF64, Int};

type Res<T = ()> = Result<T, Box<dyn Error>>;

fn dummy_closure() -> Value {
    let mut arena = TermArena::new();
    let body = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    Value::Closure(Closure {
        params: vec![],
        body,
        captures: BTreeMap::new(),
    })
}

#[test]
fn t01_try_surface_eq_closure_rejection_is_order_independent() {
    let clo = dummy_closure();
    let v1 = Value::Int(Int::from(1));
    let v2 = Value::Int(Int::from(2));

    // Tuple: closure first vs closure second must BOTH return None.
    let t_lhs_a = Value::Tuple(vec![clo.clone(), v1.clone()]);
    let t_rhs_a = Value::Tuple(vec![clo.clone(), v2.clone()]);
    let t_lhs_b = Value::Tuple(vec![v1.clone(), clo.clone()]);
    let t_rhs_b = Value::Tuple(vec![v2.clone(), clo.clone()]);
    assert_eq!(try_surface_eq(&t_lhs_a, &t_rhs_a), None);
    assert_eq!(try_surface_eq(&t_lhs_b, &t_rhs_b), None);

    // Record: closure in field a vs field b must BOTH return None.
    let mut interner = Interner::new();
    let sa = interner.intern("a");
    let sb = interner.intern("b");
    let mut r1 = BTreeMap::new();
    r1.insert(sa, clo.clone());
    r1.insert(sb, v1.clone());
    let mut r2 = BTreeMap::new();
    r2.insert(sa, clo.clone());
    r2.insert(sb, v2.clone());
    assert_eq!(try_surface_eq(&Value::Record(r1), &Value::Record(r2)), None);

    // Atom payload: closure first vs second must BOTH return None.
    let tag = interner.intern("tag");
    let a1 = Value::Atom {
        name: tag,
        payload: vec![clo.clone(), v1.clone()],
    };
    let a2 = Value::Atom {
        name: tag,
        payload: vec![clo.clone(), v2.clone()],
    };
    assert_eq!(try_surface_eq(&a1, &a2), None);

    // Different tuple lengths containing a closure must still reject.
    let short_clo = Value::Tuple(vec![clo]);
    let long_int = Value::Tuple(vec![v1, v2]);
    assert_eq!(try_surface_eq(&short_clo, &long_int), None);
}

#[test]
fn t02_compare_values_and_min_validate_trailing_tuple_elements() {
    let clo = dummy_closure();
    let i1 = Value::Int(Int::from(1));
    let i2 = Value::Int(Int::from(2));
    let i3 = Value::Int(Int::from(3));
    let f3 = Value::F64(CanonF64::new(3.0));
    let sa = Value::Str("a".into());

    // Incompatible trailing tuple element must return None even when prefix differs!
    let lhs_str = Value::Tuple(vec![i1.clone(), sa]);
    let rhs_int = Value::Tuple(vec![i2.clone(), i3.clone()]);
    assert_eq!(ieee_order(&lhs_str, &rhs_int), None);
    assert_eq!(surface_order(&lhs_str, &rhs_int), None);

    // Unorderable closure in trailing position must return None even when prefix differs!
    let lhs_clo = Value::Tuple(vec![i1.clone(), clo.clone()]);
    let rhs_clo = Value::Tuple(vec![i2.clone(), clo]);
    assert_eq!(ieee_order(&lhs_clo, &rhs_clo), None);
    assert_eq!(surface_order(&lhs_clo, &rhs_clo), None);

    // surface_min must reject mismatched trailing numeric types (Int vs F64) even when prefix differs!
    let lhs_num = Value::Tuple(vec![i1.clone(), i2.clone()]);
    let rhs_num = Value::Tuple(vec![i2.clone(), f3]);
    assert_eq!(surface_min(&lhs_num, &rhs_num), None);

    // Sanity positive control: homogeneous tuples still order cleanly.
    let ok_lhs = Value::Tuple(vec![i1, i2.clone()]);
    let ok_rhs = Value::Tuple(vec![i2, i3]);
    assert_eq!(surface_min(&ok_lhs, &ok_rhs), Some(ok_lhs));
}

#[test]
fn t03_keypath_shard_handles_bigint_prefix_and_shard_count() -> Res {
    let mut arena = TermArena::new();
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let kp = Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]);
    let kp_t = arena.alloc(Term::Lit(kp));
    let two_t = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let huge_plen = Int::from(i64::MAX).add(&Int::from(1)); // 2^63 > i64::MAX
    let huge_plen_t = arena.alloc(Term::Lit(Value::Int(huge_plen)));
    let sc8_t = arena.alloc(Term::Lit(Value::Int(Int::from(8))));

    let call_exact = arena.alloc(Term::Prim {
        prim: Prim::KeypathShard,
        args: vec![kp_t, two_t, sc8_t],
    });
    let call_huge_plen = arena.alloc(Term::Prim {
        prim: Prim::KeypathShard,
        args: vec![kp_t, huge_plen_t, sc8_t],
    });
    let v_exact = eval_with_interner(&arena, call_exact, &mut env, atoms, &interner)?;
    let v_huge = eval_with_interner(&arena, call_huge_plen, &mut env, atoms, &interner)?;
    assert_eq!(
        v_huge, v_exact,
        "positive BigInt prefix_len > i64::MAX must clamp to steps.len(), not truncate to 0"
    );

    // Huge shard_count = 2^64 > u64::MAX must return raw u64 digest (non-zero), not 0!
    let huge_sc = Int::from(u64::MAX).add(&Int::from(1));
    let huge_sc_t = arena.alloc(Term::Lit(Value::Int(huge_sc)));
    let call_huge_sc = arena.alloc(Term::Prim {
        prim: Prim::KeypathShard,
        args: vec![kp_t, two_t, huge_sc_t],
    });
    let v_huge_sc = eval_with_interner(&arena, call_huge_sc, &mut env, atoms, &interner)?;
    assert_ne!(
        v_huge_sc,
        Value::Int(Int::zero()),
        "positive BigInt shard_count > i64::MAX must not collapse to 0"
    );
    Ok(())
}

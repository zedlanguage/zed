//! Iterative `Drop for Value` regressions: arbitrarily deep nested values of
//! every container kind are destroyed on the heap with zero OS stack growth,
//! and the consuming `into_*` accessors return payloads or the original value.

use std::collections::BTreeMap;
use std::thread;

use zed_intern::Interner;
use zed_num::{Int, Rat};

use zed_kernel::{BuiltinAtoms, Closure, IntRange, Term, TermArena, TermId, Value, eval};

const DEEP: usize = 100_000;
/// Deliberately tiny stack so any recursive destruction overflows immediately.
const SMALL_STACK: usize = 128 * 1024;

fn wrap(kind: usize, inner: Value, tag: zed_intern::SymId) -> Value {
    match kind % 7 {
        0 => Value::Tuple(vec![inner, Value::Unit]),
        1 => Value::Atom {
            name: tag,
            payload: vec![inner],
        },
        2 => Value::KeyPath(vec![Value::Int(Int::from(1)), inner]),
        3 => Value::Record(BTreeMap::from([(tag, inner)])),
        4 => Value::Family(BTreeMap::from([(Value::Int(Int::from(0)), inner)])),
        5 => Value::Family(BTreeMap::from([(inner, Value::Bool(true))])),
        _ => Value::Closure(Closure {
            params: vec![tag],
            body: TermId(0),
            captures: BTreeMap::from([(tag, inner)]),
        }),
    }
}

fn build_deep(kind_of: impl Fn(usize) -> usize, depth: usize) -> Value {
    let mut interner = Interner::new();
    let tag = interner.intern("tag");
    let mut v = Value::Str("leaf".to_owned());
    for i in 0..depth {
        v = wrap(kind_of(i), v, tag);
    }
    v
}

/// Runs `f` on a fresh thread with a tiny stack, returning `true` on success.
fn on_small_stack(f: impl FnOnce() + Send + 'static) -> bool {
    thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(f)
        .is_ok_and(|handle| handle.join().is_ok())
}

#[test]
fn deep_values_of_every_container_kind_drop_on_a_tiny_stack() {
    for kind in 0..7 {
        let v = build_deep(move |_| kind, DEEP);
        assert!(on_small_stack(move || drop(v)));
    }
    let mixed = build_deep(|i| i, DEEP);
    assert!(on_small_stack(move || drop(mixed)));
}

#[test]
fn deep_value_clone_compare_and_drop_iterative_stay_stack_safe() {
    let v = build_deep(|i| i * 3, DEEP);
    assert!(on_small_stack(move || {
        let copy = v.clone();
        assert!(copy == v);
        copy.drop_iterative();
        v.drop_iterative();
    }));
}

#[test]
fn deep_literal_survives_evaluation_and_result_drop() {
    let v = build_deep(|_| 0, DEEP);
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let root = arena.alloc(Term::Lit(v));
    let mut env = BTreeMap::new();
    let out = eval(&arena, root, &mut env, atoms).expect("deep literal evaluates");
    assert!(matches!(out, Value::Tuple(_)));
    drop(arena);
    assert!(on_small_stack(move || drop(out)));
}

#[test]
fn shallow_and_wide_values_drop_with_ordinary_glue() {
    let wide = Value::Tuple((0..10_000).map(|i| Value::Int(Int::from(i))).collect());
    let nested_once = Value::Tuple(vec![
        Value::Tuple(Vec::new()),
        Value::Record(BTreeMap::new()),
        Value::Family(BTreeMap::new()),
        Value::KeyPath(Vec::new()),
        Value::Tuple(vec![Value::Unit, Value::Bool(false)]),
    ]);
    let wide_of_deep = Value::Tuple((0..64).map(|_| build_deep(|i| i, 2_000)).collect());
    assert!(on_small_stack(move || {
        drop(wide);
        drop(nested_once);
        drop(wide_of_deep);
    }));
}

#[test]
fn consuming_accessors_return_payload_or_original_value() {
    let mut interner = Interner::new();
    let tag = interner.intern("tag");

    assert_eq!(Value::Int(Int::from(7)).into_int(), Ok(Int::from(7)));
    assert_eq!(Value::Rat(Rat::zero()).into_rat(), Ok(Rat::zero()));
    assert_eq!(Value::Str("s".into()).into_str(), Ok("s".to_owned()));
    assert_eq!(Value::Bytes(vec![1, 2]).into_bytes(), Ok(vec![1, 2]));
    assert_eq!(
        Value::Tuple(vec![Value::Unit]).into_tuple(),
        Ok(vec![Value::Unit])
    );
    assert_eq!(
        Value::KeyPath(vec![Value::Unit]).into_keypath(),
        Ok(vec![Value::Unit])
    );
    let rec = BTreeMap::from([(tag, Value::Unit)]);
    assert_eq!(Value::Record(rec.clone()).into_record(), Ok(rec));
    let fam = BTreeMap::from([(Value::Unit, Value::Bool(true))]);
    assert_eq!(Value::Family(fam.clone()).into_family(), Ok(fam));
    let cl = Closure {
        params: vec![tag],
        body: TermId(3),
        captures: BTreeMap::from([(tag, Value::Int(Int::from(1)))]),
    };
    assert_eq!(Value::Closure(cl.clone()).into_closure(), Ok(cl));
    let range = IntRange::closed(Int::from(0), Int::from(9));
    let got = Value::Range(range.clone()).into_range();
    assert!(got.is_ok_and(|r| Value::Range(r) == Value::Range(range)));
    assert_eq!(
        Value::Atom {
            name: tag,
            payload: vec![Value::Unit],
        }
        .into_atom(),
        Ok((tag, vec![Value::Unit]))
    );

    // Every accessor returns the untouched original on a variant mismatch.
    assert_eq!(Value::Unit.into_int(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_rat(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_str(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_bytes(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_tuple(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_keypath(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_record(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_family(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_closure(), Err(Value::Unit));
    assert_eq!(Value::Unit.into_range(), Err(Value::Unit));
    assert_eq!(Value::Bool(true).into_atom(), Err(Value::Bool(true)));
}

//! Iterative `Drop for Value` regressions: arbitrarily deep nested values of
//! every container kind are destroyed on the heap with zero OS stack growth,
//! and the consuming `into_*` accessors return payloads or the original value.

use std::collections::BTreeMap;
use std::thread;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, Closure, FamilyId, IntRange, KernelError, Term, TermArena, TermId, Value, eval,
};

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

#[derive(Debug)]
#[expect(
    dead_code,
    reason = "mirror type solely compares std derived Debug output"
)]
struct MirrorClosure {
    params: Vec<SymId>,
    body: TermId,
    captures: BTreeMap<SymId, MirrorValue>,
}

#[derive(Debug)]
#[expect(
    dead_code,
    reason = "mirror type solely compares std derived Debug output"
)]
enum MirrorValue {
    Unit,
    Bool(bool),
    Int(Int),
    Rat(Rat),
    F64(CanonF64),
    Str(String),
    Bytes(Vec<u8>),
    Atom {
        name: SymId,
        payload: Vec<MirrorValue>,
    },
    Tuple(Vec<MirrorValue>),
    Record(BTreeMap<SymId, MirrorValue>),
    KeyPath(Vec<MirrorValue>),
    Range(IntRange),
    IntervalSet(Vec<(i64, i64)>),
    Family(BTreeMap<MirrorValue, MirrorValue>),
    Closure(MirrorClosure),
    Lazy(FamilyId),
    UnboundKey,
}

impl PartialEq for MirrorValue {
    fn eq(&self, other: &Self) -> bool {
        format!("{self:?}") == format!("{other:?}")
    }
}
impl Eq for MirrorValue {}
impl PartialOrd for MirrorValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for MirrorValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        format!("{self:?}").cmp(&format!("{other:?}"))
    }
}

fn to_mirror(v: &Value) -> MirrorValue {
    match v {
        Value::Unit => MirrorValue::Unit,
        Value::Bool(b) => MirrorValue::Bool(*b),
        Value::Int(n) => MirrorValue::Int(n.clone()),
        Value::Rat(r) => MirrorValue::Rat(r.clone()),
        Value::F64(x) => MirrorValue::F64(*x),
        Value::Str(s) => MirrorValue::Str(s.clone()),
        Value::Bytes(b) => MirrorValue::Bytes(b.clone()),
        Value::Atom { name, payload } => MirrorValue::Atom {
            name: *name,
            payload: payload.iter().map(to_mirror).collect(),
        },
        Value::Tuple(xs) => MirrorValue::Tuple(xs.iter().map(to_mirror).collect()),
        Value::Record(m) => {
            MirrorValue::Record(m.iter().map(|(&k, v)| (k, to_mirror(v))).collect())
        }
        Value::KeyPath(xs) => MirrorValue::KeyPath(xs.iter().map(to_mirror).collect()),
        Value::Range(r) => MirrorValue::Range(r.clone()),
        Value::IntervalSet(ivs) => MirrorValue::IntervalSet(ivs.clone()),
        Value::Family(m) => MirrorValue::Family(
            m.iter()
                .map(|(k, v)| (to_mirror(k), to_mirror(v)))
                .collect(),
        ),
        Value::Closure(cl) => MirrorValue::Closure(MirrorClosure {
            params: cl.params.clone(),
            body: cl.body,
            captures: cl
                .captures
                .iter()
                .map(|(&k, v)| (k, to_mirror(v)))
                .collect(),
        }),
        Value::Lazy(id) => MirrorValue::Lazy(*id),
        Value::UnboundKey => MirrorValue::UnboundKey,
    }
}

#[test]
fn iterative_debug_matches_derived_debug_in_compact_and_alternate_modes() {
    let s0 = SymId(0);
    let s1 = SymId(1);
    let cl_empty = Closure {
        params: Vec::new(),
        body: TermId(2),
        captures: BTreeMap::new(),
    };
    let cl_full = Closure {
        params: vec![s0, s1],
        body: TermId(9),
        captures: BTreeMap::from([
            (s0, Value::Int(Int::from(42))),
            (s1, Value::Tuple(vec![Value::Unit, Value::Bool(true)])),
        ]),
    };
    let samples = vec![
        Value::Unit,
        Value::UnboundKey,
        Value::Bool(true),
        Value::Int(Int::from(-123)),
        Value::Rat(Rat::from_f64(0.75).expect("rat")),
        Value::F64(CanonF64::new(1.5)),
        Value::Str("a\nb\"c".to_owned()),
        Value::Bytes(vec![0, 255]),
        Value::Range(IntRange::closed(Int::from(1), Int::from(5))),
        Value::Range(IntRange::open(Int::from(0))),
        Value::Lazy(FamilyId(7)),
        Value::Atom {
            name: s0,
            payload: Vec::new(),
        },
        Value::Atom {
            name: s1,
            payload: vec![Value::Int(Int::from(1)), Value::Bool(false)],
        },
        Value::Tuple(Vec::new()),
        Value::Tuple(vec![
            Value::Unit,
            Value::Tuple(vec![Value::Int(Int::from(2))]),
        ]),
        Value::KeyPath(Vec::new()),
        Value::KeyPath(vec![Value::Int(Int::from(0)), Value::Str("k".to_owned())]),
        Value::Record(BTreeMap::new()),
        Value::Record(BTreeMap::from([
            (s0, Value::Bool(true)),
            (
                s1,
                Value::Range(IntRange::half_open(Int::from(0), Int::from(3))),
            ),
        ])),
        Value::Family(BTreeMap::new()),
        Value::Family(BTreeMap::from([
            (Value::Int(Int::from(1)), Value::Str("one".to_owned())),
            (
                Value::Int(Int::from(2)),
                Value::Tuple(vec![Value::Unit, Value::UnboundKey]),
            ),
        ])),
        Value::Closure(cl_empty.clone()),
        Value::Closure(cl_full.clone()),
    ];

    for val in &samples {
        let mirror = to_mirror(val);
        let expected_compact = format!("{mirror:?}")
            .replace("MirrorClosure", "Closure")
            .replace("MirrorValue", "Value");
        let expected_alt = format!("{mirror:#?}")
            .replace("MirrorClosure", "Closure")
            .replace("MirrorValue", "Value");
        assert_eq!(format!("{val:?}"), expected_compact);
        assert_eq!(format!("{val:#?}"), expected_alt);
    }

    // Standalone Closure Debug matches derived format in both compact and alternate modes.
    for cl in [&cl_empty, &cl_full] {
        let mc = MirrorClosure {
            params: cl.params.clone(),
            body: cl.body,
            captures: cl
                .captures
                .iter()
                .map(|(&k, v)| (k, to_mirror(v)))
                .collect(),
        };
        assert_eq!(
            format!("{cl:?}"),
            format!("{mc:?}").replace("MirrorClosure", "Closure")
        );
        assert_eq!(
            format!("{cl:#?}"),
            format!("{mc:#?}").replace("MirrorClosure", "Closure")
        );
    }

    // Deep alternate indentation exceeding 16 levels (64+ spaces) exercises multi-chunk indent.
    let nested = build_deep(|_| 0, 20);
    let mirror_nested = to_mirror(&nested);
    assert_eq!(format!("{nested:#?}"), format!("{mirror_nested:#?}"));

    // Formatting errors from failing sinks propagate cleanly without panicking.
    struct FailAfter(usize);
    impl std::fmt::Write for FailAfter {
        fn write_str(&mut self, _s: &str) -> std::fmt::Result {
            if self.0 == 0 {
                return Err(std::fmt::Error);
            }
            self.0 -= 1;
            Ok(())
        }
    }
    let composite = Value::Tuple(vec![
        Value::Atom {
            name: s0,
            payload: vec![Value::Range(IntRange::closed(Int::from(1), Int::from(2)))],
        },
        Value::Record(BTreeMap::from([
            (s0, Value::Unit),
            (s1, Value::Bool(false)),
        ])),
        Value::Family(BTreeMap::from([
            (Value::Int(Int::from(1)), Value::Unit),
            (Value::Int(Int::from(2)), Value::Closure(cl_full)),
        ])),
    ]);
    for limit in 0..160 {
        let _ = std::fmt::write(&mut FailAfter(limit), format_args!("{composite:?}"));
        let _ = std::fmt::write(&mut FailAfter(limit), format_args!("{composite:#?}"));
    }
}

#[test]
fn deep_values_and_kernel_errors_format_on_a_tiny_stack() {
    for kind in 0..7 {
        let v = build_deep(move |_| kind, DEEP);
        assert!(on_small_stack(move || {
            let err = KernelError::KeyCollision { key: v };
            let rendered = err.to_string();
            assert!(rendered.starts_with("key collision at "));
            assert!(rendered.contains("\"leaf\""));
        }));
    }

    // Deep standalone Closure and multi-value KernelError variants also stay stack-safe.
    let deep_tuple = build_deep(|_| 0, DEEP);
    let deep_closure = Closure {
        params: vec![SymId(0)],
        body: TermId(0),
        captures: BTreeMap::from([(SymId(1), build_deep(|_| 6, DEEP))]),
    };
    assert!(on_small_stack(move || {
        let cl_text = format!("{deep_closure:?}");
        assert!(cl_text.starts_with("Closure { params: [SymId(0)]"));
        let distinct = KernelError::DistinctKeysCollision {
            port: SymId(3),
            key: deep_tuple,
        };
        assert!(distinct.to_string().contains("duplicate key Tuple("));
    }));
}

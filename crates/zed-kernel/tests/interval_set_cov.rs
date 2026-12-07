//! Exhaustive unit-coverage suite for `zed-kernel::interval_set` and
//! `Value::IntervalSet` traits (Debug, Ord, diff_eq, keypath hash).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::interval_set::{
    KERNEL_INTERVAL_SET_MAGIC, coalesce_kernel_intervals, decode_spec_bytes,
    kernel_intervals_contains, kernel_intervals_diff, kernel_intervals_intersect,
    kernel_intervals_total_len, kernel_intervals_union,
};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, IntRange, KernelError, MemoryPorts, Prim, Term, TermArena, Value,
    eval_with_ports, surface_eq,
};
use zed_num::Int;

fn eval_prim(prim: Prim, args: Vec<Value>) -> Result<Value, KernelError> {
    let mut arena = TermArena::new();
    let arg_ids: Vec<_> = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim,
        args: arg_ids,
    });
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut ports = MemoryPorts::new();
    let mut env = BTreeMap::new();
    eval_with_ports(
        &arena,
        root,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
}

fn encode_test_spec(flags: u8, ivs: &[(i64, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + ivs.len() * 16);
    out.extend_from_slice(KERNEL_INTERVAL_SET_MAGIC);
    out.extend_from_slice(&[flags, 0, 0, 0]);
    out.extend_from_slice(&(ivs.len() as u32).to_le_bytes());
    for &(lo, hi) in ivs {
        out.extend_from_slice(&lo.to_le_bytes());
        out.extend_from_slice(&hi.to_le_bytes());
    }
    out
}

#[test]
fn kernel_interval_set_algebra_and_value_traits() {
    let mut raw = vec![(20, 30), (0, 10), (11, 15), (9, 2)];
    coalesce_kernel_intervals(&mut raw);
    assert_eq!(raw, vec![(0, 15), (20, 30)]);

    let b = vec![(5, 25), (100, 110), (200, 210), (300, 310), (400, 410)];
    assert!(kernel_intervals_contains(&raw, 12) && !kernel_intervals_contains(&raw, 18));
    assert!(kernel_intervals_contains(&b, 305) && !kernel_intervals_contains(&b, 250));
    assert_eq!(kernel_intervals_total_len(&raw), Int::from(27));
    assert_eq!(
        kernel_intervals_total_len(&[(i64::MIN, i64::MAX)]),
        Int::from(1u128 << 64)
    );

    let u = kernel_intervals_union(&raw, &b);
    let inter = kernel_intervals_intersect(&raw, &b);
    let diff = kernel_intervals_diff(&raw, &b);
    assert_eq!(inter, vec![(5, 15), (20, 25)]);
    assert_eq!(diff, vec![(0, 4), (26, 30)]);
    assert_eq!(kernel_intervals_diff(&u, &b), diff);

    let v1 = Value::IntervalSet(raw);
    let v2 = Value::IntervalSet(b);
    assert!(format!("{v1:?}").contains("IntervalSet"));
    assert!(surface_eq(&v1, &v1));
    assert!(!surface_eq(&v1, &v2));
    assert_eq!(v1.cmp(&v2), Ordering::Less);
}

#[test]
fn kernel_interval_set_prims_codec_and_errors() {
    let enc = encode_test_spec(3, &[(0, 10)]);
    assert_eq!(decode_spec_bytes(&enc), Some((true, vec![(0, 10)])));
    assert_eq!(decode_spec_bytes(b"BAD"), None);
    let mut bad = enc.clone();
    bad[8] = 9;
    assert_eq!(decode_spec_bytes(&bad), None);
    let mut bad_len = enc.clone();
    bad_len.pop();
    assert_eq!(decode_spec_bytes(&bad_len), None);

    assert_eq!(
        eval_prim(
            Prim::TestIntervalSet,
            vec![Value::Bytes(enc.clone()), Value::Int(Int::from(5))]
        )
        .ok(),
        Some(Value::Bool(false))
    );
    assert_eq!(
        eval_prim(
            Prim::TestIntervalSet,
            vec![Value::Bytes(enc.clone()), Value::Bool(true)]
        )
        .ok(),
        Some(Value::Bool(true))
    );
    assert_eq!(
        eval_prim(
            Prim::TestIntervalSet,
            vec![
                Value::Bytes(enc),
                Value::Int(Int::from(i128::from(i64::MAX) + 5))
            ]
        )
        .ok(),
        Some(Value::Bool(true))
    );
    assert!(eval_prim(Prim::TestIntervalSet, vec![Value::Unit]).is_err());
    assert!(
        eval_prim(
            Prim::TestIntervalSet,
            vec![Value::Unit, Value::Int(Int::from(0))]
        )
        .is_err()
    );
    assert!(
        eval_prim(
            Prim::TestIntervalSet,
            vec![Value::Bytes(vec![1, 2]), Value::Int(Int::from(0))]
        )
        .is_err()
    );
    let mut bad_inv = encode_test_spec(0, &[(10, 5)]);
    assert_eq!(decode_spec_bytes(&bad_inv), None);
    bad_inv = encode_test_spec(0, &[(1, 2), (2, 5)]);
    assert_eq!(decode_spec_bytes(&bad_inv), None);
}

#[test]
fn kernel_interval_set_make_count_and_set_algebra_prims() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_atom = Value::atom(atoms.div_by_zero);

    assert_eq!(
        eval_prim(Prim::IntervalSetMake, vec![Value::Unit]).ok(),
        Some(Value::IntervalSet(vec![]))
    );
    assert_eq!(
        eval_prim(Prim::IntervalSetMake, vec![err_atom.clone()]).ok(),
        Some(err_atom.clone())
    );
    let r = Value::Range(IntRange::closed(Int::from(0), Int::from(10)));
    let r_empty = Value::Range(IntRange::closed(Int::from(10), Int::from(0)));
    assert_eq!(
        eval_prim(Prim::IntervalSetMake, vec![r_empty]).ok(),
        Some(Value::IntervalSet(vec![]))
    );
    let made = eval_prim(
        Prim::IntervalSetMake,
        vec![Value::Tuple(vec![r.clone(), Value::Int(Int::from(20))])],
    )
    .ok();
    assert_eq!(made, Some(Value::IntervalSet(vec![(0, 10), (20, 20)])));
    assert_eq!(
        eval_prim(
            Prim::IntervalSetMake,
            vec![Value::Tuple(vec![r.clone(), err_atom.clone()])]
        )
        .ok(),
        Some(err_atom.clone())
    );
    assert_eq!(
        eval_prim(
            Prim::IntervalSetMake,
            vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]
        )
        .ok(),
        Some(Value::IntervalSet(vec![(1, 2)]))
    );
    assert!(
        eval_prim(
            Prim::IntervalSetMake,
            vec![Value::Range(IntRange::open(Int::from(0)))]
        )
        .is_err()
    );
    assert!(eval_prim(Prim::IntervalSetMake, vec![Value::Bool(true)]).is_err());
}

#[test]
fn kernel_interval_set_count_algebra_and_digest() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_atom = Value::atom(atoms.div_by_zero);
    let r = Value::Range(IntRange::closed(Int::from(0), Int::from(10)));
    let v1 = Value::IntervalSet(vec![(0, 15), (20, 30)]);
    assert_eq!(
        eval_prim(Prim::IntervalSetCount, vec![v1.clone()]).ok(),
        Some(Value::Int(Int::from(2)))
    );
    assert_eq!(
        eval_prim(Prim::IntervalSetCount, vec![err_atom.clone()]).ok(),
        Some(err_atom.clone())
    );
    assert!(eval_prim(Prim::IntervalSetCount, vec![Value::Bool(false)]).is_err());
    assert!(eval_prim(Prim::IntervalSetCount, vec![v1.clone(), v1.clone()]).is_err());
    assert_eq!(
        eval_prim(Prim::Count, vec![v1.clone()]).ok(),
        Some(Value::Int(Int::from(27)))
    );
    assert_eq!(
        eval_prim(
            Prim::ContainsKey,
            vec![Value::Int(Int::from(5)), v1.clone()]
        )
        .ok(),
        Some(Value::Bool(true))
    );
    assert_eq!(
        eval_prim(Prim::SetUnion, vec![r.clone(), v1.clone()]).ok(),
        Some(Value::IntervalSet(vec![(0, 15), (20, 30)]))
    );
    assert_eq!(
        eval_prim(Prim::SetUnion, vec![v1.clone(), err_atom.clone()]).ok(),
        Some(err_atom)
    );
    assert!(eval_prim(Prim::SetUnion, vec![v1.clone(), Value::Bool(true)]).is_err());
    assert_eq!(
        eval_prim(Prim::SetInter, vec![v1.clone(), r.clone()]).ok(),
        Some(Value::IntervalSet(vec![(0, 10)]))
    );
    assert_eq!(
        eval_prim(Prim::Eq, vec![v1.clone(), v1.clone()]).ok(),
        Some(Value::Bool(true))
    );
    assert_eq!(
        eval_prim(Prim::SetDiff, vec![v1.clone(), r]).ok(),
        Some(Value::IntervalSet(vec![(11, 15), (20, 30)]))
    );
    assert!(zed_kernel::try_value_digest(&v1, Some(&interner)).is_ok());
}

#[test]
fn kernel_diff_eq_range_and_slice_stop_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let r5 = Value::Range(IntRange::closed(Int::from(0), Int::from(5)));
    assert_eq!(
        eval_prim(Prim::Eq, vec![r5.clone(), r5]).ok(),
        Some(Value::Bool(true))
    );
    let mut arena = TermArena::new();
    let seq = arena.alloc(Term::Lit(Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::Int(Int::from(2)),
    ])));
    let mode = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let lo = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let hi = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let p_x = interner.intern("x");
    let x_var = arena.alloc(Term::Var(p_x));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let inc = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, one],
    });
    let kf = arena.alloc(Term::Lambda {
        params: vec![p_x],
        body: inc,
    });
    let rng = arena.alloc(Term::Range {
        start: lo,
        end: Some(hi),
        inclusive: true,
    });
    let bad_call = arena.alloc(Term::App {
        callee: one,
        args: vec![x_var],
    });
    let lazy_err = arena.alloc(Term::Fam {
        domain: rng,
        key_var: p_x,
        body: bad_call,
    });
    let kf_err = arena.alloc(Term::Lambda {
        params: vec![p_x],
        body: lazy_err,
    });
    let (mut env, mut ports) = (BTreeMap::new(), MemoryPorts::new());
    for (coll, f, ok) in [
        (seq, kf, true),
        (rng, kf, true),
        (seq, kf_err, false),
        (rng, kf_err, false),
        (seq, one, false),
        (rng, one, false),
    ] {
        let root = arena.alloc(Term::Prim {
            prim: Prim::SeqSliceByKey,
            args: vec![coll, mode, lo, hi, f],
        });
        let got = eval_with_ports(
            &arena,
            root,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default(),
        );
        assert_eq!(got.is_ok(), ok, "sliceByKey ok={ok}: {got:?}");
    }
}

#[test]
fn kernel_diff_eq_interval_set_range_and_fuel_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let k1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let k2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let iset = arena.alloc(Term::Lit(Value::IntervalSet(vec![(0, 5), (10, 15)])));
    let c0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let c5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let rng_raw = arena.alloc(Term::Range {
        start: c0,
        end: Some(c5),
        inclusive: true,
    });
    let rng = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![rng_raw, c1],
    });
    let m1 = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![k1, iset, k2, rng],
    });
    let m2 = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![k1, iset, k2, rng],
    });
    let diff = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![m1, m2, c0],
    });
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let res = eval_with_ports(
        &arena,
        diff,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert!(res.is_ok(), "diff: {res:?}");
    let tiny = EvalConfig {
        fuel: Some(5),
        ..EvalConfig::default()
    };
    assert!(eval_with_ports(&arena, diff, &mut env, &mut ports, atoms, tiny).is_err());
}

//! Coverage and adversarial edge-case audit tests for `zed-kernel`
//! (`type_test`, `type_test_dec`, `term`).

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::type_test::{KERNEL_TYPE_TEST_MAGIC, eval_type_test};
use zed_kernel::{
    BuiltinAtoms, FamilyArena, FoldPolicy, IntRange, ParForkJoinMode, Prim, Term, TermArena, Value,
    eval,
};
use zed_num::{CanonF64, Int, Rat};

fn encode_spec(negated: bool, root: u32, nodes: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(KERNEL_TYPE_TEST_MAGIC);
    out.push(u8::from(negated));
    out.extend_from_slice(&root.to_le_bytes());
    out.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    for n in nodes {
        out.extend_from_slice(n);
    }
    out
}

fn n_carrier(code: u8) -> Vec<u8> {
    vec![0, code]
}

fn n_bool(b: bool) -> Vec<u8> {
    vec![1, u8::from(b)]
}

fn n_int_bound(lo: Option<i64>, hi: Option<i64>) -> Vec<u8> {
    let flags = u8::from(lo.is_some()) | (u8::from(hi.is_some()) << 1);
    let mut v = vec![2, flags];
    v.extend_from_slice(&lo.unwrap_or(0).to_le_bytes());
    v.extend_from_slice(&hi.unwrap_or(0).to_le_bytes());
    v
}

fn n_int_mod(modulus: i64, rem: i64) -> Vec<u8> {
    let mut v = vec![3];
    v.extend_from_slice(&modulus.to_le_bytes());
    v.extend_from_slice(&rem.to_le_bytes());
    v
}

fn n_int_set(ivs: &[(i64, i64)]) -> Vec<u8> {
    let mut v = vec![4];
    v.extend_from_slice(&(ivs.len() as u32).to_le_bytes());
    for &(lo, hi) in ivs {
        v.extend_from_slice(&lo.to_le_bytes());
        v.extend_from_slice(&hi.to_le_bytes());
    }
    v
}

fn n_float_bound(lo: Option<f64>, hi: Option<f64>, may_nan: bool) -> Vec<u8> {
    let flags = u8::from(lo.is_some()) | (u8::from(hi.is_some()) << 1) | (u8::from(may_nan) << 2);
    let mut v = vec![5, flags];
    v.extend_from_slice(&lo.map_or(0u64, f64::to_bits).to_le_bytes());
    v.extend_from_slice(&hi.map_or(0u64, f64::to_bits).to_le_bytes());
    v
}

fn n_idx_list(tag: u8, items: &[u32]) -> Vec<u8> {
    let mut v = vec![tag];
    v.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for &i in items {
        v.extend_from_slice(&i.to_le_bytes());
    }
    v
}

fn n_record(open: bool, fields: &[(u32, u32)]) -> Vec<u8> {
    let mut v = vec![10, u8::from(open)];
    v.extend_from_slice(&(fields.len() as u32).to_le_bytes());
    for &(k, p) in fields {
        v.extend_from_slice(&k.to_le_bytes());
        v.extend_from_slice(&p.to_le_bytes());
    }
    v
}

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn check(fam: &FamilyArena, bytes: &[u8], val: &Value) -> bool {
    let res = eval_type_test(fam, bytes, val);
    assert!(matches!(res, Ok(Value::Bool(_))), "unexpected {res:?}");
    matches!(res, Ok(Value::Bool(true)))
}

fn eval_type_test_on_array(spec: Vec<u8>, elems: &[Value]) -> bool {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    // Build a PVec via ArraySlice(Tuple(elems), 0, elems.len())
    let tup = arena.alloc(Term::Lit(Value::Tuple(elems.to_vec())));
    let z = arena.alloc(Term::Lit(iv(0)));
    let n = arena.alloc(Term::Lit(iv(elems.len() as i64)));
    let pvec = arena.alloc(Term::Prim {
        prim: Prim::ArraySlice,
        args: vec![tup, z, n],
    });
    let spec_term = arena.alloc(Term::Lit(Value::Bytes(spec)));
    let root = arena.alloc(Term::Prim {
        prim: Prim::TestIntervalSet,
        args: vec![spec_term, pvec],
    });
    let mut env = BTreeMap::new();
    let res = eval(&arena, root, &mut env, atoms);
    assert!(matches!(res, Ok(Value::Bool(_))), "unexpected {res:?}");
    matches!(res, Ok(Value::Bool(true)))
}

#[test]
fn type_test_scalars_and_carriers() {
    let fam = FamilyArena::new();
    let set_val = Value::Family(BTreeMap::from([(iv(1), iv(1))]));
    let map_val = Value::Family(BTreeMap::from([(iv(1), iv(2))]));
    let rng = Value::Range(IntRange::closed(Int::from(0), Int::from(3)));
    let vals: &[(u8, Value)] = &[
        (0, Value::Unit),
        (1, Value::Bool(true)),
        (2, iv(42)),
        (3, Value::Rat(Rat::one())),
        (4, Value::F64(CanonF64::new(1.5))),
        (5, Value::Str("hi".to_owned())),
        (6, Value::Bytes(vec![1, 2])),
        (8, set_val),
        (9, map_val),
        (10, rng),
        (11, Value::IntervalSet(vec![(0, 5)])),
        (12, Value::Record(BTreeMap::new())),
        (13, Value::Tuple(vec![])),
        (15, Value::atom(SymId(1))),
        (16, Value::Unit),
    ];
    for (code, val) in vals {
        let spec = encode_spec(false, 0, &[n_carrier(*code)]);
        assert!(check(&fam, &spec, val), "carrier {code} failed");
    }
    assert!(eval_type_test_on_array(
        encode_spec(false, 0, &[n_carrier(7)]),
        &[iv(1)]
    ));
    let bad_carrier = encode_spec(false, 0, &[n_carrier(99)]);
    assert!(!check(&fam, &bad_carrier, &Value::Unit));

    let b_true = encode_spec(false, 0, &[n_bool(true)]);
    assert!(check(&fam, &b_true, &Value::Bool(true)));
    assert!(!check(&fam, &b_true, &Value::Bool(false)));
    assert!(!check(&fam, &b_true, &iv(1)));

    let neg_spec = encode_spec(true, 0, &[n_bool(true)]);
    assert!(!check(&fam, &neg_spec, &Value::Bool(true)));
    assert!(check(&fam, &neg_spec, &Value::Bool(false)));
}

#[test]
fn type_test_numeric_edges_i64_min_and_float_specials() {
    let fam = FamilyArena::new();
    let ib = encode_spec(false, 0, &[n_int_bound(Some(i64::MIN), Some(10))]);
    assert!(check(&fam, &ib, &iv(i64::MIN)));
    assert!(check(&fam, &ib, &iv(10)));
    assert!(!check(&fam, &ib, &iv(11)));
    assert!(!check(&fam, &ib, &Value::Unit));

    let im = encode_spec(false, 0, &[n_int_mod(4, 1)]);
    assert!(check(&fam, &im, &iv(5)));
    assert!(check(&fam, &im, &iv(-3)));
    assert!(!check(&fam, &im, &iv(6)));
    assert!(!check(&fam, &im, &Value::Unit));

    let iset = encode_spec(false, 0, &[n_int_set(&[(i64::MIN, -10), (0, 5), (10, 20)])]);
    assert!(check(&fam, &iset, &iv(i64::MIN)));
    assert!(check(&fam, &iset, &iv(3)));
    assert!(!check(&fam, &iset, &iv(7)));
    assert!(!check(&fam, &iset, &Value::Unit));

    let fb_no_nan = encode_spec(false, 0, &[n_float_bound(Some(-0.0), Some(1.0), false)]);
    assert!(check(&fam, &fb_no_nan, &Value::F64(CanonF64::new(-0.0))));
    assert!(check(&fam, &fb_no_nan, &Value::F64(CanonF64::new(0.0))));
    assert!(check(
        &fam,
        &fb_no_nan,
        &Value::F64(CanonF64::new(f64::MIN_POSITIVE / 2.0))
    ));
    assert!(!check(&fam, &fb_no_nan, &Value::F64(CanonF64::new(-1.0))));
    assert!(!check(&fam, &fb_no_nan, &Value::F64(CanonF64::new(2.0))));
    assert!(!check(
        &fam,
        &fb_no_nan,
        &Value::F64(CanonF64::new(f64::NAN))
    ));
    assert!(!check(&fam, &fb_no_nan, &iv(0)));

    let fb_nan = encode_spec(false, 0, &[n_float_bound(None, None, true)]);
    assert!(check(&fam, &fb_nan, &Value::F64(CanonF64::new(f64::NAN))));
}

#[test]
fn type_test_atoms_tuples_records_arrays_and_combinators() {
    let fam = FamilyArena::new();
    let mut tag = vec![6];
    tag.extend_from_slice(&7u32.to_le_bytes());
    let mut bare = vec![7];
    bare.extend_from_slice(&7u32.to_le_bytes());
    let mut payload_node = vec![8];
    payload_node.extend_from_slice(&7u32.to_le_bytes());
    payload_node.extend_from_slice(&0u32.to_le_bytes());

    let atom_bare = Value::atom(SymId(7));
    let atom_one = Value::Atom {
        name: SymId(7),
        payload: vec![iv(5)],
    };
    let atom_two = Value::Atom {
        name: SymId(7),
        payload: vec![iv(5), Value::Bool(true)],
    };
    assert!(check(&fam, &encode_spec(false, 0, &[tag]), &atom_one));
    assert!(check(
        &fam,
        &encode_spec(false, 0, &[bare.clone()]),
        &atom_bare
    ));
    assert!(!check(&fam, &encode_spec(false, 0, &[bare]), &atom_one));

    let sp_one = encode_spec(false, 1, &[n_carrier(2), payload_node.clone()]);
    assert!(check(&fam, &sp_one, &atom_one));
    assert!(!check(&fam, &sp_one, &atom_bare));
    assert!(!check(&fam, &sp_one, &iv(5)));

    let sp_two = encode_spec(
        false,
        3,
        &[
            n_idx_list(9, &[1, 2]),
            n_carrier(2),
            n_carrier(1),
            payload_node,
        ],
    );
    assert!(check(&fam, &sp_two, &atom_two));

    let t_empty = encode_spec(false, 0, &[n_idx_list(9, &[])]);
    assert!(check(&fam, &t_empty, &Value::Tuple(vec![])));
    assert!(!check(&fam, &t_empty, &Value::Tuple(vec![Value::Unit])));
    assert!(!check(&fam, &t_empty, &Value::Unit));

    let t_pair = encode_spec(
        false,
        2,
        &[n_carrier(2), n_carrier(1), n_idx_list(9, &[0, 1])],
    );
    assert!(check(
        &fam,
        &t_pair,
        &Value::Tuple(vec![iv(1), Value::Bool(false)])
    ));
    assert!(!check(
        &fam,
        &t_pair,
        &Value::Tuple(vec![Value::Bool(true), Value::Bool(false)])
    ));

    let r_empty = encode_spec(false, 0, &[n_record(false, &[])]);
    assert!(check(&fam, &r_empty, &Value::Record(BTreeMap::new())));
    assert!(!check(&fam, &r_empty, &Value::Unit));

    let r_closed = encode_spec(
        false,
        2,
        &[
            n_carrier(2),
            n_carrier(1),
            n_record(false, &[(1, 0), (2, 1)]),
        ],
    );
    let rec_ok = Value::Record(BTreeMap::from([
        (SymId(1), iv(9)),
        (SymId(2), Value::Bool(true)),
    ]));
    let rec_extra = Value::Record(BTreeMap::from([
        (SymId(1), iv(9)),
        (SymId(2), Value::Bool(true)),
        (SymId(3), Value::Unit),
    ]));
    let rec_miss = Value::Record(BTreeMap::from([(SymId(1), iv(9)), (SymId(9), Value::Unit)]));
    assert!(check(&fam, &r_closed, &rec_ok));
    assert!(!check(&fam, &r_closed, &rec_extra));
    assert!(!check(&fam, &r_closed, &rec_miss));

    let r_open = encode_spec(
        false,
        2,
        &[
            n_carrier(2),
            n_carrier(1),
            n_record(true, &[(1, 0), (2, 1)]),
        ],
    );
    assert!(check(&fam, &r_open, &rec_extra));

    // Array via real PVec in eval_test_or_interval_set
    let mut arr_node = vec![11];
    arr_node.extend_from_slice(&0u32.to_le_bytes());
    let arr_spec = encode_spec(false, 1, &[n_carrier(2), arr_node]);
    assert!(eval_type_test_on_array(arr_spec.clone(), &[]));
    assert!(eval_type_test_on_array(arr_spec.clone(), &[iv(1), iv(2)]));
    assert!(!eval_type_test_on_array(
        arr_spec.clone(),
        &[iv(1), Value::Bool(true)]
    ));
    assert!(!check(&fam, &arr_spec, &Value::Unit));

    // Union (12), Inter (13), Not (14)
    let u_empty = encode_spec(false, 0, &[n_idx_list(12, &[])]);
    assert!(!check(&fam, &u_empty, &Value::Unit));
    let u_two = encode_spec(
        false,
        2,
        &[n_carrier(1), n_carrier(2), n_idx_list(12, &[0, 1])],
    );
    assert!(check(&fam, &u_two, &iv(3)));
    assert!(!check(&fam, &u_two, &Value::Unit));

    let i_empty = encode_spec(false, 0, &[n_idx_list(13, &[])]);
    assert!(check(&fam, &i_empty, &Value::Unit));
    let i_two = encode_spec(
        false,
        2,
        &[
            n_int_bound(Some(0), Some(10)),
            n_int_mod(2, 0),
            n_idx_list(13, &[0, 1]),
        ],
    );
    assert!(check(&fam, &i_two, &iv(4)));
    assert!(!check(&fam, &i_two, &iv(3)));

    let mut not_node = vec![14];
    not_node.extend_from_slice(&0u32.to_le_bytes());
    let not_spec = encode_spec(false, 1, &[n_carrier(2), not_node]);
    assert!(!check(&fam, &not_spec, &iv(1)));
    assert!(check(&fam, &not_spec, &Value::Unit));
}

#[test]
fn type_test_rejects_corrupt_descriptors_and_term_tags() {
    let fam = FamilyArena::new();
    assert!(eval_type_test(&fam, b"short", &Value::Unit).is_err());
    assert!(eval_type_test(&fam, &encode_spec(false, 0, &[]), &Value::Unit).is_err());
    let mut trailing = encode_spec(false, 0, &[n_carrier(0)]);
    trailing.push(0xFF);
    assert!(eval_type_test(&fam, &trailing, &Value::Unit).is_err());
    let mut cyc = vec![14];
    cyc.extend_from_slice(&0u32.to_le_bytes());
    assert!(eval_type_test(&fam, &encode_spec(false, 0, &[cyc]), &Value::Unit).is_err());
    let dup = encode_spec(
        false,
        1,
        &[n_carrier(0), n_record(false, &[(1, 0), (1, 0)])],
    );
    assert!(eval_type_test(&fam, &dup, &Value::Unit).is_err());
    assert!(
        eval_type_test(
            &fam,
            &encode_spec(false, 0, &[n_int_set(&[(5, 2)])]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(
        eval_type_test(
            &fam,
            &encode_spec(false, 0, &[n_int_set(&[(0, 5), (5, 9)])]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(
        eval_type_test(
            &fam,
            &encode_spec(false, 0, &[n_int_mod(0, 0)]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(eval_type_test(&fam, &encode_spec(false, 0, &[vec![99]]), &Value::Unit).is_err());

    assert_eq!(FoldPolicy::Default.to_tag(), 0);
    assert_eq!(FoldPolicy::CanonicalTree.to_tag(), 1);
    assert_eq!(FoldPolicy::Compensated.to_tag(), 2);
    assert_eq!(FoldPolicy::Unordered.to_tag(), 3);
    assert_eq!(FoldPolicy::Exact.to_tag(), 4);
    assert_eq!(ParForkJoinMode::All.to_tag(), 0);
    assert_eq!(ParForkJoinMode::CancelOnFalse.to_tag(), 1);
    assert_eq!(ParForkJoinMode::CancelOnTrue.to_tag(), 2);
    assert_eq!(ParForkJoinMode::SpeculativeSelect.to_tag(), 3);
}

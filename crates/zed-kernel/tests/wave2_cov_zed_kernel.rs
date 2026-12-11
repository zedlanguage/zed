//! Wave 2 coverage tests for `zed-kernel` (`type_test_dec.rs`, `term_prim.rs`,
//! `keypath_prims.rs`, `coll_prims.rs`).

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::type_test::{KERNEL_TYPE_TEST_MAGIC, eval_type_test};
use zed_kernel::{
    BuiltinAtoms, Closure, FamilyArena, GrammarEvaluator, IntRange, KernelError, LazyFamilyNode,
    Prim, StoreEvaluator, Term, TermArena, TermId, Value, eval, eval_with_interner,
};
use zed_num::{CanonF64, Int, Rat};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn build_spec(negated: bool, root: u32, nodes: &[Vec<u8>]) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(KERNEL_TYPE_TEST_MAGIC);
    b.push(u8::from(negated));
    b.extend_from_slice(&root.to_le_bytes());
    b.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    for n in nodes {
        b.extend_from_slice(n);
    }
    b
}

fn n_carrier(code: u8) -> Vec<u8> {
    vec![0, code]
}

fn n_bool_lit(v: bool) -> Vec<u8> {
    vec![1, u8::from(v)]
}

fn n_int_bound(lo: Option<i64>, hi: Option<i64>) -> Vec<u8> {
    let mut v = vec![2, u8::from(lo.is_some()) | (u8::from(hi.is_some()) << 1)];
    v.extend_from_slice(&lo.unwrap_or(0).to_le_bytes());
    v.extend_from_slice(&hi.unwrap_or(0).to_le_bytes());
    v
}

fn n_int_mod(m: i64, r: i64) -> Vec<u8> {
    let mut v = vec![3];
    v.extend_from_slice(&m.to_le_bytes());
    v.extend_from_slice(&r.to_le_bytes());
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
    let f = u8::from(lo.is_some()) | (u8::from(hi.is_some()) << 1) | (u8::from(may_nan) << 2);
    let mut v = vec![5, f];
    v.extend_from_slice(&lo.unwrap_or(0.0).to_bits().to_le_bytes());
    v.extend_from_slice(&hi.unwrap_or(0.0).to_bits().to_le_bytes());
    v
}

fn n_atom_tag(tag: u32) -> Vec<u8> {
    let mut v = vec![6];
    v.extend_from_slice(&tag.to_le_bytes());
    v
}

fn n_atom_bare(tag: u32) -> Vec<u8> {
    let mut v = vec![7];
    v.extend_from_slice(&tag.to_le_bytes());
    v
}

fn n_atom_payload(tag: u32, payload: u32) -> Vec<u8> {
    let mut v = vec![8];
    v.extend_from_slice(&tag.to_le_bytes());
    v.extend_from_slice(&payload.to_le_bytes());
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

fn n_unary(tag: u8, child: u32) -> Vec<u8> {
    let mut v = vec![tag];
    v.extend_from_slice(&child.to_le_bytes());
    v
}

#[test]
fn type_test_dec_all_nodes_carriers_and_malformed_blobs() -> TestRes {
    let mut fam = FamilyArena::new();

    let nodes = vec![
        n_carrier(2),
        n_bool_lit(true),
        n_int_bound(Some(0), Some(10)),
        n_int_mod(3, 1),
        n_int_set(&[(1, 3), (7, 9)]),
        n_float_bound(Some(-1.0), Some(2.0), true),
        n_atom_tag(10),
        n_atom_bare(10),
        n_atom_payload(10, 0),
        n_idx_list(9, &[0, 1]),
        n_record(true, &[(1, 0)]),
        n_unary(11, 0),
        n_idx_list(12, &[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
        n_idx_list(13, &[2, 3]),
        n_unary(14, 12),
    ];
    let full = build_spec(false, 14, &nodes);
    assert_eq!(
        eval_type_test(&fam, &full, &Value::Unit)?,
        Value::Bool(true)
    );
    for cut in 0..full.len() {
        assert!(eval_type_test(&fam, &full[..cut], &Value::Unit).is_err());
    }
    let mut bad_magic = full.clone();
    bad_magic[0] = b'X';
    assert!(eval_type_test(&fam, &bad_magic, &Value::Unit).is_err());

    let mut trailing = full.clone();
    trailing.push(0);
    assert!(eval_type_test(&fam, &trailing, &Value::Unit).is_err());

    assert!(eval_type_test(&fam, &build_spec(false, 0, &[]), &Value::Unit).is_err());
    assert!(eval_type_test(&fam, &build_spec(false, 1, &[n_carrier(0)]), &Value::Unit).is_err());
    assert!(eval_type_test(&fam, &build_spec(false, 0, &[vec![99]]), &Value::Unit).is_err());
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_int_mod(0, 0)]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_int_mod(3, -1)]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_int_mod(3, 3)]),
            &Value::Unit
        )
        .is_err()
    );
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_int_set(&[(5, 2)])]),
            &Value::Unit
        )
        .is_err()
    );

    let mut big_list = vec![9u8];
    big_list.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(eval_type_test(&fam, &build_spec(false, 0, &[big_list]), &Value::Unit).is_err());
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_idx_list(9, &[99])]),
            &Value::Unit
        )
        .is_err()
    );

    let mut big_set = vec![4u8];
    big_set.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(eval_type_test(&fam, &build_spec(false, 0, &[big_set]), &Value::Unit).is_err());

    let mut big_rec = vec![10u8, 0u8];
    big_rec.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(eval_type_test(&fam, &build_spec(false, 0, &[big_rec]), &Value::Unit).is_err());
    assert!(
        eval_type_test(
            &fam,
            &build_spec(false, 0, &[n_record(false, &[(1, 99)])]),
            &Value::Unit
        )
        .is_err()
    );

    let mut set_m = BTreeMap::new();
    set_m.insert(Value::Int(Int::from(1)), Value::Int(Int::from(1)));
    let mut nonset_m = BTreeMap::new();
    nonset_m.insert(Value::Int(Int::from(1)), Value::Int(Int::from(2)));
    let lazy_conc_set = Value::Lazy(fam.alloc(LazyFamilyNode::Concrete {
        entries: set_m.clone(),
        is_interval: false,
    }));
    let lazy_conc_nonset = Value::Lazy(fam.alloc(LazyFamilyNode::Concrete {
        entries: nonset_m.clone(),
        is_interval: false,
    }));
    let rng = IntRange::half_open(Int::from(0), Int::from(3));
    let lazy_rng = Value::Lazy(fam.alloc(LazyFamilyNode::Range(rng.clone())));
    let clo = Value::Closure(Closure {
        params: vec![SymId(1)],
        body: TermId(0),
        captures: BTreeMap::new(),
    });
    let samples: Vec<(u8, Value)> = vec![
        (0, Value::Unit),
        (1, Value::Bool(true)),
        (2, Value::Int(Int::from(5))),
        (3, Value::Rat(Rat::from_int(Int::from(3)))),
        (4, Value::F64(CanonF64::new(1.5))),
        (5, Value::Str("a".into())),
        (6, Value::Bytes(vec![1])),
        (8, Value::Family(set_m)),
        (8, lazy_conc_set),
        (9, Value::Family(nonset_m.clone())),
        (9, lazy_conc_nonset.clone()),
        (10, Value::Range(rng)),
        (10, lazy_rng.clone()),
        (11, Value::IntervalSet(vec![(1, 3)])),
        (12, Value::Record(BTreeMap::new())),
        (13, Value::Tuple(vec![])),
        (14, clo),
        (15, Value::atom(SymId(1))),
        (16, Value::Unit),
    ];
    for (code, val) in samples {
        let sp = build_spec(false, 0, &[n_carrier(code)]);
        assert_eq!(
            eval_type_test(&fam, &sp, &val)?,
            Value::Bool(true),
            "code={code}"
        );
    }
    let sp_set = build_spec(false, 0, &[n_carrier(8)]);
    assert_eq!(
        eval_type_test(&fam, &sp_set, &Value::Family(nonset_m))?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_set, &lazy_conc_nonset)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_set, &lazy_rng)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_set, &Value::Unit)?,
        Value::Bool(false)
    );

    // Also exercise Lazy(PBytes), Lazy(PVec), Lazy(PMap set & non-set) via Prim::TestIntervalSet!
    {
        let mut it = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut it);
        let mut a = TermArena::new();
        let i1 = a.alloc(Term::Lit(Value::Int(Int::from(1))));
        let i2 = a.alloc(Term::Lit(Value::Int(Int::from(2))));
        let emp_t = a.alloc(Term::Lit(Value::Tuple(vec![])));
        let emp_m = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
        let lb = a.alloc(Term::Prim {
            prim: Prim::BytesMake,
            args: vec![i1],
        });
        let lv = a.alloc(Term::Prim {
            prim: Prim::ArrayPush,
            args: vec![emp_t, i1],
        });
        let lms = a.alloc(Term::Prim {
            prim: Prim::SetInsert,
            args: vec![emp_m, i1],
        });
        let lmn = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![emp_m, i1, i2],
        });
        for (code, target, expect) in [
            (6u8, lb, true),
            (7, lv, true),
            (8, lms, true),
            (8, lmn, false),
            (9, lmn, true),
        ] {
            let sp = a.alloc(Term::Lit(Value::Bytes(build_spec(
                false,
                0,
                &[n_carrier(code)],
            ))));
            let tst = a.alloc(Term::Prim {
                prim: Prim::TestIntervalSet,
                args: vec![sp, target],
            });
            let mut env = BTreeMap::new();
            assert_eq!(
                eval_with_interner(&a, tst, &mut env, atoms, &it)?,
                Value::Bool(expect)
            );
        }
    }

    let sp_map = build_spec(false, 0, &[n_carrier(9)]);
    assert_eq!(
        eval_type_test(&fam, &sp_map, &lazy_rng)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_map, &Value::Unit)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &build_spec(false, 0, &[n_carrier(99)]), &Value::Unit)?,
        Value::Bool(false)
    );

    let sp_ib = build_spec(false, 0, &[n_int_bound(Some(2), Some(5))]);
    assert_eq!(
        eval_type_test(&fam, &sp_ib, &Value::Unit)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_ib, &Value::Int(Int::from(1)))?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_ib, &Value::Int(Int::from(6)))?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_ib, &Value::Int(Int::from(3)))?,
        Value::Bool(true)
    );

    let sp_im = build_spec(false, 0, &[n_int_mod(3, 1)]);
    assert_eq!(
        eval_type_test(&fam, &sp_im, &Value::Unit)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_im, &Value::Int(Int::from(4)))?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_im, &Value::Int(Int::from(5)))?,
        Value::Bool(false)
    );

    let sp_is = build_spec(false, 0, &[n_int_set(&[(1, 3), (7, 9)])]);
    assert_eq!(
        eval_type_test(&fam, &sp_is, &Value::Unit)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_is, &Value::Int(Int::from(2)))?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_is, &Value::Int(Int::from(5)))?,
        Value::Bool(false)
    );
    let huge = Int::from(1i128 << 100);
    assert_eq!(
        eval_type_test(&fam, &sp_is, &Value::Int(huge))?,
        Value::Bool(false)
    );

    let sp_fb = build_spec(true, 0, &[n_float_bound(Some(1.0), Some(5.0), false)]);
    assert_eq!(
        eval_type_test(&fam, &sp_fb, &Value::Unit)?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_fb, &Value::F64(CanonF64::new(f64::NAN)))?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_fb, &Value::F64(CanonF64::new(0.5)))?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_fb, &Value::F64(CanonF64::new(6.0)))?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_type_test(&fam, &sp_fb, &Value::F64(CanonF64::new(3.0)))?,
        Value::Bool(false)
    );

    let sp_fb_nan = build_spec(false, 0, &[n_float_bound(None, None, true)]);
    assert_eq!(
        eval_type_test(&fam, &sp_fb_nan, &Value::F64(CanonF64::new(f64::NAN)))?,
        Value::Bool(true)
    );
    Ok(())
}

fn dummy_codec(op: i64, param: i64, _v: Value, _atoms: BuiltinAtoms) -> Value {
    Value::Int(Int::from(op + param))
}

fn dummy_dbsp(op: i64, _a: Value, _b: Value, _c: Value, _atoms: BuiltinAtoms) -> Value {
    Value::Int(Int::from(op))
}

fn dummy_grammar(op: u8, _blob: &[u8], rule: u32, args: Vec<Value>, _atoms: BuiltinAtoms) -> Value {
    Value::Int(Int::from(
        i64::from(op) * 100 + i64::from(rule) + args.len() as i64,
    ))
}

fn dummy_store(
    state: &mut Option<Box<dyn std::any::Any>>,
    op: u8,
    _sym: &[u8],
    args: Vec<Value>,
    _atoms: BuiltinAtoms,
    _interner: Option<&Interner>,
) -> Value {
    if state.is_none() {
        *state = Some(Box::new(1u64));
    }
    Value::Int(Int::from(i64::from(op) + args.len() as i64))
}

fn run_prim(
    arena: &mut TermArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
    interner: Option<&Interner>,
) -> Result<Value, KernelError> {
    let arg_ids: Vec<TermId> = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim,
        args: arg_ids,
    });
    let mut env = BTreeMap::new();
    match interner {
        Some(it) => eval_with_interner(arena, root, &mut env, atoms, it),
        None => eval(arena, root, &mut env, atoms),
    }
}

#[test]
fn term_prim_debug_keypath_prims_and_coll_prims_full_coverage() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let invalid_lim_sym = interner.intern("invalidLimit");

    let ge = GrammarEvaluator(dummy_grammar);
    let se = StoreEvaluator(dummy_store);
    assert_eq!(format!("{ge:?}"), "GrammarEvaluator(..)");
    assert_eq!(format!("{se:?}"), "StoreEvaluator(..)");

    let mut arena = TermArena::new();

    // KeypathShow
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathShow,
            vec![],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathShow,
            vec![Value::Unit, Value::Int(Int::from(0))],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathShow,
            vec![
                Value::Unit,
                Value::Str("bad".into()),
                Value::Int(Int::from(1))
            ],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    let show_ok = run_prim(
        &mut arena,
        Prim::KeypathShow,
        vec![
            Value::Unit,
            Value::Int(Int::from(0)),
            Value::Str("k".into()),
            Value::Int(Int::from(1)),
            Value::Int(Int::from(2)),
            Value::Int(Int::from(1)),
            Value::Unit,
            Value::Int(Int::from(2)),
            Value::Str("fld".into()),
            Value::Int(Int::from(2)),
            Value::Unit,
            Value::Int(Int::from(3)),
            Value::Int(Int::from(4)),
            Value::Int(Int::from(3)),
            Value::Unit,
            Value::Int(Int::from(4)),
            Value::Int(Int::from(5)),
            Value::Int(Int::from(4)),
            Value::Unit,
            Value::Int(Int::from(5)),
            Value::Int(Int::from(6)),
            Value::Int(Int::from(5)),
            Value::Unit,
            Value::Int(Int::from(99)),
            Value::Int(Int::from(7)),
        ],
        atoms,
        Some(&interner),
    )?;
    assert!(
        matches!(show_ok, Value::Str(ref s) if s.contains("@2") && s.contains(".fld") && s.contains("gen(4)") && s.contains("site(5)") && s.contains("seq(6)"))
    );

    // KeypathOrigin + KeypathOriginShow
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathOrigin,
            vec![Value::Unit],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathOrigin,
            vec![
                Value::Unit,
                Value::Int(Int::from(1)),
                Value::Str("v".into())
            ],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    let orig_ok = run_prim(
        &mut arena,
        Prim::KeypathOrigin,
        vec![
            Value::Int(Int::from(1)),
            Value::Str("root".into()),
            Value::Str("value".into()),
            Value::Int(Int::from(0)),
            Value::Int(Int::from(9)),
        ],
        atoms,
        Some(&interner),
    )?;
    let orig_fail = run_prim(
        &mut arena,
        Prim::KeypathOrigin,
        vec![
            Value::atom(atoms.not_found),
            Value::Str("root".into()),
            Value::Str("value".into()),
        ],
        atoms,
        Some(&interner),
    )?;
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathOriginShow,
            vec![orig_ok],
            atoms,
            Some(&interner)
        )?,
        Value::Str("root@[9] (value)".into())
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathOriginShow,
            vec![orig_fail],
            atoms,
            Some(&interner)
        )?,
        Value::Str("root@[] (failure)".into())
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathOriginShow,
            vec![Value::atom(atoms.not_found)],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.not_found)
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathOriginShow,
            vec![Value::Int(Int::from(1))],
            atoms,
            Some(&interner)
        )
        .is_err()
    );

    // KeypathShard
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::atom(atoms.invalid),
                Value::Int(Int::from(1)),
                Value::Int(Int::from(4))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.invalid)
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::Tuple(vec![]),
                Value::Str("x".into()),
                Value::Int(Int::from(4))
            ],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::Tuple(vec![]),
                Value::Int(Int::from(1)),
                Value::Int(Int::from(0))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::Int(Int::zero())
    );
    assert!(matches!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::Tuple(vec![Value::Int(Int::from(1)), Value::Str("a".into())]),
                Value::Int(Int::from(2)),
                Value::Int(Int::from(8))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::Int(_)
    ));
    assert!(matches!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::KeyPath(vec![Value::Int(Int::from(1))]),
                Value::Int(Int::from(1)),
                Value::Int(Int::from(8))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::Int(_)
    ));
    assert!(matches!(
        run_prim(
            &mut arena,
            Prim::KeypathShard,
            vec![
                Value::Int(Int::from(7)),
                Value::Int(Int::from(1)),
                Value::Int(Int::from(8))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::Int(_)
    ));

    // KeypathEntries
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::atom(atoms.not_found)],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.not_found)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Tuple(vec![
                Value::Int(Int::from(10)),
                Value::Int(Int::from(20))
            ])],
            atoms,
            Some(&interner)
        )?,
        Value::Tuple(vec![Value::Str("[0]".into()), Value::Str("[1]".into())])
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Range(IntRange::open(Int::from(0)))],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Range(IntRange::closed(Int::from(1), Int::from(2)))],
            atoms,
            Some(&interner)
        )?,
        Value::Tuple(vec![Value::Str("[1]".into()), Value::Str("[2]".into())])
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Range(IntRange::half_open(
                Int::from(1),
                Int::from(3)
            ))],
            atoms,
            Some(&interner)
        )?,
        Value::Tuple(vec![Value::Str("[1]".into()), Value::Str("[2]".into())])
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Range(IntRange::half_open(
                Int::from(5),
                Int::from(2)
            ))],
            atoms,
            Some(&interner)
        )?,
        Value::Tuple(vec![])
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Family(BTreeMap::new())],
            atoms,
            Some(&interner)
        )?,
        Value::Tuple(vec![])
    );
    let mut inner = BTreeMap::new();
    inner.insert(Value::Str("b".into()), Value::Int(Int::from(1)));
    let mut nested = BTreeMap::new();
    nested.insert(Value::Str("a".into()), Value::Family(inner));
    nested.insert(Value::Str("e".into()), Value::Family(BTreeMap::new()));
    let nested_out = run_prim(
        &mut arena,
        Prim::KeypathEntries,
        vec![Value::Family(nested)],
        atoms,
        Some(&interner),
    )?;
    assert!(matches!(nested_out, Value::Tuple(ref v) if v.len() == 2));
    assert!(
        run_prim(
            &mut arena,
            Prim::KeypathEntries,
            vec![Value::Int(Int::from(1))],
            atoms,
            Some(&interner)
        )
        .is_err()
    );

    {
        let empty_t = arena.alloc(Term::Lit(Value::Tuple(vec![])));
        let one_t = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
        let pv_t = arena.alloc(Term::Prim {
            prim: Prim::ArrayPush,
            args: vec![empty_t, one_t],
        });
        let ke_t = arena.alloc(Term::Prim {
            prim: Prim::KeypathEntries,
            args: vec![pv_t],
        });
        let mut env = BTreeMap::new();
        assert_eq!(
            eval_with_interner(&arena, ke_t, &mut env, atoms, &interner)?,
            Value::Tuple(vec![Value::Str("[0]".into())])
        );
    }

    // coll_prims: missing hooks -> TypeMismatch
    assert!(
        run_prim(
            &mut arena,
            Prim::CodecApply,
            vec![
                Value::Int(Int::from(1)),
                Value::Int(Int::from(2)),
                Value::Unit
            ],
            atoms,
            None
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::DbspApply,
            vec![
                Value::Int(Int::from(1)),
                Value::Unit,
                Value::Unit,
                Value::Unit
            ],
            atoms,
            None
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::GrammarParse,
            vec![Value::Bytes(vec![]), Value::Int(Int::from(0))],
            atoms,
            None
        )
        .is_err()
    );
    assert!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![Value::Int(Int::from(1)), Value::Bytes(vec![])],
            atoms,
            None
        )
        .is_err()
    );

    arena.codec_eval = Some(dummy_codec);
    arena.dbsp_eval = Some(dummy_dbsp);
    arena.grammar_eval = Some(ge);
    arena.store_eval = Some(se);

    let big_i = Int::from(1i128 << 100);
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::CodecApply,
            vec![Value::Unit, Value::Int(Int::from(1)), Value::Unit],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::CodecApply,
            vec![
                Value::Int(big_i.clone()),
                Value::Int(Int::from(1)),
                Value::Unit
            ],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::CodecApply,
            vec![
                Value::Int(Int::from(3)),
                Value::Int(Int::from(4)),
                Value::Unit
            ],
            atoms,
            None
        )?,
        Value::Int(Int::from(7))
    );

    assert_eq!(
        run_prim(
            &mut arena,
            Prim::DbspApply,
            vec![
                Value::Int(Int::from(1)),
                Value::atom(atoms.empty),
                Value::Unit,
                Value::Unit
            ],
            atoms,
            None
        )?,
        Value::atom(atoms.empty)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::DbspApply,
            vec![Value::Unit, Value::Unit, Value::Unit, Value::Unit],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::DbspApply,
            vec![Value::Int(big_i), Value::Unit, Value::Unit, Value::Unit],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::DbspApply,
            vec![
                Value::Int(Int::from(9)),
                Value::Unit,
                Value::Unit,
                Value::Unit
            ],
            atoms,
            None
        )?,
        Value::Int(Int::from(9))
    );

    assert!(
        run_prim(
            &mut arena,
            Prim::RtCompile,
            vec![Value::Int(Int::from(1))],
            atoms,
            Some(&interner)
        )
        .is_err()
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::RtCompile,
            vec![
                Value::Int(Int::from(1)),
                Value::Unit,
                Value::Int(Int::from(10)),
                Value::Unit
            ],
            atoms,
            Some(&interner)
        )?,
        Value::atom(invalid_lim_sym)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::RtCompile,
            vec![
                Value::Int(Int::from(1)),
                Value::Int(Int::from(0)),
                Value::Int(Int::from(10)),
                Value::Unit
            ],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::RtCompile,
            vec![
                Value::Int(Int::from(1)),
                Value::Int(Int::from(10)),
                Value::Int(Int::from(10)),
                Value::Unit
            ],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.invalid)
    );
    let body_t = arena.alloc(Term::Var(SymId(1)));
    let clo_v = Value::Closure(Closure {
        params: vec![SymId(1), SymId(2)],
        body: body_t,
        captures: BTreeMap::new(),
    });
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::RtCompile,
            vec![
                Value::Int(Int::from(1)),
                Value::Int(Int::from(10)),
                Value::Int(Int::from(10)),
                clo_v.clone(),
                Value::Int(Int::from(1)),
                Value::Int(Int::from(2)),
                Value::Int(Int::from(3))
            ],
            atoms,
            Some(&interner)
        )?,
        Value::atom(atoms.invalid)
    );
    let bound = run_prim(
        &mut arena,
        Prim::RtCompile,
        vec![
            Value::Int(Int::from(1)),
            Value::Int(Int::from(10)),
            Value::Int(Int::from(10)),
            clo_v,
            Value::Int(Int::from(42)),
        ],
        atoms,
        Some(&interner),
    )?;
    assert!(matches!(bound, Value::Closure(ref c) if c.params.len() == 1));

    for p in [
        Prim::GrammarParse,
        Prim::GrammarSerialize,
        Prim::GrammarParseRecover,
    ] {
        assert_eq!(
            run_prim(
                &mut arena,
                p,
                vec![
                    Value::Bytes(vec![1]),
                    Value::Int(Int::from(2)),
                    Value::Str("in".into())
                ],
                atoms,
                None
            )?,
            Value::Int(Int::from(match p {
                Prim::GrammarParse => 3,
                Prim::GrammarSerialize => 103,
                _ => 203,
            }))
        );
    }
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::GrammarParse,
            vec![Value::Bytes(vec![])],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::GrammarParse,
            vec![Value::Int(Int::from(0)), Value::Int(Int::from(0))],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::GrammarParse,
            vec![Value::Bytes(vec![]), Value::Unit],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::GrammarParse,
            vec![Value::Bytes(vec![]), Value::Int(Int::from(-1))],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );

    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![Value::Int(Int::from(1))],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![Value::Unit, Value::Bytes(vec![])],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![Value::Int(Int::from(999)), Value::Bytes(vec![])],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![Value::Int(Int::from(1)), Value::Unit],
            atoms,
            None
        )?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StoreOp,
            vec![
                Value::Int(Int::from(5)),
                Value::Bytes(vec![1]),
                Value::Str("a".into())
            ],
            atoms,
            Some(&interner)
        )?,
        Value::Int(Int::from(6))
    );

    assert_eq!(
        run_prim(
            &mut arena,
            Prim::StrUpper,
            vec![Value::Str("hi".into())],
            atoms,
            None
        )?,
        Value::Str("HI".into())
    );
    {
        let dom = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
            Int::from(0),
            Int::from(2),
        ))));
        let var_x = arena.alloc(Term::Var(SymId(10)));
        let fam_t = arena.alloc(Term::Fam {
            key_var: SymId(10),
            domain: dom,
            body: var_x,
        });
        let k_t = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
        let v_t = arena.alloc(Term::Lit(Value::Int(Int::from(9))));
        let ms_t = arena.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![fam_t, k_t, v_t],
        });
        let mk_t = arena.alloc(Term::Prim {
            prim: Prim::MapKeys,
            args: vec![ms_t],
        });
        let mut env = BTreeMap::new();
        let out = eval_with_interner(&arena, mk_t, &mut env, atoms, &interner)?;
        assert!(matches!(out, Value::Tuple(ref xs) if xs.len() == 3));
    }

    // Exercise arity errors and unbounded-family materialization/key-normalization `?` error regions in coll_prims & keypath_prims!
    {
        let fin_dom = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
            Int::from(0),
            Int::from(1),
        ))));
        let bad_var = arena.alloc(Term::Var(SymId(99_999)));
        let unb = arena.alloc(Term::Fam {
            key_var: SymId(11),
            domain: fin_dom,
            body: bad_var,
        });
        let i1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
        let i0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
        let b0 = arena.alloc(Term::Lit(Value::Bytes(vec![])));
        let s0 = arena.alloc(Term::Lit(Value::Str("a".into())));
        let u0 = arena.alloc(Term::Lit(Value::Unit));
        let emp = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));

        let err_cases: Vec<(Prim, Vec<TermId>)> = vec![
            (Prim::CodecApply, vec![i1]),
            (Prim::CodecApply, vec![i1, i1, unb]),
            (Prim::DbspApply, vec![i1]),
            (Prim::DbspApply, vec![i1, unb, u0, u0]),
            (Prim::DbspApply, vec![i1, u0, unb, u0]),
            (Prim::DbspApply, vec![i1, u0, u0, unb]),
            (Prim::GrammarParse, vec![unb, i0]),
            (Prim::GrammarParse, vec![b0, i0, unb]),
            (Prim::StoreOp, vec![i1, unb]),
            (Prim::StoreOp, vec![i1, b0, unb]),
            (Prim::MapSet, vec![i1]),
            (Prim::MapSet, vec![unb, i1, i1]),
            (Prim::MapSet, vec![emp, unb, i1]),
            (Prim::MapRemove, vec![i1]),
            (Prim::MapRemove, vec![emp, unb]),
            (Prim::MapKeys, vec![i1, i1]),
            (Prim::SetInsert, vec![i1]),
            (Prim::SetInsert, vec![emp, unb]),
            (Prim::MapGet, vec![i1]),
            (Prim::MapGet, vec![emp, unb]),
            (Prim::MapMake, vec![i1]),
            (Prim::MapMake, vec![unb, i1]),
            (Prim::SetMake, vec![unb]),
            (Prim::SetUnion, vec![i1]),
            (Prim::SetInter, vec![i1]),
            (Prim::SetDiff, vec![i1]),
            (Prim::KeypathShow, vec![u0, i0, unb]),
            (Prim::KeypathOrigin, vec![u0, s0, s0, i0, unb]),
            (Prim::KeypathOrigin, vec![u0, s0, s0, s0, i0]),
            (Prim::KeypathOriginShow, vec![i1, i1]),
            (Prim::KeypathShard, vec![i1]),
            (Prim::KeypathShard, vec![unb, i1, i1]),
            (Prim::KeypathEntries, vec![i1, i1]),
            (Prim::KeypathEntries, vec![unb]),
        ];
        for (prim, args) in err_cases {
            let root = arena.alloc(Term::Prim { prim, args });
            let mut env = BTreeMap::new();
            assert!(
                eval_with_interner(&arena, root, &mut env, atoms, &interner).is_err(),
                "{prim:?}"
            );
        }
    }
    Ok(())
}

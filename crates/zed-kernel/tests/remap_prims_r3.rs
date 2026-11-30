//! Comprehensive `zed-kernel` tests for `MapInverse`, `MapImage`, `Classes`,
//! `ArrayToFamily`, and `Group` (1-arg/2-arg over maps & arrays) (`R3-02a`).

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, ClassesMode, EvalConfig, KernelError, MemoryPorts, Prim, Term, TermArena, Value,
    eval_with_ports,
};
use zed_num::Int;

type TestResult = Result<(), Box<dyn Error>>;

fn eval_term(
    arena: &TermArena,
    root: zed_kernel::TermId,
    interner: &mut Interner,
) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let atoms = BuiltinAtoms::from_interner(interner);
    eval_with_ports(
        arena,
        root,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
}

fn int_val(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn family_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn map_inverse_bijective_collision_array_range_and_atom_bubbling() -> TestResult {
    let mut interner = Interner::new();
    let mut a = TermArena::new();

    // Bijective map `{1: 10, 2: 20}` -> `{10: 1, 20: 2}`.
    let m_ok = a.alloc(Term::Lit(family_of(vec![
        (int_val(1), int_val(10)),
        (int_val(2), int_val(20)),
    ])));
    let inv_ok = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![m_ok],
    });
    assert_eq!(
        eval_term(&a, inv_ok, &mut interner)?,
        family_of(vec![(int_val(10), int_val(1)), (int_val(20), int_val(2))])
    );

    // Colliding map `{1: 10, 2: 10}` -> `#collision`.
    let m_col = a.alloc(Term::Lit(family_of(vec![
        (int_val(1), int_val(10)),
        (int_val(2), int_val(10)),
    ])));
    let inv_col = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![m_col],
    });
    let col_sym = interner.intern("collision");
    assert_eq!(eval_term(&a, inv_col, &mut interner)?, Value::atom(col_sym));

    // Positional array `[100, 200]` -> `{100: 0, 200: 1}`.
    let arr = a.alloc(Term::Lit(Value::Tuple(vec![int_val(100), int_val(200)])));
    let inv_arr = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![arr],
    });
    assert_eq!(
        eval_term(&a, inv_arr, &mut interner)?,
        family_of(vec![(int_val(100), int_val(0)), (int_val(200), int_val(1))])
    );

    // Atom bubbling preserves upstream failure atom.
    let err_sym = interner.intern("upstream");
    let atom_t = a.alloc(Term::Lit(Value::atom(err_sym)));
    let inv_atom = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![atom_t],
    });
    assert_eq!(
        eval_term(&a, inv_atom, &mut interner)?,
        Value::atom(err_sym)
    );

    // Unbounded open range raises `UnboundedFamily`; scalar raises `TypeMismatch`.
    let z = a.alloc(Term::Lit(int_val(0)));
    let open_rng = a.alloc(Term::Range {
        start: z,
        end: None,
        inclusive: false,
    });
    let inv_open = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![open_rng],
    });
    assert!(matches!(
        eval_term(&a, inv_open, &mut interner),
        Err(KernelError::UnboundedFamily(_))
    ));
    let inv_bad = a.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![z],
    });
    assert!(matches!(
        eval_term(&a, inv_bad, &mut interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::MapInverse
        })
    ));
    Ok(())
}

#[test]
fn map_image_array_to_family_and_group_1arg_2arg_parity() -> TestResult {
    let mut interner = Interner::new();
    let mut a = TermArena::new();

    // `MapImage` deduplicates values into self-map `Set(V)`.
    let m = a.alloc(Term::Lit(family_of(vec![
        (int_val(1), int_val(10)),
        (int_val(2), int_val(20)),
        (int_val(3), int_val(10)),
    ])));
    let img = a.alloc(Term::Prim {
        prim: Prim::MapImage,
        args: vec![m],
    });
    assert_eq!(
        eval_term(&a, img, &mut interner)?,
        family_of(vec![(int_val(10), int_val(10)), (int_val(20), int_val(20))])
    );

    // `ArrayToFamily` maps `[10, 20]` -> `{0: 10, 1: 20}` and bubbles atoms.
    let arr = a.alloc(Term::Lit(Value::Tuple(vec![int_val(10), int_val(20)])));
    let fam = a.alloc(Term::Prim {
        prim: Prim::ArrayToFamily,
        args: vec![arr],
    });
    assert_eq!(
        eval_term(&a, fam, &mut interner)?,
        family_of(vec![(int_val(0), int_val(10)), (int_val(1), int_val(20))])
    );
    let err_sym = interner.intern("boom");
    let err_t = a.alloc(Term::Lit(Value::atom(err_sym)));
    let fam_err = a.alloc(Term::Prim {
        prim: Prim::ArrayToFamily,
        args: vec![err_t],
    });
    assert_eq!(eval_term(&a, fam_err, &mut interner)?, Value::atom(err_sym));
    let img_err = a.alloc(Term::Prim {
        prim: Prim::MapImage,
        args: vec![err_t],
    });
    assert_eq!(eval_term(&a, img_err, &mut interner)?, Value::atom(err_sym));
    let fam_pass = a.alloc(Term::Prim {
        prim: Prim::ArrayToFamily,
        args: vec![m],
    });
    assert!(matches!(
        eval_term(&a, fam_pass, &mut interner)?,
        Value::Family(_)
    ));
    let scalar = a.alloc(Term::Lit(int_val(1)));
    let bad_a2f = a.alloc(Term::Prim {
        prim: Prim::ArrayToFamily,
        args: vec![scalar],
    });
    assert!(matches!(
        eval_term(&a, bad_a2f, &mut interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::ArrayToFamily
        })
    ));

    // `Group` on array with 1-arg (`v -> v % 2`) and 2-arg (`(k, v) -> k + v`).
    let k_sym = interner.intern("k");
    let v_sym = interner.intern("v");
    let two = a.alloc(Term::Lit(int_val(2)));
    let v_ref = a.alloc(Term::Var(v_sym));
    let v_mod = a.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_ref, two],
    });
    let lam1 = a.alloc(Term::Lambda {
        params: vec![v_sym],
        body: v_mod,
    });
    let arr3 = a.alloc(Term::Lit(Value::Tuple(vec![
        int_val(10),
        int_val(11),
        int_val(12),
    ])));
    let grp1 = a.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![arr3, lam1],
    });
    assert_eq!(
        eval_term(&a, grp1, &mut interner)?,
        family_of(vec![
            (
                int_val(0),
                family_of(vec![(int_val(0), int_val(10)), (int_val(2), int_val(12))])
            ),
            (int_val(1), family_of(vec![(int_val(1), int_val(11))])),
        ])
    );

    let k_ref = a.alloc(Term::Var(k_sym));
    let kv_sum = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_ref, v_ref],
    });
    let lam2 = a.alloc(Term::Lambda {
        params: vec![k_sym, v_sym],
        body: kv_sum,
    });
    let grp2 = a.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![arr, lam2],
    });
    assert_eq!(
        eval_term(&a, grp2, &mut interner)?,
        family_of(vec![
            (int_val(10), family_of(vec![(int_val(0), int_val(10))])),
            (int_val(21), family_of(vec![(int_val(1), int_val(20))])),
        ])
    );
    Ok(())
}

#[test]
fn classes_partitions_pairs_link_maps_and_adjacency_collections_canonically() -> TestResult {
    let mut interner = Interner::new();
    let mut a = TermArena::new();

    // 1. Array of pairs `[(3, 1), (5, 3), (4, 2)]` -> two components rooted at min keys `1` and `2`.
    let pairs = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![int_val(3), int_val(1)]),
        Value::Tuple(vec![int_val(5), int_val(3)]),
        Value::Tuple(vec![int_val(4), int_val(2)]),
    ])));
    let cls_pairs = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![pairs],
    });
    let expected = family_of(vec![
        (
            int_val(1),
            family_of(vec![
                (int_val(1), Value::Unit),
                (int_val(3), Value::Unit),
                (int_val(5), Value::Unit),
            ]),
        ),
        (
            int_val(2),
            family_of(vec![(int_val(2), Value::Unit), (int_val(4), Value::Unit)]),
        ),
    ]);
    assert_eq!(eval_term(&a, cls_pairs, &mut interner)?, expected);

    // 2. Link map `{3: 1, 5: 3, 4: 2}` -> identical canonical partition!
    let link_map = a.alloc(Term::Lit(family_of(vec![
        (int_val(3), int_val(1)),
        (int_val(5), int_val(3)),
        (int_val(4), int_val(2)),
    ])));
    let cls_links = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::LinkMap),
        args: vec![link_map],
    });
    assert_eq!(eval_term(&a, cls_links, &mut interner)?, expected);

    // 3. Adjacency map with Set values `{3: Set(1, 5), 4: Set(2)}` -> identical partition!
    let adj_set = a.alloc(Term::Lit(family_of(vec![
        (
            int_val(3),
            family_of(vec![(int_val(1), int_val(1)), (int_val(5), int_val(5))]),
        ),
        (int_val(4), family_of(vec![(int_val(2), int_val(2))])),
    ])));
    let cls_adj_set = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::AdjMap),
        args: vec![adj_set],
    });
    assert_eq!(eval_term(&a, cls_adj_set, &mut interner)?, expected);

    // 4. Adjacency map with Array values `{3: [1, 5], 4: [2]}` -> identical partition!
    let adj_arr = a.alloc(Term::Lit(family_of(vec![
        (int_val(3), Value::Tuple(vec![int_val(1), int_val(5)])),
        (int_val(4), Value::Tuple(vec![int_val(2)])),
    ])));
    let cls_adj_arr = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::AdjMap),
        args: vec![adj_arr],
    });
    assert_eq!(eval_term(&a, cls_adj_arr, &mut interner)?, expected);

    // 5. Set of pairs `{ (3, 1): (3, 1), (5, 3): (5, 3), (4, 2): (4, 2) }` -> identical partition!
    let p31 = Value::Tuple(vec![int_val(3), int_val(1)]);
    let p53 = Value::Tuple(vec![int_val(5), int_val(3)]);
    let p42 = Value::Tuple(vec![int_val(4), int_val(2)]);
    let set_pairs = a.alloc(Term::Lit(family_of(vec![
        (p31.clone(), p31),
        (p53.clone(), p53),
        (p42.clone(), p42),
    ])));
    let cls_set_pairs = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSet),
        args: vec![set_pairs],
    });
    assert_eq!(eval_term(&a, cls_set_pairs, &mut interner)?, expected);

    // 5b. Tuple-keyed LinkMap `Map(((1, 2), (1, 2)))` and `Map(((1, 2), (3, 4)))` preserve tuple nodes!
    let t12 = Value::Tuple(vec![int_val(1), int_val(2)]);
    let t34 = Value::Tuple(vec![int_val(3), int_val(4)]);
    let self_link = a.alloc(Term::Lit(family_of(vec![(t12.clone(), t12.clone())])));
    let cls_self_tup = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::LinkMap),
        args: vec![self_link],
    });
    assert_eq!(
        eval_term(&a, cls_self_tup, &mut interner)?,
        family_of(vec![(
            t12.clone(),
            family_of(vec![(t12.clone(), Value::Unit)])
        )])
    );
    let tup_link = a.alloc(Term::Lit(family_of(vec![(t12.clone(), t34.clone())])));
    let cls_tup_link = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::LinkMap),
        args: vec![tup_link],
    });
    assert_eq!(
        eval_term(&a, cls_tup_link, &mut interner)?,
        family_of(vec![(
            t12.clone(),
            family_of(vec![(t12, Value::Unit), (t34, Value::Unit)])
        )])
    );

    // 6. Empty input -> empty partition; atom bubbles; bad element errors cleanly.
    let empty_arr = a.alloc(Term::Lit(Value::Tuple(Vec::new())));
    let cls_empty = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![empty_arr],
    });
    assert_eq!(eval_term(&a, cls_empty, &mut interner)?, family_of(vec![]));

    let err_sym = interner.intern("bad_links");
    let err_t = a.alloc(Term::Lit(Value::atom(err_sym)));
    let cls_err = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![err_t],
    });
    assert_eq!(eval_term(&a, cls_err, &mut interner)?, Value::atom(err_sym));

    let bad_arr = a.alloc(Term::Lit(Value::Tuple(vec![int_val(1)])));
    let cls_bad = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![bad_arr],
    });
    assert!(matches!(
        eval_term(&a, cls_bad, &mut interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::Classes(ClassesMode::PairSeq)
        })
    ));
    let bad_set = a.alloc(Term::Lit(family_of(vec![(int_val(1), int_val(1))])));
    let cls_bad_set = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSet),
        args: vec![bad_set],
    });
    assert!(matches!(
        eval_term(&a, cls_bad_set, &mut interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::Classes(ClassesMode::PairSet)
        })
    ));

    // Ascending edge order (`ra < rb`) and wrong-arity checks on all 4 remap prims.
    let asc_pairs = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![int_val(1), int_val(3)]),
        Value::Tuple(vec![int_val(2), int_val(4)]),
        Value::Tuple(vec![int_val(1), int_val(5)]),
    ])));
    let cls_asc = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![asc_pairs],
    });
    assert_eq!(eval_term(&a, cls_asc, &mut interner)?, expected);

    // Adjacency map with empty set & scalar bad `classes`.
    let adj_empty = a.alloc(Term::Lit(family_of(vec![(
        int_val(7),
        Value::Family(BTreeMap::new()),
    )])));
    let cls_iso = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::AdjMap),
        args: vec![adj_empty],
    });
    assert_eq!(
        eval_term(&a, cls_iso, &mut interner)?,
        family_of(vec![(
            int_val(7),
            family_of(vec![(int_val(7), Value::Unit)])
        )])
    );
    let one = a.alloc(Term::Lit(int_val(1)));
    for prim in [
        Prim::MapInverse,
        Prim::MapImage,
        Prim::Classes(ClassesMode::PairSeq),
        Prim::ArrayToFamily,
    ] {
        let bad_arity = a.alloc(Term::Prim {
            prim,
            args: vec![one, one],
        });
        assert!(matches!(
            eval_term(&a, bad_arity, &mut interner),
            Err(KernelError::TypeMismatch { .. })
        ));
    }
    let bad_cls_scalar = a.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![one],
    });
    assert!(matches!(
        eval_term(&a, bad_cls_scalar, &mut interner),
        Err(KernelError::TypeMismatch {
            prim: Prim::Classes(ClassesMode::PairSeq)
        })
    ));
    Ok(())
}

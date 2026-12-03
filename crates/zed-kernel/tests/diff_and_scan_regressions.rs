//! Kernel regression tests covering:
//! - Data-atom `PrefixScan` (`allow_atom_acc` bit `1024`) on tree and linear paths,
//! - `SeqRangeSummary` empty-slice carrier identity (`0`, `-0.0` `0x8000_0000_0000_0000`, `0r`)
//!   with optional static carrier hint and non-numeric rejection,
//! - `Map.diff` `Tuple` vs `PVec` distinction and full `diff_values_equal` variant coverage,
//! - Zero-argument `Prim::SeqMake` (`[]`) and lazy-key normalization in collections.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, IntRange, KernelError, Prim, ReindexWitness, Term, TermArena, Value, eval,
};
use zed_num::{CanonF64, Int, Rat};

fn run_term(
    arena: &TermArena,
    root: zed_kernel::TermId,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    eval(arena, root, &mut env, atoms)
}

#[test]
fn prefix_scan_allow_atom_acc_tree_and_linear_parity() -> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let tag_sym = interner.intern("tag");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");

    // Step function `(a, b) -> a`: returns accumulator even when `a` is `#tag`.
    let build_scan = |flags: i64| -> (TermArena, zed_kernel::TermId) {
        let mut arena = TermArena::new();
        let e1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
        let e2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
        let e3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
        let arr = arena.alloc(Term::Prim {
            prim: Prim::SeqMake,
            args: vec![e1, e2, e3],
        });
        let f_term = arena.alloc(Term::Lit(Value::Int(Int::from(flags))));
        let body = arena.alloc(Term::Var(a_sym));
        let step_fn = arena.alloc(Term::Lambda {
            params: vec![a_sym, b_sym],
            body,
        });
        let init = arena.alloc(Term::Lit(Value::atom(tag_sym)));
        let root = arena.alloc(Term::Prim {
            prim: Prim::PrefixScan,
            args: vec![arr, f_term, step_fn, init],
        });
        (arena, root)
    };

    // Flag bits: bit 0 = exclusive (1), bit 2 = canonical_tree (4), bit 4 = has_init (16), bit 10 = allow_atom_acc (1024).
    for base in [16, 1 | 16, 4 | 16, 1 | 4 | 16] {
        // WITH allow_atom_acc (1024): `#tag` is treated as data, yielding `[#tag, #tag, #tag]`.
        let (arena_ok, root_ok) = build_scan(base | 1024);
        let out_ok = run_term(&arena_ok, root_ok, atoms)?;
        assert_eq!(
            out_ok,
            Value::Tuple(vec![
                Value::atom(tag_sym),
                Value::atom(tag_sym),
                Value::atom(tag_sym),
            ])
        );

        // WITHOUT allow_atom_acc: `#tag` bubbles immediately as a failure atom.
        let (arena_fail, root_fail) = build_scan(base);
        let out_fail = run_term(&arena_fail, root_fail, atoms)?;
        assert_eq!(out_fail, Value::atom(tag_sym));
    }
    Ok(())
}

#[test]
fn range_summary_empty_carrier_identity_neg_zero_rat_and_hints()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_sym = interner.intern("err");

    let eval_rs =
        |elems: Vec<Value>, lo: i64, hi: i64, hint: Option<i64>| -> Result<Value, KernelError> {
            let mut arena = TermArena::new();
            let elem_terms: Vec<_> = elems
                .into_iter()
                .map(|v| arena.alloc(Term::Lit(v)))
                .collect();
            let seq = arena.alloc(Term::Prim {
                prim: Prim::SeqMake,
                args: elem_terms,
            });
            let lo_t = arena.alloc(Term::Lit(Value::Int(Int::from(lo))));
            let hi_t = arena.alloc(Term::Lit(Value::Int(Int::from(hi))));
            let mut args = vec![seq, lo_t, hi_t];
            if let Some(h) = hint {
                args.push(arena.alloc(Term::Lit(Value::Int(Int::from(h)))));
            }
            let root = arena.alloc(Term::Prim {
                prim: Prim::SeqRangeSummary,
                args,
            });
            run_term(&arena, root, atoms)
        };

    // 1. Empty slice of non-empty [f64] -> bit-exact -0.0 (0x8000_0000_0000_0000).
    let f_empty = eval_rs(
        vec![
            Value::F64(CanonF64::new(1.5)),
            Value::F64(CanonF64::new(2.5)),
        ],
        1,
        1,
        None,
    )?;
    match f_empty {
        Value::F64(cf) => assert_eq!(cf.get().to_bits(), (-0.0f64).to_bits()),
        other => return Err(format!("expected f64 -0.0, got {other:?}").into()),
    }

    // 2. Empty sequence [] with carrier hints 0/1 (int 0), 2 (f64 -0.0), 3 (rat 0/1), 9 (TypeMismatch).
    assert_eq!(eval_rs(vec![], 0, 0, None)?, Value::Int(Int::zero()));
    assert_eq!(eval_rs(vec![], 0, 0, Some(1))?, Value::Int(Int::zero()));
    match eval_rs(vec![], 0, 0, Some(2))? {
        Value::F64(cf) => assert_eq!(cf.get().to_bits(), (-0.0f64).to_bits()),
        other => return Err(format!("expected f64 -0.0 from hint 2, got {other:?}").into()),
    }
    assert_eq!(eval_rs(vec![], 0, 0, Some(3))?, Value::Rat(Rat::zero()));
    assert!(matches!(
        eval_rs(vec![], 0, 0, Some(9)),
        Err(KernelError::TypeMismatch {
            prim: Prim::SeqRangeSummary
        })
    ));

    // 3. All-atom sequence skips atoms and falls back to carrier hint.
    match eval_rs(vec![Value::atom(err_sym)], 0, 0, Some(2))? {
        Value::F64(cf) => assert_eq!(cf.get().to_bits(), (-0.0f64).to_bits()),
        other => return Err(format!("expected f64 -0.0 for all-atom seq, got {other:?}").into()),
    }

    // 4. Empty slice of non-empty [rat] -> 0r; empty slice of [String] -> TypeMismatch.
    let half = Rat::new(Int::from(1), Int::from(2))?;
    assert_eq!(
        eval_rs(vec![Value::Rat(half)], 0, 0, None)?,
        Value::Rat(Rat::zero())
    );
    assert!(matches!(
        eval_rs(vec![Value::Str("abc".to_owned())], 0, 0, None),
        Err(KernelError::TypeMismatch {
            prim: Prim::SeqRangeSummary
        })
    ));

    // 5. Wrong arity -> TypeMismatch.
    let mut arena = TermArena::new();
    let seq = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![],
    });
    let bad = arena.alloc(Term::Prim {
        prim: Prim::SeqRangeSummary,
        args: vec![seq],
    });
    assert!(matches!(
        run_term(&arena, bad, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::SeqRangeSummary
        })
    ));
    Ok(())
}

#[test]
fn map_diff_distinguishes_tuple_vs_pvec_and_covers_all_value_variants()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f_sym = interner.intern("f");
    let g_sym = interner.intern("g");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let k_sym = interner.intern("k");
    let v_sym = interner.intern("v");

    // 1. `Map((1, (1, 2))).diff(Map((1, [1, 2])))` MUST report 1 changed entry (`#changed`),
    //    while `Tuple` vs `Tuple` and `PVec` vs `PVec` report 0 changes.
    let run_diff = |arena: &mut TermArena,
                    v1: zed_kernel::TermId,
                    v2: zed_kernel::TermId|
     -> Result<Value, KernelError> {
        let k1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
        let m1 = arena.alloc(Term::Prim {
            prim: Prim::MapMake,
            args: vec![k1, v1],
        });
        let m2 = arena.alloc(Term::Prim {
            prim: Prim::MapMake,
            args: vec![k1, v2],
        });
        let mode = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
        let root = arena.alloc(Term::Prim {
            prim: Prim::JoinDiff,
            args: vec![m1, m2, mode],
        });
        run_term(arena, root, atoms)
    };

    let mut arena = TermArena::new();
    let i1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let i2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let tup = arena.alloc(Term::Tuple(vec![i1, i2]));
    let pvec = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![i1, i2],
    });
    let empty_pvec = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![],
    });
    let empty_tup = arena.alloc(Term::Tuple(vec![]));

    // Tuple vs PVec -> changed (len 1).
    let Value::Family(ref d1) = run_diff(&mut arena, tup, pvec)? else {
        return Err("expected diff Family".into());
    };
    assert_eq!(d1.len(), 1);
    // Empty Tuple vs empty PVec -> changed (len 1).
    let Value::Family(ref d_empty) = run_diff(&mut arena, empty_tup, empty_pvec)? else {
        return Err("expected diff Family".into());
    };
    assert_eq!(d_empty.len(), 1);
    // PVec vs PVec equal -> empty diff (len 0).
    let Value::Family(ref d_eq_pvec) = run_diff(&mut arena, pvec, pvec)? else {
        return Err("expected diff Family".into());
    };
    assert!(d_eq_pvec.is_empty());
    // Tuple vs Tuple equal -> empty diff (len 0).
    let Value::Family(ref d_eq_tup) = run_diff(&mut arena, tup, tup)? else {
        return Err("expected diff Family".into());
    };
    assert!(d_eq_tup.is_empty());

    // 2. Exercise `diff_values_equal` across every Value variant: Bytes, Unit, Bool, Rat, F64
    //    (-0.0 vs +0.0), Str, Range, Atom with payload, KeyPath, Record, nested Family, and lazy Reindex.
    let mut rec_a = BTreeMap::new();
    rec_a.insert(f_sym, Value::Int(Int::from(1)));
    let mut rec_b = BTreeMap::new();
    rec_b.insert(f_sym, Value::Int(Int::from(1)));
    let mut rec_diff_key = BTreeMap::new();
    rec_diff_key.insert(g_sym, Value::Int(Int::from(1)));
    let mut rec_len2 = rec_a.clone();
    rec_len2.insert(g_sym, Value::Int(Int::from(2)));

    let r1 = IntRange {
        start: Int::from(0),
        end: Some(Int::from(3)),
        inclusive: false,
    };
    let half = Rat::new(Int::from(1), Int::from(2))?;
    let mut inner_fam = BTreeMap::new();
    inner_fam.insert(Value::Int(Int::from(9)), Value::Int(Int::from(99)));
    let mut inner_fam_diff = BTreeMap::new();
    inner_fam_diff.insert(Value::Int(Int::from(9)), Value::Int(Int::from(100)));

    let equal_pairs = vec![
        (Value::Unit, Value::Unit),
        (Value::Bool(true), Value::Bool(true)),
        (Value::Rat(half.clone()), Value::Rat(half)),
        (
            Value::F64(CanonF64::new(-0.0)),
            Value::F64(CanonF64::new(-0.0)),
        ),
        (Value::Str("hi".to_owned()), Value::Str("hi".to_owned())),
        (Value::Bytes(vec![1, 2]), Value::Bytes(vec![1, 2])),
        (Value::Range(r1.clone()), Value::Range(r1)),
        (
            Value::Atom {
                name: a_sym,
                payload: vec![Value::Int(Int::from(5))],
            },
            Value::Atom {
                name: a_sym,
                payload: vec![Value::Int(Int::from(5))],
            },
        ),
        (
            Value::KeyPath(vec![Value::Int(Int::from(1))]),
            Value::KeyPath(vec![Value::Int(Int::from(1))]),
        ),
        (Value::Record(rec_a.clone()), Value::Record(rec_b)),
        (
            Value::Family(inner_fam.clone()),
            Value::Family(inner_fam.clone()),
        ),
    ];
    for (va, vb) in equal_pairs {
        let ta = arena.alloc(Term::Lit(va));
        let tb = arena.alloc(Term::Lit(vb));
        let Value::Family(ref diff) = run_diff(&mut arena, ta, tb)? else {
            return Err("expected diff Family".into());
        };
        assert!(diff.is_empty());
    }

    let unequal_pairs = vec![
        (
            Value::F64(CanonF64::new(-0.0)),
            Value::F64(CanonF64::new(0.0)),
        ),
        (Value::Bytes(vec![1, 2]), Value::Bytes(vec![1, 3])),
        (Value::Record(rec_a.clone()), Value::Record(rec_diff_key)),
        (Value::Record(rec_a), Value::Record(rec_len2)),
        (Value::Family(inner_fam), Value::Family(inner_fam_diff)),
        (
            Value::Atom {
                name: a_sym,
                payload: vec![Value::Int(Int::from(1))],
            },
            Value::Atom {
                name: b_sym,
                payload: vec![Value::Int(Int::from(1))],
            },
        ),
        (
            Value::Tuple(vec![Value::Int(Int::from(1))]),
            Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]),
        ),
        (Value::Int(Int::from(1)), Value::Bool(true)),
    ];
    for (va, vb) in unequal_pairs {
        let ta = arena.alloc(Term::Lit(va));
        let tb = arena.alloc(Term::Lit(vb));
        let Value::Family(ref diff) = run_diff(&mut arena, ta, tb)? else {
            return Err("expected diff Family".into());
        };
        assert_eq!(diff.len(), 1);
    }

    // 3. Lazy family (Reindex) inside Map.diff AND PVec key normalization in MapSet / MapGet.
    let k_var = arena.alloc(Term::Var(k_sym));
    let v_var = arena.alloc(Term::Var(v_sym));
    let src_map = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, i2],
    });
    let lazy_fam = arena.alloc(Term::Reindex {
        source: src_map,
        key_var: k_sym,
        val_var: Some(v_sym),
        new_key: k_var,
        new_val: Some(v_var),
        witness: ReindexWitness::Identity,
    });
    let Value::Family(ref d_lazy) = run_diff(&mut arena, src_map, lazy_fam)? else {
        return Err("expected diff Family".into());
    };
    assert!(d_lazy.is_empty());

    // Lazy PVec key inserted via MapSet and looked up via concrete Tuple key -> hit!
    let empty_m = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![],
    });
    let m_set = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![empty_m, pvec, i2],
    });
    let got = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_set, tup],
    });
    assert_eq!(run_term(&arena, got, atoms)?, Value::Int(Int::from(2)));
    Ok(())
}

#[test]
fn diff_eq_covers_lazy_bytes_range_closure_and_map_mismatch()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let i1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let i2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let i3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let b1 = arena.alloc(Term::Prim {
        prim: Prim::BytesMake,
        args: vec![i1, i2],
    });
    let b2 = arena.alloc(Term::Prim {
        prim: Prim::BytesMake,
        args: vec![i1, i2],
    });
    let b3 = arena.alloc(Term::Prim {
        prim: Prim::BytesMake,
        args: vec![i1, i3],
    });
    let pvec = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![i1, i2],
    });
    let fin_rng = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(1),
        Int::from(2),
    ))));
    let unb_rng = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(1)))));
    let x_sym = interner.intern("x");
    let x_var = arena.alloc(Term::Var(x_sym));
    let lam1 = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: x_var,
    });
    let lam2 = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: x_var,
    });

    // Nested multi-entry Family maps (triggers sort_by closure), PBytes, Range, Closure, same lazy root,
    // mismatched map lengths, mismatched map keys, and PMap values.
    let sub_a = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i2, i2, i1, i1],
    });
    let sub_b = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, i1, i2, i2],
    });
    let sub_len = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, i1],
    });
    let sub_key = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, i1, i3, i2],
    });
    let pmap_a = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![sub_len, i2, i2],
    });
    let pmap_b = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![sub_len, i2, i2],
    });
    let i4 = arena.alloc(Term::Lit(Value::Int(Int::from(4))));
    let i5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let i6 = arena.alloc(Term::Lit(Value::Int(Int::from(6))));
    let i7 = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let i8 = arena.alloc(Term::Lit(Value::Int(Int::from(8))));
    let i9 = arena.alloc(Term::Lit(Value::Int(Int::from(9))));
    let i10 = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let i11 = arena.alloc(Term::Lit(Value::Int(Int::from(11))));
    let pbytes_a = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![b1, b2],
    });
    let pbytes_b = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![b1, b2],
    });
    let rk_sym = interner.intern("rk");
    let rv_sym = interner.intern("rv");
    let rk_var = arena.alloc(Term::Var(rk_sym));
    let rv_var = arena.alloc(Term::Var(rv_sym));
    let lazy_re_a = arena.alloc(Term::Reindex {
        source: sub_a,
        key_var: rk_sym,
        val_var: Some(rv_sym),
        new_key: rk_var,
        new_val: Some(rv_var),
        witness: ReindexWitness::Identity,
    });
    let lazy_re_b = arena.alloc(Term::Reindex {
        source: sub_b,
        key_var: rk_sym,
        val_var: Some(rv_sym),
        new_key: rk_var,
        new_val: Some(rv_var),
        witness: ReindexWitness::Identity,
    });
    let same_sym = interner.intern("shared_arr");
    let same_var = arena.alloc(Term::Var(same_sym));
    let m_left = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![
            i1, sub_a, i2, b1, i3, lam1, i4, same_var, i5, sub_a, i6, sub_a, i7, pmap_a, i8, b1,
            i9, lazy_re_a, i10, pbytes_a, i11, lazy_re_a,
        ],
    });
    let m_right = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![
            i1, sub_b, i2, b2, i3, lam2, i4, same_var, i5, sub_len, i6, sub_key, i7, pmap_b, i8,
            b3, i9, pvec, i10, pbytes_b, i11, lazy_re_b,
        ],
    });
    let unit = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let diff_body = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![m_left, m_right, unit],
    });
    let diff_term = arena.alloc(Term::Let {
        name: same_sym,
        value: pvec,
        body: diff_body,
    });
    let Value::Family(ref dmap) = run_term(&arena, diff_term, atoms)? else {
        return Err("expected Family diff".into());
    };
    // Keys 1, 2, 3, 4, 7, 10, 11 equal; keys 5 (len), 6 (key), 8 (bytes), 9 (lazy reindex vs pvec) changed.
    assert_eq!(dmap.len(), 4);

    // Direct JoinDiff on Tuples, lazy PVecs, finite Ranges, lazy PBytes (err), and unbounded Range (err).
    let tup = arena.alloc(Term::Tuple(vec![i1, i2]));
    let d_tup = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![tup, tup, unit],
    });
    assert_eq!(
        run_term(&arena, d_tup, atoms)?,
        Value::Family(BTreeMap::new())
    );

    let d_pvec = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![pvec, pvec, unit],
    });
    assert_eq!(
        run_term(&arena, d_pvec, atoms)?,
        Value::Family(BTreeMap::new())
    );

    let d_rng = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![fin_rng, fin_rng, unit],
    });
    assert_eq!(
        run_term(&arena, d_rng, atoms)?,
        Value::Family(BTreeMap::new())
    );

    let d_bytes = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![pbytes_a, pbytes_b, unit],
    });
    assert!(matches!(
        run_term(&arena, d_bytes, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::JoinDiff
        })
    ));

    let d_unb = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![unb_rng, fin_rng, unit],
    });
    assert!(matches!(
        run_term(&arena, d_unb, atoms),
        Err(KernelError::UnboundedFamily(_))
    ));

    // Nested unbounded lazy family as map value propagates UnboundedFamily through diff_values_equal.
    let lazy_unb_a = arena.alloc(Term::Reindex {
        source: unb_rng,
        key_var: rk_sym,
        val_var: Some(rv_sym),
        new_key: rk_var,
        new_val: Some(rv_var),
        witness: ReindexWitness::Identity,
    });
    let lazy_unb_b = arena.alloc(Term::Reindex {
        source: unb_rng,
        key_var: rk_sym,
        val_var: Some(rv_sym),
        new_key: rk_var,
        new_val: Some(rv_var),
        witness: ReindexWitness::Identity,
    });
    let m_unb_a = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, lazy_unb_a],
    });
    let m_unb_b = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, lazy_unb_b],
    });
    let d_nested_unb = arena.alloc(Term::Prim {
        prim: Prim::JoinDiff,
        args: vec![m_unb_a, m_unb_b, unit],
    });
    assert!(matches!(
        run_term(&arena, d_nested_unb, atoms),
        Err(KernelError::UnboundedFamily(_))
    ));
    Ok(())
}

#[test]
fn kernel_coll_eval_remap_and_seq_edge_paths() -> Result<(), Box<dyn std::error::Error>> {
    use zed_kernel::ClassesMode;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let i0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let i1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let i2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let i_neg = arena.alloc(Term::Lit(Value::Int(Int::from(-1))));
    let t_bool = arena.alloc(Term::Lit(Value::Bool(true)));
    let pvec = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![i1, i2],
    });
    let bool_arr = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![t_bool, t_bool],
    });
    let fin_rng = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(1),
        Int::from(2),
    ))));
    let base_map = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![i1, i2],
    });
    let pmap = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![base_map, i2, i1],
    });
    let k_sym = interner.intern("k");
    let v_sym = interner.intern("v");
    let k_var = arena.alloc(Term::Var(k_sym));
    let v_var = arena.alloc(Term::Var(v_sym));
    let lazy_reindex = arena.alloc(Term::Reindex {
        source: base_map,
        key_var: k_sym,
        val_var: Some(v_sym),
        new_key: k_var,
        new_val: Some(v_var),
        witness: ReindexWitness::Identity,
    });

    // 1. `coll_prims`: MapSet/MapGet on lazy PVec (err), MapSet on Range, MapGet miss on lazy Reindex, wrong arities.
    for (prim, args) in [
        (Prim::MapSet, vec![pvec, i1, i2]),
        (Prim::MapGet, vec![pvec, i1]),
        (Prim::MapSet, vec![base_map]),
        (Prim::MapRemove, vec![base_map]),
        (Prim::MapKeys, vec![]),
        (Prim::SetInsert, vec![base_map]),
        (Prim::MapGet, vec![base_map]),
        (Prim::SetUnion, vec![base_map]),
    ] {
        let term = arena.alloc(Term::Prim { prim, args });
        assert!(matches!(
            run_term(&arena, term, atoms),
            Err(KernelError::TypeMismatch { .. } | KernelError::NotCallable)
        ));
    }
    let set_on_rng = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![fin_rng, i0, i0],
    });
    let _ = run_term(&arena, set_on_rng, atoms)?;
    let miss_lazy = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![lazy_reindex, i2],
    });
    assert_eq!(
        run_term(&arena, miss_lazy, atoms)?,
        Value::atom(atoms.not_found)
    );

    // 2. `eval_dispatch`: TupleGet bad idx on PVec, Var fast-index with lazy key / unbound / lazy Reindex / PMap.
    let bad_tget = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![pvec, t_bool],
    });
    assert!(matches!(
        run_term(&arena, bad_tget, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::TupleGet
        })
    ));

    let m_sym = interner.intern("m_var");
    let m_var = arena.alloc(Term::Var(m_sym));
    let unbound_sym = interner.intern("never_bound");
    let unbound_var = arena.alloc(Term::Var(unbound_sym));
    let unbound_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![unbound_var, i1],
    });
    assert!(matches!(
        run_term(&arena, unbound_at, atoms),
        Err(KernelError::UnboundVar(_))
    ));

    let lazy_key_body = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_var, pvec],
    });
    let lazy_key_get = arena.alloc(Term::Let {
        name: m_sym,
        value: pmap,
        body: lazy_key_body,
    });
    assert_eq!(
        run_term(&arena, lazy_key_get, atoms)?,
        Value::atom(atoms.not_found)
    );

    let lazy_at_body = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![m_var, i1],
    });
    let lazy_at = arena.alloc(Term::Let {
        name: m_sym,
        value: lazy_reindex,
        body: lazy_at_body,
    });
    assert_eq!(run_term(&arena, lazy_at, atoms)?, Value::Int(Int::from(2)));

    for bad_prim in [Prim::TupleGet, Prim::BytesGet] {
        let bad_body = arena.alloc(Term::Prim {
            prim: bad_prim,
            args: vec![m_var, i0],
        });
        let term = arena.alloc(Term::Let {
            name: m_sym,
            value: pmap,
            body: bad_body,
        });
        assert!(matches!(
            run_term(&arena, term, atoms),
            Err(KernelError::TypeMismatch { .. } | KernelError::NotCallable)
        ));
    }

    // 3. `remap_prims`: Group atom propagation on lazy PVec + error paths on Group/Refine/MapImage/Classes.
    let err_atom = arena.alloc(Term::Lit(Value::atom(atoms.invalid)));
    let grp_atom = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![pvec, err_atom],
    });
    assert_eq!(
        run_term(&arena, grp_atom, atoms)?,
        Value::atom(atoms.invalid)
    );

    let triple = arena.alloc(Term::Tuple(vec![i1, i2, i0]));
    let seq_triple = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![triple],
    });
    let set_triple = arena.alloc(Term::Prim {
        prim: Prim::SetMake,
        args: vec![triple],
    });
    for (prim, args) in [
        (Prim::Group, vec![pvec, i1]),
        (Prim::Refine, vec![i1, i1]),
        (Prim::MapImage, vec![i1]),
        (Prim::Classes(ClassesMode::PairSeq), vec![seq_triple]),
        (Prim::Classes(ClassesMode::PairSet), vec![i1]),
        (Prim::Classes(ClassesMode::PairSet), vec![set_triple]),
        (Prim::Classes(ClassesMode::LinkMap), vec![i1]),
        (Prim::Classes(ClassesMode::AdjMap), vec![i1]),
        (Prim::Classes(ClassesMode::AdjMap), vec![base_map]),
    ] {
        let term = arena.alloc(Term::Prim { prim, args });
        assert!(matches!(
            run_term(&arena, term, atoms),
            Err(KernelError::TypeMismatch { .. } | KernelError::NotCallable)
        ));
    }

    // 4. `seq_prims`: bad arities, bad carrier_hint, non-numeric rangeSummary fold error, bad bounds, bad flags, lazy PMap sliceByKey.
    for (prim, args) in [
        (Prim::SeqRangeSummary, vec![pvec, i0]),
        (Prim::SeqRangeSummary, vec![pvec, i0, i0, i0, i0]),
        (Prim::SeqRangeSummary, vec![pvec, i0, i0, i_neg]),
        (Prim::SeqRangeSummary, vec![bool_arr, i0, i2]),
        (Prim::SeqRangeSummary, vec![pvec, t_bool, i1]),
        (Prim::SeqSlice, vec![pvec, t_bool, i1]),
        (Prim::SeqSort, vec![pvec]),
        (Prim::SeqSort, vec![pvec, i0, i0, i0]),
        (Prim::SeqSort, vec![pvec, t_bool]),
        (Prim::SeqSliceByKey, vec![pmap]),
        (Prim::SeqSliceByKey, vec![pmap, i0]),
        (Prim::SeqSliceByKey, vec![pmap, i0, i1, i2, i1, i2]),
        (Prim::SeqSliceByKey, vec![pmap, t_bool, i1]),
    ] {
        let term = arena.alloc(Term::Prim { prim, args });
        assert!(matches!(
            run_term(&arena, term, atoms),
            Err(KernelError::TypeMismatch { .. } | KernelError::NotCallable)
        ));
    }
    let slice_pmap = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pmap, i0, i1, i2],
    });
    let Value::Family(ref sliced) = run_term(&arena, slice_pmap, atoms)? else {
        return Err("expected Family from sliceByKey on lazy PMap".into());
    };
    assert_eq!(sliced.len(), 1);
    Ok(())
}

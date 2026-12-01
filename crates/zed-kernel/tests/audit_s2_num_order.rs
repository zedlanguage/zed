//! Slice 02 audit regressions: `S2-06`/`S2-07`/`S2-08`/`S2-09` numeric/fold semantics & `S2-10` canonical ordering.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};

use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, CompensatedSum, EvalConfig, EvalSession, FoldPolicy,
    MemoryPorts, PortHost, Prim, Term, TermArena, TermId, Value, canonical_value_cmp, eval,
    fold_values_prim,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

fn reduce_tree_ref(xs: &[f64]) -> f64 {
    if xs.len() == 1 {
        return xs[0];
    }
    let m = (xs.len() - 1).next_power_of_two() / 2;
    let m = m.max(1);
    let left_len = if xs.len().is_power_of_two() {
        xs.len() / 2
    } else {
        1usize << (usize::BITS - 1 - xs.len().leading_zeros())
    };
    let _ = m;
    reduce_tree_ref(&xs[..left_len]) + reduce_tree_ref(&xs[left_len..])
}

#[test]
fn s2_06_07_08_09_float_tree_fold_compensated_sum_and_euclidean_div() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // S2-06: right-to-left trailing carry combination matches recursive reduce_tree.
    let xs = [1e16_f64, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0];
    let expected_tree = reduce_tree_ref(&xs);
    assert_eq!(
        expected_tree.to_bits(),
        10_000_000_000_000_002.0_f64.to_bits()
    );

    let vals: Vec<Value> = xs.iter().map(|&x| Value::F64(CanonF64::new(x))).collect();
    let got_tree = fold_values_prim(
        Prim::Add,
        vals.clone(),
        None,
        FoldPolicy::CanonicalTree,
        atoms,
    )
    .unwrap();
    assert_eq!(got_tree, Value::F64(CanonF64::new(expected_tree)));

    // Verify `current_prefix` matches recursive `reduce_tree` for every length 1..=15.
    let seq: Vec<f64> = vec![
        1e16, 0.0, 0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 1.0, 0.0, 1.0, 1.0, 0.0, 1.0,
    ];
    let mut fold = CanonicalTreeFold::new();
    let mut add_f64 = |a: Value, b: Value| match (a, b) {
        (Value::F64(x), Value::F64(y)) => Ok(Value::F64(CanonF64::new(x.get() + y.get()))),
        _ => Err(zed_kernel::KernelError::TypeMismatch { prim: Prim::Add }),
    };
    for (idx, &x) in seq.iter().enumerate() {
        fold.push(Value::F64(CanonF64::new(x)), &mut add_f64)
            .unwrap();
        let pref = fold.current_prefix(&mut add_f64).unwrap().unwrap();
        assert!(matches!(pref, Value::F64(_)));
        if let Value::F64(cf) = pref {
            assert_eq!(
                cf.get().to_bits(),
                reduce_tree_ref(&seq[..=idx]).to_bits(),
                "prefix mismatch at len {}",
                idx + 1
            );
        }
    }

    // S2-06 + S2-08 + S2-09: CompensatedSum trailing combination, empty -> -0.0, negative zero preservation.
    let mut csum = CompensatedSum::new();
    for &x in &xs {
        csum.push(x);
    }
    assert_eq!(
        csum.finish().unwrap().get().to_bits(),
        10_000_000_000_000_002.0_f64.to_bits()
    );

    let empty_comp =
        fold_values_prim(Prim::Add, Vec::new(), None, FoldPolicy::Compensated, atoms).unwrap();
    assert_eq!(empty_comp, Value::F64(CanonF64::new(-0.0)));
    if let Value::F64(cf) = empty_comp {
        assert!(cf.get().is_sign_negative());
    }

    for neg_seq in [vec![-0.0_f64], vec![-0.0_f64, -0.0_f64]] {
        let v_in: Vec<Value> = neg_seq
            .iter()
            .map(|&x| Value::F64(CanonF64::new(x)))
            .collect();
        let out = fold_values_prim(Prim::Add, v_in, None, FoldPolicy::Compensated, atoms).unwrap();
        assert_eq!(out, Value::F64(CanonF64::new(-0.0)));
        assert_eq!(
            match out {
                Value::F64(cf) => Some(cf.to_bits()),
                _ => None,
            },
            Some((-0.0_f64).to_bits())
        );
    }
    // [-0.0, +0.0] -> +0.0 per IEEE 754.
    let pos_zero = fold_values_prim(
        Prim::Add,
        vec![
            Value::F64(CanonF64::new(-0.0)),
            Value::F64(CanonF64::new(0.0)),
        ],
        None,
        FoldPolicy::Compensated,
        atoms,
    )
    .unwrap();
    assert_eq!(
        match pos_zero {
            Value::F64(cf) => Some(cf.to_bits()),
            _ => None,
        },
        Some(0.0_f64.to_bits())
    );

    // S2-08: `Prim::Sum` supports optional 2nd typed-identity argument.
    let mut arena = TermArena::new();
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let neg_zero_lit = arena.alloc(Term::Lit(Value::F64(CanonF64::new(-0.0))));
    let sum_with_id = arena.alloc(Term::Prim {
        prim: Prim::Sum,
        args: vec![empty_fam, neg_zero_lit],
    });
    assert_eq!(
        eval(&arena, sum_with_id, &mut BTreeMap::new(), atoms),
        Ok(Value::F64(CanonF64::new(-0.0)))
    );

    // S2-07: `Prim::Div` uses `Int::div_euclid` (`#divByZero` iff `d == 0`);
    // `Prim::Mod` uses `Int::rem_positive` (`0 <= r < d` for `d > 0`, `#divByZero` for `d <= 0`).
    for (a, b, q_exp, r_exp) in [
        (7, 2, 3, Some(1)),
        (-7, 2, -4, Some(1)),
        (7, -2, -3, None),
        (-7, -2, 4, None),
        (-1, 4, -1, Some(3)),
        (1, -4, 0, None),
        (-13, -5, 3, None),
        (13, -5, -2, None),
    ] {
        let al = int_lit(&mut arena, a);
        let bl = int_lit(&mut arena, b);
        let div_t = arena.alloc(Term::Prim {
            prim: Prim::Div,
            args: vec![al, bl],
        });
        let mod_t = arena.alloc(Term::Prim {
            prim: Prim::Mod,
            args: vec![al, bl],
        });
        assert_eq!(
            eval(&arena, div_t, &mut BTreeMap::new(), atoms),
            Ok(Value::Int(Int::from(q_exp)))
        );
        match r_exp {
            Some(r) => {
                assert_eq!(
                    eval(&arena, mod_t, &mut BTreeMap::new(), atoms),
                    Ok(Value::Int(Int::from(r)))
                );
                assert_eq!(b * q_exp + r, a);
                assert!(r >= 0 && r < b);
            }
            None => {
                assert_eq!(
                    eval(&arena, mod_t, &mut BTreeMap::new(), atoms),
                    Ok(Value::atom(atoms.div_by_zero))
                );
            }
        }
    }
    let zero_lit = int_lit(&mut arena, 0);
    let seven_lit = int_lit(&mut arena, 7);
    let mod0 = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![seven_lit, zero_lit],
    });
    assert_eq!(
        eval(&arena, mod0, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
}

#[test]
fn s2_10_interning_order_independent_ordering() {
    let mut int_a = Interner::new();
    let atoms_a = BuiltinAtoms::from_interner(&mut int_a);
    let zebra_a = int_a.intern("zebra");
    let apple_a = int_a.intern("apple");
    let fz_a = int_a.intern("z_field");
    let fa_a = int_a.intern("a_field");
    let log_a = int_a.intern("log");
    assert!(zebra_a < apple_a);

    let mut int_b = Interner::new();
    let atoms_b = BuiltinAtoms::from_interner(&mut int_b);
    let apple_b = int_b.intern("apple");
    let zebra_b = int_b.intern("zebra");
    let fa_b = int_b.intern("a_field");
    let fz_b = int_b.intern("z_field");
    let log_b = int_b.intern("log");
    assert!(apple_b < zebra_b);

    // Direct `canonical_value_cmp` agrees regardless of SymId order.
    assert_eq!(
        canonical_value_cmp(&Value::atom(apple_a), &Value::atom(zebra_a), &int_a),
        Ordering::Less
    );
    assert_eq!(
        canonical_value_cmp(&Value::atom(apple_b), &Value::atom(zebra_b), &int_b),
        Ordering::Less
    );
    let rec_a1 = Value::Record(BTreeMap::from([(fa_a, Value::Int(Int::from(1)))]));
    let rec_a2 = Value::Record(BTreeMap::from([(fz_a, Value::Int(Int::from(1)))]));
    assert_eq!(
        canonical_value_cmp(&rec_a1, &rec_a2, &int_a),
        Ordering::Less
    );
    let rec_b1 = Value::Record(BTreeMap::from([(fa_b, Value::Int(Int::from(1)))]));
    let rec_b2 = Value::Record(BTreeMap::from([(fz_b, Value::Int(Int::from(1)))]));
    assert_eq!(
        canonical_value_cmp(&rec_b1, &rec_b2, &int_b),
        Ordering::Less
    );
    assert_eq!(
        canonical_value_cmp(
            &Value::Tuple(vec![Value::atom(apple_a)]),
            &Value::Tuple(vec![Value::atom(zebra_a)]),
            &int_a
        ),
        Ordering::Less
    );
    assert_eq!(
        canonical_value_cmp(
            &Value::KeyPath(vec![Value::atom(zebra_a)]),
            &Value::KeyPath(vec![Value::atom(apple_a)]),
            &int_a
        ),
        Ordering::Greater
    );

    let run_with = |interner: &Interner,
                    atoms: BuiltinAtoms,
                    apple: zed_intern::SymId,
                    zebra: zed_intern::SymId,
                    log_p: zed_intern::SymId| {
        let mut arena = TermArena::new();
        let fam_val = Value::Family(BTreeMap::from([
            (Value::atom(apple), Value::F64(CanonF64::new(1e16))),
            (Value::atom(zebra), Value::F64(CanonF64::new(1.0))),
        ]));
        let fam_t = arena.alloc(Term::Lit(fam_val));
        let first_t = arena.alloc(Term::Prim {
            prim: Prim::First,
            args: vec![fam_t],
        });
        let last_t = arena.alloc(Term::Prim {
            prim: Prim::Last,
            args: vec![fam_t],
        });
        let ord_t = arena.alloc(Term::Prim {
            prim: Prim::OrderedValues,
            args: vec![fam_t],
        });
        let keys_t = arena.alloc(Term::Prim {
            prim: Prim::MapKeys,
            args: vec![fam_t],
        });
        let vals_t = arena.alloc(Term::Prim {
            prim: Prim::MapValues,
            args: vec![fam_t],
        });
        let all = arena.alloc(Term::Tuple(vec![first_t, last_t, ord_t, keys_t, vals_t]));
        let mut ports = MemoryPorts::new();
        ports.add_log(log_p);
        let mut sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
        .with_interner(interner);
        let res = sess.eval(all).unwrap();
        let _ = ports.push(
            log_p,
            None,
            Value::atom(zebra),
            &[Value::atom(zebra)],
            atoms,
        );
        let _ = ports.push(
            log_p,
            None,
            Value::atom(apple),
            &[Value::atom(apple)],
            atoms,
        );
        let port_order: Vec<String> = ports
            .canonical_values_with_interner(log_p, interner)
            .into_iter()
            .map(|v| match v {
                Value::Atom { name, .. } => interner.resolve(name).unwrap_or("").to_owned(),
                _ => String::new(),
            })
            .collect();
        (res, port_order)
    };

    let (res_a, log_ord_a) = run_with(&int_a, atoms_a, apple_a, zebra_a, log_a);
    let (res_b, log_ord_b) = run_with(&int_b, atoms_b, apple_b, zebra_b, log_b);
    assert_eq!(log_ord_a, vec!["apple".to_owned(), "zebra".to_owned()]);
    assert_eq!(log_ord_a, log_ord_b);

    // First is 1e16 (`apple`), last is 1.0 (`zebra`), orderedValues & MapValues match identically!
    assert!(matches!(res_a, Value::Tuple(_)));
    assert!(matches!(res_b, Value::Tuple(_)));
    if let (Value::Tuple(ta), Value::Tuple(tb)) = (&res_a, &res_b) {
        assert_eq!(ta[0], Value::F64(CanonF64::new(1e16)));
        assert_eq!(tb[0], Value::F64(CanonF64::new(1e16)));
        assert_eq!(ta[1], Value::F64(CanonF64::new(1.0)));
        assert_eq!(tb[1], Value::F64(CanonF64::new(1.0)));
        assert_eq!(ta[2], tb[2]);
        assert_eq!(ta[4], tb[4]);
    }
}

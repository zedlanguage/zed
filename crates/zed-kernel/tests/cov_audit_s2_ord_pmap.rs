//! Targeted coverage suite for Slice 02 `PMap`, `MapGet`, lazy `count`/`last`,
//! interner-ordered streams, and deep lazy materialization.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, KernelError, MemoryPorts, Prim, ReindexWitness,
    Term, TermArena, TermId, Value, eval,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn cov_pmap_coll_lazy_count_last_and_interner_streams() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let z = interner.intern("zebra");
    let a = interner.intern("apple");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let f = interner.intern("f");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let three = int_lit(&mut arena, 3);
    let four = int_lit(&mut arena, 4);
    let five = int_lit(&mut arena, 5);
    let ten = int_lit(&mut arena, 10);
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));

    // PMap: build from lazy Fam + Range, test ContainsKey, At miss on contiguous/non-contiguous/atom PMap,
    // empty PMap first/last, remove left-only child, and PMap with nested Lazy value materialized.
    let r02 = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let r010 = arena.alloc(Term::Range {
        start: zero,
        end: Some(ten),
        inclusive: false,
    });
    let r_open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let fam_02 = arena.alloc(Term::Fam {
        domain: r02,
        key_var: k,
        body: k_var,
    });
    let pm_from_fam = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![fam_02, two, two],
    });
    let pm_from_range = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![r02, five, five],
    });
    let pm_contains = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![two, pm_from_fam],
    });
    let pm_oob = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![pm_from_fam, ten],
    });
    let pm_gap_nf = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![pm_from_range, ten],
    });
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let pm_one = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![empty_m, two, two],
    });
    let pm_left_child = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![pm_one, one, one],
    });
    let pm_rm_root_left = arena.alloc(Term::Prim {
        prim: Prim::MapRemove,
        args: vec![pm_left_child, two],
    });
    let pm_empty = arena.alloc(Term::Prim {
        prim: Prim::MapRemove,
        args: vec![pm_one, two],
    });
    let pm_empty_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![pm_empty],
    });
    let pm_empty_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![pm_empty],
    });
    let pm_nested_lazy = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![empty_m, zero, fam_02],
    });
    assert_eq!(
        eval(&arena, pm_contains, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, pm_oob, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval(&arena, pm_gap_nf, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.not_found))
    );
    assert_eq!(
        eval(&arena, pm_empty_first, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.none))
    );
    assert_eq!(
        eval(&arena, pm_empty_last, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.none))
    );
    let exp_02 = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), Value::Int(Int::from(0))),
        (Value::Int(Int::from(1)), Value::Int(Int::from(1))),
    ]));
    assert_eq!(
        eval(&arena, pm_rm_root_left, &mut BTreeMap::new(), atoms),
        Ok(Value::Family(BTreeMap::from([(
            Value::Int(Int::from(1)),
            Value::Int(Int::from(1))
        )])))
    );
    let nested_val = eval(&arena, pm_nested_lazy, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(
        nested_val,
        Value::Family(BTreeMap::from([(Value::Int(Int::from(0)), exp_02.clone())]))
    );

    // MapGet on finite & unbounded Range and unbounded Fam.
    let mg_r_hit = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![r02, one],
    });
    let mg_r_miss = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![r02, ten],
    });
    let mg_r_unb = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![r_open, one],
    });
    let fam_open = arena.alloc(Term::Fam {
        domain: r_open,
        key_var: k,
        body: k_var,
    });
    let mg_fam_unb = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![fam_open, one],
    });
    assert_eq!(
        eval(&arena, mg_r_hit, &mut BTreeMap::new(), atoms),
        Ok(Value::Int(Int::from(1)))
    );
    assert_eq!(
        eval(&arena, mg_r_miss, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.not_found))
    );
    assert_eq!(
        eval(&arena, mg_r_unb, &mut BTreeMap::new(), atoms),
        Err(KernelError::UnboundedFamily("map.get"))
    );
    assert_eq!(
        eval(&arena, mg_fam_unb, &mut BTreeMap::new(), atoms),
        Err(KernelError::UnboundedFamily("map.get"))
    );

    // Lazy `count` on Take/Drop/Slice (bounded & infinite interval-like) and `last` on empty Fam.
    let take_fin = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r010, four],
    });
    let take_inf = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![fam_open, five],
    });
    let drop_fin = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![fam_02, one],
    });
    let drop_over = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![fam_02, five],
    });
    let drop_inf = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![fam_open, two],
    });
    let slice_empty = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r010, five, two],
    });
    let slice_fin = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r010, two, five],
    });
    let slice_inf = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![drop_inf, one, four],
    });
    for (term, exp) in [
        (take_fin, 4),
        (take_inf, 5),
        (drop_fin, 1),
        (drop_over, 0),
        (slice_empty, 0),
        (slice_fin, 3),
        (slice_inf, 3),
    ] {
        let ct = arena.alloc(Term::Prim {
            prim: Prim::Count,
            args: vec![term],
        });
        assert_eq!(
            eval(&arena, ct, &mut BTreeMap::new(), atoms),
            Ok(Value::Int(Int::from(exp)))
        );
    }
    let r_empty = arena.alloc(Term::Range {
        start: two,
        end: Some(zero),
        inclusive: false,
    });
    let empty_fam_lazy = arena.alloc(Term::Fam {
        domain: r_empty,
        key_var: k,
        body: k_var,
    });
    let last_empty = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![empty_fam_lazy],
    });
    assert_eq!(
        eval(&arena, last_empty, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.none))
    );

    // Repeated Drop lookup (hits cached drop_first_kept) + Drop miss on non-source key.
    let d_sym = interner.intern("dr");
    let d_var = arena.alloc(Term::Var(d_sym));
    let drop_a = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, one],
    });
    let drop_b = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, one],
    });
    let drop_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, ten],
    });
    let drop_tup = arena.alloc(Term::Tuple(vec![drop_a, drop_b, drop_miss]));
    let drop_let = arena.alloc(Term::Let {
        name: d_sym,
        value: drop_fin,
        body: drop_tup,
    });
    assert_eq!(
        eval(&arena, drop_let, &mut BTreeMap::new(), atoms),
        Ok(Value::Tuple(vec![
            Value::Int(Int::from(1)),
            Value::Int(Int::from(1)),
            Value::atom(atoms.not_found),
        ]))
    );

    // Interner-ordered Reindex, PMap, and DefinednessFix streams + symbol PMap At miss.
    let az_map = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (Value::atom(z), Value::Int(Int::from(2))),
        (Value::atom(a), Value::Int(Int::from(1))),
    ]))));
    let z_lit = arena.alloc(Term::Lit(Value::atom(z)));
    let pm_sym = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![az_map, z_lit, three],
    });
    let pm_sym_ord = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![pm_sym],
    });
    let pm_sym_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![pm_sym],
    });
    let pm_sym_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![pm_sym, ten],
    });
    let k_tup = arena.alloc(Term::Tuple(vec![k_var]));
    let reidx_sym = arena.alloc(Term::Reindex {
        source: az_map,
        key_var: k,
        val_var: Some(v),
        new_key: k_tup,
        new_val: Some(v_var),
        witness: ReindexWitness::Residue,
    });
    let reidx_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![reidx_sym],
    });
    let int_map = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (Value::Int(Int::from(1)), Value::Int(Int::from(10))),
        (Value::Int(Int::from(2)), Value::Int(Int::from(20))),
    ]))));
    let tup_nosym_map = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Tuple(vec![Value::Int(Int::from(1))]),
        Value::Int(Int::from(10)),
    )]))));
    let fam_key_map = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (
            Value::Family(BTreeMap::from([(Value::atom(z), Value::Int(Int::from(1)))])),
            Value::Int(Int::from(2)),
        ),
        (
            Value::Family(BTreeMap::from([(Value::atom(a), Value::Int(Int::from(1)))])),
            Value::Int(Int::from(1)),
        ),
    ]))));
    let map_over_conc = arena.alloc(Term::Reindex {
        source: int_map,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(v_var),
        witness: ReindexWitness::Identity,
    });
    let conc_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![map_over_conc],
    });
    let conc_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![map_over_conc],
    });
    let int_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![int_map],
    });
    let int_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![int_map],
    });
    let emp_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![empty_m],
    });
    let emp_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![empty_m],
    });
    let tns_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![tup_nosym_map],
    });
    let tns_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![tup_nosym_map],
    });
    let fk_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![fam_key_map],
    });
    let fix_sym = arena.alloc(Term::Fix {
        self_var: f,
        init: empty_m,
        step: k_var,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(az_map),
        },
    });
    let fix_sym_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![fix_sym],
    });
    let sym_bundle = arena.alloc(Term::Tuple(vec![
        pm_sym_ord,
        pm_sym_last,
        pm_sym_miss,
        reidx_first,
        fix_sym_first,
        conc_ct,
        conc_last,
        int_first,
        int_last,
        emp_first,
        emp_last,
        tns_first,
        tns_last,
        fk_first,
    ]));
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner);
    let sym_res = sess.eval(sym_bundle).unwrap();
    assert_eq!(
        sym_res,
        Value::Tuple(vec![
            Value::Family(BTreeMap::from([
                (Value::Int(Int::from(0)), Value::Int(Int::from(1))),
                (Value::Int(Int::from(1)), Value::Int(Int::from(3))),
            ])),
            Value::Int(Int::from(3)),
            Value::atom(atoms.not_found),
            Value::Int(Int::from(1)),
            Value::atom(a),
            Value::Int(Int::from(2)),
            Value::Int(Int::from(20)),
            Value::Int(Int::from(10)),
            Value::Int(Int::from(20)),
            Value::atom(atoms.none),
            Value::atom(atoms.none),
            Value::Int(Int::from(10)),
            Value::Int(Int::from(10)),
            Value::Int(Int::from(1)),
        ])
    );

    // Deep materialize_finite_lazy_deep & materialize_value over Record, Atom, Family, KeyPath, unbounded Lazy.
    let rec_lazy = arena.alloc(Term::Record(vec![(a, fam_02)]));
    let atom_lazy = arena.alloc(Term::Atom {
        name: a,
        payload: vec![fam_02],
    });
    let kp_lazy = arena.alloc(Term::KeyPath(vec![fam_02]));
    let fam_with_lazy = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![zero, fam_02],
    });
    let eq_rec = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![rec_lazy, rec_lazy],
    });
    let eq_atom = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![atom_lazy, atom_lazy],
    });
    let eq_kp = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kp_lazy, kp_lazy],
    });
    let eq_fam_lazy = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![fam_with_lazy, fam_with_lazy],
    });
    let u_sym = interner.intern("u_unb");
    let u_var = arena.alloc(Term::Var(u_sym));
    let u_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![u_var, u_var],
    });
    let eq_unb = arena.alloc(Term::Let {
        name: u_sym,
        value: fam_open,
        body: u_eq,
    });
    assert_eq!(
        eval(&arena, eq_rec, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, eq_atom, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, eq_kp, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, eq_fam_lazy, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, eq_unb, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    let kp_mat = eval(&arena, kp_lazy, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(kp_mat, Value::KeyPath(vec![exp_02.clone()]));
    assert!(!contains_any_lazy(&kp_mat));
    let fam_mat = eval(&arena, fam_with_lazy, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(
        fam_mat,
        Value::Family(BTreeMap::from([(Value::Int(Int::from(0)), exp_02)]))
    );
    assert!(!contains_any_lazy(&fam_mat));
}

fn contains_any_lazy(root: &Value) -> bool {
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        match v {
            Value::Lazy(_) => return true,
            Value::Tuple(xs) | Value::KeyPath(xs) | Value::Atom { payload: xs, .. } => {
                stack.extend(xs.iter());
            }
            Value::Record(m) => stack.extend(m.values()),
            Value::Family(m) => {
                for (k, val) in m {
                    stack.push(k);
                    stack.push(val);
                }
            }
            _ => {}
        }
    }
    false
}

#[test]
fn range_contains_and_contains_key_bubble_atoms_and_reject_mismatches() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let mut arena = TermArena::new();
    let rng = arena.alloc(Term::Lit(Value::Range(zed_kernel::IntRange::closed(
        Int::zero(),
        Int::from(5),
    ))));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let nine = arena.alloc(Term::Lit(Value::Int(Int::from(9))));
    let btrue = arena.alloc(Term::Lit(Value::Bool(true)));
    let a_div = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let a_e1 = arena.alloc(Term::Lit(Value::atom(e1)));
    let a_e2 = arena.alloc(Term::Lit(Value::atom(e2)));

    let rc_hit = arena.alloc(Term::Prim {
        prim: Prim::RangeContains,
        args: vec![rng, three],
    });
    let rc_miss = arena.alloc(Term::Prim {
        prim: Prim::RangeContains,
        args: vec![rng, nine],
    });
    let rc_key_atom = arena.alloc(Term::Prim {
        prim: Prim::RangeContains,
        args: vec![rng, a_div],
    });
    let rc_both_atoms = arena.alloc(Term::Prim {
        prim: Prim::RangeContains,
        args: vec![a_e1, a_e2],
    });
    let rc_bad = arena.alloc(Term::Prim {
        prim: Prim::RangeContains,
        args: vec![rng, btrue],
    });
    let ck_rng_atom = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![a_div, rng],
    });

    assert_eq!(
        eval(&arena, rc_hit, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, rc_miss, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval(&arena, rc_key_atom, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, rc_both_atoms, &mut BTreeMap::new(), atoms),
        Ok(Value::Atom {
            name: atoms.errs,
            payload: vec![Value::Family(BTreeMap::from([
                (Value::atom(e1), Value::atom(e1)),
                (Value::atom(e2), Value::atom(e2)),
            ]))],
        })
    );
    assert!(matches!(
        eval(&arena, rc_bad, &mut BTreeMap::new(), atoms),
        Err(zed_kernel::KernelError::TypeMismatch {
            prim: Prim::RangeContains
        })
    ));
    assert_eq!(
        eval(&arena, ck_rng_atom, &mut BTreeMap::new(), atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
}

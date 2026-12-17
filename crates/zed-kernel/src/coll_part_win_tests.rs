//! Unit tests for `coll_part_win_prims.rs`, `coll_part_win_seq.rs`, and
//! `coll_part_win_dedup.rs` covering error paths, atom propagation, lazy
//! families (`PBytes`/`PMap`/`PSet`), open ranges, `UndefinedDep`, and edge cases.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use crate::coll_part_win_prims as m;
use crate::error::BuiltinAtoms;
use crate::eval::{EvalConfig, EvalOutcome, EvalSession};
use crate::eval_frames::EvalBreak;
use crate::family::LazyFamilyNode;
use crate::port::MemoryPorts;
use crate::term::{Prim, Term, TermArena};
use crate::value::{IntRange, Value};

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn eval_cpw(
    arena: &TermArena,
    atoms: BuiltinAtoms,
    args: Vec<Value>,
) -> Result<Value, crate::KernelError> {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    match sess.eval_coll_part_win(args) {
        Ok(EvalOutcome::Value(v)) => Ok(v),
        Ok(_) | Err(EvalBreak::UndefinedDep { .. } | EvalBreak::GenAtom(_)) => {
            Err(crate::KernelError::TypeMismatch {
                prim: Prim::CollPartWin,
            })
        }
        Err(EvalBreak::Err(e)) => Err(e),
    }
}

fn make_const_fn(arena: &mut TermArena, it: &mut Interner, arity: usize, body_val: Value) -> Value {
    let params = (0..arity).map(|i| it.intern(&format!("_p{i}"))).collect();
    let body = arena.alloc(Term::Lit(body_val));
    let lam = arena.alloc(Term::Lambda { params, body });
    let atoms = BuiltinAtoms::from_interner(it);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    sess.eval(lam).expect("closure")
}

#[test]
fn cpw_dispatch_errors_and_atom_propagation() {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let mut arena = TermArena::new();
    let err_a = Value::atom(it.intern("err"));
    let none_a = Value::atom(atoms.none);
    let tag_ok = it.intern("ok");
    let tag_pair = it.intern("pair");
    let fn_atom = make_const_fn(&mut arena, &mut it, 1, err_a.clone());
    let fn_int = make_const_fn(&mut arena, &mut it, 1, iv(99));
    let fn2_atom = make_const_fn(&mut arena, &mut it, 2, err_a.clone());
    let fn2_int = make_const_fn(&mut arena, &mut it, 2, iv(99));
    let fn2_true = make_const_fn(&mut arena, &mut it, 2, Value::Bool(true));
    let fn_false = make_const_fn(&mut arena, &mut it, 1, Value::Bool(false));
    let fn_true = make_const_fn(&mut arena, &mut it, 1, Value::Bool(true));
    let fn_five = make_const_fn(&mut arena, &mut it, 1, iv(5));
    let fn_ok = make_const_fn(&mut arena, &mut it, 1, Value::atom(tag_ok));
    let fn_pair = make_const_fn(
        &mut arena,
        &mut it,
        1,
        Value::Atom {
            name: tag_pair,
            payload: vec![iv(1), iv(2)],
        },
    );
    let arr = Value::Tuple(vec![iv(1), iv(2)]);
    let bs = Value::Bytes(vec![1, 2, 3]);
    let open = Value::Range(IntRange {
        start: Int::from(0),
        end: None,
        inclusive: false,
    });
    let closed = Value::Range(IntRange {
        start: Int::from(1),
        end: Some(Int::from(4)),
        inclusive: true,
    });

    // Missing args, bad mode, unknown mode, bad recv, non-bool, non-callable, bytes/win errors
    let bad_cb = iv(42);
    let err_cases: Vec<Vec<Value>> = vec![
        vec![],
        vec![iv(1)],
        vec![Value::Bool(true), arr.clone()],
        vec![iv(9999), arr.clone()],
        vec![iv(m::WHERE_MAP_1), arr.clone(), fn_int.clone()],
        vec![iv(m::WHERE_MAP_1), iv(7), fn_int.clone(), none_a.clone()],
        vec![iv(m::PARTITION_1), iv(7), fn_int.clone()],
        vec![iv(m::PARTITION_MAP_1), iv(7), fn_int.clone()],
        vec![iv(m::TAKE_WHILE_1), iv(7), fn_int.clone()],
        vec![iv(m::SPLIT_WHEN_1), iv(7), fn_int.clone()],
        vec![iv(m::SPLIT_BY_ELEM), iv(7), iv(1)],
        vec![iv(m::STARTS_WITH), iv(7), arr.clone()],
        vec![iv(m::STARTS_WITH), arr.clone(), iv(7)],
        vec![iv(m::IS_SORTED), iv(7)],
        vec![iv(m::DISTINCT), iv(7)],
        vec![iv(m::DEDUP), iv(7)],
        vec![iv(m::FREQUENCIES), iv(7)],
        vec![iv(m::PAIRS), iv(7)],
        vec![iv(m::WINDOWS), iv(7), iv(2)],
        vec![iv(m::PARTITION_1), arr.clone(), fn_int.clone()],
        vec![iv(m::TAKE_WHILE_1), arr.clone(), fn_int.clone()],
        vec![iv(m::TAKE_WHILE_1), open.clone(), fn_int.clone()],
        vec![iv(m::SPLIT_WHEN_1), arr.clone(), fn_int.clone()],
        vec![iv(m::DEDUP_BY), arr.clone(), fn2_int],
        vec![iv(m::DEDUP_BY), arr.clone()],
        vec![
            iv(m::PARTITION_MAP_1),
            arr.clone(),
            fn_int.clone(),
            iv(5),
            iv(0),
        ],
        vec![
            iv(m::PARTITION_MAP_1),
            arr.clone(),
            fn_int,
            Value::atom(tag_ok),
            iv(0),
        ],
        vec![iv(m::SPLIT_BY_ELEM), bs.clone(), Value::Bool(true)],
        vec![iv(m::SPLIT_BY_ELEM), bs.clone(), iv(999)],
        vec![iv(m::SPLIT_BY_SUBSEQ), bs.clone(), iv(1)],
        vec![iv(m::WINDOWS), arr.clone(), Value::Bool(true)],
        vec![
            iv(m::WHERE_MAP_1),
            arr.clone(),
            bad_cb.clone(),
            none_a.clone(),
        ],
        vec![iv(m::PARTITION_1), arr.clone(), bad_cb.clone()],
        vec![
            iv(m::PARTITION_MAP_1),
            arr.clone(),
            bad_cb.clone(),
            Value::atom(tag_ok),
            iv(0),
        ],
        vec![iv(m::TAKE_WHILE_1), arr.clone(), bad_cb.clone()],
        vec![iv(m::TAKE_WHILE_1), open.clone(), bad_cb.clone()],
        vec![iv(m::SPLIT_WHEN_1), arr.clone(), bad_cb.clone()],
        vec![iv(m::IS_SORTED_BY_1), arr.clone(), bad_cb.clone()],
        vec![iv(m::DISTINCT_BY_1), arr.clone(), bad_cb.clone()],
        vec![iv(m::DEDUP_BY), arr.clone(), bad_cb.clone()],
        vec![iv(m::COUNTS_BY_1), arr.clone(), bad_cb],
    ];
    for case in err_cases {
        assert!(eval_cpw(&arena, atoms, case).is_err());
    }
    for mode in [
        m::WHERE_MAP_1,
        m::PARTITION_1,
        m::PARTITION_MAP_1,
        m::TAKE_WHILE_1,
        m::SPLIT_WHEN_1,
        m::SPLIT_BY_ELEM,
        m::STARTS_WITH,
        m::WINDOWS,
    ] {
        assert!(eval_cpw(&arena, atoms, vec![iv(mode), arr.clone()]).is_err());
    }

    // Atom propagation cases
    for args in [
        vec![iv(m::DISTINCT), err_a.clone()],
        vec![iv(m::PARTITION_1), arr.clone(), fn_atom.clone()],
        vec![iv(m::TAKE_WHILE_1), arr.clone(), fn_atom.clone()],
        vec![iv(m::TAKE_WHILE_1), open.clone(), fn_atom.clone()],
        vec![iv(m::SPLIT_WHEN_1), arr.clone(), fn_atom.clone()],
        vec![iv(m::IS_SORTED_BY_1), arr.clone(), fn_atom.clone()],
        vec![iv(m::DISTINCT_BY_1), arr.clone(), fn_atom.clone()],
        vec![iv(m::DEDUP_BY), arr.clone(), fn2_atom],
        vec![iv(m::COUNTS_BY_1), arr.clone(), fn_atom],
    ] {
        assert_eq!(eval_cpw(&arena, atoms, args).expect("atom"), err_a);
    }

    // Range/subseq/windows/partitionMap/dedup/open-range happy-path edge cases
    assert_eq!(
        eval_cpw(&arena, atoms, vec![iv(m::IS_SORTED), closed]).expect("rs"),
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(
            &arena,
            atoms,
            vec![iv(m::IS_SORTED), Value::Tuple(vec![iv(3), iv(1)])]
        )
        .expect("us"),
        Value::Bool(false)
    );
    assert_eq!(
        eval_cpw(&arena, atoms, vec![iv(m::WINDOWS), arr.clone(), iv(0)]).expect("w0"),
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        eval_cpw(
            &arena,
            atoms,
            vec![
                iv(m::INDEX_OF_SUBSEQ),
                arr.clone(),
                Value::Tuple(vec![iv(99)])
            ]
        )
        .expect("nf"),
        none_a
    );
    let px = it.intern("_px");
    let vx = arena.alloc(Term::Var(px));
    let c0 = arena.alloc(Term::Lit(iv(0)));
    let eq0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![vx, c0],
    });
    let lam_eq0 = arena.alloc(Term::Lambda {
        params: vec![px],
        body: eq0,
    });
    let fn_eq0 = {
        let mut p = MemoryPorts::new();
        EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut p,
            atoms,
            EvalConfig::default(),
        )
        .eval(lam_eq0)
        .expect("fn_eq0")
    };
    for ok_args in [
        vec![
            iv(m::PARTITION_MAP_1),
            arr.clone(),
            fn_pair,
            Value::atom(tag_pair),
            iv(0),
        ],
        vec![
            iv(m::PARTITION_MAP_1),
            bs,
            fn_ok,
            Value::atom(tag_ok),
            iv(0),
        ],
        vec![iv(m::DROP_WHILE_1), open.clone(), fn_false.clone()],
        vec![iv(m::SPAN_1), open.clone(), fn_false],
        vec![iv(m::TAKE_WHILE_1), open.clone(), fn_eq0.clone()],
        vec![iv(m::DROP_WHILE_1), open.clone(), fn_eq0.clone()],
        vec![iv(m::SPAN_1), open.clone(), fn_eq0.clone()],
        vec![iv(m::TAKE_WHILE_1), arr.clone(), fn_eq0.clone()],
        vec![iv(m::DROP_WHILE_1), arr.clone(), fn_eq0.clone()],
        vec![iv(m::SPAN_1), arr.clone(), fn_eq0],
        vec![iv(m::DEDUP), Value::Bytes(vec![1, 1, 2])],
        vec![iv(m::DEDUP_BY), arr.clone(), fn2_true],
    ] {
        assert!(eval_cpw(&arena, atoms, ok_args).is_ok());
    }

    // UndefinedDep propagation & normalize_key_if_lazy error paths via DefinednessFix
    let (sv, kv, p_u, p_u2) = (
        it.intern("_s"),
        it.intern("_k"),
        it.intern("_u"),
        it.intern("_u2"),
    );
    let v_sv = arena.alloc(Term::Var(sv));
    let k0 = arena.alloc(Term::Lit(iv(0)));
    let step = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![v_sv, k0],
    });
    let mut ports_u = MemoryPorts::new();
    let fid = {
        let mut s = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports_u,
            atoms,
            EvalConfig::default(),
        );
        s.families.alloc(LazyFamilyNode::DefinednessFix {
            self_var: sv,
            key_var: kv,
            domain: None,
            step,
            captures: BTreeMap::new(),
            defined: Default::default(),
            schedule: crate::FixSchedule::Rounds,
        })
    };
    let lit_f = arena.alloc(Term::Lit(Value::Lazy(fid)));
    let idx_t = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![lit_f, k0],
    });
    let lam1 = arena.alloc(Term::Lambda {
        params: vec![p_u],
        body: idx_t,
    });
    let lam2 = arena.alloc(Term::Lambda {
        params: vec![p_u, p_u2],
        body: idx_t,
    });
    let (fn_u1, fn_u2) = {
        let mut s = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports_u,
            atoms,
            EvalConfig::default(),
        );
        (s.eval(lam1).expect("u1"), s.eval(lam2).expect("u2"))
    };
    let mut sess_u = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports_u,
        atoms,
        EvalConfig::default(),
    );
    let fid2 = sess_u.families.alloc(LazyFamilyNode::DefinednessFix {
        self_var: sv,
        key_var: kv,
        domain: None,
        step,
        captures: BTreeMap::new(),
        defined: Default::default(),
        schedule: crate::FixSchedule::Rounds,
    });
    sess_u.active_fixes.push((fid2, iv(0)));
    for args in [
        vec![
            iv(m::WHERE_MAP_1),
            arr.clone(),
            fn_u1.clone(),
            none_a.clone(),
        ],
        vec![iv(m::PARTITION_1), arr.clone(), fn_u1.clone()],
        vec![
            iv(m::PARTITION_MAP_1),
            arr.clone(),
            fn_u1.clone(),
            Value::atom(tag_ok),
            iv(0),
        ],
        vec![iv(m::TAKE_WHILE_1), arr.clone(), fn_u1.clone()],
        vec![iv(m::TAKE_WHILE_1), open, fn_u1.clone()],
        vec![iv(m::SPLIT_WHEN_1), arr.clone(), fn_u1.clone()],
        vec![iv(m::IS_SORTED_BY_1), arr.clone(), fn_u1.clone()],
        vec![iv(m::DISTINCT_BY_1), arr.clone(), fn_u1.clone()],
        vec![iv(m::DEDUP_BY), arr.clone(), fn_u2],
        vec![iv(m::COUNTS_BY_1), arr.clone(), fn_u1],
    ] {
        assert!(matches!(
            sess_u.eval_coll_part_win(args),
            Ok(EvalOutcome::UndefinedDep { .. })
        ));
    }
    drop(sess_u);

    let dom_rng = IntRange {
        start: Int::from(0),
        end: Some(Int::from(1)),
        inclusive: true,
    };
    let fid3 = {
        let mut s = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports_u,
            atoms,
            EvalConfig::default(),
        );
        let d = s.families.alloc(LazyFamilyNode::Range(dom_rng.clone()));
        s.families.alloc(LazyFamilyNode::DefinednessFix {
            self_var: sv,
            key_var: kv,
            domain: Some(d),
            step,
            captures: BTreeMap::new(),
            defined: Default::default(),
            schedule: crate::FixSchedule::Rounds,
        })
    };
    let lit3 = arena.alloc(Term::Lit(Value::Lazy(fid3)));
    let lam3 = arena.alloc(Term::Lambda {
        params: vec![p_u],
        body: lit3,
    });
    let fn_fid3 = {
        let mut p = MemoryPorts::new();
        EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut p,
            atoms,
            EvalConfig::default(),
        )
        .eval(lam3)
        .expect("fn_fid3")
    };
    let mut s3 = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports_u,
        atoms,
        EvalConfig::default(),
    );
    let d2 = s3.families.alloc(LazyFamilyNode::Range(dom_rng));
    let fid3_live = s3.families.alloc(LazyFamilyNode::DefinednessFix {
        self_var: sv,
        key_var: kv,
        domain: Some(d2),
        step,
        captures: BTreeMap::new(),
        defined: Default::default(),
        schedule: crate::FixSchedule::Rounds,
    });
    s3.active_fixes.push((fid3_live, iv(0)));
    let lazy_arr = Value::Tuple(vec![Value::Lazy(fid3_live)]);
    for args in [
        vec![iv(m::IS_SORTED), lazy_arr.clone()],
        vec![iv(m::IS_SORTED_BY_1), arr.clone(), fn_fid3.clone()],
        vec![iv(m::DISTINCT), lazy_arr.clone()],
        vec![iv(m::DISTINCT_BY_1), arr.clone(), fn_fid3.clone()],
        vec![iv(m::FREQUENCIES), lazy_arr],
        vec![iv(m::COUNTS_BY_1), arr, fn_fid3],
    ] {
        let _ = s3.eval_coll_part_win(args);
    }

    // Lazy PBytes, PMap, PSet
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let pbr = sess.families.pbytes.build_from_vec(vec![10, 20, 30]);
    let pb = Value::Lazy(sess.families.alloc(LazyFamilyNode::PBytes { root: pbr }));
    let mut sm = BTreeMap::new();
    sm.insert(iv(1), Value::Unit);
    let r1 = sess.families.pmaps.build_from_btree(&sm);
    let lazy_set = Value::Lazy(sess.families.alloc(LazyFamilyNode::PMap { root: r1 }));
    let mut mp = BTreeMap::new();
    mp.insert(iv(1), iv(10));
    let r2 = sess.families.pmaps.build_from_btree(&mp);
    let lazy_map = Value::Lazy(sess.families.alloc(LazyFamilyNode::PMap { root: r2 }));
    assert!(sess.eval_coll_part_win(vec![iv(m::DISTINCT), pb]).is_ok());
    assert!(
        sess.eval_coll_part_win(vec![iv(m::PARTITION_1), Value::Family(sm), fn_true])
            .is_ok()
    );
    assert!(
        sess.eval_coll_part_win(vec![
            iv(m::WHERE_MAP_1),
            lazy_set,
            fn_five.clone(),
            none_a.clone()
        ])
        .is_ok()
    );
    assert!(
        sess.eval_coll_part_win(vec![iv(m::WHERE_MAP_1), lazy_map, fn_five, none_a])
            .is_ok()
    );
}

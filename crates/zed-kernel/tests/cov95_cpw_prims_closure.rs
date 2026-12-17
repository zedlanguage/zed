//! Comprehensive coverage and soundness closure tests for `coll_part_win_seq.rs`,
//! `coll_part_win_prims.rs`, `coll_part_win_dedup.rs`, `seq_prims.rs`, and
//! `eval_fold_trampoline.rs`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FixSchedule, IntRange, KernelError,
    MemoryPorts, Prim, Term, TermArena, TermId, Value,
};

type Res = Result<(), Box<dyn std::error::Error>>;

const WHERE_MAP_2: i64 = 2;
const PARTITION_2: i64 = 4;
const PARTITION_MAP_1: i64 = 5;
const PARTITION_MAP_2: i64 = 6;
const TAKE_WHILE_1: i64 = 7;
const TAKE_WHILE_2: i64 = 8;
const DROP_WHILE_1: i64 = 9;
const DROP_WHILE_2: i64 = 10;
const SPAN_1: i64 = 11;
const SPAN_2: i64 = 12;
const SPLIT_WHEN_1: i64 = 13;
const SPLIT_WHEN_2: i64 = 14;
const IS_SORTED: i64 = 21;
const IS_SORTED_BY_1: i64 = 22;
const IS_SORTED_BY_2: i64 = 23;
const DISTINCT: i64 = 28;
const DISTINCT_BY_1: i64 = 29;
const DISTINCT_BY_2: i64 = 30;
const DEDUP: i64 = 31;
const DEDUP_BY: i64 = 32;
const FREQUENCIES: i64 = 33;
const COUNTS_BY_1: i64 = 34;
const COUNTS_BY_2: i64 = 35;

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn make_closure(
    arena: &mut TermArena,
    it: &mut Interner,
    params: Vec<SymId>,
    body: TermId,
) -> Result<Value, KernelError> {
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
    sess.eval(lam)
}

fn eval_in_arena(arena: &TermArena, it: &mut Interner, root: TermId) -> Result<Value, KernelError> {
    let atoms = BuiltinAtoms::from_interner(it);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(it);
    sess.eval(root)
}

fn call_cpw_with_arena(
    arena: &mut TermArena,
    it: &mut Interner,
    args: Vec<Value>,
) -> Result<Value, KernelError> {
    let ids = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim: Prim::CollPartWin,
        args: ids,
    });
    eval_in_arena(arena, it, root)
}

#[test]
fn cpw_prims_and_dedup_two_arg_bytes_maps_sets_and_counts() -> Res {
    let mut it = Interner::new();
    let mut arena = TermArena::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let none = Value::atom(atoms.none);
    let (k_sym, v_sym) = (it.intern("k"), it.intern("v"));
    let (a_sym, b_sym) = (it.intern("a"), it.intern("b"));
    let (tag_lo, tag_hi, f_lo, f_hi) = (
        it.intern("lo"),
        it.intern("hi"),
        it.intern("los"),
        it.intern("his"),
    );

    // 2-arg predicate: (k, v) -> v < 3
    let v_ref = arena.alloc(Term::Var(v_sym));
    let three = arena.alloc(Term::Lit(iv(3)));
    let lt_body = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![v_ref, three],
    });
    let pred2 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], lt_body)?;
    let v_ref1 = arena.alloc(Term::Var(v_sym));
    let three1 = arena.alloc(Term::Lit(iv(3)));
    let lt_body1 = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![v_ref1, three1],
    });
    let pred1 = make_closure(&mut arena, &mut it, vec![v_sym], lt_body1)?;

    // 2-arg key fn: (k, v) -> v mod 2
    let v_m = arena.alloc(Term::Var(v_sym));
    let two = arena.alloc(Term::Lit(iv(2)));
    let mod_body = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_m, two],
    });
    let key2 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], mod_body)?;

    // 2-arg eq fn: (a, b) -> a == b
    let a_r = arena.alloc(Term::Var(a_sym));
    let b_r = arena.alloc(Term::Var(b_sym));
    let eq_body = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![a_r, b_r],
    });
    let eq2 = make_closure(&mut arena, &mut it, vec![a_sym, b_sym], eq_body)?;

    // 2-arg whereMap on Bytes, Map, and Set
    let bs = Value::Bytes(vec![1, 2, 3, 2, 1]);
    let mut map_m = BTreeMap::new();
    map_m.insert(iv(10), iv(1));
    map_m.insert(iv(20), iv(4));
    let map_v = Value::Family(map_m);
    let mut set_m = BTreeMap::new();
    set_m.insert(iv(1), Value::Unit);
    set_m.insert(iv(4), Value::Unit);
    let set_v = Value::Family(set_m);

    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(WHERE_MAP_2), bs.clone(), key2.clone(), none.clone()]
        )
        .is_ok()
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(PARTITION_2), bs.clone(), pred2.clone()]
        )
        .is_ok()
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(PARTITION_2), map_v.clone(), pred2.clone()]
        )
        .is_ok()
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(PARTITION_2), set_v.clone(), pred2.clone()]
        )
        .is_ok()
    );

    // partitionMap with 0-payload, 1-payload, 2-payload, and unknown atom tags on Bytes
    let atom1 = Value::Atom {
        name: tag_lo,
        payload: vec![iv(7)],
    };
    let atom2 = Value::Atom {
        name: tag_hi,
        payload: vec![iv(8), iv(9)],
    };
    let fn_a1_b = arena.alloc(Term::Lit(atom1));
    let fn_a1 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], fn_a1_b)?;
    let fn_a2_b = arena.alloc(Term::Lit(atom2));
    let fn_a2 = make_closure(&mut arena, &mut it, vec![v_sym], fn_a2_b)?;
    let fn_unk_b = arena.alloc(Term::Lit(Value::atom(it.intern("other"))));
    let fn_unk = make_closure(&mut arena, &mut it, vec![v_sym], fn_unk_b)?;
    let spec = vec![
        Value::atom(tag_lo),
        iv(i64::from(f_lo.0)),
        Value::atom(tag_hi),
        iv(i64::from(f_hi.0)),
    ];
    let mut pm1 = vec![iv(PARTITION_MAP_2), bs.clone(), fn_a1];
    pm1.extend(spec.clone());
    assert!(call_cpw_with_arena(&mut arena, &mut it, pm1).is_ok());
    let mut pm2 = vec![iv(PARTITION_MAP_1), map_v.clone(), fn_a2];
    pm2.extend(spec.clone());
    assert!(call_cpw_with_arena(&mut arena, &mut it, pm2).is_ok());
    let mut pm3 = vec![iv(PARTITION_MAP_1), set_v, fn_unk];
    pm3.extend(spec);
    assert!(call_cpw_with_arena(&mut arena, &mut it, pm3).is_ok());

    // takeWhile/dropWhile/span/splitWhen on Bytes (1-arg and 2-arg) + open range
    for mode in [TAKE_WHILE_1, DROP_WHILE_1, SPAN_1, SPLIT_WHEN_1] {
        assert!(
            call_cpw_with_arena(
                &mut arena,
                &mut it,
                vec![iv(mode), bs.clone(), pred1.clone()]
            )
            .is_ok()
        );
    }
    for mode in [TAKE_WHILE_2, DROP_WHILE_2, SPAN_2, SPLIT_WHEN_2] {
        assert!(
            call_cpw_with_arena(
                &mut arena,
                &mut it,
                vec![iv(mode), bs.clone(), pred2.clone()]
            )
            .is_ok()
        );
    }
    let open = Value::Range(IntRange::open(Int::from(0)));
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(SPAN_2), open, pred2]).is_ok());

    // isSorted / distinct / dedup / frequencies / countsBy
    let sorted_arr = Value::Tuple(vec![iv(1), iv(2), iv(2), iv(5)]);
    let closed_rng = Value::Range(IntRange::closed(Int::from(1), Int::from(5)));
    assert_eq!(
        call_cpw_with_arena(&mut arena, &mut it, vec![iv(IS_SORTED), closed_rng])?,
        Value::Bool(true)
    );
    assert_eq!(
        call_cpw_with_arena(&mut arena, &mut it, vec![iv(IS_SORTED), sorted_arr.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(IS_SORTED_BY_2), bs.clone(), key2.clone()]
        )?,
        Value::Bool(false)
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(IS_SORTED_BY_1), sorted_arr.clone(), pred1]
        )
        .is_ok()
    );
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(DISTINCT), bs.clone()]).is_ok());
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(DISTINCT_BY_2), sorted_arr.clone(), key2.clone()]
        )
        .is_ok()
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(DISTINCT_BY_1), bs.clone(), key2.clone()]
        )
        .is_err()
    );
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(DEDUP), bs.clone()]).is_ok());
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(DEDUP_BY), sorted_arr.clone(), eq2]
        )
        .is_ok()
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(FREQUENCIES), sorted_arr.clone()]
        )
        .is_ok()
    );
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(COUNTS_BY_2), bs, key2]).is_ok());
    let v_id = arena.alloc(Term::Var(v_sym));
    let id1 = make_closure(&mut arena, &mut it, vec![v_sym], v_id)?;
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(COUNTS_BY_1), map_v, id1]).is_ok());

    // Callback atom propagation and non-bool DEDUP_BY error paths in coll_part_win_dedup.rs
    let err_atom = Value::atom(it.intern("dedup_boom"));
    let atom_t = arena.alloc(Term::Lit(err_atom.clone()));
    let atom1 = make_closure(&mut arena, &mut it, vec![v_sym], atom_t)?;
    let atom2 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], atom_t)?;
    let int_t = arena.alloc(Term::Lit(iv(7)));
    let non_bool2 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], int_t)?;
    for op in [IS_SORTED_BY_1, DISTINCT_BY_1, COUNTS_BY_1] {
        assert_eq!(
            call_cpw_with_arena(
                &mut arena,
                &mut it,
                vec![iv(op), sorted_arr.clone(), atom1.clone()]
            )?,
            err_atom
        );
    }
    assert_eq!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(DEDUP_BY), sorted_arr.clone(), atom2]
        )?,
        err_atom
    );
    assert!(
        call_cpw_with_arena(
            &mut arena,
            &mut it,
            vec![iv(DEDUP_BY), sorted_arr.clone(), non_bool2]
        )
        .is_err()
    );
    let dup_arr = Value::Tuple(vec![iv(3), iv(1), iv(1), iv(2), iv(2), iv(3)]);
    assert_eq!(
        call_cpw_with_arena(&mut arena, &mut it, vec![iv(IS_SORTED), dup_arr.clone()])?,
        Value::Bool(false)
    );
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(DISTINCT), dup_arr.clone()]).is_ok());
    assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(DEDUP), dup_arr]).is_ok());
    assert!(
        call_cpw_with_arena(&mut arena, &mut it, vec![iv(IS_SORTED), sorted_arr.clone()]).is_ok()
    );
    for bad_op in [IS_SORTED, DISTINCT, DEDUP, FREQUENCIES] {
        assert!(call_cpw_with_arena(&mut arena, &mut it, vec![iv(bad_op), iv(42)]).is_err());
    }
    for bad_cb_op in [IS_SORTED_BY_1, DISTINCT_BY_1, DEDUP_BY, COUNTS_BY_1] {
        assert!(
            call_cpw_with_arena(
                &mut arena,
                &mut it,
                vec![iv(bad_cb_op), sorted_arr.clone(), iv(42)]
            )
            .is_err()
        );
    }
    Ok(())
}

#[test]
fn cpw_dedup_undefined_dep_in_chaotic_fix_and_dup_eq() -> Res {
    let mut it = Interner::new();
    let mut arena = TermArena::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let (f_s, k_s, v_s) = (it.intern("df"), it.intern("dk"), it.intern("dv"));
    let z0 = arena.alloc(Term::Lit(iv(0)));
    let z1 = arena.alloc(Term::Lit(iv(1)));
    let z2 = arena.alloc(Term::Lit(iv(2)));
    let r02 = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let k_r = arena.alloc(Term::Var(k_s));
    let f_r = arena.alloc(Term::Var(f_s));
    let is_one = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_r, z1],
    });
    let read_f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_r, z1],
    });
    let v_r = arena.alloc(Term::Var(v_s));
    let add_vf1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_r, read_f1],
    });
    let cb = arena.alloc(Term::Lambda {
        params: vec![v_s],
        body: add_vf1,
    });
    let op_t = arena.alloc(Term::Lit(iv(IS_SORTED_BY_1)));
    let arr_t = arena.alloc(Term::Lit(Value::Tuple(vec![iv(1), iv(2)])));
    let cpw_call = arena.alloc(Term::Prim {
        prim: Prim::CollPartWin,
        args: vec![op_t, arr_t, cb],
    });
    let step = arena.alloc(Term::If {
        cond: is_one,
        then_br: z1,
        else_br: cpw_call,
    });
    let empty_f = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fix_t = arena.alloc(Term::Fix {
        self_var: f_s,
        init: empty_f,
        step,
        kind: FixKind::Definedness {
            key_var: k_s,
            domain: Some(r02),
        },
    });
    let cfg = EvalConfig {
        fix_schedule: FixSchedule::Chaotic { seed: 1 },
        ..EvalConfig::default()
    };
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(&arena, BTreeMap::new(), &mut ports, atoms, cfg);
    let out = sess.eval(fix_t)?;
    let Value::Family(ref m) = out else {
        return Err("expected fix Family".into());
    };
    assert_eq!(m.get(&iv(1)), Some(&iv(1)));
    assert_eq!(m.get(&iv(0)), Some(&Value::Bool(true)));
    Ok(())
}

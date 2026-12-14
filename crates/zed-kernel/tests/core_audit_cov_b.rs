//! Wave 2 coverage closure tests for `zed-kernel`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use std::collections::BTreeMap;
use zed_intern::{Interner, SymId};
use zed_kernel::type_test::{KERNEL_TYPE_TEST_MAGIC, eval_type_test};
use zed_kernel::{
    BuiltinAtoms, FamilyArena, KernelError, MatchArm, Pattern, Prim, Term, TermArena, TermId,
    Value, eval_with_interner,
};
use zed_num::{Int, Rat};

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn lit_i(a: &mut TermArena, n: i64) -> TermId {
    a.alloc(Term::Lit(iv(n)))
}

fn mk_prim(a: &mut TermArena, prim: Prim, args: Vec<TermId>) -> TermId {
    a.alloc(Term::Prim { prim, args })
}

fn run_t(
    arena: &TermArena,
    t: TermId,
    atoms: BuiltinAtoms,
    interner: &Interner,
) -> Result<Value, KernelError> {
    eval_with_interner(arena, t, &mut BTreeMap::new(), atoms, interner)
}

fn encode_spec(negated: bool, root: u32, nodes: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::from(KERNEL_TYPE_TEST_MAGIC);
    out.push(u8::from(negated));
    out.extend_from_slice(&root.to_le_bytes());
    out.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    nodes.iter().for_each(|n| out.extend_from_slice(n));
    out
}

fn n_list(tag: u8, ids: &[u32]) -> Vec<u8> {
    let mut out = vec![tag];
    out.extend_from_slice(&(ids.len() as u32).to_le_bytes());
    ids.iter()
        .for_each(|id| out.extend_from_slice(&id.to_le_bytes()));
    out
}

fn n_record(open: bool, fields: &[(u32, u32)]) -> Vec<u8> {
    let mut out = vec![10, u8::from(open)];
    out.extend_from_slice(&(fields.len() as u32).to_le_bytes());
    for &(k, p) in fields {
        out.extend_from_slice(&k.to_le_bytes());
        out.extend_from_slice(&p.to_le_bytes());
    }
    out
}

fn n_u32s(tag: u8, vals: &[u32]) -> Vec<u8> {
    let mut out = vec![tag];
    vals.iter()
        .for_each(|v| out.extend_from_slice(&v.to_le_bytes()));
    out
}

fn test_nodes() -> Vec<Vec<u8>> {
    vec![
        vec![0, 2],
        vec![1, 1],
        n_list(13, &[0, 0]),
        n_list(12, &[1, 0]),
        n_u32s(14, &[1]),
        n_list(9, &[2, 3]),
        n_record(false, &[(10, 2), (11, 3)]),
        n_u32s(11, &[0]),
        n_u32s(8, &[7, 5]),
        n_record(true, &[]),
        n_list(9, &[]),
        n_list(13, &[]),
        n_list(12, &[]),
        vec![0, 6],
        n_u32s(8, &[7, 0]),
    ]
}

fn mk_fam(a: &mut TermArena, pairs: &[(i64, i64)]) -> TermId {
    let m: BTreeMap<_, _> = pairs.iter().map(|&(k, v)| (iv(k), iv(v))).collect();
    a.alloc(Term::Lit(Value::Family(m)))
}

#[test]
fn type_test_compound_nodes_and_owned_val_continuations() {
    let fam = FamilyArena::new();
    let nodes = test_nodes();
    let rec = Value::Record(BTreeMap::from([(SymId(10), iv(1)), (SymId(11), iv(2))]));
    let cases = [
        (false, 5, Value::Tuple(vec![iv(3), iv(4)]), true),
        (true, 5, Value::Tuple(vec![Value::Bool(false), iv(4)]), true),
        (false, 5, Value::Unit, false),
        (false, 5, Value::Tuple(vec![]), false),
        (false, 10, Value::Tuple(vec![]), true),
        (false, 11, Value::Unit, true),
        (false, 12, Value::Unit, false),
        (false, 4, Value::Bool(false), true),
        (false, 6, rec, true),
        (false, 9, Value::Record(BTreeMap::new()), true),
        (false, 6, Value::Unit, false),
        (
            false,
            14,
            Value::Atom {
                name: SymId(7),
                payload: vec![iv(9)],
            },
            true,
        ),
        (
            false,
            8,
            Value::Atom {
                name: SymId(7),
                payload: vec![iv(1), iv(2)],
            },
            true,
        ),
        (
            false,
            8,
            Value::Atom {
                name: SymId(7),
                payload: vec![],
            },
            false,
        ),
        (false, 8, Value::Unit, false),
    ];
    for (neg, root, val, want) in cases {
        assert_eq!(
            eval_type_test(&fam, &encode_spec(neg, root, &nodes), &val).expect("ok"),
            Value::Bool(want)
        );
    }
    assert!(eval_type_test(&fam, b"BADMAGIC", &Value::Unit).is_err());
    let bad_tag = encode_spec(false, 0, &[vec![255, 0]]);
    assert!(matches!(
        eval_type_test(&fam, &bad_tag, &Value::Unit),
        Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet
        })
    ));
}

#[test]
fn type_test_lazy_array_and_pbytes_dispatch() {
    let nodes = test_nodes();
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let (i1, i2, b65, b66) = (
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 2),
        lit_i(&mut arena, 65),
        lit_i(&mut arena, 66),
    );
    let seq_empty = mk_prim(&mut arena, Prim::SeqMake, vec![]);
    let seq_ints = mk_prim(&mut arena, Prim::SeqMake, vec![i1, i2]);
    let pbytes = mk_prim(&mut arena, Prim::BytesMake, vec![b65, b66]);
    let spec_arr = arena.alloc(Term::Lit(Value::Bytes(encode_spec(false, 7, &nodes))));
    let spec_bytes = arena.alloc(Term::Lit(Value::Bytes(encode_spec(false, 13, &nodes))));
    for (spec_t, target_t, expect) in [
        (spec_arr, seq_empty, true),
        (spec_arr, seq_ints, true),
        (spec_arr, pbytes, false),
        (spec_bytes, pbytes, true),
        (spec_bytes, seq_ints, false),
    ] {
        let t = mk_prim(&mut arena, Prim::TestIntervalSet, vec![spec_t, target_t]);
        assert_eq!(
            run_t(&arena, t, atoms, &interner).expect("ok"),
            Value::Bool(expect)
        );
    }
}

#[test]
fn term_atom_payload_match_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (tag, x, a, b) = (
        interner.intern("pair"),
        interner.intern("x"),
        interner.intern("a"),
        interner.intern("b"),
    );
    let mut arena = TermArena::new();
    let (p10, p20, lit1, lit2) = (
        lit_i(&mut arena, 10),
        lit_i(&mut arena, 20),
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 2),
    );
    let atom_term = arena.alloc(Term::Atom {
        name: tag,
        payload: vec![p10, p20],
    });
    let var_x = arena.alloc(Term::Var(x));
    let m_tup = arena.alloc(Term::Match {
        scrutinee: atom_term,
        arms: vec![MatchArm {
            pattern: Pattern::Atom {
                name: tag,
                payload: vec![Pattern::Tuple(vec![Pattern::Bind(a), Pattern::Bind(b)])],
            },
            body: lit1,
        }],
    });
    let m_var = arena.alloc(Term::Match {
        scrutinee: atom_term,
        arms: vec![MatchArm {
            pattern: Pattern::Atom {
                name: tag,
                payload: vec![Pattern::Bind(x)],
            },
            body: var_x,
        }],
    });
    let m_wild = arena.alloc(Term::Match {
        scrutinee: atom_term,
        arms: vec![MatchArm {
            pattern: Pattern::Atom {
                name: tag,
                payload: vec![Pattern::Wildcard],
            },
            body: lit2,
        }],
    });
    assert_eq!(run_t(&arena, m_tup, atoms, &interner).expect("ok"), iv(1));
    assert_eq!(
        run_t(&arena, m_var, atoms, &interner).expect("ok"),
        Value::Tuple(vec![iv(10), iv(20)])
    );
    assert_eq!(run_t(&arena, m_wild, atoms, &interner).expect("ok"), iv(2));
}

#[test]
fn prim_cast_float_format_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let (lit1, i7, i999) = (
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 7),
        lit_i(&mut arena, 999),
    );
    let rat_t = arena.alloc(Term::Lit(Value::Rat(
        Rat::new(Int::from(3i64), Int::from(2i64)).expect("ok"),
    )));
    let (bt, bf) = (
        arena.alloc(Term::Lit(Value::Bool(true))),
        arena.alloc(Term::Lit(Value::Bool(false))),
    );
    let c_int = mk_prim(&mut arena, Prim::CastFloatFormat, vec![i7, lit1]);
    let c_rat = mk_prim(&mut arena, Prim::CastFloatFormat, vec![rat_t, lit1]);
    let c_bad_tag = mk_prim(&mut arena, Prim::CastFloatFormat, vec![i7, i999]);
    let c_bad_val = mk_prim(&mut arena, Prim::CastFloatFormat, vec![bt, lit1]);
    let c_bad_fmt = mk_prim(&mut arena, Prim::CastFloatFormat, vec![i7, bf]);
    assert!(matches!(
        run_t(&arena, c_int, atoms, &interner).expect("ok"),
        Value::F64(_)
    ));
    assert!(matches!(
        run_t(&arena, c_rat, atoms, &interner).expect("ok"),
        Value::F64(_)
    ));
    assert!(
        run_t(&arena, c_bad_tag, atoms, &interner)
            .expect("ok")
            .is_atom()
    );
    assert!(run_t(&arena, c_bad_val, atoms, &interner).is_err());
    assert!(run_t(&arena, c_bad_fmt, atoms, &interner).is_err());
}

#[test]
fn join_nway_diff_and_join3_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let (i0, i1) = (lit_i(&mut arena, 0), lit_i(&mut arena, 1));
    let m1 = mk_fam(&mut arena, &[(0, 5), (1, 10), (2, 20)]);
    let m2 = mk_fam(&mut arena, &[(1, 10), (2, 25), (3, 30)]);
    let m3 = mk_fam(&mut arena, &[(9, 90)]);
    let zip_ok = mk_prim(&mut arena, Prim::JoinNWay, vec![i1, m1, m1]);
    let zip_bad = mk_prim(&mut arena, Prim::JoinNWay, vec![i1, m1, m3]);
    let inner_miss = mk_prim(&mut arena, Prim::JoinNWay, vec![i0, m1, m2, m3]);
    assert!(matches!(
        run_t(&arena, zip_ok, atoms, &interner).expect("ok"),
        Value::Family(_)
    ));
    assert!(
        run_t(&arena, zip_bad, atoms, &interner)
            .expect("ok")
            .is_atom()
    );
    assert!(matches!(
        run_t(&arena, inner_miss, atoms, &interner).expect("ok"),
        Value::Family(_)
    ));
    for mode in [0i64, 1, 2, 3] {
        let mt = lit_i(&mut arena, mode);
        let d = mk_prim(&mut arena, Prim::JoinDiff, vec![m1, m2, mt]);
        assert!(matches!(
            run_t(&arena, d, atoms, &interner).expect("ok"),
            Value::Family(_)
        ));
    }
}

#[test]
fn join3_handlers_and_flags_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (k_a, px, py, pz) = (
        interner.intern("a"),
        interner.intern("px"),
        interner.intern("py"),
        interner.intern("pz"),
    );
    let mut arena = TermArena::new();
    let (i1, i2) = (lit_i(&mut arena, 1), lit_i(&mut arena, 2));
    let m1 = mk_fam(&mut arena, &[(0, 5), (1, 10), (2, 20)]);
    let m2 = mk_fam(&mut arena, &[(1, 10), (2, 25), (3, 30)]);
    let err_atom = arena.alloc(Term::Atom {
        name: k_a,
        payload: vec![],
    });
    let h_left = arena.alloc(Term::Lambda {
        params: vec![px, py],
        body: err_atom,
    });
    let h_both = arena.alloc(Term::Lambda {
        params: vec![px, py, pz],
        body: i1,
    });
    let h_right = arena.alloc(Term::Lambda {
        params: vec![px, py],
        body: i2,
    });
    let j3_fl = lit_i(&mut arena, 1 | (1 << 2) | (1 << 4) | 1024);
    let j3_h = mk_prim(
        &mut arena,
        Prim::Join3,
        vec![m1, m2, j3_fl, h_left, h_both, h_right],
    );
    assert!(run_t(&arena, j3_h, atoms, &interner).is_ok());
    for flags in [
        1,
        1 << 4,
        1 | (1 << 4),
        1 | (1 << 2) | (1 << 4) | (1 << 6) | (2 << 8),
        (1 << 2) | 2048,
        2 | (1 << 2),
        1 | (2 << 4),
    ] {
        let fl = lit_i(&mut arena, flags);
        let t = mk_prim(&mut arena, Prim::Join3, vec![m1, m2, fl]);
        assert!(run_t(&arena, t, atoms, &interner).is_ok());
    }
}

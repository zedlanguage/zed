//! Unit tests for [`super`] kernel `@memoized` call lookup, hashing, and storage.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use super::*;
use crate::error::BuiltinAtoms;
use crate::eval::EvalConfig;
use crate::port::MemoryPorts;
use crate::term::{Prim, Term, TermArena};

#[test]
fn kernel_eval_memo_caches_calls_and_skips_closures() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let f = interner.intern("f");
    let mut arena = TermArena::new();
    let vx = arena.alloc(Term::Var(x));
    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vx, c1],
    });
    let lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body,
    });
    let vf = arena.alloc(Term::Var(f));
    let c5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let call1 = arena.alloc(Term::App {
        callee: vf,
        args: vec![c5],
    });
    let call2 = arena.alloc(Term::App {
        callee: vf,
        args: vec![c5],
    });
    let sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![call1, call2],
    });
    let root = arena.alloc(Term::Let {
        name: f,
        value: lam,
        body: sum,
    });

    let mut table = FuncMemoTable::new();
    assert!(table.is_empty());
    table.fn_bodies.insert(body, 0);
    assert!(!table.is_empty());

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_memo(table.clone());
    assert_eq!(sess.eval(root), Ok(Value::Int(Int::from(12))));
    assert_eq!(sess.memo_stats(), (1, 1));

    // Closure arguments, Record/Family closure scans, and unhashable Lazy families are skipped cleanly.
    let clo = Value::Closure(crate::value::Closure {
        params: vec![x],
        body,
        captures: BTreeMap::new(),
    });
    assert!(value_contains_closure(&Value::Tuple(vec![clo.clone()])));
    let mut rec = BTreeMap::new();
    rec.insert(x, clo.clone());
    assert!(value_contains_closure(&Value::Record(rec)));
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), clo.clone());
    assert!(value_contains_closure(&Value::Family(fam)));
    let mut fam_clean = BTreeMap::new();
    fam_clean.insert(Value::Int(Int::from(1)), Value::Int(Int::from(2)));
    assert!(!value_contains_closure(&Value::Family(fam_clean)));
    assert!(hash_memo_args(0, std::slice::from_ref(&clo), &FamilyArena::new(), None).is_none());

    // Lazy pvec / pbytes resolution and unresolvable lazy fallback.
    let mut fa = FamilyArena::new();
    let pv_root = fa
        .pvecs
        .build_from_vec(vec![Value::Int(Int::from(3)), Value::Int(Int::from(4))]);
    let pv_id = fa.alloc_pvec(pv_root);
    assert!(hash_memo_args(0, &[Value::Lazy(pv_id)], &fa, None).is_some());
    let pv_clo_root = fa.pvecs.build_from_vec(vec![clo.clone()]);
    let pv_clo = fa.alloc_pvec(pv_clo_root);
    assert!(hash_memo_args(0, &[Value::Lazy(pv_clo)], &fa, None).is_none());
    let pb_root = fa.pbytes.build_from_vec(vec![1u8, 2, 3]);
    let pb_id = fa.alloc_pbytes(pb_root);
    assert!(hash_memo_args(0, &[Value::Lazy(pb_id)], &fa, None).is_some());
    let missing_lazy = Value::Lazy(crate::value::FamilyId(9999));
    assert!(hash_memo_args(0, &[missing_lazy], &fa, None).is_none());

    // Session-level lookup/store edge cases: empty table, Skip on unhashable arg, store skips closure.
    let mut empty_ports = MemoryPorts::new();
    let mut empty_sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut empty_ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_memo(FuncMemoTable::new());
    assert_eq!(empty_sess.memo_stats(), (0, 0));
    assert!(matches!(
        empty_sess.lookup_memo_call(body, &[Value::Int(Int::from(1))]),
        MemoLookup::NotMemoized
    ));
    empty_sess.store_memo_result(0, Digest::ZERO, &Value::Int(Int::from(1)));

    assert!(matches!(
        sess.lookup_memo_call(body, std::slice::from_ref(&clo)),
        MemoLookup::Skip
    ));
    sess.store_memo_result(0, Digest::ZERO, &clo);
}

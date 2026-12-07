//! Tests for `FoldPolicy::Unordered` canonical hashing and reference key-order evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, FoldOp, FoldPolicy, ParForkJoinMode, Prim, Term, TermArena, Value, eval,
    term_node_digest_with_interner,
};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};

fn vint(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn build_fold(policy: FoldPolicy) -> (Interner, BuiltinAtoms, TermArena, zed_kernel::TermId) {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let five = arena.alloc(Term::Lit(vint(5)));
    let ten = arena.alloc(Term::Lit(vint(10)));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let k_ref = arena.alloc(Term::Var(k));
    let k_plus_1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_ref, one],
    });
    let source = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: k_plus_1,
    });
    let a_ref = arena.alloc(Term::Var(a));
    let b_ref = arena.alloc(Term::Var(b));
    let a_mul_10 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![a_ref, ten],
    });
    let op_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_mul_10, b_ref],
    });
    let func = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: op_body,
    });
    let fold = arena.alloc(Term::Fold {
        source,
        op: FoldOp::Func {
            func,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy,
    });
    (interner, atoms, arena, fold)
}

#[test]
fn fold_policy_unordered_distinct_digest_and_key_order_eval() {
    let (interner_u, atoms_u, arena_u, fold_u) = build_fold(FoldPolicy::Unordered);
    let (interner_d, _, arena_d, fold_d) = build_fold(FoldPolicy::Default);
    let (_, atoms_t, arena_t, fold_t) = build_fold(FoldPolicy::CanonicalTree);

    assert_eq!(FoldPolicy::Default.to_tag(), 0);
    assert_eq!(FoldPolicy::CanonicalTree.to_tag(), 1);
    assert_eq!(FoldPolicy::Compensated.to_tag(), 2);
    assert_eq!(FoldPolicy::Unordered.to_tag(), 3);

    let root_addr = Hasher::new(Domain::Value).finish();
    let dig_u = term_node_digest_with_interner(&arena_u, fold_u, root_addr, Some(&interner_u));
    let dig_d = term_node_digest_with_interner(&arena_d, fold_d, root_addr, Some(&interner_d));
    assert_ne!(dig_u, dig_d);

    // Reference evaluator folds `Unordered` deterministically in key order: (((1*10+2)*10+3)*10+4)*10+5 = 12345.
    assert_eq!(
        eval(&arena_u, fold_u, &mut BTreeMap::new(), atoms_u),
        Ok(vint(12345))
    );
    // Negative control: `CanonicalTree` evaluates ((1,2),(3,4)) then 5 = ((12*10+34)*10+5) = 1545.
    assert_eq!(
        eval(&arena_t, fold_t, &mut BTreeMap::new(), atoms_t),
        Ok(vint(1545))
    );

    assert_eq!(ParForkJoinMode::All.to_tag(), 0);
    assert_eq!(ParForkJoinMode::CancelOnFalse.to_tag(), 1);
    assert_eq!(ParForkJoinMode::CancelOnTrue.to_tag(), 2);
    assert_eq!(ParForkJoinMode::SpeculativeSelect.to_tag(), 3);

    let mut def_arena = TermArena::default();
    assert!(def_arena.is_empty());
    assert_eq!(def_arena.len(), 0);
    let sp = Span::new(FileId(1), BytePos(2), BytePos(5));
    let id = def_arena.alloc_spanned(Term::Lit(vint(7)), sp);
    assert!(!def_arena.is_empty());
    assert_eq!(def_arena.len(), 1);
    assert_eq!(def_arena.span(id), Some(sp));
}

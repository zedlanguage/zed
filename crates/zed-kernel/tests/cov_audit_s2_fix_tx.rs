//! Defensive coverage top-up for `fix_tx.rs` (`#493` / `#512`), keeping every
//! test file well under 500 LOC with zero edits to `crates/zed-kernel/src/**`.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, DiscardMode, FixKind, KernelError, Prim, Term, TermArena, TermId, Value, eval,
};
use zed_num::Int;

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn cov_fix_tx_defensive_branches_reach_over_95_percent() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (k, v, f, fin, p, u, dk) = (
        interner.intern("k"),
        interner.intern("v"),
        interner.intern("f"),
        interner.intern("fin"),
        interner.intern("p"),
        interner.intern("u"),
        interner.intern("dk"),
    );
    let mut arena = TermArena::new();
    let (zero, one, two, three) = (
        int_lit(&mut arena, 0),
        int_lit(&mut arena, 1),
        int_lit(&mut arena, 2),
        int_lit(&mut arena, 3),
    );
    let tr = arena.alloc(Term::Lit(Value::Bool(true)));
    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let (kv, vv, fv, finv, pv, uv, dkv) = (
        arena.alloc(Term::Var(k)),
        arena.alloc(Term::Var(v)),
        arena.alloc(Term::Var(f)),
        arena.alloc(Term::Var(fin)),
        arena.alloc(Term::Var(p)),
        arena.alloc(Term::Var(u)),
        arena.alloc(Term::Var(dk)),
    );

    // 1. Unbound variable inside a lambda call hits `active_cap_fids.last()` == `Some(None)` (`fix_tx.rs:208`).
    let lam = arena.alloc(Term::Lambda {
        params: vec![],
        body: uv,
    });
    let app = arena.alloc(Term::App {
        callee: lam,
        args: vec![],
    });
    assert_eq!(
        eval(&arena, app, &mut BTreeMap::new(), atoms),
        Err(KernelError::UnboundVar(u))
    );

    // 2-4. Outer `fix` records `f[k - 1]` into `deps` and binds `p = fix_pending_atom()`,
    // then enters inner `fix` (`v = 1` passes `dom_disc` immediately via `dk == 1`):
    //   - `f[p]` inside inner `fix` (where inner `in_fix_discovery() == false`) hits `is_fix_pending(key)` (`fix_tx.rs:420`),
    //   - `fin[0]` checks `dom_disc` at `dk = 0` -> reads outer `f[k - 1]` -> propagates `UndefinedDep` out of
    //     `family_contains_key(dom_id, key)?` (`fix_tx.rs:430`),
    //   - outer `finish_attempt_result` receives `UndefinedDep { outer, k - 1 }` while `deps` already contains `k - 1`
    //     (`fix_tx.rs:381`).
    let km1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![kv, one],
    });
    let vm1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![vv, one],
    });
    let f_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, km1],
    });
    let seed0 = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(5)),
    )]))));
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let f_at_p = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, pv],
    });
    let is_dk1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![dkv, one],
    });
    let is_fprev_zero = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![f_prev, zero],
    });
    let dom_pred = arena.alloc(Term::If {
        cond: is_dk1,
        then_br: tr,
        else_br: is_fprev_zero,
    });
    let dom_disc = arena.alloc(Term::Discard {
        source: r03,
        key_var: dk,
        val_var: u,
        pred: dom_pred,
        mode: DiscardMode::Shallow,
    });
    let fin_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![finv, vm1],
    });
    let inner_body = arena.alloc(Term::Let {
        name: u,
        value: f_at_p,
        body: fin_prev,
    });
    let inner_fix = arena.alloc(Term::Fix {
        self_var: fin,
        init: empty_m,
        step: inner_body,
        kind: FixKind::Definedness {
            key_var: v,
            domain: Some(dom_disc),
        },
    });
    let ask_inner = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_fix, one],
    });
    let outer_step = arena.alloc(Term::Let {
        name: p,
        value: f_prev,
        body: ask_inner,
    });
    let outer_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: seed0,
        step: outer_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r03),
        },
    });
    let ask_outer = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_fix, two],
    });
    // `f[0] = 5` (so `f[0] == 0` is false -> `0` is discarded from `dom_disc` -> `fin[0]` returns `#notFound`).
    let res = eval(&arena, ask_outer, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(res, Value::atom(atoms.not_found));
}

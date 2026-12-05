//! Targeted unit tests for `zed-kernel` per-function/SCC `@fuel(n)` runtime
//! enforcement (`eval_fuel.rs`, `gen_eval.rs`, `eval_frames.rs`, `0` `unsafe`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncFuelEntry, FuncFuelTable, GuardPos, KernelError,
    MemoryPorts, Prim, Term, TermArena, TermId, Value,
};
use zed_num::Int;

fn eval_with_fuel(
    arena: &TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    table: FuncFuelTable,
) -> Result<Value, KernelError> {
    let mut ports = MemoryPorts::new();
    EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_fuel(table)
    .eval(root)
}

#[test]
fn func_fuel_table_empty_atom_callee_errors_and_nested_scc_unwind() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let fuel_atom = interner.intern("fuelExhausted");

    let empty = FuncFuelTable::new();
    assert!(empty.is_empty());

    // 1. Empty table via `with_func_fuel`, atom callee propagation, NotCallable, ArityMismatch.
    let mut arena = TermArena::new();
    let atom_v = arena.alloc(Term::Lit(Value::atom(fuel_atom)));
    let call_atom = arena.alloc(Term::App {
        callee: atom_v,
        args: vec![],
    });
    assert_eq!(
        eval_with_fuel(&arena, call_atom, atoms, FuncFuelTable::new()),
        Ok(Value::atom(fuel_atom))
    );

    let int_v = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let call_int = arena.alloc(Term::App {
        callee: int_v,
        args: vec![],
    });
    assert_eq!(
        eval_with_fuel(&arena, call_int, atoms, FuncFuelTable::new()),
        Err(KernelError::NotCallable)
    );

    let x_sym = interner.intern("x");
    let vx = arena.alloc(Term::Var(x_sym));
    let lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: vx,
    });
    let bad_arity = arena.alloc(Term::App {
        callee: lam,
        args: vec![],
    });
    assert_eq!(
        eval_with_fuel(&arena, bad_arity, atoms, FuncFuelTable::new()),
        Err(KernelError::ArityMismatch {
            expected: 1,
            got: 0,
        })
    );

    // 2. Non-empty fuel table with Z-combinator self-recursion:
    //    inner SCC(1) exhausts at 2 steps while outer SCC(0) catches `#fuelExhausted` -> 99,
    //    plus an error inside inner SCC(1) unwinds `ExitFuelScope` and `RestoreBind`.
    let z_sym = interner.intern("z");
    let self_sym = interner.intern("self_fn");
    let g_sym = interner.intern("g");
    let f_sym = interner.intern("f");
    let n_sym = interner.intern("n");
    let tmp_sym = interner.intern("tmp");
    let err_sym = interner.intern("boom");

    let mut a2 = TermArena::new();
    let vn = a2.alloc(Term::Var(n_sym));
    let zero = a2.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = a2.alloc(Term::Lit(Value::Int(Int::from(1))));
    let cond_neg = a2.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![vn, zero],
    });
    let bad_call = a2.alloc(Term::App {
        callee: zero,
        args: vec![],
    });
    let n_minus_1 = a2.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![vn, one],
    });
    let vself = a2.alloc(Term::Var(self_sym));
    let rec_fn = a2.alloc(Term::App {
        callee: vself,
        args: vec![vself],
    });
    let rec_call = a2.alloc(Term::App {
        callee: rec_fn,
        args: vec![n_minus_1],
    });
    let cond_zero = a2.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![vn, zero],
    });
    let inner_if = a2.alloc(Term::If {
        cond: cond_zero,
        then_br: zero,
        else_br: rec_call,
    });
    let inner_core = a2.alloc(Term::If {
        cond: cond_neg,
        then_br: bad_call,
        else_br: inner_if,
    });
    // Wrap in `Let` so `RestoreBind` sits on the frame stack during unwind.
    let inner_body = a2.alloc(Term::Let {
        name: tmp_sym,
        value: one,
        body: inner_core,
    });
    let inner_lam = a2.alloc(Term::Lambda {
        params: vec![n_sym],
        body: inner_body,
    });
    let z_lam = a2.alloc(Term::Lambda {
        params: vec![self_sym],
        body: inner_lam,
    });
    let vz = a2.alloc(Term::Var(z_sym));
    let mk_g = a2.alloc(Term::App {
        callee: vz,
        args: vec![vz],
    });

    let vn2 = a2.alloc(Term::Var(n_sym));
    let vg = a2.alloc(Term::Var(g_sym));
    let call_g = a2.alloc(Term::App {
        callee: vg,
        args: vec![vn2],
    });
    let val99 = a2.alloc(Term::Lit(Value::Int(Int::from(99))));
    let outer_body = a2.alloc(Term::Else {
        expr: call_g,
        atoms: vec![fuel_atom],
        bind: Some(err_sym),
        fallback: val99,
    });
    let outer_lam = a2.alloc(Term::Lambda {
        params: vec![n_sym],
        body: outer_body,
    });

    let build_prog = |arena: &mut TermArena, arg: i64| {
        let arg_t = arena.alloc(Term::Lit(Value::Int(Int::from(arg))));
        let vf = arena.alloc(Term::Var(f_sym));
        let call_f = arena.alloc(Term::App {
            callee: vf,
            args: vec![arg_t],
        });
        let let_f = arena.alloc(Term::Let {
            name: f_sym,
            value: outer_lam,
            body: call_f,
        });
        let let_g = arena.alloc(Term::Let {
            name: g_sym,
            value: mk_g,
            body: let_f,
        });
        arena.alloc(Term::Let {
            name: z_sym,
            value: z_lam,
            body: let_g,
        })
    };

    let prog_catch = build_prog(&mut a2, 5);
    let prog_err = build_prog(&mut a2, -1);

    let mut table = FuncFuelTable::new();
    table.fn_bodies.insert(
        inner_body,
        FuncFuelEntry {
            scc_id: 1,
            limit: 2,
            exhaust_atom: fuel_atom,
        },
    );
    table.fn_bodies.insert(
        outer_body,
        FuncFuelEntry {
            scc_id: 0,
            limit: 5,
            exhaust_atom: fuel_atom,
        },
    );
    assert!(!table.is_empty());

    assert_eq!(
        eval_with_fuel(&a2, prog_catch, atoms, table.clone()),
        Ok(Value::Int(Int::from(99)))
    );
    assert_eq!(
        eval_with_fuel(&a2, prog_err, atoms, table),
        Err(KernelError::NotCallable)
    );
}

#[test]
fn term_gen_charges_active_scc_fuel_and_returns_fuel_exhausted() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let fuel_atom = interner.intern("fuelExhausted");
    let s_sym = interner.intern("s");
    let t_sym = interner.intern("t");
    let f_sym = interner.intern("run_gen");

    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let five = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let vs = arena.alloc(Term::Var(s_sym));
    let vt = arena.alloc(Term::Var(t_sym));
    let step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vs, one],
    });
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![vt, five],
    });
    let gen_term = arena.alloc(Term::Gen {
        state_var: s_sym,
        step_var: Some(t_sym),
        init: zero,
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let four = arena.alloc(Term::Lit(Value::Int(Int::from(4))));
    let gen_body = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![gen_term, four],
    });
    let fn_lam = arena.alloc(Term::Lambda {
        params: vec![],
        body: gen_body,
    });
    let vf = arena.alloc(Term::Var(f_sym));
    let call_f = arena.alloc(Term::App {
        callee: vf,
        args: vec![],
    });
    let prog = arena.alloc(Term::Let {
        name: f_sym,
        value: fn_lam,
        body: call_f,
    });

    // Limit 2 < 5 steps -> `#fuelExhausted` (only when `step` is registered in `gen_terms`).
    let mut tight = FuncFuelTable::new();
    tight.fn_bodies.insert(
        gen_body,
        FuncFuelEntry {
            scc_id: 0,
            limit: 2,
            exhaust_atom: fuel_atom,
        },
    );
    tight.gen_terms.insert(step, 0);
    assert_eq!(
        eval_with_fuel(&arena, prog, atoms, tight),
        Ok(Value::atom(fuel_atom))
    );

    // Limit 10 >= 5 steps -> succeeds and returns `5`.
    let mut ample = FuncFuelTable::new();
    ample.fn_bodies.insert(
        gen_body,
        FuncFuelEntry {
            scc_id: 0,
            limit: 10,
            exhaust_atom: fuel_atom,
        },
    );
    ample.gen_terms.insert(step, 0);
    assert_eq!(
        eval_with_fuel(&arena, prog, atoms, ample),
        Ok(Value::Int(Int::from(5)))
    );

    // `#1077` Defect 4A: an unfueled helper's `Term::Gen` called from an outer `@fuel(2)`
    // function MUST NOT be charged against the outer SCC (parity with native JIT/AOT).
    let helper_sym = interner.intern("unfueled_gen_helper");
    let outer_sym = interner.intern("fueled_caller");
    let vh = arena.alloc(Term::Var(helper_sym));
    let call_h = arena.alloc(Term::App {
        callee: vh,
        args: vec![],
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![],
        body: call_h,
    });
    let vo = arena.alloc(Term::Var(outer_sym));
    let call_o = arena.alloc(Term::App {
        callee: vo,
        args: vec![],
    });
    let let_o = arena.alloc(Term::Let {
        name: outer_sym,
        value: outer_lam,
        body: call_o,
    });
    let prog_unfueled_helper = arena.alloc(Term::Let {
        name: helper_sym,
        value: fn_lam,
        body: let_o,
    });
    let mut outer_only = FuncFuelTable::new();
    outer_only.fn_bodies.insert(
        call_h,
        FuncFuelEntry {
            scc_id: 7,
            limit: 1,
            exhaust_atom: fuel_atom,
        },
    );
    assert_eq!(
        eval_with_fuel(&arena, prog_unfueled_helper, atoms, outer_only),
        Ok(Value::Int(Int::from(5)))
    );

    // `#1077` Defect 4B: inner `Term::Else` inside a fueled function MUST NOT swallow
    // `Term::Gen` `#fuelExhausted`; unwinding must pop `Frame::ExitFuelScope` cleanly so
    // an outer `Term::Else` outside the SCC catches `#fuelExhausted` with zero leaked scope.
    let fb_inner = arena.alloc(Term::Lit(Value::Int(Int::from(999))));
    let fb_outer = arena.alloc(Term::Lit(Value::Int(Int::from(777))));
    let inner_else_body = arena.alloc(Term::Else {
        expr: gen_body,
        atoms: vec![fuel_atom],
        bind: None,
        fallback: fb_inner,
    });
    let inner_else_lam = arena.alloc(Term::Lambda {
        params: vec![],
        body: inner_else_body,
    });
    let vf2 = arena.alloc(Term::Var(f_sym));
    let call_f2 = arena.alloc(Term::App {
        callee: vf2,
        args: vec![],
    });
    let caught_outer = arena.alloc(Term::Else {
        expr: call_f2,
        atoms: vec![fuel_atom],
        bind: None,
        fallback: fb_outer,
    });
    let prog_else = arena.alloc(Term::Let {
        name: f_sym,
        value: inner_else_lam,
        body: caught_outer,
    });
    let mut tight_else = FuncFuelTable::new();
    tight_else.fn_bodies.insert(
        inner_else_body,
        FuncFuelEntry {
            scc_id: 9,
            limit: 2,
            exhaust_atom: fuel_atom,
        },
    );
    tight_else.gen_terms.insert(step, 9);
    // Inner `else` (999) is bypassed; outer `else` (777) catches cleanly!
    assert_eq!(
        eval_with_fuel(&arena, prog_else, atoms, tight_else.clone()),
        Ok(Value::Int(Int::from(777)))
    );
    // And without an outer `else`, `#fuelExhausted` propagates directly out of the SCC.
    let prog_uncaught = arena.alloc(Term::Let {
        name: f_sym,
        value: inner_else_lam,
        body: call_f2,
    });
    assert_eq!(
        eval_with_fuel(&arena, prog_uncaught, atoms, tight_else),
        Ok(Value::atom(fuel_atom))
    );

    // `#1077` Defect 4C: nested `Term::Gen` whose `step` expression forces an inner
    // fueled `Term::Gen` that trips fuel aborts cleanly via `tripped_fuel_atom()`.
    let outer_gen = arena.alloc(Term::Gen {
        state_var: s_sym,
        step_var: Some(t_sym),
        init: zero,
        step: gen_body,
        guard,
        guard_pos: GuardPos::Before,
    });
    let nested_body = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![outer_gen, one],
    });
    let nested_lam = arena.alloc(Term::Lambda {
        params: vec![],
        body: nested_body,
    });
    let vf3 = arena.alloc(Term::Var(f_sym));
    let call_f3 = arena.alloc(Term::App {
        callee: vf3,
        args: vec![],
    });
    let prog_nested = arena.alloc(Term::Let {
        name: f_sym,
        value: nested_lam,
        body: call_f3,
    });
    let mut nested_tbl = FuncFuelTable::new();
    nested_tbl.fn_bodies.insert(
        nested_body,
        FuncFuelEntry {
            scc_id: 11,
            limit: 1,
            exhaust_atom: fuel_atom,
        },
    );
    nested_tbl.gen_terms.insert(step, 11);
    assert_eq!(
        eval_with_fuel(&arena, prog_nested, atoms, nested_tbl),
        Ok(Value::atom(fuel_atom))
    );
}

//! Targeted adversarial audit regressions for `eval_fuel.rs` and `eval_memo.rs`:
//! loop back-edge charging (`loop_step_bodies`), Z-wrapper eta-body detection,
//! SCC re-entry (`ExitReentry`), `apply_closure_with_fuel` via `Term::Fold`
//! (success, exhaustion, and atom callee), unhashable non-closure captures,
//! and `@memoized` non-poisoning under `DefinednessFix` discovery.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FoldOp, FoldPolicy, FuncFuelEntry,
    FuncFuelTable, FuncMemoTable, IntRange, MemoryPorts, Prim, Term, TermArena, Value,
};
use zed_num::Int;

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn eval_fuel_loop_backedge_reentry_apply_closure_and_z_wrappers() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let fuel_atom = interner.intern("fuelExhausted");
    let mut arena = TermArena::new();

    let s_sym = interner.intern("s");
    let n_sym = interner.intern("n");
    let loop_sym = interner.intern("step");
    let tmp_sym = interner.intern("tmp");
    let vs = arena.alloc(Term::Var(s_sym));
    let vn = arena.alloc(Term::Var(n_sym));
    let v_loop = arena.alloc(Term::Var(loop_sym));
    let t0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let t1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let t2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let t5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));

    // Loop step body: if n <= 0 { 0 } else { let tmp = 1 in (s(s))(n - 1) }
    // Tests `loop_step_bodies`, `ExitLoopScope`, `is_loop_backedge` (with `RestoreBind`),
    // and loop exhaustion unwinding!
    let cond_done = arena.alloc(Term::Prim {
        prim: Prim::Le,
        args: vec![vn, t0],
    });
    let n_dec = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![vn, t1],
    });
    let ss = arena.alloc(Term::App {
        callee: vs,
        args: vec![vs],
    });
    let tail_rec = arena.alloc(Term::App {
        callee: ss,
        args: vec![n_dec],
    });
    let let_tail = arena.alloc(Term::Let {
        name: tmp_sym,
        value: t1,
        body: tail_rec,
    });
    let loop_body = arena.alloc(Term::If {
        cond: cond_done,
        then_br: t0,
        else_br: let_tail,
    });
    let loop_inner = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: loop_body,
    });
    let loop_maker = arena.alloc(Term::Lambda {
        params: vec![s_sym],
        body: loop_inner,
    });
    let step_val = arena.alloc(Term::App {
        callee: loop_maker,
        args: vec![loop_maker],
    });

    // Z-wrapper forms: eta wrapper `(\n -> (s(s))(n))`, tuple-of-lambdas `(\s -> (eta,))`,
    // and self-app `(\s -> s(s))` invoked inside fueled SCC 0.
    let eta_call = arena.alloc(Term::App {
        callee: ss,
        args: vec![vn],
    });
    let eta_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: eta_call,
    });
    let z_tuple_body = arena.alloc(Term::Tuple(vec![eta_lam]));
    let z_tuple_maker = arena.alloc(Term::Lambda {
        params: vec![s_sym],
        body: z_tuple_body,
    });
    let tup_app = arena.alloc(Term::App {
        callee: z_tuple_maker,
        args: vec![loop_maker],
    });
    let z_first = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![tup_app, t0],
    });
    let z_call_0 = arena.alloc(Term::App {
        callee: z_first,
        args: vec![t0],
    });
    // Also a classic Z-combinator app `(\f -> f(\x -> (s(s))(x)))` shape.
    let f_param = interner.intern("f_wrap");
    let vf_param = arena.alloc(Term::Var(f_param));
    let z_app_body = arena.alloc(Term::App {
        callee: vf_param,
        args: vec![eta_lam],
    });
    let z_app_lam = arena.alloc(Term::Lambda {
        params: vec![f_param, s_sym],
        body: z_app_body,
    });
    let id_u = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: vn,
    });
    let z_app_res = arena.alloc(Term::App {
        callee: z_app_lam,
        args: vec![id_u, loop_maker],
    });
    let z_app_call0 = arena.alloc(Term::App {
        callee: z_app_res,
        args: vec![t0],
    });

    // SCC 0 outer wrapper calling `step(n) + z_call_0 + z_app_call0`.
    let call_step_n = arena.alloc(Term::App {
        callee: v_loop,
        args: vec![vn],
    });
    let sum_z = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![z_call_0, z_app_call0],
    });
    let outer_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![call_step_n, sum_z],
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: outer_body,
    });

    // Mutual re-entry through an unfueled bridge function -> exercises `ExitReentry`!
    let h_self = interner.intern("h_self");
    let vh_self = arena.alloc(Term::Var(h_self));
    let u_param = interner.intern("u_fn");
    let vu_param = arena.alloc(Term::Var(u_param));
    let unfueled_bridge_body = arena.alloc(Term::App {
        callee: vu_param,
        args: vec![n_dec],
    });
    let unfueled_bridge = arena.alloc(Term::Lambda {
        params: vec![u_param, n_sym],
        body: unfueled_bridge_body,
    });
    let self_app_h = arena.alloc(Term::App {
        callee: vh_self,
        args: vec![vh_self],
    });
    let bridge_call = arena.alloc(Term::App {
        callee: unfueled_bridge,
        args: vec![self_app_h, vn],
    });
    let reentry_scc_body = arena.alloc(Term::If {
        cond: cond_done,
        then_br: t0,
        else_br: bridge_call,
    });
    let reentry_inner = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: reentry_scc_body,
    });
    let reentry_maker = arena.alloc(Term::Lambda {
        params: vec![h_self],
        body: reentry_inner,
    });
    let reentry_fn = arena.alloc(Term::App {
        callee: reentry_maker,
        args: vec![reentry_maker],
    });
    let call_re2 = arena.alloc(Term::App {
        callee: reentry_fn,
        args: vec![t2],
    });
    let call_re5 = arena.alloc(Term::App {
        callee: reentry_fn,
        args: vec![t5],
    });

    // `Term::Fold` calling fueled closures -> exercises `apply_closure_with_fuel`
    // (PushBoundary/exit_fuel_boundary, Exhausted/swap_fuel_scc, and atom callee).
    let acc_sym = interner.intern("acc");
    let elem_sym = interner.intern("el");
    let vacc = arena.alloc(Term::Var(acc_sym));
    let velem = arena.alloc(Term::Var(elem_sym));
    let fold_fn_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vacc, velem],
    });
    let fold_fn_lam = arena.alloc(Term::Lambda {
        params: vec![acc_sym, elem_sym],
        body: fold_fn_body,
    });
    let small_rng = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(1),
        Int::from(2),
    ))));
    let fold_ok = arena.alloc(Term::Fold {
        source: small_rng,
        op: FoldOp::Func {
            func: fold_fn_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    // Calling `fold_exh` inside an SCC(2) wrapper whose limit=0 causes SCC(2) re-entry
    // inside `apply_closure_with_fuel`, hitting `FuelCallAction::Exhausted` directly!
    let fold_exh_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vacc, velem],
    });
    let fold_exh_lam = arena.alloc(Term::Lambda {
        params: vec![acc_sym, elem_sym],
        body: fold_exh_body,
    });
    let fold_exh_inner = arena.alloc(Term::Fold {
        source: small_rng,
        op: FoldOp::Func {
            func: fold_exh_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let fold_exh_wrap_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: fold_exh_inner,
    });
    let fold_exh = arena.alloc(Term::App {
        callee: fold_exh_wrap_lam,
        args: vec![t0],
    });
    let err_op = arena.alloc(Term::Lit(Value::atom(fuel_atom)));
    let fold_atom = arena.alloc(Term::Fold {
        source: small_rng,
        op: FoldOp::Func {
            func: err_op,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });

    let mut fuel_tbl = FuncFuelTable::new();
    fuel_tbl.fn_bodies.insert(
        outer_body,
        FuncFuelEntry {
            scc_id: 0,
            limit: 3,
            exhaust_atom: fuel_atom,
        },
    );
    fuel_tbl.loop_step_bodies.insert(loop_body, 0);
    fuel_tbl.fn_bodies.insert(
        fold_fn_body,
        FuncFuelEntry {
            scc_id: 1,
            limit: 5,
            exhaust_atom: fuel_atom,
        },
    );
    fuel_tbl.fn_bodies.insert(
        fold_exh_inner,
        FuncFuelEntry {
            scc_id: 2,
            limit: 0,
            exhaust_atom: fuel_atom,
        },
    );
    fuel_tbl.fn_bodies.insert(
        fold_exh_body,
        FuncFuelEntry {
            scc_id: 2,
            limit: 0,
            exhaust_atom: fuel_atom,
        },
    );
    fuel_tbl.fn_bodies.insert(
        reentry_scc_body,
        FuncFuelEntry {
            scc_id: 3,
            limit: 3,
            exhaust_atom: fuel_atom,
        },
    );

    let o_sym = interner.intern("outer");
    let vo = arena.alloc(Term::Var(o_sym));
    let call_o2 = arena.alloc(Term::App {
        callee: vo,
        args: vec![t2],
    });
    let call_o5 = arena.alloc(Term::App {
        callee: vo,
        args: vec![t5],
    });
    let tuple_res = arena.alloc(Term::Tuple(vec![
        call_o2, call_o5, call_re2, call_re5, fold_ok, fold_exh, fold_atom,
    ]));
    let with_outer = arena.alloc(Term::Let {
        name: o_sym,
        value: outer_lam,
        body: tuple_res,
    });
    let prog = arena.alloc(Term::Let {
        name: loop_sym,
        value: step_val,
        body: with_outer,
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_fuel(fuel_tbl);
    let out = sess.eval(prog)?;
    assert_eq!(
        out,
        Value::Tuple(vec![
            Value::Int(Int::from(0)),
            Value::atom(fuel_atom),
            Value::Int(Int::from(0)),
            Value::atom(fuel_atom),
            Value::Int(Int::from(3)),
            Value::atom(fuel_atom),
            Value::atom(fuel_atom),
        ])
    );
    Ok(())
}

#[test]
fn eval_memo_skips_unhashable_captures_and_fix_discovery_never_poisons() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let n_sym = interner.intern("n");
    let cap_sym = interner.intern("cap");
    let m_sym = interner.intern("m");
    let vn = arena.alloc(Term::Var(n_sym));
    let v_cap = arena.alloc(Term::Var(cap_sym));
    let v_m = arena.alloc(Term::Var(m_sym));
    let t0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let t1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));

    // Unhashable non-closure capture (tuple holding a closure) causes `MemoLookup::Skip`.
    let id_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: vn,
    });
    let unhashable_cap = arena.alloc(Term::Tuple(vec![t1, id_lam]));
    let m_body = arena.alloc(Term::Tuple(vec![vn, v_cap]));
    let m_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: m_body,
    });
    let m_call = arena.alloc(Term::App {
        callee: v_m,
        args: vec![t1],
    });
    let m_let = arena.alloc(Term::Let {
        name: m_sym,
        value: m_lam,
        body: m_call,
    });
    let m_root = arena.alloc(Term::Let {
        name: cap_sym,
        value: unhashable_cap,
        body: m_let,
    });

    let mut memo_tbl = FuncMemoTable::new();
    memo_tbl.fn_bodies.insert(m_body, 1);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_memo(memo_tbl);
    assert!(sess.eval(m_root).is_ok());
    assert_eq!(sess.memo_stats(), (0, 0));

    // Memoized function invoked inside DefinednessFix discovery does not cache during discovery.
    let self_f = interner.intern("fx");
    let fk = interner.intern("fk");
    let vfk = arena.alloc(Term::Var(fk));
    let add1_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vn, t1],
    });
    let add1_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: add1_body,
    });
    let f_dom = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::zero(),
        Int::from(1),
    ))));
    let fix_step = arena.alloc(Term::App {
        callee: v_m,
        args: vec![vfk],
    });
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fix_term = arena.alloc(Term::Fix {
        self_var: self_f,
        init: empty_fam,
        step: fix_step,
        kind: FixKind::Definedness {
            key_var: fk,
            domain: Some(f_dom),
        },
    });
    let fix_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_term, t0],
    });
    let fix_prog = arena.alloc(Term::Let {
        name: m_sym,
        value: add1_lam,
        body: fix_at0,
    });
    let mut memo_fix = FuncMemoTable::new();
    memo_fix.fn_bodies.insert(add1_body, 2);
    let mut ports2 = MemoryPorts::new();
    let mut sess2 = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_memo(memo_fix);
    assert_eq!(sess2.eval(fix_prog)?, Value::Int(Int::from(1)));
    Ok(())
}

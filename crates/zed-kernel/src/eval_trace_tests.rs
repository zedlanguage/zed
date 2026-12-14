//! Unit tests for opt-in runtime value and loop-stage tracing (`eval_trace.rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use crate::error::BuiltinAtoms;
use crate::eval::{EvalConfig, EvalSession};
use crate::eval_trace::{DEFAULT_MAX_TRACE_STAGES, EvalValueTrace, StageValue, VarValueTrace};
use crate::fix_tx::fix_pending_atom;
use crate::port::MemoryPorts;
use crate::term::{
    FixKind, FoldOp, FoldPolicy, GuardPos, MatchArm, Pattern, Prim, Term, TermArena, TermId,
};
use crate::value::{IntRange, Value};

fn int_val(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn prim2(arena: &mut TermArena, prim: Prim, a: TermId, b: TermId) -> TermId {
    arena.alloc(Term::Prim {
        prim,
        args: vec![a, b],
    })
}

fn eval_traced(arena: &TermArena, atoms: BuiltinAtoms, root: TermId) -> (Value, EvalValueTrace) {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_value_trace(DEFAULT_MAX_TRACE_STAGES);
    let v = sess.eval(root).expect("traced eval");
    (v, sess.take_value_trace().unwrap_or_default())
}

#[test]
fn default_session_has_no_trace_and_trace_structs_ignore_fix_pending() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let c42 = arena.alloc(Term::Lit(int_val(42)));
    let vx = arena.alloc(Term::Var(x));
    let root = arena.alloc(Term::Let {
        name: x,
        value: c42,
        body: vx,
    });

    let mut ports = MemoryPorts::new();
    let mut plain = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(plain.eval(root), Ok(int_val(42)));
    assert_eq!(plain.take_value_trace(), None);

    let mut def_trace = EvalValueTrace::default();
    assert_eq!(def_trace.max_stages(), DEFAULT_MAX_TRACE_STAGES);
    assert!(def_trace.vars().is_empty());
    def_trace.record_bind(x, &fix_pending_atom());
    assert_eq!(def_trace.get(x), None);

    let mut clamped = EvalValueTrace::new(0);
    assert_eq!(clamped.max_stages(), 1);
    clamped.record_bind(x, &int_val(10));
    assert_eq!(
        clamped.get(x).map(VarValueTrace::stages_with_final),
        Some(vec![StageValue {
            step: 0,
            value: int_val(10),
        }])
    );
    clamped.record_bind(x, &int_val(20));
    let vt = clamped.get(x);
    assert!(vt.is_some());
    if let Some(vt) = vt {
        assert_eq!(vt.total_stages, 2);
        assert_eq!(vt.last_value, Some(int_val(20)));
        assert_eq!(
            vt.stages_with_final(),
            vec![
                StageValue {
                    step: 0,
                    value: int_val(10)
                },
                StageValue {
                    step: 1,
                    value: int_val(20)
                },
            ]
        );
    }
}

#[test]
fn traces_lets_and_multi_call_closures() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (f, p, doubled) = (
        interner.intern("f"),
        interner.intern("p"),
        interner.intern("doubled"),
    );
    let mut arena = TermArena::new();
    let (vp, c2) = (
        arena.alloc(Term::Var(p)),
        arena.alloc(Term::Lit(int_val(2))),
    );
    let mul = prim2(&mut arena, Prim::Mul, vp, c2);
    let vd = arena.alloc(Term::Var(doubled));
    let fn_body = arena.alloc(Term::Let {
        name: doubled,
        value: mul,
        body: vd,
    });
    let lam = arena.alloc(Term::Lambda {
        params: vec![p],
        body: fn_body,
    });
    let vf = arena.alloc(Term::Var(f));
    let (c3, c5) = (
        arena.alloc(Term::Lit(int_val(3))),
        arena.alloc(Term::Lit(int_val(5))),
    );
    let call1 = arena.alloc(Term::App {
        callee: vf,
        args: vec![c3],
    });
    let call2 = arena.alloc(Term::App {
        callee: vf,
        args: vec![c5],
    });
    let sum = prim2(&mut arena, Prim::Add, call1, call2);
    let root = arena.alloc(Term::Let {
        name: f,
        value: lam,
        body: sum,
    });

    let (val, tr) = eval_traced(&arena, atoms, root);
    assert_eq!(val, int_val(16));
    let p_tr = tr.get(p).cloned().unwrap_or_default();
    assert_eq!(p_tr.total_stages, 2);
    assert_eq!(p_tr.stages[0].value, int_val(3));
    assert_eq!(p_tr.stages[1].value, int_val(5));
    let d_tr = tr.get(doubled).cloned().unwrap_or_default();
    assert_eq!(d_tr.total_stages, 2);
    assert_eq!(d_tr.last_value, Some(int_val(10)));
}

#[test]
fn traces_match_else_and_fold_callbacks() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_tag = interner.intern("oops");
    let err_bind = interner.intern("eb");
    let match_bind = interner.intern("mb");
    let (fa, fb) = (interner.intern("fa"), interner.intern("fb"));

    let mut arena = TermArena::new();
    let atom_lit = arena.alloc(Term::Atom {
        name: err_tag,
        payload: Vec::new(),
    });
    let c7 = arena.alloc(Term::Lit(int_val(7)));
    let else_term = arena.alloc(Term::Else {
        expr: atom_lit,
        atoms: vec![err_tag],
        bind: Some(err_bind),
        fallback: c7,
    });
    let vmb = arena.alloc(Term::Var(match_bind));
    let match_term = arena.alloc(Term::Match {
        scrutinee: else_term,
        arms: vec![MatchArm {
            pattern: Pattern::Bind(match_bind),
            body: vmb,
        }],
    });

    let (vfa, vfb) = (arena.alloc(Term::Var(fa)), arena.alloc(Term::Var(fb)));
    let add_ab = prim2(&mut arena, Prim::Add, vfa, vfb);
    let fold_fn = arena.alloc(Term::Lambda {
        params: vec![fa, fb],
        body: add_ab,
    });
    let rng = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(1),
        Int::from(3),
    ))));
    let c0 = arena.alloc(Term::Lit(int_val(0)));
    let fold_term = arena.alloc(Term::Fold {
        source: rng,
        op: FoldOp::Func {
            func: fold_fn,
            consumes_atoms: false,
        },
        identity: Some(c0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let root = prim2(&mut arena, Prim::Add, match_term, fold_term);

    let (val, tr) = eval_traced(&arena, atoms, root);
    assert_eq!(val, int_val(13));
    assert_eq!(
        tr.get(err_bind).and_then(|v| v.last_value.clone()),
        Some(Value::atom(err_tag))
    );
    assert_eq!(
        tr.get(match_bind).and_then(|v| v.last_value.clone()),
        Some(int_val(7))
    );
    assert!(tr.get(fa).map_or(0, |v| v.total_stages) >= 1);
}

fn build_z_sum_loop(
    arena: &mut TermArena,
    syms: (
        zed_intern::SymId,
        zed_intern::SymId,
        zed_intern::SymId,
        zed_intern::SymId,
    ),
    limit: i64,
) -> TermId {
    let (z_x, step_self, i_sym, acc_sym) = syms;
    let (vi, vacc) = (
        arena.alloc(Term::Var(i_sym)),
        arena.alloc(Term::Var(acc_sym)),
    );
    let clim = arena.alloc(Term::Lit(int_val(limit)));
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![vi, clim],
    });
    let c1 = arena.alloc(Term::Lit(int_val(1)));
    let next_i = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vi, c1],
    });
    let next_acc = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vacc, next_i],
    });
    let vself = arena.alloc(Term::Var(step_self));
    let recur = arena.alloc(Term::App {
        callee: vself,
        args: vec![next_i, next_acc],
    });
    let step_body = arena.alloc(Term::If {
        cond,
        then_br: recur,
        else_br: vacc,
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![i_sym, acc_sym],
        body: step_body,
    });

    let vx = arena.alloc(Term::Var(z_x));
    let xx = arena.alloc(Term::App {
        callee: vx,
        args: vec![vx],
    });
    let eta_app = arena.alloc(Term::App {
        callee: xx,
        args: vec![vi, vacc],
    });
    let eta = arena.alloc(Term::Lambda {
        params: vec![i_sym, acc_sym],
        body: eta_app,
    });
    let bind_self = arena.alloc(Term::Let {
        name: step_self,
        value: eta,
        body: inner_lam,
    });
    let half = arena.alloc(Term::Lambda {
        params: vec![z_x],
        body: bind_self,
    });
    let step_fn = arena.alloc(Term::App {
        callee: half,
        args: vec![half],
    });
    let c0 = arena.alloc(Term::Lit(int_val(0)));
    arena.alloc(Term::App {
        callee: step_fn,
        args: vec![c0, c0],
    })
}

#[test]
fn traces_1000_step_loop_with_64_stage_cap_and_exact_final_value() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let syms = (
        interner.intern("zx"),
        interner.intern("self"),
        interner.intern("i"),
        interner.intern("acc"),
    );
    let mut arena = TermArena::new();
    let root = build_z_sum_loop(&mut arena, syms, 1_000);

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_value_trace(64);
    assert_eq!(sess.eval(root), Ok(int_val(500_500)));
    let tr = sess.take_value_trace().unwrap_or_default();
    let acc_tr = tr.get(syms.3).cloned().unwrap_or_default();
    assert_eq!(acc_tr.stages.len(), 64);
    assert!(acc_tr.total_stages >= 1_000);
    assert_eq!(acc_tr.stages[0].value, int_val(0));
    assert_eq!(acc_tr.last_value, Some(int_val(500_500)));
    let full = acc_tr.stages_with_final();
    assert_eq!(full.len(), 65);
    assert_eq!(full[64].step, acc_tr.total_stages - 1);
    assert_eq!(full[64].value, int_val(500_500));
}

#[test]
fn traces_gen_before_after_and_materializes_lazy_let_bindings() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (st_b, sv_b) = (interner.intern("st_b"), interner.intern("sv_b"));
    let (st_a, sv_a) = (interner.intern("st_a"), interner.intern("sv_a"));
    let lazy_let = interner.intern("lazy_let");

    let mut arena = TermArena::new();
    let (c0, c1, c3) = (
        arena.alloc(Term::Lit(int_val(0))),
        arena.alloc(Term::Lit(int_val(1))),
        arena.alloc(Term::Lit(int_val(3))),
    );
    let vst_b = arena.alloc(Term::Var(st_b));
    let guard_b = prim2(&mut arena, Prim::Lt, vst_b, c3);
    let step_b = prim2(&mut arena, Prim::Add, vst_b, c1);
    let gen_before = arena.alloc(Term::Gen {
        state_var: st_b,
        step_var: Some(sv_b),
        init: c0,
        step: step_b,
        guard: guard_b,
        guard_pos: GuardPos::Before,
    });

    let vst_a = arena.alloc(Term::Var(st_a));
    let step_a = prim2(&mut arena, Prim::Add, vst_a, c1);
    let guard_a = prim2(&mut arena, Prim::Ge, vst_a, c3);
    let gen_after = arena.alloc(Term::Gen {
        state_var: st_a,
        step_var: Some(sv_a),
        init: c0,
        step: step_a,
        guard: guard_a,
        guard_pos: GuardPos::After,
    });

    let vlazy = arena.alloc(Term::Var(lazy_let));
    let tup = arena.alloc(Term::Tuple(vec![vlazy, gen_after]));
    let root = arena.alloc(Term::Let {
        name: lazy_let,
        value: gen_before,
        body: tup,
    });

    let (_, tr) = eval_traced(&arena, atoms, root);
    let mut ports = MemoryPorts::new();
    let mut untraced = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert!(untraced.eval(root).is_ok() && untraced.take_value_trace().is_none());
    assert!(matches!(
        tr.get(lazy_let).and_then(|v| v.last_value.as_ref()),
        Some(Value::Family(m)) if m.len() == 4
    ));
    assert_eq!(tr.get(st_b).map_or(0, |v| v.total_stages), 4);
    assert_eq!(tr.get(sv_b).map_or(0, |v| v.total_stages), 3);
    assert_eq!(tr.get(st_a).map_or(0, |v| v.total_stages), 4);
    assert_eq!(tr.get(sv_a).map_or(0, |v| v.total_stages), 3);
}

#[test]
fn traces_lattice_fixpoint() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (lat_var, ja, jb) = (
        interner.intern("lat_var"),
        interner.intern("ja"),
        interner.intern("jb"),
    );
    let mut arena = TermArena::new();
    let (c0, c1, c2) = (
        arena.alloc(Term::Lit(int_val(0))),
        arena.alloc(Term::Lit(int_val(1))),
        arena.alloc(Term::Lit(int_val(2))),
    );
    let vlat = arena.alloc(Term::Var(lat_var));
    let lat_inc = prim2(&mut arena, Prim::Add, vlat, c1);
    let lat_cap = prim2(&mut arena, Prim::Lt, vlat, c2);
    let lat_step = arena.alloc(Term::If {
        cond: lat_cap,
        then_br: lat_inc,
        else_br: vlat,
    });
    let (vja, vjb) = (arena.alloc(Term::Var(ja)), arena.alloc(Term::Var(jb)));
    let jgt = prim2(&mut arena, Prim::Gt, vja, vjb);
    let jbody = arena.alloc(Term::If {
        cond: jgt,
        then_br: vja,
        else_br: vjb,
    });
    let join_fn = arena.alloc(Term::Lambda {
        params: vec![ja, jb],
        body: jbody,
    });
    let lat_fix = arena.alloc(Term::Fix {
        self_var: lat_var,
        init: c0,
        step: lat_step,
        kind: FixKind::Lattice { join: join_fn },
    });
    let (_, tr) = eval_traced(&arena, atoms, lat_fix);
    assert_eq!(
        tr.get(lat_var).and_then(|v| v.last_value.clone()),
        Some(int_val(2))
    );
}

#[test]
fn traces_definedness_fixpoint() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (def_self, def_k) = (interner.intern("def_self"), interner.intern("def_k"));
    let mut arena = TermArena::new();
    let (c0, c1, c2) = (
        arena.alloc(Term::Lit(int_val(0))),
        arena.alloc(Term::Lit(int_val(1))),
        arena.alloc(Term::Lit(int_val(2))),
    );
    let (vk, vds) = (
        arena.alloc(Term::Var(def_k)),
        arena.alloc(Term::Var(def_self)),
    );
    let keq0 = prim2(&mut arena, Prim::Eq, vk, c0);
    let km1 = prim2(&mut arena, Prim::Sub, vk, c1);
    let prev_lk = prim2(&mut arena, Prim::At, vds, km1);
    let step_rec = prim2(&mut arena, Prim::Add, prev_lk, c2);
    let def_step = arena.alloc(Term::If {
        cond: keq0,
        then_br: c1,
        else_br: step_rec,
    });
    let empty_map = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let dom = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(0),
        Int::from(2),
    ))));
    let def_fix = arena.alloc(Term::Fix {
        self_var: def_self,
        init: empty_map,
        step: def_step,
        kind: FixKind::Definedness {
            key_var: def_k,
            domain: Some(dom),
        },
    });
    let fvar = interner.intern("fvar");
    let vf = arena.alloc(Term::Var(fvar));
    let root = arena.alloc(Term::Let {
        name: fvar,
        value: def_fix,
        body: vf,
    });
    let (_, tr) = eval_traced(&arena, atoms, root);
    let mut ports = MemoryPorts::new();
    let mut untraced = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert!(untraced.eval(root).is_ok() && untraced.take_value_trace().is_none());
    assert_eq!(tr.get(def_self).map_or(0, |v| v.total_stages), 3);
    assert_eq!(
        tr.get(def_self).and_then(|v| v.last_value.clone()),
        Some(int_val(5))
    );
    assert!(matches!(
        tr.get(fvar).and_then(|v| v.last_value.as_ref()),
        Some(Value::Family(_))
    ));
}

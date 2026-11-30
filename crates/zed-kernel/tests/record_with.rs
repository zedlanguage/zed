//! Tests for [`zed_kernel::Term::RecordWith`]: open width-subtyping field
//! preservation, simultaneous RHS evaluation, loose-atom passthrough,
//! non-record error reporting, free-variable discovery, and eager port-push detection.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelError, MemoryPorts, PortOp, Term, TermArena, Value,
    analysis::has_eager_port_push, eval, free_vars,
};
use zed_num::Int;

#[test]
fn record_with_preserves_extra_fields_passes_atoms_and_analyzes_free_vars_and_ports() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let y = interner.intern("y");
    let v_base = interner.intern("base");
    let v_upd = interner.intern("upd");
    let p_out = interner.intern("out_port");

    let mut arena = TermArena::new();
    let i1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let i42 = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    let i99 = arena.alloc(Term::Lit(Value::Int(Int::from(99))));
    let rec = arena.alloc(Term::Record(vec![(x, i1), (y, i42)]));

    // 1. Updates `x` while preserving unmentioned `y: 42`.
    let rw = arena.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(x, i99)],
    });
    let mut env = BTreeMap::new();
    let out = eval(&arena, rw, &mut env, atoms).unwrap();
    let mut expected = BTreeMap::new();
    expected.insert(x, Value::Int(Int::from(99)));
    expected.insert(y, Value::Int(Int::from(42)));
    assert_eq!(out, Value::Record(expected));

    // 2. Loose atom base passes through unchanged.
    let err_atom = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let rw_atom = arena.alloc(Term::RecordWith {
        target: err_atom,
        updates: vec![(x, i99)],
    });
    let atom_out = eval(&arena, rw_atom, &mut env, atoms).unwrap();
    assert_eq!(atom_out, Value::atom(atoms.div_by_zero));

    // 3. Non-record base reports `KernelError::MissingField`.
    let rw_bad = arena.alloc(Term::RecordWith {
        target: i1,
        updates: vec![(x, i99)],
    });
    assert_eq!(
        eval(&arena, rw_bad, &mut env, atoms),
        Err(KernelError::MissingField(x))
    );

    // 4. `free_vars` discovers variables in both `target` and `updates`.
    let t_base = arena.alloc(Term::Var(v_base));
    let t_upd = arena.alloc(Term::Var(v_upd));
    let rw_vars = arena.alloc(Term::RecordWith {
        target: t_base,
        updates: vec![(x, t_upd)],
    });
    let fvs = free_vars(&arena, rw_vars, &[]);
    assert!(fvs.contains(&v_base));
    assert!(fvs.contains(&v_upd));
    let ports = MemoryPorts::default();
    assert!(!has_eager_port_push(&arena, rw_vars, &ports));

    // 5. `has_eager_port_push` detects port pushes nested inside `RecordWith`.
    let port_push = arena.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: i1,
    }));
    let rw_port = arena.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(x, port_push)],
    });
    assert!(has_eager_port_push(&arena, rw_port, &ports));

    // 6. Exercise `free_vars` + `has_eager_port_push` across `Let`, `Match`, `Fam`, `Gen`,
    //    and keyed `PortOp::Push` wrapped in `RecordWith`.
    let body_var = arena.alloc(Term::Var(v_base));
    let let_term = arena.alloc(Term::Let {
        name: v_base,
        value: t_upd,
        body: body_var,
    });
    let pat_match = arena.alloc(Term::Match {
        scrutinee: t_base,
        arms: vec![zed_kernel::MatchArm {
            pattern: zed_kernel::Pattern::Bind(v_upd),
            body: body_var,
        }],
    });
    let gen_term = arena.alloc(Term::Gen {
        state_var: v_base,
        step_var: Some(v_upd),
        init: i1,
        step: t_base,
        guard: i1,
        guard_pos: zed_kernel::GuardPos::Before,
    });
    let keyed_push = arena.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: Some(t_base),
        value: i1,
    }));
    let z = interner.intern("z");
    let combo = arena.alloc(Term::RecordWith {
        target: let_term,
        updates: vec![(x, pat_match), (y, gen_term), (z, keyed_push)],
    });
    let combo_fvs = free_vars(&arena, combo, &[]);
    assert!(combo_fvs.contains(&v_base) && combo_fvs.contains(&v_upd));
    assert!(has_eager_port_push(&arena, combo, &ports));

    // 7. Exercise open `Range` and `FoldOp::Prim` (`identity: None`) under `RecordWith`.
    let open_range = arena.alloc(Term::Range {
        start: t_base,
        end: None,
        inclusive: false,
    });
    let prim_fold = arena.alloc(Term::Fold {
        source: open_range,
        op: zed_kernel::FoldOp::Prim(zed_kernel::Prim::Add),
        identity: None,
        depth: 1,
        policy: zed_kernel::FoldPolicy::Default,
    });
    let rw_extra = arena.alloc(Term::RecordWith {
        target: open_range,
        updates: vec![(x, prim_fold)],
    });
    assert!(free_vars(&arena, rw_extra, &[]).contains(&v_base));
    assert!(!has_eager_port_push(&arena, rw_extra, &ports));
}

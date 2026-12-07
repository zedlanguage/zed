//! Regression tests for fail-closed commit-ack verification and `#distinctKeys`
//! pure-region key enforcement & canonical output ordering.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, FixKind, KernelError, MemoryPorts, PortHost, PortOp, Prim,
    PureRegionKind, Term, TermArena, Value, eval_with_ports, eval_with_ports_and_interner,
};
use zed_num::Int;

fn vint(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn fix_commit_ack_mismatch_fails_closed() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("p");
    let f = interner.intern("f");
    let k = interner.intern("k");
    let u = interner.intern("_u");
    let timeout = interner.intern("timeout");

    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: false,
    });
    let init = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let k_ref = arena.alloc(Term::Var(k));
    let push = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: None,
        value: k_ref,
    }));
    let step = arena.alloc(Term::Let {
        name: u,
        value: push,
        body: k_ref,
    });
    let fx = arena.alloc(Term::Fix {
        self_var: f,
        init,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });

    let mut ports = MemoryPorts::new();
    ports.add_output(p, Commutes::All, None);
    ports.enqueue_ack(p, Value::atom(timeout));
    let res = eval_with_ports(
        &arena,
        fx,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(
        res,
        Err(KernelError::PortAckMismatch {
            port: p,
            ack: Value::atom(timeout),
        })
    );

    // Control: without a scripted non-#ok ack, commit succeeds and records 1 entry.
    let mut ok_ports = MemoryPorts::new();
    ok_ports.add_output(p, Commutes::All, None);
    let mut want = BTreeMap::new();
    want.insert(vint(0), vint(0));
    assert_eq!(
        eval_with_ports(
            &arena,
            fx,
            &mut BTreeMap::new(),
            &mut ok_ports,
            atoms,
            EvalConfig::default(),
        ),
        Ok(Value::Family(want))
    );
    assert_eq!(ok_ports.output_entries(p).len(), 1);
}

fn build_fam_push(
    arena: &mut TermArena,
    p: zed_intern::SymId,
    k: zed_intern::SymId,
    u: zed_intern::SymId,
    keyed: bool,
) -> zed_kernel::TermId {
    let zero = arena.alloc(Term::Lit(vint(0)));
    let two = arena.alloc(Term::Lit(vint(2)));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let k_ref = arena.alloc(Term::Var(k));
    let push = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: keyed.then_some(k_ref),
        value: k_ref,
    }));
    let body = arena.alloc(Term::Let {
        name: u,
        value: push,
        body: k_ref,
    });
    arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body,
    })
}

#[test]
fn keyless_distinct_push_in_fam_rejected_and_keyed_allowed() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("p");
    let k = interner.intern("k");
    let u = interner.intern("_u");
    let mut arena = TermArena::new();

    let keyless_fam = build_fam_push(&mut arena, p, k, u, false);
    let mut ports = MemoryPorts::new();
    ports.add_output(p, Commutes::DistinctKeys, None);
    assert_eq!(
        eval_with_ports(
            &arena,
            keyless_fam,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        ),
        Err(KernelError::DisallowedPortInPureRegion {
            port: p,
            commutes: Commutes::DistinctKeys,
            region: PureRegionKind::Fam,
        })
    );

    let keyed_fam = build_fam_push(&mut arena, p, k, u, true);
    let mut ok_ports = MemoryPorts::new();
    ok_ports.add_output(p, Commutes::DistinctKeys, None);
    let want = BTreeMap::from([(vint(0), vint(0)), (vint(1), vint(1))]);
    assert_eq!(
        eval_with_ports(
            &arena,
            keyed_fam,
            &mut BTreeMap::new(),
            &mut ok_ports,
            atoms,
            EvalConfig::default(),
        ),
        Ok(Value::Family(want))
    );
}

#[test]
fn distinct_keys_canonical_values_sorted() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("p");
    let mut ports = MemoryPorts::new();
    ports.add_output(p, Commutes::DistinctKeys, None);
    assert_eq!(
        ports.push(p, Some(vint(2)), vint(20), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(
        ports.push(p, Some(vint(1)), vint(10), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(ports.canonical_values(p), vec![vint(10), vint(20)]);
    assert_eq!(
        ports.canonical_values_with_interner(p, &interner),
        vec![vint(10), vint(20)]
    );

    let missing = interner.intern("missing");
    assert!(ports.canonical_values(missing).is_empty());
    assert!(
        ports
            .canonical_values_with_interner(missing, &interner)
            .is_empty()
    );

    let ordered = interner.intern("ordered");
    let mut def_ports = MemoryPorts::default();
    def_ports.add_output(ordered, Commutes::None, None);
    assert_eq!(
        def_ports.push(ordered, None, vint(9), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(
        def_ports.push(ordered, None, vint(3), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(def_ports.canonical_values(ordered), vec![vint(9), vint(3)]);
}

fn wrap_bounded_fix(
    arena: &mut TermArena,
    f: zed_intern::SymId,
    k: zed_intern::SymId,
    dom: zed_kernel::TermId,
    step: zed_kernel::TermId,
    one: zed_kernel::TermId,
) -> zed_kernel::TermId {
    let init = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fx = arena.alloc(Term::Fix {
        self_var: f,
        init,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fx, one],
    })
}

fn build_bounded_replay_pair(
    interner: &mut Interner,
    atoms: BuiltinAtoms,
    p: zed_intern::SymId,
) -> (TermArena, zed_kernel::TermId, zed_kernel::TermId) {
    let (f, k, ack) = (
        interner.intern("f"),
        interner.intern("k"),
        interner.intern("ack"),
    );
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let two = arena.alloc(Term::Lit(vint(2)));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let f_ref = arena.alloc(Term::Var(f));
    let k_ref = arena.alloc(Term::Var(k));
    let k_eq_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_ref, zero],
    });
    let push_k = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: None,
        value: k_ref,
    }));
    let ack_ref = arena.alloc(Term::Var(ack));
    let ok_lit = arena.alloc(Term::Lit(Value::atom(atoms.ok)));
    let is_ok = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![ack_ref, ok_lit],
    });
    let self_cycle = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_ref, k_ref],
    });
    let dep0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_ref, zero],
    });
    let ok_branch = arena.alloc(Term::If {
        cond: k_eq_0,
        then_br: zero,
        else_br: dep0,
    });
    let cyc_body = arena.alloc(Term::If {
        cond: is_ok,
        then_br: ok_branch,
        else_br: self_cycle,
    });
    let step_cycle = arena.alloc(Term::Let {
        name: ack,
        value: push_k,
        body: cyc_body,
    });
    let step_ok = arena.alloc(Term::Let {
        name: ack,
        value: push_k,
        body: ok_branch,
    });
    let demand_cycle = wrap_bounded_fix(&mut arena, f, k, dom, step_cycle, one);
    let demand_ok = wrap_bounded_fix(&mut arena, f, k, dom, step_ok, one);
    (arena, demand_cycle, demand_ok)
}

#[test]
fn bounded_canonical_replay_with_interner_and_cycle_rollback() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("p");
    let (arena, demand_cycle, demand_ok) = build_bounded_replay_pair(&mut interner, atoms, p);

    let mut ports_cycle = MemoryPorts::new();
    ports_cycle.add_output(p, Commutes::All, Some(1));
    let err = eval_with_ports_and_interner(
        &arena,
        demand_cycle,
        &mut BTreeMap::new(),
        &mut ports_cycle,
        atoms,
        EvalConfig::default(),
        &interner,
    );
    assert_eq!(
        err,
        Err(KernelError::UndefinedCycle {
            keys: vec![vint(1)]
        })
    );
    assert!(ports_cycle.output_entries(p).is_empty());

    let mut ports_ok = MemoryPorts::new();
    ports_ok.add_output(p, Commutes::All, Some(1));
    let res = eval_with_ports_and_interner(
        &arena,
        demand_ok,
        &mut BTreeMap::new(),
        &mut ports_ok,
        atoms,
        EvalConfig::default(),
        &interner,
    );
    assert_eq!(res, Ok(vint(0)));
    assert_eq!(
        ports_ok.canonical_values_with_interner(p, &interner),
        vec![vint(0)]
    );
}

struct MinimalPortHost;

impl PortHost for MinimalPortHost {
    fn commutes(&self, _port: zed_intern::SymId) -> Option<Commutes> {
        Some(Commutes::All)
    }
    fn is_log(&self, _port: zed_intern::SymId) -> bool {
        false
    }
    fn read(&mut self, _port: zed_intern::SymId, _keypath: &[Value]) -> Result<Value, KernelError> {
        Ok(vint(7))
    }
    fn lookup(
        &mut self,
        _port: zed_intern::SymId,
        _key: &Value,
        _keypath: &[Value],
        _atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(vint(9))
    }
    fn push(
        &mut self,
        _port: zed_intern::SymId,
        _key: Option<Value>,
        _value: Value,
        _keypath: &[Value],
        atoms: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(Value::atom(atoms.ok))
    }
    fn begin_tx(&mut self) -> zed_kernel::PortTxMark {
        zed_kernel::PortTxMark(0)
    }
    fn rollback_tx(&mut self, _mark: zed_kernel::PortTxMark) {}
    fn take_tx(&mut self, _mark: zed_kernel::PortTxMark) -> Vec<zed_kernel::BufferedPush> {
        Vec::new()
    }
    fn apply_committed(
        &mut self,
        _pushes: Vec<zed_kernel::BufferedPush>,
        _atoms: BuiltinAtoms,
    ) -> Result<(), KernelError> {
        Ok(())
    }
}

#[test]
fn port_host_defaults_and_nested_tx_commit_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p = interner.intern("p");
    let mut host = MinimalPortHost;
    assert_eq!(host.remaining_capacity(p), None);
    assert_eq!(
        host.read_with_interner(p, &[], Some(&interner)),
        Ok(vint(7))
    );
    assert_eq!(
        host.lookup_with_interner(p, &vint(1), &[], atoms, Some(&interner)),
        Ok(vint(9))
    );

    let mut mp = MemoryPorts::new();
    mp.add_output(p, Commutes::All, Some(2));
    mp.enqueue_ack(p, Value::atom(atoms.ok));
    let m1 = mp.begin_tx();
    assert_eq!(
        mp.apply_committed(
            vec![zed_kernel::BufferedPush {
                port: p,
                keypath: Vec::new(),
                key: None,
                value: vint(42),
            }],
            atoms
        ),
        Ok(())
    );
    let taken = mp.take_tx(m1);
    assert_eq!(mp.apply_committed(taken, atoms), Ok(()));
    assert_eq!(mp.canonical_values(p), vec![vint(42)]);

    // Cover scripted `enqueue_read`, `commit_single` capacity overflow, and unknown port commit.
    let inp = interner.intern("inp");
    mp.enqueue_read(inp, vint(123));
    assert_eq!(mp.read(inp, &[]), Ok(vint(123)));
    let overflow = vec![
        zed_kernel::BufferedPush {
            port: p,
            keypath: Vec::new(),
            key: None,
            value: vint(43),
        },
        zed_kernel::BufferedPush {
            port: p,
            keypath: Vec::new(),
            key: None,
            value: vint(44),
        },
    ];
    assert_eq!(
        mp.apply_committed(overflow, atoms),
        Err(KernelError::PortAckMismatch {
            port: p,
            ack: Value::atom(atoms.full),
        })
    );
    let ghost = interner.intern("ghost");
    assert_eq!(
        mp.apply_committed(
            vec![zed_kernel::BufferedPush {
                port: ghost,
                keypath: Vec::new(),
                key: None,
                value: vint(0),
            }],
            atoms
        ),
        Err(KernelError::UnknownPort(ghost))
    );
}

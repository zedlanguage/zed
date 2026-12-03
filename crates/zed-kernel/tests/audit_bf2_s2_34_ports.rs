//! Non-vacuous `#1077` regression tests for `S2-34`:
//! - Allocation-order-independent `value_digest` / `keypath_digest`
//! - `#interchangeable` `PortOp::Lookup` (lazy `key` and lazy `current_keypath()`)
//! - `#interchangeable` `PortOp::Read` (lazy `current_keypath()`)
//! - `#distinctKeys` / `#keypath` `PortOp::Push` (lazy `key` and lazy `current_keypath()`)

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, EvalSession, FamilyId, KernelError, KeyPath, KeyStep,
    LazyFamilyNode, MemoryPorts, PortOp, Prim, Term, TermArena, Value, try_value_digest,
};
use zed_num::Int;

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn single_family_value(res: Result<Value, KernelError>) -> Option<Value> {
    match res.ok()? {
        Value::Family(ref m) if m.len() == 1 => m.values().next().cloned(),
        _ => None,
    }
}

#[test]
fn s2_34_lazy_digest_and_interchangeable_lookup_key_materialization() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_s = interner.intern("k");
    let p_rng = interner.intern("rng");
    let p_dk = interner.intern("dk_out");

    let mut a = TermArena::new();
    let z0 = a.alloc(Term::Lit(iv(0)));
    let z1 = a.alloc(Term::Lit(iv(1)));
    let z3 = a.alloc(Term::Lit(iv(3)));
    let z10 = a.alloc(Term::Lit(iv(10)));
    let vk = a.alloc(Term::Var(k_s));
    let r03 = a.alloc(Term::Range {
        start: z0,
        end: Some(z3),
        inclusive: false,
    });
    let r_open = a.alloc(Term::Range {
        start: z0,
        end: None,
        inclusive: false,
    });
    let k_mul10 = a.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![vk, z10],
    });
    let k_diff = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_mul10, z1],
    });
    let fam_a_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: k_mul10,
    });
    let fam_dummy_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: vk,
    });
    let fam_b_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: k_mul10,
    });
    let fam_c_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: k_diff,
    });
    let fam_unb_t = a.alloc(Term::Fam {
        domain: r_open,
        key_var: k_s,
        body: vk,
    });

    let expected_concrete = Value::Family(BTreeMap::from([
        (iv(0), iv(0)),
        (iv(1), iv(10)),
        (iv(2), iv(20)),
    ]));
    let conc_a_t = a.alloc(Term::Lit(expected_concrete.clone()));
    let mk_lookup_at0 = |arena: &mut TermArena, key_t| {
        let draw = arena.alloc(Term::Port(PortOp::Lookup {
            port: p_rng,
            key: key_t,
        }));
        let f = arena.alloc(Term::Fam {
            domain: r03,
            key_var: k_s,
            body: draw,
        });
        arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![f, z0],
        })
    };
    let at0_a = mk_lookup_at0(&mut a, fam_a_t);
    let at0_b = mk_lookup_at0(&mut a, fam_b_t);
    let at0_conc = mk_lookup_at0(&mut a, conc_a_t);
    let at0_c = mk_lookup_at0(&mut a, fam_c_t);
    let at0_unb = mk_lookup_at0(&mut a, fam_unb_t);

    let push_a = a.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(fam_a_t),
        value: z0,
    }));
    let push_b = a.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(fam_b_t),
        value: z1,
    }));
    let push_unb = a.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(fam_unb_t),
        value: z0,
    }));

    let mut ports = MemoryPorts::new();
    ports.add_interchangeable(p_rng, 777);
    ports.add_output(p_dk, Commutes::DistinctKeys, None);
    let mut sess = EvalSession::new(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner);

    let lazy_a = sess.eval_raw(fam_a_t).unwrap();
    let _dummy = sess.eval_raw(fam_dummy_t).unwrap();
    let lazy_b = sess.eval_raw(fam_b_t).unwrap();
    let lazy_c = sess.eval_raw(fam_c_t).unwrap();
    let lazy_unb = sess.eval_raw(fam_unb_t).unwrap();
    assert_ne!(lazy_a, lazy_b);

    // Direct hashing never leaks raw FamilyId counters and try_digest rejects unmaterialized Lazy.
    assert_eq!(
        KeyPath::from_value(&Value::Lazy(FamilyId(1))).digest(&interner),
        KeyPath::from_value(&Value::Lazy(FamilyId(999))).digest(&interner)
    );
    assert_eq!(
        try_value_digest(&lazy_a, Some(&interner)),
        Err(KernelError::UnboundedFamily("digest"))
    );
    assert_eq!(
        KeyPath::from_value(&lazy_a).try_digest(&interner),
        Err(KernelError::UnboundedFamily("digest"))
    );

    // Session-level value_digest & keypath_digest materialize finite Lazy -> concrete parity & distinctness.
    let d_a = sess.value_digest(lazy_a.clone()).unwrap();
    let d_b = sess.value_digest(lazy_b.clone()).unwrap();
    let d_c = sess.value_digest(lazy_c).unwrap();
    assert_eq!(d_a, d_b);
    assert_eq!(
        d_a,
        try_value_digest(&expected_concrete, Some(&interner)).unwrap()
    );
    assert_ne!(d_a, d_c);
    assert_eq!(
        sess.keypath_digest(
            &KeyPath::from_steps(vec![KeyStep::Key(lazy_a.clone())]),
            &interner
        )
        .unwrap(),
        sess.keypath_digest(&KeyPath::from_steps(vec![KeyStep::Key(lazy_b)]), &interner)
            .unwrap()
    );
    assert_eq!(
        sess.keypath_digest(
            &KeyPath::from_steps(vec![KeyStep::Rank(0), KeyStep::Key(lazy_a)]),
            &interner
        )
        .unwrap(),
        KeyPath::from_steps(vec![
            KeyStep::Rank(0),
            KeyStep::Key(expected_concrete.clone()),
        ])
        .try_digest(&interner)
        .unwrap()
    );
    assert_eq!(
        sess.keypath_digest(&KeyPath::from_steps(vec![KeyStep::Rank(0)]), &interner)
            .unwrap(),
        KeyPath::from_steps(vec![KeyStep::Rank(0)])
            .try_digest(&interner)
            .unwrap()
    );
    assert_eq!(
        sess.value_digest(lazy_unb.clone()),
        Err(KernelError::UnboundedFamily("materialize"))
    );
    assert_eq!(
        sess.keypath_digest(&KeyPath::from_value(&lazy_unb), &interner),
        Err(KernelError::UnboundedFamily("materialize"))
    );

    // `#interchangeable` PortOp::Lookup with lazy key:
    // allocation-invariant, exact concrete parity, distinct on distinct finite lazy, rejects unbounded.
    let v_draw_a = sess.eval(at0_a).unwrap();
    let _dummy2 = sess.eval_raw(fam_dummy_t).unwrap();
    let v_draw_b = sess.eval(at0_b).unwrap();
    let v_draw_conc = sess.eval(at0_conc).unwrap();
    let v_draw_c = sess.eval(at0_c).unwrap();
    assert!(matches!(v_draw_a, Value::Int(_)));
    assert_eq!(v_draw_a, v_draw_b);
    assert_eq!(v_draw_a, v_draw_conc);
    assert_ne!(v_draw_a, v_draw_c);
    assert_eq!(
        sess.eval(at0_unb),
        Err(KernelError::UnboundedFamily("materialize"))
    );

    // `#distinctKeys` PortOp::Push materializes lazy keys so equal lazy keys collide and unbounded is rejected.
    assert_eq!(sess.eval(push_a), Ok(Value::atom(atoms.ok)));
    assert_eq!(
        sess.eval(push_b),
        Err(KernelError::DistinctKeysCollision {
            port: p_dk,
            key: expected_concrete,
        })
    );
    assert_eq!(
        sess.eval(push_unb),
        Err(KernelError::UnboundedFamily("materialize"))
    );
}

#[test]
fn s2_34_interchangeable_read_lookup_and_push_materialize_lazy_keypath() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_s = interner.intern("k");
    let p_rng = interner.intern("rng");
    let p_kp = interner.intern("kp_out");
    let dom_sym = interner.intern("lazy_key_dom");

    let mut a = TermArena::new();
    let z0 = a.alloc(Term::Lit(iv(0)));
    let z1 = a.alloc(Term::Lit(iv(1)));
    let z3 = a.alloc(Term::Lit(iv(3)));
    let z10 = a.alloc(Term::Lit(iv(10)));
    let r03 = a.alloc(Term::Range {
        start: z0,
        end: Some(z3),
        inclusive: false,
    });
    let r_open = a.alloc(Term::Range {
        start: z0,
        end: None,
        inclusive: false,
    });
    let vk = a.alloc(Term::Var(k_s));
    let km = a.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![vk, z10],
    });
    let kd = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![km, z1],
    });
    let fam_a_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: km,
    });
    let fam_c_t = a.alloc(Term::Fam {
        domain: r03,
        key_var: k_s,
        body: kd,
    });
    let fam_unb_t = a.alloc(Term::Fam {
        domain: r_open,
        key_var: k_s,
        body: vk,
    });
    let dom_v = a.alloc(Term::Var(dom_sym));
    let read_rng = a.alloc(Term::Port(PortOp::Read { port: p_rng }));
    let lookup_rng = a.alloc(Term::Port(PortOp::Lookup {
        port: p_rng,
        key: z0,
    }));
    let push_kp = a.alloc(Term::Port(PortOp::Push {
        port: p_kp,
        key: None,
        value: z1,
    }));
    let fam_read = a.alloc(Term::Fam {
        domain: dom_v,
        key_var: k_s,
        body: read_rng,
    });
    let fam_lookup = a.alloc(Term::Fam {
        domain: dom_v,
        key_var: k_s,
        body: lookup_rng,
    });
    let fam_push = a.alloc(Term::Fam {
        domain: dom_v,
        key_var: k_s,
        body: push_kp,
    });

    let mut ports = MemoryPorts::new();
    ports.add_interchangeable(p_rng, 555);
    ports.add_output(p_kp, Commutes::Keypath, None);
    let mut sess = EvalSession::new(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner);
    let lazy_a = sess.eval_raw(fam_a_t).unwrap();
    let _dummy = sess.eval_raw(fam_c_t).unwrap();
    let lazy_b = sess.eval_raw(fam_a_t).unwrap();
    let lazy_c = sess.eval_raw(fam_c_t).unwrap();
    let lazy_unb = sess.eval_raw(fam_unb_t).unwrap();
    assert_ne!(lazy_a, lazy_b);
    let concrete_a = Value::Family(BTreeMap::from([
        (iv(0), iv(0)),
        (iv(1), iv(10)),
        (iv(2), iv(20)),
    ]));

    let (_, mut families) = sess.into_parts();
    let mut run_kp = |term, key_val: Value| -> Result<Value, KernelError> {
        let dom_fid = families.alloc(LazyFamilyNode::Concrete {
            entries: BTreeMap::from([(key_val, iv(0))]),
            is_interval: false,
        });
        let env = BTreeMap::from([(dom_sym, Value::Lazy(dom_fid))]);
        let fams = std::mem::take(&mut families);
        let mut s = EvalSession::new(&a, env, &mut ports, atoms, EvalConfig::default())
            .with_interner(&interner)
            .with_families(fams);
        let res = s.eval(term);
        families = s.into_parts().1;
        res
    };

    // Both PortOp::Read and PortOp::Lookup over lazy current_keypath():
    // allocation-invariant, exact concrete parity, distinct draws for distinct finite lazy keys, rejects unbounded.
    for term in [fam_read, fam_lookup] {
        let da = single_family_value(run_kp(term, lazy_a.clone())).unwrap();
        let db = single_family_value(run_kp(term, lazy_b.clone())).unwrap();
        let dconc = single_family_value(run_kp(term, concrete_a.clone())).unwrap();
        let dc = single_family_value(run_kp(term, lazy_c.clone())).unwrap();
        assert!(matches!(da, Value::Int(_)));
        assert_eq!(da, db);
        assert_eq!(da, dconc);
        assert_ne!(da, dc);
        assert_eq!(
            run_kp(term, lazy_unb.clone()),
            Err(KernelError::UnboundedFamily("materialize"))
        );
    }

    // `#keypath` PortOp::Push inside Fam over lazy key records materialized concrete keypath and rejects unbounded.
    let push_ok = single_family_value(run_kp(fam_push, lazy_a)).unwrap();
    assert_eq!(push_ok, Value::atom(atoms.ok));
    assert_eq!(
        run_kp(fam_push, lazy_unb),
        Err(KernelError::UnboundedFamily("materialize"))
    );
    drop(run_kp);
    let entries = ports.output_entries(p_kp);
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].keypath, vec![concrete_a]);
}

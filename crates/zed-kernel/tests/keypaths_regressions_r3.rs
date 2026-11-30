//! Regression tests for Round 1 verifier findings in `zed-kernel` keypaths & lineage:
//! - Bijective swap `reindex(k -> 1 - k)` preserves non-empty pre-swap `trace_back`
//! - Schedule-identical & deduplicated `failures()` across `Pull`/`Rounds`/`Chaotic`
//! - Multi-stage `fam -> discard` failure deduplication
//! - Definedness `fix` with port pushes under provenance tracking.

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, FixKind, FixSchedule, KeyPath, MemoryPorts,
    OriginKind, PortOp, Prim, ReindexWitness, Term, TermArena, Value, eval_with_provenance,
    term_node_digest,
};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn bijective_swap_reindex_preserves_preswap_traceback() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let ten = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let k_var = arena.alloc(Term::Var(k));

    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let fam_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, ten],
    });
    let fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: fam_body,
    });
    let swap_key = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![one, k_var],
    });
    let swapped = arena.alloc(Term::Reindex {
        source: fam,
        key_var: k,
        val_var: None,
        new_key: swap_key,
        new_val: None,
        witness: ReindexWitness::Residue,
    });

    let seed = KeyPath::root().digest(&interner);
    let mut ports = MemoryPorts::new();
    let (val, lineage) = eval_with_provenance(
        &arena,
        swapped,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        term_node_digest(&arena, swapped, seed),
    )?;
    let expected = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), Value::Int(Int::from(11))),
        (Value::Int(Int::from(1)), Value::Int(Int::from(10))),
    ]));
    assert_eq!(val, expected);

    let k0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    let k1 = KeyPath::from_value(&Value::Int(Int::from(1)));
    // `[0]` came from pre-swap `[1]`, and `[1]` came from pre-swap `[0]`.
    assert_eq!(lineage.trace_back(&k0), vec![k1.clone()]);
    assert_eq!(lineage.trace_back(&k1), vec![k0]);
    Ok(())
}

#[test]
fn multi_failure_fix_schedule_equivalence_and_discard_dedup() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let dp = interner.intern("dp");
    let i = interner.intern("i");
    let p_all = interner.intern("out");
    let mut arena = TermArena::new();

    // Definedness fix over 0..5 where odd keys divide by 0 (#divByZero) and even keys push to port `out`.
    let seed_t = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(10)),
    )]))));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let five = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let dp_var = arena.alloc(Term::Var(dp));
    let i_var = arena.alloc(Term::Var(i));
    let rem = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![i_var, two],
    });
    let is_odd = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![rem, one],
    });
    let div_zero = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![i_var, zero],
    });
    let prev_even = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![i_var, two],
    });
    let prev_val = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dp_var, prev_even],
    });
    let next_even = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![prev_val, i_var],
    });
    let push_even = arena.alloc(Term::Port(PortOp::Push {
        port: p_all,
        key: None,
        value: next_even,
    }));
    let even_branch = arena.alloc(Term::Let {
        name: interner.intern("_p"),
        value: push_even,
        body: next_even,
    });
    let step = arena.alloc(Term::If {
        cond: is_odd,
        then_br: div_zero,
        else_br: even_branch,
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: dp,
        init: seed_t,
        step,
        kind: FixKind::Definedness {
            key_var: i,
            domain: Some(dom),
        },
    });

    let root_seed = KeyPath::root().digest(&interner);
    let fix_addr = term_node_digest(&arena, fix_t, root_seed);
    let mut fail_snapshots = Vec::new();
    let mut port_snapshots = Vec::new();
    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 99 },
    ] {
        let mut ports = MemoryPorts::new();
        ports.add_output(p_all, Commutes::All, None);
        let (_val, lineage) = eval_with_provenance(
            &arena,
            fix_t,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
            fix_addr,
        )?;
        fail_snapshots.push(lineage.failures());
        port_snapshots.push(ports.output_entries(p_all).to_vec());
    }
    let expected_failures = vec![
        (
            KeyPath::from_value(&Value::Int(Int::from(1))),
            atoms.div_by_zero,
        ),
        (
            KeyPath::from_value(&Value::Int(Int::from(3))),
            atoms.div_by_zero,
        ),
    ];
    assert_eq!(fail_snapshots[0], expected_failures);
    assert_eq!(fail_snapshots[0], fail_snapshots[1]);
    assert_eq!(fail_snapshots[0], fail_snapshots[2]);
    assert_eq!(port_snapshots[0], port_snapshots[1]);
    assert_eq!(port_snapshots[0], port_snapshots[2]);

    // Multi-stage `fam -> discard` deduplicates the failure at key [0].
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut d_arena = TermArena::new();
    let dz = d_arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let d3 = d_arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let d10 = d_arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let kv = d_arena.alloc(Term::Var(k));
    let d_dom = d_arena.alloc(Term::Range {
        start: dz,
        end: Some(d3),
        inclusive: false,
    });
    let d_body = d_arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![d10, kv],
    });
    let d_fam = d_arena.alloc(Term::Fam {
        domain: d_dom,
        key_var: k,
        body: d_body,
    });
    let keep_true = d_arena.alloc(Term::Lit(Value::Bool(true)));
    let d_disc = d_arena.alloc(Term::Discard {
        source: d_fam,
        key_var: k,
        val_var: v,
        pred: keep_true,
        mode: DiscardMode::Shallow,
    });
    let mut ports2 = MemoryPorts::new();
    let (_dv, d_lin) = eval_with_provenance(
        &d_arena,
        d_disc,
        &mut BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
        term_node_digest(&d_arena, d_disc, root_seed),
    )?;
    assert_eq!(
        d_lin.failures(),
        vec![(
            KeyPath::from_value(&Value::Int(Int::from(0))),
            atoms.div_by_zero
        )]
    );
    assert_eq!(
        d_lin
            .get(&KeyPath::from_value(&Value::Int(Int::from(0))))
            .ok_or("entry 0")?
            .origin
            .kind(),
        OriginKind::FailureAtom
    );
    Ok(())
}

#[test]
fn eval_provenance_fix_schedule_determinism_and_failure_forensics() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let dp = interner.intern("dp");
    let i = interner.intern("i");
    let mut arena = TermArena::new();

    let mut seed_map = BTreeMap::new();
    seed_map.insert(Value::Int(Int::from(0)), Value::Int(Int::from(0)));
    let seed_t = arena.alloc(Term::Lit(Value::Family(seed_map)));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let six = arena.alloc(Term::Lit(Value::Int(Int::from(6))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(six),
        inclusive: false,
    });
    let dp_var = arena.alloc(Term::Var(dp));
    let i_var = arena.alloc(Term::Var(i));
    let prev_i = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![i_var, one],
    });
    let prev_val = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dp_var, prev_i],
    });
    let step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![prev_val, i_var],
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: dp,
        init: seed_t,
        step,
        kind: FixKind::Definedness {
            key_var: i,
            domain: Some(dom),
        },
    });
    let root_seed = KeyPath::root().digest(&interner);
    let fix_addr = term_node_digest(&arena, fix_t, root_seed);

    let mut snapshots = Vec::new();
    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 77 },
    ] {
        let mut ports = MemoryPorts::new();
        let (val, lineage) = eval_with_provenance(
            &arena,
            fix_t,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
            fix_addr,
        )?;
        let summary: Vec<(KeyPath, Vec<KeyPath>, String)> = lineage
            .iter()
            .map(|(_, e)| {
                (
                    e.target.clone(),
                    e.sources.clone(),
                    e.origin.show(&interner),
                )
            })
            .collect();
        snapshots.push((val, summary));
    }
    assert_eq!(snapshots[0], snapshots[1]);
    assert_eq!(snapshots[0], snapshots[2]);
    assert!(
        snapshots[0]
            .1
            .iter()
            .any(|(kp, _, _)| *kp == KeyPath::from_value(&Value::Int(Int::from(5))))
    );

    // Failure forensics: 10 / k produces #divByZero specifically at keypath [0] with span.
    let k = interner.intern("k");
    let mut f_arena = TermArena::new();
    let sp_div = Span::new(FileId(3), BytePos(100), BytePos(112));
    let f_zero = f_arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let f_three = f_arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let f_ten = f_arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let k_var = f_arena.alloc(Term::Var(k));
    let f_dom = f_arena.alloc(Term::Range {
        start: f_zero,
        end: Some(f_three),
        inclusive: false,
    });
    let body = f_arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Div,
            args: vec![f_ten, k_var],
        },
        sp_div,
    );
    let fam = f_arena.alloc(Term::Fam {
        domain: f_dom,
        key_var: k,
        body,
    });
    let fam_addr = term_node_digest(&f_arena, fam, root_seed);
    let mut ports_f = MemoryPorts::new();
    let (_val, f_lineage) = eval_with_provenance(
        &f_arena,
        fam,
        &mut BTreeMap::new(),
        &mut ports_f,
        atoms,
        EvalConfig::default(),
        fam_addr,
    )?;
    let failures = f_lineage.failures();
    assert_eq!(failures.len(), 1);
    let (fail_kp, fail_atom) = &failures[0];
    assert_eq!(*fail_kp, KeyPath::from_value(&Value::Int(Int::from(0))));
    assert_eq!(*fail_atom, atoms.div_by_zero);
    let fail_entry = f_lineage.get(fail_kp).ok_or("failure entry")?;
    assert_eq!(fail_entry.origin.kind(), OriginKind::FailureAtom);
    assert_eq!(fail_entry.origin.span(), sp_div);
    Ok(())
}

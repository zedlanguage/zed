//! R3-02a end-to-end evaluator provenance, schedule determinism, and failure forensic tests.

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};

use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FoldOp, FoldPolicy, GuardPos, KeyPath,
    KeyStep, MemoryPorts, OriginKind, Prim, ReindexWitness, Term, TermArena, Value, eval,
    eval_with_provenance, term_node_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn eval_provenance_fam_reindex_discard_fold_and_zero_overhead_parity() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let sp = |a, b| Span::new(FileId(1), BytePos(a), BytePos(b));
    let zero = arena.alloc_spanned(Term::Lit(Value::Int(Int::from(0))), sp(0, 1));
    let two = arena.alloc_spanned(Term::Lit(Value::Int(Int::from(2))), sp(2, 3));
    let five = arena.alloc_spanned(Term::Lit(Value::Int(Int::from(5))), sp(4, 5));
    let ten = arena.alloc_spanned(Term::Lit(Value::Int(Int::from(10))), sp(6, 8));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));

    let dom = arena.alloc_spanned(
        Term::Range {
            start: zero,
            end: Some(five),
            inclusive: false,
        },
        sp(10, 15),
    );
    let fam_body = arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Mul,
            args: vec![k_var, two],
        },
        sp(16, 22),
    );
    let fam = arena.alloc_spanned(
        Term::Fam {
            domain: dom,
            key_var: k,
            body: fam_body,
        },
        sp(10, 23),
    );
    let shifted_key = arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Add,
            args: vec![k_var, ten],
        },
        sp(25, 32),
    );
    let reindexed = arena.alloc_spanned(
        Term::Reindex {
            source: fam,
            key_var: k,
            val_var: Some(v),
            new_key: shifted_key,
            new_val: None,
            witness: ReindexWitness::Residue,
        },
        sp(24, 35),
    );
    let keep_pred = arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Ge,
            args: vec![v_var, two],
        },
        sp(36, 44),
    );
    let kept = arena.alloc_spanned(
        Term::Discard {
            source: reindexed,
            key_var: k,
            val_var: v,
            pred: keep_pred,
            mode: DiscardMode::Shallow,
        },
        sp(36, 45),
    );
    let folded = arena.alloc_spanned(
        Term::Fold {
            source: kept,
            op: FoldOp::Prim(Prim::Add),
            identity: Some(zero),
            depth: 1,
            policy: FoldPolicy::Default,
        },
        sp(46, 60),
    );

    let mut env_plain = BTreeMap::new();
    let plain_val = eval(&arena, folded, &mut env_plain, atoms)?;
    assert_eq!(plain_val, Value::Int(Int::from(2 + 4 + 6 + 8)));

    let root_seed = KeyPath::root().digest(&interner);
    let root_addr = term_node_digest(&arena, folded, root_seed);
    let mut env_prov = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let (prov_val, lineage) = eval_with_provenance(
        &arena,
        folded,
        &mut env_prov,
        &mut ports,
        atoms,
        EvalConfig::default(),
        root_addr,
    )?;
    assert_eq!(prov_val, plain_val);
    assert!(!lineage.is_empty());
    assert!(lineage.failures().is_empty());

    let k12 = KeyPath::from_value(&Value::Int(Int::from(12)));
    let k2 = KeyPath::from_value(&Value::Int(Int::from(2)));
    let entry_12 = lineage.get(&k12).ok_or("key 12 recorded")?;
    assert_eq!(entry_12.origin.keypath(), &k12);
    assert!(entry_12.origin.source_keypath().is_some());
    assert!(lineage.fact_addr_of(&k12).is_some());
    assert!(lineage.origin_of(&k12).is_some());
    let origin_text = entry_12.origin.show(&interner);
    assert!(origin_text.contains('@'));
    assert!(origin_text.contains("<-"));

    assert!(lineage.downstream_of(&k2).contains(&k12));
    let roots = lineage.trace_back(&k12);
    assert_eq!(roots, vec![k2]);

    // Top-level fold preserves its FoldResult entry and fan-in lineage at KeyPath::root().
    let root_entry = lineage.get(&KeyPath::root()).ok_or("root fold entry")?;
    assert_eq!(root_entry.origin.kind(), OriginKind::FoldResult);
    assert_eq!(
        lineage.trace_back(&KeyPath::root()),
        vec![
            KeyPath::from_value(&Value::Int(Int::from(1))),
            KeyPath::from_value(&Value::Int(Int::from(2))),
            KeyPath::from_value(&Value::Int(Int::from(3))),
            KeyPath::from_value(&Value::Int(Int::from(4))),
        ]
    );

    let mut ports2 = MemoryPorts::new();
    let mut plain_sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
    );
    assert!(plain_sess.take_lineage().is_none());
    Ok(())
}

#[test]
fn eval_provenance_nested_fold_gen_and_topdown_discard() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let s = interner.intern("s");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let four = arena.alloc(Term::Lit(Value::Int(Int::from(4))));
    let s_var = arena.alloc(Term::Var(s));
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![s_var, four],
    });
    let next_s = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![s_var, one],
    });
    let gen_term = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: next_s,
        guard,
        guard_pos: GuardPos::Before,
    });
    let seed = KeyPath::root().digest(&interner);
    let gen_addr = term_node_digest(&arena, gen_term, seed);
    let mut ports = MemoryPorts::new();
    let (gen_val, gen_lineage) = eval_with_provenance(
        &arena,
        gen_term,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        gen_addr,
    )?;
    // Sentinel frame -1 plus frames 0..3 -> 5 entries total.
    assert!(matches!(gen_val, Value::Family(ref m) if m.len() == 5));
    let g2 = KeyPath::from_steps(vec![KeyStep::Gen(2)]);
    let g_init = KeyPath::from_steps(vec![KeyStep::Gen(-1)]);
    let g2_entry = gen_lineage.get(&g2).ok_or("gen step 2 recorded")?;
    assert_eq!(g2_entry.origin.kind(), OriginKind::GenFrame);
    assert_eq!(g2_entry.origin.kind().label(), "gen");
    assert_eq!(gen_lineage.trace_back(&g2), vec![g_init.clone()]);
    assert_eq!(
        gen_lineage.get(&g_init).ok_or("sentinel")?.origin.kind(),
        OriginKind::GenFrame
    );

    // 1b. Gen with After guard (`until s >= 3`) records both continuing and terminal frames.
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let until_guard = arena.alloc(Term::Prim {
        prim: Prim::Ge,
        args: vec![s_var, three],
    });
    let gen_after = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: next_s,
        guard: until_guard,
        guard_pos: GuardPos::After,
    });
    let mut ports_after = MemoryPorts::new();
    let (ga_val, ga_lin) = eval_with_provenance(
        &arena,
        gen_after,
        &mut BTreeMap::new(),
        &mut ports_after,
        atoms,
        EvalConfig::default(),
        term_node_digest(&arena, gen_after, seed),
    )?;
    assert!(matches!(ga_val, Value::Family(ref m) if m.len() == 4));
    assert!(
        ga_lin
            .get(&KeyPath::from_steps(vec![KeyStep::Gen(0)]))
            .is_some()
    );
    assert!(
        ga_lin
            .get(&KeyPath::from_steps(vec![KeyStep::Gen(2)]))
            .is_some()
    );

    // 1c. Demand-driven At lookup through Identity-Map and Shallow Discard (kept + dropped).
    let dom3 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let k_var_d = arena.alloc(Term::Var(k));
    let v_var_d = arena.alloc(Term::Var(v));
    let fam3 = arena.alloc(Term::Fam {
        domain: dom3,
        key_var: k,
        body: k_var_d,
    });
    let add_one = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_var_d, one],
    });
    let mapped3 = arena.alloc(Term::Reindex {
        source: fam3,
        key_var: k,
        val_var: Some(v),
        new_key: k_var_d,
        new_val: Some(add_one),
        witness: ReindexWitness::Identity,
    });
    let keep_gt1 = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![v_var_d, one],
    });
    let disc3 = arena.alloc(Term::Discard {
        source: mapped3,
        key_var: k,
        val_var: v,
        pred: keep_gt1,
        mode: DiscardMode::Shallow,
    });
    let two_lit = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let at_kept = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![disc3, two_lit],
    });
    let at_drop = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![disc3, zero],
    });
    let pair_at = arena.alloc(Term::Tuple(vec![at_kept, at_drop]));
    let mut ports_at = MemoryPorts::new();
    let (at_val, at_lin) = eval_with_provenance(
        &arena,
        pair_at,
        &mut BTreeMap::new(),
        &mut ports_at,
        atoms,
        EvalConfig::default(),
        term_node_digest(&arena, pair_at, seed),
    )?;
    assert_eq!(
        at_val,
        Value::Tuple(vec![Value::Int(Int::from(3)), Value::atom(atoms.not_found)])
    );
    let kept_kp = KeyPath::from_value(&Value::Int(Int::from(2)));
    assert_eq!(
        at_lin.get(&kept_kp).ok_or("kept entry")?.origin.kind(),
        OriginKind::DiscardEntry
    );

    let mut inner0 = BTreeMap::new();
    inner0.insert(Value::Int(Int::from(0)), Value::Int(Int::from(10)));
    inner0.insert(Value::Int(Int::from(1)), Value::Int(Int::from(20)));
    let mut inner1 = BTreeMap::new();
    inner1.insert(Value::Int(Int::from(0)), Value::Int(Int::from(30)));
    inner1.insert(Value::Int(Int::from(1)), Value::Int(Int::from(999)));
    let mut outer = BTreeMap::new();
    outer.insert(Value::Int(Int::from(0)), Value::Family(inner0));
    outer.insert(Value::Int(Int::from(1)), Value::Family(inner1));
    let nested_lit = arena.alloc(Term::Lit(Value::Family(outer)));

    let k_var = arena.alloc(Term::Var(k));
    let drop_kp = arena.alloc(Term::Lit(Value::KeyPath(vec![
        Value::Int(Int::from(1)),
        Value::Int(Int::from(1)),
    ])));
    let td_pred = arena.alloc(Term::Prim {
        prim: Prim::Ne,
        args: vec![k_var, drop_kp],
    });
    let td = arena.alloc(Term::Discard {
        source: nested_lit,
        key_var: k,
        val_var: v,
        pred: td_pred,
        mode: DiscardMode::TopDown,
    });
    let nested_fold = arena.alloc(Term::Fold {
        source: td,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 2,
        policy: FoldPolicy::Default,
    });
    let nf_addr = term_node_digest(&arena, nested_fold, seed);
    let mut ports2 = MemoryPorts::new();
    let (nf_val, nf_lineage) = eval_with_provenance(
        &arena,
        nested_fold,
        &mut BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
        nf_addr,
    )?;
    let expected = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), Value::Int(Int::from(30))),
        (Value::Int(Int::from(1)), Value::Int(Int::from(30))),
    ]));
    assert_eq!(nf_val, expected);
    let p0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    let f0 = nf_lineage.get(&p0).ok_or("inner fold at key 0")?;
    assert_eq!(f0.origin.kind(), OriginKind::FoldResult);
    assert_eq!(f0.sources.len(), 2);
    Ok(())
}

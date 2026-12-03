//! Strict `O(n log n)` 1x-vs-8x scaling and zero-overhead tests for `zed-kernel` keypaths.

use std::collections::BTreeMap;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FactAddr, FoldOp, FoldPolicy, KeyPath,
    KeyStep, LineageEntry, LineageMap, MemoryPorts, Origin, OriginKind, Prim, ReindexWitness, Term,
    TermArena, TermId, Value, eval, eval_with_provenance, term_node_digest,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct ProvFixture {
    n: usize,
    arena: TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    interner: Interner,
    root_addr: zed_hash::Digest,
    expected: Value,
}

fn build_provenance_pipeline(n: usize) -> ProvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let offset = arena.alloc(Term::Lit(Value::Int(Int::from(100_000))));
    let end = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));

    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(end),
        inclusive: false,
    });
    let val_expr = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![k_var, two],
    });
    let fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: val_expr,
    });
    let shifted_key = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, offset],
    });
    let reindexed = arena.alloc(Term::Reindex {
        source: fam,
        key_var: k,
        val_var: Some(v),
        new_key: shifted_key,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let rem = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_var, two],
    });
    let is_even = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![rem, zero],
    });
    let filtered = arena.alloc(Term::Discard {
        source: reindexed,
        key_var: k,
        val_var: v,
        pred: is_even,
        mode: DiscardMode::Shallow,
    });
    let root = arena.alloc(Term::Fold {
        source: filtered,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });

    let root_seed = KeyPath::root().digest(&interner);
    let root_addr = term_node_digest(&arena, root, root_seed);
    let n_i64 = n as i64;
    let expected = Value::Int(Int::from(n_i64 * (n_i64 - 1)));
    ProvFixture {
        n,
        arena,
        root,
        atoms,
        interner,
        root_addr,
        expected,
    }
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{}) (preferred <= {:.1}x)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        PREFERRED_RATIO
    );
    assert_eq!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(rep.assert_bytes(BytesExpectation::MustAllocate), Ok(()));
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred {:.1}x: work={:.2}x bytes={:?}",
        rep.name, PREFERRED_RATIO, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

#[test]
fn keypaths_scaling_1x_vs_8x_suite() -> TestRes {
    let rep_eval = check_scaling(
        "kernel_keypath_eval_provenance_pipeline",
        500,
        3,
        build_provenance_pipeline,
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::with_provenance(
                &fx.arena,
                BTreeMap::new(),
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
                fx.root_addr,
            );
            assert!(sess.is_provenance_enabled());
            let val = sess.eval(fx.root).unwrap();
            assert_eq!(val, fx.expected);
            let recorded = sess.provenance_events_recorded();
            assert!(
                recorded > fx.n * 3,
                "expected Fam + Reindex + Discard + Fold provenance entries, got {recorded}"
            );
            let lineage = sess.take_lineage().unwrap();
            let fold_entry = lineage.get(&KeyPath::root()).unwrap();
            assert_eq!(fold_entry.origin.kind(), OriginKind::FoldResult);
            assert_eq!(fold_entry.sources.len(), fx.n);
            let parts = sess.into_parts();
            black_box((val, lineage, parts, ports))
        },
    )?;
    assert_scaling(&rep_eval);

    let rep_map = check_scaling(
        "kernel_keypath_hash_shard_and_lineage",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let f_col = interner.intern("col");
            (n, interner, f_col)
        },
        |&(n, ref interner, f_col)| {
            let mut lm = LineageMap::new();
            let base_seed = KeyPath::root().digest(interner);
            let mut shard_acc = 0u64;
            let mut prev_kp: Option<KeyPath> = None;
            let mut root_kp: Option<KeyPath> = None;
            for i in 0..n {
                let kp = KeyPath::from_steps(vec![
                    KeyStep::Rank((i / 8) as u64),
                    KeyStep::Field(f_col),
                    KeyStep::SeqKey(i as u64),
                ]);
                let d = kp.digest(interner);
                shard_acc = shard_acc.wrapping_add(kp.shard_for_prefix(2, 64, interner));
                let seed = kp.derive_prng_seed(base_seed, interner);
                shard_acc = shard_acc.wrapping_add(u64::from(seed.as_bytes()[0]));
                let parent_src: Vec<KeyPath> = prev_kp.into_iter().collect();
                if i == 0 {
                    root_kp = Some(kp.clone());
                }
                let origin = Origin::new(
                    FactAddr::new(d, kp.clone()),
                    Span::synthetic(),
                    parent_src.first().cloned(),
                    OriginKind::MapEntry,
                );
                prev_kp = Some(kp.clone());
                lm.record(LineageEntry {
                    target: kp,
                    sources: parent_src,
                    origin,
                    failure_atom: None,
                });
            }
            assert!(prev_kp.is_some() && root_kp.is_some());
            let chain = if let (Some(tail), Some(root)) = (prev_kp, root_kp) {
                let c = lm.trace_back(&tail);
                assert_eq!(c, vec![root]);
                c
            } else {
                Vec::new()
            };
            black_box((shard_acc, lm, chain))
        },
    )?;
    assert_scaling(&rep_map);

    // S2-25: Measure provenance-OFF scaling AND verify provenance-ON vs OFF output parity + bounded overhead.
    let rep_plain = check_scaling(
        "kernel_keypath_eval_no_provenance",
        500,
        3,
        build_provenance_pipeline,
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                BTreeMap::new(),
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            assert!(!sess.is_provenance_enabled());
            let val = sess.eval(fx.root).unwrap();
            assert_eq!(val, fx.expected);
            assert_eq!(sess.provenance_events_recorded(), 0);
            assert!(sess.take_lineage().is_none());
            let parts = sess.into_parts();
            black_box((val, parts, ports))
        },
    )?;
    assert_scaling(&rep_plain);

    // Quadratic negative control proving the scaling harness catches O(n^2) regressions.
    let neg = check_scaling(
        "kernel_keypaths_quadratic_neg_ctrl",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));

    assert!(
        rep_plain.work_large < rep_eval.work_large && rep_plain.bytes_large < rep_eval.bytes_large,
        "provenance-OFF must do strictly less work & bytes than provenance-ON: off=({}, {}), on=({}, {})",
        rep_plain.work_large,
        rep_plain.bytes_large,
        rep_eval.work_large,
        rep_eval.bytes_large
    );
    assert!(
        rep_eval.work_large <= rep_plain.work_large * 8,
        "provenance-ON work overhead must remain bounded: off={}, on={}",
        rep_plain.work_large,
        rep_eval.work_large
    );

    let fx = build_provenance_pipeline(500);
    let mut ports_on = MemoryPorts::new();
    let root_seed = KeyPath::root().digest(&fx.interner);
    let root_addr = term_node_digest(&fx.arena, fx.root, root_seed);
    let (prov_val, lineage) = eval_with_provenance(
        &fx.arena,
        fx.root,
        &mut BTreeMap::new(),
        &mut ports_on,
        fx.atoms,
        EvalConfig::default(),
        root_addr,
    )?;
    assert!(!lineage.is_empty());

    let mut ports_off = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &fx.arena,
        BTreeMap::new(),
        &mut ports_off,
        fx.atoms,
        EvalConfig::default(),
    );
    let plain_val = sess.eval(fx.root)?;
    assert!(sess.take_lineage().is_none());

    let mut env2 = BTreeMap::new();
    let plain_val2 = eval(&fx.arena, fx.root, &mut env2, fx.atoms)?;
    assert_eq!(prov_val, plain_val);
    assert_eq!(plain_val, plain_val2);
    Ok(())
}

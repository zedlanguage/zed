//! Strict `O(n log n)` 1x-vs-8x scaling suite for `zed-kernel`.
//!
//! Installs `zed_benchkit::CountingAllocator` so BOTH retired CPU instructions
//! AND allocated heap bytes are verified against Zed's scaling limits
//! (`<= 9.0x` preferred, `< 10.5x` hard limit) in a single sequential test
//! avoiding cross-thread allocation-counter contention.

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};

use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FixKind, FixSchedule, FoldOp, FoldPolicy,
    MemoryPorts, Prim, ReindexWitness, Term, TermArena, TermId, Value, fold_values_prim,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct EvalFixture {
    arena: TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
}

fn build_deep_let_fixture(n: usize) -> EvalFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let x_var = arena.alloc(Term::Var(x));
    let mut cur = x_var;
    for _ in 0..n {
        let inc = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![x_var, one],
        });
        cur = arena.alloc(Term::Let {
            name: x,
            value: inc,
            body: cur,
        });
    }
    let root = arena.alloc(Term::Let {
        name: x,
        value: zero,
        body: cur,
    });
    EvalFixture { arena, root, atoms }
}

fn build_family_pipeline_fixture(n: usize) -> EvalFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let end = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let range = arena.alloc(Term::Range {
        start: zero,
        end: Some(end),
        inclusive: false,
    });
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let mapped_val = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![v_var, three],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: range,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(mapped_val),
        witness: ReindexWitness::Identity,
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
        source: mapped,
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
    EvalFixture { arena, root, atoms }
}

fn build_fix_chain_fixture(n: usize) -> EvalFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let dp = interner.intern("dp");
    let i = interner.intern("i");
    let mut arena = TermArena::new();
    let mut seed = BTreeMap::new();
    seed.insert(Value::Int(Int::from(0)), Value::Int(Int::from(0)));
    let seed_t = arena.alloc(Term::Lit(Value::Family(seed)));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: None,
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
    let target = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let root = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_t, target],
    });
    EvalFixture { arena, root, atoms }
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "{}: metric={:?} work={:.2}x bytes={:.2}x (preferred <= {:.1}x)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.bytes_ratio.unwrap_or(0.0),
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
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes_ratio {:?} > {:.1}x",
        rep.name,
        rep.bytes_ratio,
        PREFERRED_RATIO
    );
}

#[test]
fn scaling_1x_vs_8x_suite() {
    // 1. Deep expression evaluation (2k vs 16k nested Lets).
    let deep = check_scaling("kernel_deep_eval", 2_000, 3, build_deep_let_fixture, |fx| {
        let mut ports = MemoryPorts::new();
        let mut sess = EvalSession::new(
            &fx.arena,
            BTreeMap::new(),
            &mut ports,
            fx.atoms,
            EvalConfig::default(),
        );
        let v = sess.eval(fx.root).unwrap();
        let parts = sess.into_parts();
        black_box((v, parts, ports))
    })
    .unwrap();
    assert_scaling(&deep);

    // 2. Large family map / filter / fold (1k vs 8k).
    let fam = check_scaling(
        "kernel_family_map_filter_fold",
        1_000,
        3,
        build_family_pipeline_fixture,
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                BTreeMap::new(),
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            let parts = sess.into_parts();
            black_box((v, parts, ports))
        },
    )
    .unwrap();
    assert_scaling(&fam);

    // 3. Canonical-tree float reduction (4k vs 32k, fresh owned input outside timing).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let tree = check_scaling_fresh(
        "kernel_canonical_tree_f64",
        4_000,
        3,
        |n| {
            (0..n)
                .map(|i| Value::F64(CanonF64::new((i as f64) * 0.25 + 0.125)))
                .collect::<Vec<_>>()
        },
        |vals| {
            let res =
                fold_values_prim(Prim::Add, vals, None, FoldPolicy::CanonicalTree, atoms).unwrap();
            black_box(res)
        },
    )
    .unwrap();
    assert_scaling(&tree);

    // 4. Definedness `fix` convergence across Pull, Rounds, and Chaotic (500 vs 4k).
    for (label, sched) in [
        ("kernel_fix_pull", FixSchedule::Pull),
        ("kernel_fix_rounds", FixSchedule::Rounds),
        ("kernel_fix_chaotic", FixSchedule::Chaotic { seed: 42 }),
    ] {
        let rep = check_scaling(label, 500, 3, build_fix_chain_fixture, |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                BTreeMap::new(),
                &mut ports,
                fx.atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: sched,
                },
            );
            let v = sess.eval(fx.root).unwrap();
            let parts = sess.into_parts();
            black_box((v, parts, ports))
        })
        .unwrap();
        assert_scaling(&rep);
    }

    // 5. R3-01 collections: MapKeys/Values, SetUnion/Inter/Diff, Array/Bytes/Range ops
    //    (returns owned `(fx, parts, ports, v)` so drops run outside the measured window).
    let coll = check_scaling_fresh(
        "kernel_collections_map_set_bytes_range",
        1_000,
        3,
        build_collections_fixture,
        |(fx, env)| {
            let mut ports = MemoryPorts::new();
            let mut sess =
                EvalSession::new(&fx.arena, env, &mut ports, fx.atoms, EvalConfig::default());
            let v = sess.eval(fx.root).unwrap();
            let parts = sess.into_parts();
            black_box((fx, parts, ports, v))
        },
    )
    .unwrap();
    assert_scaling(&coll);

    // Negative control: deliberate O(n^2) work must fail WorkLimitExceeded.
    let neg = check_scaling(
        "kernel_scaling_quadratic_neg_ctrl",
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
}

fn build_collections_fixture(n: usize) -> (EvalFixture, BTreeMap<zed_intern::SymId, Value>) {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let m_sym = interner.intern("m");
    let s1_sym = interner.intern("s1");
    let s2_sym = interner.intern("s2");
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let r_sym = interner.intern("r");

    let mut m_map = BTreeMap::new();
    let mut s1_map = BTreeMap::new();
    let mut s2_map = BTreeMap::new();
    let mut arr_elems = Vec::with_capacity(n);
    let mut bytes_buf = Vec::with_capacity(n);
    for i in 0..n {
        let k = Value::Int(Int::from(i as i64));
        let v = Value::Int(Int::from((i * 2) as i64));
        m_map.insert(k.clone(), v);
        s1_map.insert(k.clone(), k.clone());
        let k2 = Value::Int(Int::from((i + n / 2) as i64));
        s2_map.insert(k2.clone(), k2);
        arr_elems.push(k);
        bytes_buf.push((i % 256) as u8);
    }
    let mut base_env = BTreeMap::new();
    base_env.insert(m_sym, Value::Family(m_map));
    base_env.insert(s1_sym, Value::Family(s1_map));
    base_env.insert(s2_sym, Value::Family(s2_map));
    base_env.insert(a_sym, Value::Tuple(arr_elems));
    base_env.insert(b_sym, Value::Bytes(bytes_buf));
    base_env.insert(
        r_sym,
        Value::Range(zed_kernel::IntRange {
            start: Int::zero(),
            end: Some(Int::from(n as i64)),
            inclusive: false,
        }),
    );

    let mut arena = TermArena::new();
    let m_var = arena.alloc(Term::Var(m_sym));
    let s1_var = arena.alloc(Term::Var(s1_sym));
    let s2_var = arena.alloc(Term::Var(s2_sym));
    let a_var = arena.alloc(Term::Var(a_sym));
    let b_var = arena.alloc(Term::Var(b_sym));
    let r_var = arena.alloc(Term::Var(r_sym));
    let c0 = arena.alloc(Term::Lit(Value::Int(Int::zero())));
    let ch = arena.alloc(Term::Lit(Value::Int(Int::from((n / 2) as i64))));

    let ks = arena.alloc(Term::Prim {
        prim: Prim::MapKeys,
        args: vec![m_var],
    });
    let vs = arena.alloc(Term::Prim {
        prim: Prim::MapValues,
        args: vec![m_var],
    });
    let kl = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![ks],
    });
    let vl = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![vs],
    });
    let si = arena.alloc(Term::Prim {
        prim: Prim::SetInter,
        args: vec![s1_var, s2_var],
    });
    let sd = arena.alloc(Term::Prim {
        prim: Prim::SetDiff,
        args: vec![s1_var, s2_var],
    });
    let sil = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![si],
    });
    let sdl = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![sd],
    });
    let asl = arena.alloc(Term::Prim {
        prim: Prim::ArraySlice,
        args: vec![a_var, c0, ch],
    });
    let ac = arena.alloc(Term::Prim {
        prim: Prim::ArrayConcat,
        args: vec![asl, asl],
    });
    let al = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![ac],
    });
    let bsl = arena.alloc(Term::Prim {
        prim: Prim::BytesSlice,
        args: vec![b_var, c0, ch],
    });
    let bc = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![bsl, bsl],
    });
    let bl = arena.alloc(Term::Prim {
        prim: Prim::BytesLen,
        args: vec![bc],
    });
    let rsl = arena.alloc(Term::Prim {
        prim: Prim::RangeSlice,
        args: vec![r_var, c0, ch],
    });
    let rl = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![rsl],
    });

    let mut root = kl;
    for part in [vl, sil, sdl, al, bl, rl] {
        root = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![root, part],
        });
    }
    (EvalFixture { arena, root, atoms }, base_env)
}

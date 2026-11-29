//! Strict `O(n log n)` 1x-vs-8x scaling suite for `zed-kernel`.
//!
//! Installs `zed_benchkit::CountingAllocator` so BOTH retired CPU instructions
//! AND allocated heap bytes are verified against Zed's scaling limits
//! (`<= 9.0x` preferred, `< 10.5x` hard limit) in a single sequential test
//! avoiding cross-thread allocation-counter contention.

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};

use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, FixKind, FixSchedule, FoldOp, FoldPolicy, MemoryPorts,
    Prim, ReindexWitness, Term, TermArena, TermId, Value, eval, eval_with_ports, fold_values_prim,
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
        let mut env = BTreeMap::new();
        let v = eval(&fx.arena, fx.root, &mut env, fx.atoms).unwrap();
        black_box(v);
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
            let mut env = BTreeMap::new();
            let v = eval(&fx.arena, fx.root, &mut env, fx.atoms).unwrap();
            black_box(v);
        },
    )
    .unwrap();
    assert_scaling(&fam);

    // 3. Canonical-tree float reduction (4k vs 32k).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let tree = check_scaling(
        "kernel_canonical_tree_f64",
        4_000,
        3,
        |n| {
            (0..n)
                .map(|i| Value::F64(CanonF64::new((i as f64) * 0.25 + 0.125)))
                .collect::<Vec<_>>()
        },
        |vals| {
            let res = fold_values_prim(
                Prim::Add,
                vals.clone(),
                None,
                FoldPolicy::CanonicalTree,
                atoms,
            )
            .unwrap();
            black_box(res);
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
            let mut env = BTreeMap::new();
            let mut ports = MemoryPorts::new();
            let v = eval_with_ports(
                &fx.arena,
                fx.root,
                &mut env,
                &mut ports,
                fx.atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: sched,
                },
            )
            .unwrap();
            black_box(v);
        })
        .unwrap();
        assert_scaling(&rep);
    }
}

//! Pinned hardware-PMU `1x -> 8x` scaling benchmark proving `fix_bounded.rs`
//! bounded-capacity canonical replay scales in `O(N log N)` (not `O(N^2)`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, FixKind, FixSchedule, FoldOp, FoldPolicy, MemoryPorts,
    PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval_with_ports,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct BoundedReplayFixture {
    arena: TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    port: SymId,
    expected: Value,
}

fn build_star_step(
    arena: &mut TermArena,
    self_sym: SymId,
    k: SymId,
    j: SymId,
    p: SymId,
    u: SymId,
    d_lit: zed_kernel::TermId,
) -> (zed_kernel::TermId, zed_kernel::TermId) {
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let self_var = arena.alloc(Term::Var(self_sym));
    let k_var = arena.alloc(Term::Var(k));
    let j_var = arena.alloc(Term::Var(j));

    let is_zero = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, zero],
    });
    let leaf_range = arena.alloc(Term::Range {
        start: one,
        end: Some(d_lit),
        inclusive: true,
    });
    let read_j = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![self_var, j_var],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: leaf_range,
        key_var: j,
        val_var: None,
        new_key: j_var,
        new_val: Some(read_j),
        witness: ReindexWitness::Identity,
    });
    let sum_leaves = arena.alloc(Term::Fold {
        source: mapped,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let push_leaf = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: None,
        value: k_var,
    }));
    let mul_leaf = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![k_var, two],
    });
    let leaf_val = arena.alloc(Term::Let {
        name: u,
        value: push_leaf,
        body: mul_leaf,
    });
    let step = arena.alloc(Term::If {
        cond: is_zero,
        then_br: sum_leaves,
        else_br: leaf_val,
    });
    (zero, step)
}

fn build_bounded_star_fix(d: usize) -> BoundedReplayFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let self_sym = interner.intern("f");
    let k = interner.intern("k");
    let j = interner.intern("j");
    let p = interner.intern("p");
    let u = interner.intern("_u");
    let mut arena = TermArena::new();

    let seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let d_lit = arena.alloc(Term::Lit(Value::Int(Int::from(d as i64))));
    let (zero, step) = build_star_step(&mut arena, self_sym, k, j, p, u, d_lit);
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(d_lit),
        inclusive: true,
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: self_sym,
        init: seed,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_t, zero],
    });
    let expected = Value::Int(Int::from((d as i64) * ((d as i64) + 1)));
    BoundedReplayFixture {
        arena,
        root,
        atoms,
        port: p,
        expected,
    }
}

fn run_schedule_scaling(
    label: &str,
    schedule: FixSchedule,
) -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(label, 500, 3, build_bounded_star_fix, |fx| {
        let mut ports = MemoryPorts::new();
        ports.add_output(fx.port, Commutes::All, Some(1));
        let cfg = EvalConfig {
            fix_schedule: schedule,
            ..EvalConfig::default()
        };
        let res = eval_with_ports(
            black_box(&fx.arena),
            fx.root,
            &mut BTreeMap::new(),
            &mut ports,
            fx.atoms,
            cfg,
        )
        .unwrap_or(Value::Unit);
        assert_eq!(res, fx.expected);
        let entries = ports.output_entries(fx.port);
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].value, Value::Int(Int::from(1)));
        black_box(res)
    })?;
    eprintln!(
        "[scaling_b04_bounded_replay] {label} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    Ok(())
}

#[test]
fn bounded_replay_pull_rounds_chaotic_scaling() -> Result<(), Box<dyn std::error::Error>> {
    run_schedule_scaling("fix_bounded_replay_pull_500_to_4000", FixSchedule::Pull)?;
    run_schedule_scaling("fix_bounded_replay_rounds_500_to_4000", FixSchedule::Rounds)?;
    run_schedule_scaling(
        "fix_bounded_replay_chaotic_500_to_4000",
        FixSchedule::Chaotic { seed: 42 },
    )
}

#[test]
fn bounded_replay_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // Negative control 1: quadratic linear-scan pop (pre-fix `pick_canonical_min_idx`) fails WorkLimitExceeded.
    let neg_quad = check_scaling(
        "fix_bounded_replay_quadratic_neg",
        128,
        3,
        |n| (0..n).rev().collect::<Vec<usize>>(),
        |xs| {
            let mut rem = xs.clone();
            let mut sum = 0usize;
            while !rem.is_empty() {
                let mut best = 0usize;
                for i in 1..rem.len() {
                    if rem[i] < rem[best] {
                        best = i;
                    }
                }
                sum = sum.wrapping_add(rem.swap_remove(best));
            }
            black_box(sum)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: allocating closure fails `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "fix_bounded_replay_expect_zero_neg",
        128,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

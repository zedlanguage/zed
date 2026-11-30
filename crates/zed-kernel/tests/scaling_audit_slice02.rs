//! Strict 1x-vs-8x scaling suite for Slice 02 audit remediations (`S2-27`, `S2-37`, `S2-38`, `S2-41`):
//! 1. Captured `n`-element `Tuple` indexed inside `fam(0..<n, i -> a[i]) >< (+)`
//! 2. Captured `n`-key `Family` indexed inside `fam(0..<n, i -> a[i]) >< (+)`
//! 3. Star-shaped `d`-fan-in definedness `fix` across `Pull`, `Rounds`, and `Chaotic`
//! 4. Linear `++` string fold over `n` strings
//! 5. Persistent `MapSet` chain inside a `Gen` (`PMapArena`)

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, FixKind, FixSchedule, FoldOp, FoldPolicy, GuardPos, MemoryPorts,
    Prim, ReindexWitness, Term, TermArena, TermId, Value, eval, eval_with_ports, fold_values_prim,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct EnvFixture {
    arena: TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    env: BTreeMap<SymId, Value>,
    expected: Value,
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
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred {:.1}x: work={:.2}x bytes={:?}",
        rep.name, PREFERRED_RATIO, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

fn build_captured_container_fam_fold(n: usize, is_tuple: bool) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let i = interner.intern("i");
    let mut arena = TermArena::new();

    let mut env = BTreeMap::new();
    if is_tuple {
        let elems: Vec<Value> = (0..n).map(|x| Value::Int(Int::from(x as i64))).collect();
        env.insert(a, Value::Tuple(elems));
    } else {
        let map: BTreeMap<Value, Value> = (0..n)
            .map(|x| {
                (
                    Value::Int(Int::from(x as i64)),
                    Value::Int(Int::from(x as i64)),
                )
            })
            .collect();
        env.insert(a, Value::Family(map));
    }

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let end = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(end),
        inclusive: false,
    });
    let a_var = arena.alloc(Term::Var(a));
    let i_var = arena.alloc(Term::Var(i));
    let body = arena.alloc(Term::Prim {
        prim: if is_tuple { Prim::TupleGet } else { Prim::At },
        args: vec![a_var, i_var],
    });
    let fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: i,
        body,
    });
    let root = arena.alloc(Term::Fold {
        source: fam,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let sum = (n as i64) * ((n as i64) - 1) / 2;
    EnvFixture {
        arena,
        root,
        atoms,
        env,
        expected: Value::Int(Int::from(sum)),
    }
}

fn build_star_fanin_fix(d: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let self_sym = interner.intern("f");
    let k = interner.intern("k");
    let j = interner.intern("j");
    let mut arena = TermArena::new();

    let seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let d_lit = arena.alloc(Term::Lit(Value::Int(Int::from(d as i64))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(d_lit),
        inclusive: true,
    });
    let self_var = arena.alloc(Term::Var(self_sym));
    let k_var = arena.alloc(Term::Var(k));
    let j_var = arena.alloc(Term::Var(j));

    // When k == 0: `(1..=d).map(j -> f[j]) >< (+)` (fan-in d!).
    // When k > 0: `k * 2`.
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
    let leaf_val = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![k_var, two],
    });
    let step = arena.alloc(Term::If {
        cond: is_zero,
        then_br: sum_leaves,
        else_br: leaf_val,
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
    EnvFixture {
        arena,
        root,
        atoms,
        env: BTreeMap::new(),
        expected,
    }
}

fn build_gen_map_set_chain(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let st = interner.intern("st");
    let step_i = interner.intern("step");
    let mut arena = TermArena::new();

    let init = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let st_var = arena.alloc(Term::Var(st));
    let step_var = arena.alloc(Term::Var(step_i));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let limit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let val_expr = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![step_var, three],
    });
    let next_map = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![st_var, step_var, val_expr],
    });
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![step_var, limit],
    });
    let gen_t = arena.alloc(Term::Gen {
        state_var: st,
        step_var: Some(step_i),
        init,
        step: next_map,
        guard,
        guard_pos: GuardPos::Before,
    });
    let final_map = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![final_map],
    });
    EnvFixture {
        arena,
        root,
        atoms,
        env: BTreeMap::new(),
        expected: Value::Int(Int::from(n as i64)),
    }
}

#[test]
fn scaling_audit_slice02_1x_vs_8x_suite() {
    // 1. Captured Tuple indexed inside fam -> fold (S2-37).
    let rep_tuple = check_scaling(
        "kernel_captured_tuple_fam_fold",
        500,
        3,
        |n| build_captured_container_fam_fold(n, true),
        |fx| {
            let mut env = fx.env.clone();
            let v = eval(&fx.arena, fx.root, &mut env, fx.atoms).unwrap();
            assert_eq!(v, fx.expected);
            black_box(v);
        },
    )
    .unwrap();
    assert_scaling(&rep_tuple);

    // 2. Captured Family indexed inside fam -> fold (S2-37).
    let rep_fam = check_scaling(
        "kernel_captured_family_fam_fold",
        500,
        3,
        |n| build_captured_container_fam_fold(n, false),
        |fx| {
            let mut env = fx.env.clone();
            let v = eval(&fx.arena, fx.root, &mut env, fx.atoms).unwrap();
            assert_eq!(v, fx.expected);
            black_box(v);
        },
    )
    .unwrap();
    assert_scaling(&rep_fam);

    // 3. Star-shaped d-fan-in definedness fix across Pull / Rounds / Chaotic (S2-38).
    for (label, sched) in [
        ("kernel_fix_star_fanin_pull", FixSchedule::Pull),
        ("kernel_fix_star_fanin_rounds", FixSchedule::Rounds),
        (
            "kernel_fix_star_fanin_chaotic",
            FixSchedule::Chaotic { seed: 42 },
        ),
    ] {
        let rep = check_scaling(label, 250, 3, build_star_fanin_fix, |fx| {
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
            assert_eq!(v, fx.expected);
            black_box(v);
        })
        .unwrap();
        assert_scaling(&rep);
    }

    // 4. Linear `++` string fold over n strings (S2-41).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let rep_concat = check_scaling(
        "kernel_concat_string_fold",
        500,
        3,
        |n| {
            (0..n)
                .map(|i| Value::Str(format!("s{i:04}-")))
                .collect::<Vec<_>>()
        },
        |vals| {
            let res =
                fold_values_prim(Prim::Concat, vals.clone(), None, FoldPolicy::Default, atoms)
                    .unwrap();
            black_box(res);
        },
    )
    .unwrap();
    assert_scaling(&rep_concat);

    // 5. Persistent MapSet chain inside a Gen (S2-37 PMapArena).
    let rep_gen = check_scaling(
        "kernel_gen_map_set_chain",
        1_000,
        3,
        build_gen_map_set_chain,
        |fx| {
            let mut env = BTreeMap::new();
            let v = eval(&fx.arena, fx.root, &mut env, fx.atoms).unwrap();
            assert_eq!(v, fx.expected);
            black_box(v);
        },
    )
    .unwrap();
    assert_scaling(&rep_gen);
}

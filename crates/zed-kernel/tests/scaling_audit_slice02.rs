//! Strict 1x-vs-8x scaling suite for Slice 02 audit remediations (`S2-27`, `S2-37`, `S2-38`, `S2-41`):
//! 1. Captured `n`-element `Tuple` indexed inside `fam(0..<n, i -> a[i]) >< (+)`
//! 2. Captured `n`-key `Family` indexed inside `fam(0..<n, i -> a[i]) >< (+)`
//! 3. Star-shaped `d`-fan-in definedness `fix` across `Pull`, `Rounds`, and `Chaotic`
//! 4. Linear `++` string fold over `n` strings
//! 5. Persistent `MapSet` chain inside a `Gen` (`PMapArena`)

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, ClassesMode, EvalConfig, EvalSession, FixKind, FixSchedule, FoldOp, FoldPolicy,
    GuardPos, MemoryPorts, Prim, ReindexWitness, Term, TermArena, TermId, Value, fold_values_prim,
    free_vars,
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
    // 1. Captured Tuple indexed inside fam -> fold (S2-37; returns all owned state outside timing).
    let rep_tuple = check_scaling_fresh(
        "kernel_captured_tuple_fam_fold",
        500,
        3,
        |n| build_captured_container_fam_fold(n, true),
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((fx.arena, parts, ports, v))
        },
    )
    .unwrap();
    assert_scaling(&rep_tuple);

    // 2. Captured Family indexed inside fam -> fold (S2-37; returns all owned state outside timing).
    let rep_fam = check_scaling_fresh(
        "kernel_captured_family_fam_fold",
        500,
        3,
        |n| build_captured_container_fam_fold(n, false),
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((fx.arena, parts, ports, v))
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
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((v, parts, ports))
        })
        .unwrap();
        assert_scaling(&rep);
    }

    // 4. Linear `++` string fold over n strings (S2-41; returns owned `res` outside timing).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let rep_concat = check_scaling_fresh(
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
                fold_values_prim(Prim::Concat, vals, None, FoldPolicy::Default, atoms).unwrap();
            black_box(res)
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
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                BTreeMap::new(),
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((v, parts, ports))
        },
    )
    .unwrap();
    assert_scaling(&rep_gen);

    // 6. All-misses on captured dense concrete map 0..<n (`A2-26`: O(log n) interval check).
    let rep_miss = check_scaling_fresh(
        "kernel_captured_family_all_misses",
        500,
        3,
        build_captured_family_all_misses,
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((fx.arena, parts, ports, v))
        },
    )
    .unwrap();
    assert_scaling(&rep_miss);

    // 7. R3-02a remapping primitives: MapInverse + Group + Classes(PairSeq) (`C2-17`).
    let rep_remap = check_scaling_fresh(
        "kernel_r3_02a_inverse_group_classes",
        1_000,
        3,
        build_r3_02a_remap_fixture,
        |fx| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &fx.arena,
                fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            let v = sess.eval(fx.root).unwrap();
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((fx.arena, parts, ports, v))
        },
    )
    .unwrap();
    assert_scaling(&rep_remap);

    // 8. Shared TermId DAG free_vars analysis (`A2-14`: O(V + E), not 2^n).
    let rep_dag = check_scaling(
        "kernel_analysis_shared_dag",
        500,
        3,
        build_shared_dag_fixture,
        |(arena, root, expected_len)| {
            let fv = free_vars(arena, *root, &[]);
            assert_eq!(fv.len(), *expected_len);
            black_box(fv)
        },
    )
    .unwrap();
    assert_scaling(&rep_dag);

    // 9. Persistent ArrayPush / ArraySet / BytesConcat chain inside Gen (`C2-18` PSeqArena).
    let rep_pseq = check_scaling(
        "kernel_gen_pseq_array_bytes_chain",
        500,
        3,
        build_gen_pseq_chain,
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
            assert_eq!(v, fx.expected);
            let parts = sess.into_parts();
            black_box((v, parts, ports))
        },
    )
    .unwrap();
    assert_scaling(&rep_pseq);

    // 10. Quadratic negative control proving the scaling harness catches O(n^2) regressions.
    let neg = check_scaling(
        "kernel_slice02_quadratic_neg_ctrl",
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

fn build_captured_family_all_misses(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let i = interner.intern("i");
    let mut arena = TermArena::new();

    let mut map = BTreeMap::new();
    for idx in 0..n {
        map.insert(
            Value::Int(Int::from(idx as i64)),
            Value::Int(Int::from(idx as i64)),
        );
    }
    let mut env = BTreeMap::new();
    env.insert(a, Value::Family(map));

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(n_lit),
        inclusive: false,
    });
    let a_var = arena.alloc(Term::Var(a));
    let i_var = arena.alloc(Term::Var(i));
    let miss_k = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![n_lit, i_var],
    });
    let body = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![a_var, miss_k],
    });
    let oob_lit = arena.alloc(Term::Lit(Value::atom(atoms.out_of_bounds)));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let is_a = arena.alloc(Term::Prim {
        prim: Prim::IsAtom,
        args: vec![body, oob_lit],
    });
    let check_body = arena.alloc(Term::If {
        cond: is_a,
        then_br: one,
        else_br: zero,
    });
    let check_val = arena.alloc(Term::Fam {
        domain: dom,
        key_var: i,
        body: check_body,
    });
    let sum_root = arena.alloc(Term::Fold {
        source: check_val,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    EnvFixture {
        arena,
        root: sum_root,
        atoms,
        env,
        expected: Value::Int(Int::from(n as i64)),
    }
}

fn build_r3_02a_remap_fixture(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let m_sym = interner.intern("m");
    let edges_sym = interner.intern("edges");
    let v_sym = interner.intern("v");
    let mut arena = TermArena::new();

    let mut m_map = BTreeMap::new();
    let mut pairs = Vec::with_capacity(n);
    for i in 0..n {
        let k = Value::Int(Int::from(i as i64));
        let v = Value::Int(Int::from((i * 2 + 1) as i64));
        m_map.insert(k.clone(), v);
        let next = Value::Int(Int::from(((i + 1) % (n / 4).max(1)) as i64));
        pairs.push(Value::Tuple(vec![k, next]));
    }
    let mut env = BTreeMap::new();
    env.insert(m_sym, Value::Family(m_map));
    env.insert(edges_sym, Value::Tuple(pairs));

    let mv = arena.alloc(Term::Var(m_sym));
    let ev = arena.alloc(Term::Var(edges_sym));
    let inv = arena.alloc(Term::Prim {
        prim: Prim::MapInverse,
        args: vec![mv],
    });
    let inv_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![inv],
    });
    let mod8 = arena.alloc(Term::Lit(Value::Int(Int::from(8))));
    let vv = arena.alloc(Term::Var(v_sym));
    let bucket = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![vv, mod8],
    });
    let key_fn = arena.alloc(Term::Lambda {
        params: vec![v_sym],
        body: bucket,
    });
    let grp = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![mv, key_fn],
    });
    let grp_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![grp],
    });
    let cls = arena.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![ev],
    });
    let cls_ct = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![cls],
    });
    let sum1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![inv_ct, grp_ct],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![sum1, cls_ct],
    });
    // m values are odd (2i+1), so mod 8 hits {1, 3, 5, 7} (4 buckets); edges form 1 component.
    EnvFixture {
        arena,
        root,
        atoms,
        env,
        expected: Value::Int(Int::from((n as i64) + 4 + 1)),
    }
}

fn build_shared_dag_fixture(n: usize) -> (TermArena, TermId, usize) {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let mut cur = arena.alloc(Term::Var(x));
    for _ in 0..n {
        cur = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![cur, cur],
        });
    }
    (arena, cur, 1)
}

fn build_gen_pseq_chain(n: usize) -> EnvFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let st = interner.intern("st");
    let t = interner.intern("t");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let limit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let empty_arr = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Int(Int::from(0))])));
    let seed_b = arena.alloc(Term::Lit(Value::Bytes(vec![7])));
    let init = arena.alloc(Term::Tuple(vec![empty_arr, seed_b]));
    let st_v = arena.alloc(Term::Var(st));
    let t_v = arena.alloc(Term::Var(t));
    let arr_cur = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![st_v, zero],
    });
    let bs_cur = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![st_v, one],
    });
    let arr_pushed = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![arr_cur, t_v],
    });
    let arr_updated = arena.alloc(Term::Prim {
        prim: Prim::ArraySet,
        args: vec![arr_pushed, zero, t_v],
    });
    let bs_next = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![bs_cur, seed_b],
    });
    let step = arena.alloc(Term::Tuple(vec![arr_updated, bs_next]));
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![t_v, limit],
    });
    let gen_t = arena.alloc(Term::Gen {
        state_var: st,
        step_var: Some(t),
        init,
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let last_pair = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    let final_arr = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![last_pair, zero],
    });
    let final_bs = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![last_pair, one],
    });
    let arr_len = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![final_arr],
    });
    let bs_len = arena.alloc(Term::Prim {
        prim: Prim::BytesLen,
        args: vec![final_bs],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![arr_len, bs_len],
    });
    EnvFixture {
        arena,
        root,
        atoms,
        env: BTreeMap::new(),
        expected: Value::Int(Int::from(((n + 1) * 2) as i64)),
    }
}

#![forbid(unsafe_code)]
//! Strict hardware-PMU 1x-vs-8x scaling suite (Part 2) for BF-2 kernel audit
//! gaps (`S2-37` definedness fast path, `S2-41` 6 sub-items, `A2-24` R3-02a
//! image/1-arg group/link+adj classes, `S2-27` chained lazy layers) plus
//! negative controls proving every scaling check can fail.

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use zed_kernel::{
    BuiltinAtoms, ClassesMode, Commutes, EvalConfig, EvalSession, FactAddr, FamilyArena, FixKind,
    FoldOp, FoldPolicy, KernelError, KeyPath, KeyStep, LazyFamilyNode, LineageEntry, LineageMap,
    MatchArm, MemoryPorts, Origin, OriginKind, Pattern, PortHost, Prim, ReindexWitness, Term,
    TermArena, TermId, Value,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct EvalFixture {
    arena: TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    env: BTreeMap<SymId, Value>,
    families: FamilyArena,
    expected: Value,
}

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(rep.assert_bytes(bytes), Ok(()));
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred {:.1}x: work={:.2}x bytes={:?}",
        rep.name, PREFERRED_RATIO, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if matches!(bytes, BytesExpectation::MustAllocate) {
        assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
    }
}

type EvalParts = (BTreeMap<SymId, Value>, FamilyArena);
type SharedOut = (Result<Value, KernelError>, EvalParts, MemoryPorts);
type FreshOut = (
    Result<Value, KernelError>,
    EvalParts,
    TermArena,
    MemoryPorts,
);

fn run_eval_shared(fx: &EvalFixture) -> SharedOut {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &fx.arena,
        BTreeMap::new(),
        &mut ports,
        fx.atoms,
        EvalConfig::default(),
    );
    let res = sess.eval(fx.root);
    assert_eq!(res.as_ref().ok(), Some(&fx.expected));
    let parts = sess.into_parts();
    black_box((res, parts, ports))
}

fn run_eval_fresh(fx: EvalFixture) -> FreshOut {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &fx.arena,
        fx.env,
        &mut ports,
        fx.atoms,
        EvalConfig::default(),
    )
    .with_families(fx.families);
    let res = sess.eval(fx.root);
    assert_eq!(res.as_ref().ok(), Some(&fx.expected));
    let parts = sess.into_parts();
    black_box((res, parts, fx.arena, ports))
}

fn alloc_range(arena: &mut TermArena, start: i64, end: i64) -> TermId {
    let s = arena.alloc(Term::Lit(Value::Int(Int::from(start))));
    let e = arena.alloc(Term::Lit(Value::Int(Int::from(end))));
    arena.alloc(Term::Range {
        start: s,
        end: Some(e),
        inclusive: false,
    })
}

fn alloc_sum_fold(arena: &mut TermArena, source: TermId) -> TermId {
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    arena.alloc(Term::Fold {
        source,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    })
}

fn kernel_fix_defined_fast_path_linear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_fix_defined_fast_path_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let big_sym = interner.intern("big");
            let f_sym = interner.intern("f");
            let k_sym = interner.intern("k");
            let j_sym = interner.intern("j");
            let mut arena = TermArena::new();

            let big_map: BTreeMap<Value, Value> = (0..n)
                .map(|x| (Value::Int(Int::from(x as i64)), Value::Int(Int::from(7))))
                .collect();
            let mut env = BTreeMap::new();
            env.insert(big_sym, Value::Family(big_map));

            let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
            let fix_dom = arena.alloc(Term::Range {
                start: zero,
                end: Some(two),
                inclusive: false,
            });
            let seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
            let kv = arena.alloc(Term::Var(k_sym));
            let fv = arena.alloc(Term::Var(f_sym));
            let bigv = arena.alloc(Term::Var(big_sym));
            let jv = arena.alloc(Term::Var(j_sym));
            let is_zero = arena.alloc(Term::Prim {
                prim: Prim::Eq,
                args: vec![kv, zero],
            });
            let big0 = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![bigv, zero],
            });
            let read_f0 = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![fv, zero],
            });
            let add_j = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![read_f0, jv],
            });
            let inner_dom = alloc_range(&mut arena, 0, n as i64);
            let inner_fam = arena.alloc(Term::Fam {
                domain: inner_dom,
                key_var: j_sym,
                body: add_j,
            });
            let inner_sum = alloc_sum_fold(&mut arena, inner_fam);
            let step = arena.alloc(Term::If {
                cond: is_zero,
                then_br: big0,
                else_br: inner_sum,
            });
            let fix = arena.alloc(Term::Fix {
                self_var: f_sym,
                init: seed,
                step,
                kind: FixKind::Definedness {
                    key_var: k_sym,
                    domain: Some(fix_dom),
                },
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![fix, one],
            });
            let expected = 7 * (n as i64) + (n as i64) * ((n as i64) - 1) / 2;
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_drop_offset_cache_linear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_drop_offset_cache_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let src_sym = interner.intern("src");
            let d_sym = interner.intern("d");
            let i_sym = interner.intern("i");
            let mut arena = TermArena::new();

            let sparse: BTreeMap<Value, Value> = (0..n)
                .map(|x| {
                    (
                        Value::Int(Int::from((x * 2) as i64)),
                        Value::Int(Int::from(x as i64)),
                    )
                })
                .collect();
            let mut env = BTreeMap::new();
            env.insert(src_sym, Value::Family(sparse));

            let src_v = arena.alloc(Term::Var(src_sym));
            let half = arena.alloc(Term::Lit(Value::Int(Int::from((n / 2) as i64))));
            let drop_t = arena.alloc(Term::Prim {
                prim: Prim::Drop,
                args: vec![src_v, half],
            });
            let dv = arena.alloc(Term::Var(d_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
            let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
            let key = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![iv, two],
            });
            let cond = arena.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![key, dv],
            });
            let at_v = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![dv, key],
            });
            let body = arena.alloc(Term::If {
                cond,
                then_br: at_v,
                else_br: zero,
            });
            let dom = alloc_range(&mut arena, 0, n as i64);
            let probes = arena.alloc(Term::Fam {
                domain: dom,
                key_var: i_sym,
                body,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let root = arena.alloc(Term::Let {
                name: d_sym,
                value: drop_t,
                body: fold,
            });
            let expected: i64 = ((n / 2)..n).map(|x| x as i64).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_port_pending_count_for_linear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_port_pending_count_for_linear",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let out_sym = interner.intern("out");
            let mut ports = MemoryPorts::new();
            ports.add_output(out_sym, Commutes::Keypath, Some(n + 16));
            let mark = ports.begin_tx();
            let items: Vec<(Value, Vec<Value>)> = (0..n)
                .map(|i| {
                    let v = Value::Int(Int::from(i as i64));
                    (v.clone(), vec![v])
                })
                .collect();
            (ports, out_sym, mark, atoms, items)
        },
        |(mut ports, out_sym, mark, atoms, items)| {
            let n = items.len();
            let ok_atom = Value::atom(atoms.ok);
            for (val, kp) in &items {
                assert_eq!(
                    ports.push(out_sym, None, val.clone(), kp, atoms),
                    Ok(ok_atom.clone())
                );
            }
            let pushes = ports.take_tx(mark);
            assert_eq!(ports.apply_committed(pushes, atoms), Ok(()));
            assert_eq!(ports.output_entries(out_sym).len(), n);
            black_box((ports, items))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_concrete_materialize_fast_path() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_concrete_materialize_fast_path",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let c_sym = interner.intern("c");
            let mut arena = TermArena::new();
            let root = arena.alloc(Term::Var(c_sym));

            let entries: BTreeMap<Value, Value> = (0..n)
                .map(|i| {
                    (
                        Value::Int(Int::from(i as i64)),
                        Value::Int(Int::from((i * 3) as i64)),
                    )
                })
                .collect();
            let mut families = FamilyArena::new();
            let fid = families.alloc(LazyFamilyNode::Concrete {
                entries,
                is_interval: false,
            });
            let mut env = BTreeMap::new();
            env.insert(c_sym, Value::Lazy(fid));
            (arena, root, atoms, env, families, n)
        },
        |(arena, root, atoms, env, families, n)| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(&arena, env, &mut ports, atoms, EvalConfig::default())
                .with_families(families);
            let res = sess.eval(root);
            assert!(matches!(&res, Ok(Value::Family(m)) if m.len() == n));
            let parts = sess.into_parts();
            black_box((res, parts, arena, ports))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_lineage_map_iter_o1_per_call() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_lineage_map_iter_o1_per_call",
        1_000,
        3,
        |n| {
            let mut lm = LineageMap::new();
            for i in 0..n {
                let kp = KeyPath::from_steps(vec![KeyStep::Rank(i as u64)]);
                let addr = FactAddr::new(Digest::from_bytes([i as u8; 32]), kp.clone());
                lm.record(LineageEntry {
                    target: kp,
                    sources: Vec::new(),
                    origin: Origin::new(addr, Span::synthetic(), None, OriginKind::FamEntry),
                    failure_atom: None,
                });
            }
            (lm, n)
        },
        |(lm, n)| {
            let mut total = 0usize;
            for _ in 0..*n {
                if let Some((kp, _)) = lm.iter().next() {
                    total = total.wrapping_add(kp.len());
                }
            }
            assert_eq!(total, *n);
            black_box(total)
        },
    )?;
    assert_linear(&rep, BytesExpectation::ExpectZero);
    Ok(())
}

fn kernel_next_btree_entry_stream_linear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_next_btree_entry_stream_linear",
        1_024,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let src_sym = interner.intern("src");
            let mut arena = TermArena::new();

            let entries: BTreeMap<Value, Value> = (0..n)
                .map(|i| {
                    (
                        Value::Str(format!("key_{i:060}")),
                        Value::Int(Int::from(i as i64)),
                    )
                })
                .collect();
            let mut env = BTreeMap::new();
            env.insert(src_sym, Value::Family(entries));

            let sv = arena.alloc(Term::Var(src_sym));
            let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
            let streamed = arena.alloc(Term::Prim {
                prim: Prim::Take,
                args: vec![sv, n_lit],
            });
            let root = alloc_sum_fold(&mut arena, streamed);
            let expected = (n as i64) * ((n as i64) - 1) / 2;
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_frame_dispatch_no_vec_clone_linear() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_frame_dispatch_no_vec_clone_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let i_sym = interner.intern("i");
            let mut arena = TermArena::new();

            let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mut arms = Vec::with_capacity(n);
            for j in 0..n {
                let body = arena.alloc(Term::Lit(Value::Int(Int::from(if j == 0 {
                    1
                } else {
                    j as i64
                }))));
                arms.push(MatchArm {
                    pattern: Pattern::Lit(Value::Int(Int::from(j as i64))),
                    body,
                });
            }
            let match_t = arena.alloc(Term::Match {
                scrutinee: zero,
                arms,
            });
            let atom_syms: Vec<SymId> = (0..n)
                .map(|j| interner.intern(&format!("err_{j}")))
                .collect();
            let else_t = arena.alloc(Term::Else {
                expr: one,
                atoms: atom_syms,
                bind: None,
                fallback: zero,
            });
            let sum_both = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![match_t, else_t],
            });
            let dom = alloc_range(&mut arena, 0, n as i64);
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: i_sym,
                body: sum_both,
            });
            let root = alloc_sum_fold(&mut arena, fam);
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(2 * (n as i64))),
            }
        },
        run_eval_shared,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_r3_02a_image_group1_classes_link_adj() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_r3_02a_image_group1_classes_link_adj",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let m_sym = interner.intern("m");
            let link_sym = interner.intern("links");
            let adj_sym = interner.intern("adj");
            let k_sym = interner.intern("k");
            let v_sym = interner.intern("v");
            let mut arena = TermArena::new();

            let half = (n / 2).max(1);
            let mut m_map = BTreeMap::new();
            let mut link_map = BTreeMap::new();
            let mut adj_map = BTreeMap::new();
            for i in 0..n {
                let k = Value::Int(Int::from(i as i64));
                let next = Value::Int(Int::from(((i + 1) % n) as i64));
                m_map.insert(k.clone(), Value::Int(Int::from((i % half) as i64)));
                link_map.insert(k.clone(), next.clone());
                adj_map.insert(k, Value::Tuple(vec![next]));
            }
            let mut env = BTreeMap::new();
            env.insert(m_sym, Value::Family(m_map));
            env.insert(link_sym, Value::Family(link_map));
            env.insert(adj_sym, Value::Family(adj_map));

            let mv = arena.alloc(Term::Var(m_sym));
            let lv = arena.alloc(Term::Var(link_sym));
            let av = arena.alloc(Term::Var(adj_sym));

            let img = arena.alloc(Term::Prim {
                prim: Prim::MapImage,
                args: vec![mv],
            });
            let img_c = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![img],
            });
            let vv = arena.alloc(Term::Var(v_sym));
            let id_fn1 = arena.alloc(Term::Lambda {
                params: vec![v_sym],
                body: vv,
            });
            let id_fn2 = arena.alloc(Term::Lambda {
                params: vec![k_sym, v_sym],
                body: vv,
            });
            let grp1 = arena.alloc(Term::Prim {
                prim: Prim::Group,
                args: vec![mv, id_fn1],
            });
            let grp1_c = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![grp1],
            });
            let grp2 = arena.alloc(Term::Prim {
                prim: Prim::Group,
                args: vec![mv, id_fn2],
            });
            let grp2_c = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![grp2],
            });
            let cls_link = arena.alloc(Term::Prim {
                prim: Prim::Classes(ClassesMode::LinkMap),
                args: vec![lv],
            });
            let cls_link_c = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![cls_link],
            });
            let cls_adj = arena.alloc(Term::Prim {
                prim: Prim::Classes(ClassesMode::AdjMap),
                args: vec![av],
            });
            let cls_adj_c = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![cls_adj],
            });
            let s1 = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![img_c, grp1_c],
            });
            let s1b = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![s1, grp2_c],
            });
            let s2 = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![cls_link_c, cls_adj_c],
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![s1b, s2],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families: FamilyArena::new(),
                expected: Value::Int(Int::from((half * 3 + 2) as i64)),
            }
        },
        run_eval_fresh,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_chained_lazy_layers_linear() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_chained_lazy_layers_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k_sym = interner.intern("k");
            let v_sym = interner.intern("v");
            let mut arena = TermArena::new();

            let mut cur = alloc_range(&mut arena, 0, 10);
            let kv = arena.alloc(Term::Var(k_sym));
            let vv = arena.alloc(Term::Var(v_sym));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let inc = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![vv, one],
            });
            for _ in 0..n {
                cur = arena.alloc(Term::Reindex {
                    source: cur,
                    key_var: k_sym,
                    val_var: Some(v_sym),
                    new_key: kv,
                    new_val: Some(inc),
                    witness: ReindexWitness::Identity,
                });
            }
            let five = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
            let root = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![cur, five],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(5 + n as i64)),
            }
        },
        run_eval_shared,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_bf2_scaling_negative_controls() -> Result<(), BenchError> {
    let neg_quad = check_scaling(
        "bf2_neg_ctrl_quadratic",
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
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic workload must fail scaling, got {neg_quad:?}"
    );

    let rep_alloc = check_scaling(
        "bf2_neg_ctrl_expect_zero",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating workload must fail BytesExpectation::ExpectZero"
    );

    let rep_const = check_scaling(
        "bf2_neg_ctrl_constant",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = n as u64;
            for i in 0..64u64 {
                acc = acc.wrapping_mul(31).wrapping_add(i);
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            rep_const.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ),
        "constant workload must fail Linear expectation"
    );
    Ok(())
}

#[test]
fn scaling_bf2_ops_suite() -> Result<(), BenchError> {
    kernel_fix_defined_fast_path_linear()?;
    kernel_drop_offset_cache_linear()?;
    kernel_port_pending_count_for_linear()?;
    kernel_concrete_materialize_fast_path()?;
    kernel_lineage_map_iter_o1_per_call()?;
    kernel_next_btree_entry_stream_linear()?;
    kernel_frame_dispatch_no_vec_clone_linear()?;
    kernel_r3_02a_image_group1_classes_link_adj()?;
    kernel_chained_lazy_layers_linear()?;
    kernel_bf2_scaling_negative_controls()?;
    Ok(())
}

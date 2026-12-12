//! Hardware-PMU `1x -> 8x` scaling benchmarks for the adversarial audit fixes
//! across `zed-kernel` and `zed-num`:
//! 1. `analysis_ports` diamond closure DAG deduplication (`O(V + E)` vs `O(2^d)`).
//! 2. `remap_prims` `Prim::Classes` union-by-rank with `min_node` (`O(n log n)`).
//! 3. `type_test_dec` iterative 3-color cycle validation over diamond `ZEDTY` DAGs (`O(V + E)`).
//! 4. `keypath_prims` `KeyPathsKeys` over `PVec` (`O(n)` without redundant `to_vec`).
//! 5. `zed_num::rat_to_int_trunc` direct `Rat::trunc` delegation (`O(n)`).
//! 6. Explicit negative controls (`WorkLimitExceeded` and `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, ClassesMode, EvalConfig, EvalSession, IntRange, MemoryPorts, Prim, Term,
    TermArena, TermId, Value,
};
use zed_num::{Int, Rat, rat_to_int_trunc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct KernelCase {
    interner: Interner,
    arena: TermArena,
    atoms: BuiltinAtoms,
    env: BTreeMap<zed_intern::SymId, Value>,
    root: TermId,
}

fn eval_case(case: &KernelCase) -> Result<Value, zed_kernel::KernelError> {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &case.arena,
        case.env.clone(),
        &mut ports,
        case.atoms,
        EvalConfig::default(),
    )
    .with_interner(&case.interner);
    sess.eval(black_box(case.root))
}

fn assert_preferred_linear(rep: &ScalingReport) -> Result<(), Box<dyn std::error::Error>> {
    eprintln!(
        "[r9_audit_scaling] {}: work={:.2}x ({} -> {}, {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded preferred work ratio {:.2}x > {PREFERRED_RATIO}",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} exceeded preferred bytes ratio {br:.2}x > {PREFERRED_RATIO}",
            rep.name
        );
    }
    Ok(())
}

fn build_diamond_closure_dag(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let x = interner.intern("x");
    let v_x = arena.alloc(Term::Var(x));

    // Pre-build `n` independent depth-4 diamond closures in `env` (`O(n)` total size).
    // Each top closure has 2^4 = 16 static call paths that `cap_intern` deduplicates to 4.
    let mut env = BTreeMap::new();
    let k = interner.intern("k");
    let v_k = arena.alloc(Term::Var(k));
    let mut acc: Option<TermId> = None;

    for i in 0..n {
        let mut prev_sym = interner.intern(&format!("b_{i}_0"));
        let mut prev_val = Value::Closure(zed_kernel::Closure {
            params: vec![x],
            body: v_x,
            captures: BTreeMap::new(),
        });
        for lvl in 1..=4usize {
            let pv = arena.alloc(Term::Var(prev_sym));
            let c1 = arena.alloc(Term::App {
                callee: pv,
                args: vec![v_x],
            });
            let c2 = arena.alloc(Term::App {
                callee: pv,
                args: vec![v_x],
            });
            let body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![c1, c2],
            });
            let mut caps = BTreeMap::new();
            caps.insert(prev_sym, prev_val);
            prev_sym = interner.intern(&format!("b_{i}_{lvl}"));
            prev_val = Value::Closure(zed_kernel::Closure {
                params: vec![x],
                body,
                captures: caps,
            });
        }
        env.insert(prev_sym, prev_val);
        let top_v = arena.alloc(Term::Var(prev_sym));
        let call = arena.alloc(Term::App {
            callee: top_v,
            args: vec![v_k],
        });
        acc = Some(match acc {
            None => call,
            Some(prev) => arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![prev, call],
            }),
        });
    }

    let fam_body = acc.unwrap_or(v_k);
    let dom = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::zero(),
        Int::zero(),
    ))));
    let root = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: fam_body,
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env,
        root,
    }
}

fn build_classes_chain(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let mut pairs = Vec::with_capacity(n);
    for i in (0..n).rev() {
        pairs.push(Value::Tuple(vec![
            Value::Int(Int::from((i + 1) as i64)),
            Value::Int(Int::from(i as i64)),
        ]));
    }
    let t_edges = arena.alloc(Term::Lit(Value::Tuple(pairs)));
    let root = arena.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![t_edges],
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env: BTreeMap::new(),
        root,
    }
}

fn build_diamond_zedty_case(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // Build an acyclic diamond ZEDTY descriptor of `n + 1` nodes:
    // node `i` (`0 <= i < n`) = Union([i + 1, i + 1]), node `n` = Carrier(Int=2).
    let count = (n + 1) as u32;
    let mut buf = Vec::with_capacity(17 + n * 13 + 2);
    buf.extend_from_slice(b"ZEDTY\x01\x00\x00");
    buf.push(0u8);
    buf.extend_from_slice(&0u32.to_le_bytes());
    buf.extend_from_slice(&count.to_le_bytes());
    for i in 0..n {
        let next = (i + 1) as u32;
        buf.push(12u8); // Union
        buf.extend_from_slice(&2u32.to_le_bytes());
        buf.extend_from_slice(&next.to_le_bytes());
        buf.extend_from_slice(&next.to_le_bytes());
    }
    buf.push(0u8); // Carrier
    buf.push(2u8); // Int

    let t_spec = arena.alloc(Term::Lit(Value::Bytes(buf)));
    let t_val = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    let root = arena.alloc(Term::Prim {
        prim: Prim::TestIntervalSet,
        args: vec![t_spec, t_val],
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env: BTreeMap::new(),
        root,
    }
}

fn build_pvec_keys_case(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let elems: Vec<Value> = (0..n).map(|i| Value::Int(Int::from(i as i64))).collect();
    let t_tup = arena.alloc(Term::Lit(Value::Tuple(elems)));
    let t_extra = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let t_pvec = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![t_tup, t_extra],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![t_pvec],
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env: BTreeMap::new(),
        root,
    }
}

fn build_free_vars_comb(n: usize) -> (TermArena, TermId) {
    let mut interner = Interner::new();
    let mut arena = TermArena::new();
    let s0 = interner.intern("v0");
    let mut cur = arena.alloc(Term::Var(s0));
    for i in 1..n {
        let s = interner.intern(&format!("v{i}"));
        let vs = arena.alloc(Term::Var(s));
        cur = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![cur, vs],
        });
    }
    (arena, cur)
}

fn build_big_rats(n: usize) -> Vec<Rat> {
    let base = Int::pow2(120);
    let den = Int::pow2(60).add(&Int::from(13));
    (0..n)
        .map(|i| {
            let num = base.add(&Int::from((i as i64) * 97 + 5));
            let r = Rat::new(num, den.clone()).unwrap_or_else(|_| Rat::zero());
            if i % 2 == 0 { r } else { r.neg() }
        })
        .collect()
}

#[test]
fn audit_syntax_domains_num_kernel_pmu_scaling_and_negative_controls()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Diamond closure DAG eager-port-push detection: O(n) vs previous O(2^n).
    let dag_rep = check_scaling_allocating(
        "audit_diamond_closure_dag_64_to_512",
        64,
        3,
        build_diamond_closure_dag,
        |case| {
            let out = eval_case(case);
            assert!(out.is_ok());
            black_box(out.is_ok())
        },
    )?;
    assert_preferred_linear(&dag_rep)?;

    // 2. Prim::Classes union-by-rank descending chain: O(n log n) <= 9.0x.
    let cls_rep = check_scaling_allocating(
        "audit_classes_union_by_rank_256_to_2048",
        256,
        3,
        build_classes_chain,
        |case| {
            let ok = matches!(eval_case(case), Ok(Value::Family(ref m)) if m.len() == 1);
            assert!(ok);
            black_box(ok)
        },
    )?;
    assert_preferred_linear(&cls_rep)?;

    // 3. ZEDTY iterative 3-color cycle check over diamond DAG: strictly O(V + E).
    let zedty_rep = check_scaling_allocating(
        "audit_zedty_diamond_acyclic_256_to_2048",
        256,
        3,
        build_diamond_zedty_case,
        |case| {
            let out = eval_case(case);
            assert_eq!(out, Ok(Value::Bool(true)));
            black_box(out.is_ok())
        },
    )?;
    assert_preferred_linear(&zedty_rep)?;

    // 4. KeypathEntries on PVec (O(n) length without extra full to_vec clone).
    let pvec_rep = check_scaling_allocating(
        "audit_keypath_pvec_keys_256_to_2048",
        256,
        3,
        build_pvec_keys_case,
        |case| {
            let len = match eval_case(case) {
                Ok(Value::Tuple(ref xs)) => xs.len(),
                _ => 0,
            };
            assert!(len > 0);
            black_box(len)
        },
    )?;
    assert_preferred_linear(&pvec_rep)?;

    // 5. free_vars over N-variable expression comb: O(N) vs previous O(N^2)!
    let fv_rep = check_scaling_allocating(
        "audit_free_vars_comb_512_to_4096",
        512,
        3,
        build_free_vars_comb,
        |(arena, root)| {
            let fvs = zed_kernel::free_vars(arena, black_box(*root), &[]);
            assert!(fvs.len() >= 512);
            black_box(fvs.len())
        },
    )?;
    assert_preferred_linear(&fv_rep)?;

    // 6. rat_to_int_trunc direct Rat::trunc delegation across big rationals.
    let trunc_rep = check_scaling_allocating(
        "audit_rat_to_int_trunc_128_to_1024",
        128,
        3,
        build_big_rats,
        |rats| {
            let mut acc = 0i64;
            for r in rats {
                let q = rat_to_int_trunc(black_box(r));
                acc = acc.wrapping_add(i64::from(q.is_negative()));
            }
            black_box(acc)
        },
    )?;
    assert_preferred_linear(&trunc_rep)?;

    // 6. Negative controls: prove BOTH work-limit and ExpectZero fail closed.
    let quad = check_scaling(
        "audit_quadratic_negative_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "audit_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![0u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    Ok(())
}

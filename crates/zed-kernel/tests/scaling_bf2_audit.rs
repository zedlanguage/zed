#![forbid(unsafe_code)]
//! Strict hardware-PMU 1x-vs-8x scaling suite (Part 1) for BF-2 kernel audit
//! gaps (`A2-03` Take/Slice contiguous+sparse+PMap, `A2-14` `has_eager_port_push`,
//! `S2-14` lazy Count/Last/MapGet, and `S2-37` `intrinsic_fv_cache`).

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use zed_kernel::analysis::has_eager_port_push;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FamilyArena, FoldOp, FoldPolicy, GuardPos, KernelError,
    MemoryPorts, Prim, Term, TermArena, TermId, Value,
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

fn log_report(rep: &ScalingReport) {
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
}

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) {
    log_report(rep);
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

fn assert_sublinear(rep: &ScalingReport, max_ratio: f64, bytes: BytesExpectation) {
    log_report(rep);
    assert_eq!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio }),
        Ok(())
    );
    assert_eq!(rep.assert_bytes(bytes), Ok(()));
    assert!(rep.work_ratio <= max_ratio);
    if matches!(bytes, BytesExpectation::MustAllocate) {
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= max_ratio),
            "{} bytes ratio {:?} exceeded sublinear limit {:.2}x",
            rep.name,
            rep.bytes_ratio,
            max_ratio
        );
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

/// Builds a pre-populated `PMap` of `n` entries `(key_step * i -> i * val_mul)`
/// inside `FamilyArena` so timed closures measure ONLY lookups/slices.
fn build_prepopulated_pmap(
    n: usize,
    key_step: i64,
    val_mul: i64,
    atoms: BuiltinAtoms,
) -> (Value, FamilyArena) {
    let mut interner = Interner::new();
    let m_sym = interner.intern("m");
    let step_sym = interner.intern("t");
    let mut arena = TermArena::new();
    let init = arena.alloc(Term::Prim {
        prim: Prim::MapMake,
        args: vec![],
    });
    let mv = arena.alloc(Term::Var(m_sym));
    let tv = arena.alloc(Term::Var(step_sym));
    let ks = arena.alloc(Term::Lit(Value::Int(Int::from(key_step))));
    let vm = arena.alloc(Term::Lit(Value::Int(Int::from(val_mul))));
    let k_expr = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![tv, ks],
    });
    let v_expr = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![tv, vm],
    });
    let step = arena.alloc(Term::Prim {
        prim: Prim::MapSet,
        args: vec![mv, k_expr, v_expr],
    });
    let n_lit = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![tv, n_lit],
    });
    let gen_t = arena.alloc(Term::Gen {
        init,
        state_var: m_sym,
        step_var: Some(step_sym),
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let last_idx = arena.alloc(Term::Lit(Value::Int(Int::from((n as i64) - 1))));
    let root = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_t, last_idx],
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let pmap_val = match sess.eval_raw(root) {
        Ok(v) => v,
        Err(err) => {
            assert_eq!(Ok(()), Err(err));
            Value::Unit
        }
    };
    assert!(matches!(pmap_val, Value::Lazy(_)));
    let (_, families) = sess.into_parts();
    (pmap_val, families)
}

fn kernel_take_slice_contiguous_o1() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_take_slice_contiguous_o1",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k = interner.intern("k");
            let i = interner.intern("i");
            let f_sym = interner.intern("f");
            let t_sym = interner.intern("t");
            let s_sym = interner.intern("s");
            let mut arena = TermArena::new();

            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mul = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let f_body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![mul, one],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k,
                body: f_body,
            });
            let fv = arena.alloc(Term::Var(f_sym));
            let half = arena.alloc(Term::Lit(Value::Int(Int::from((n / 2) as i64))));
            let q1 = arena.alloc(Term::Lit(Value::Int(Int::from((n / 4) as i64))));
            let q3 = arena.alloc(Term::Lit(Value::Int(Int::from(((3 * n) / 4) as i64))));
            let take = arena.alloc(Term::Prim {
                prim: Prim::Take,
                args: vec![fv, half],
            });
            let slice = arena.alloc(Term::Prim {
                prim: Prim::Slice,
                args: vec![fv, q1, q3],
            });
            let tv = arena.alloc(Term::Var(t_sym));
            let sv = arena.alloc(Term::Var(s_sym));
            let iv = arena.alloc(Term::Var(i));
            let q1_i = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![q1, iv],
            });
            let t_at = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![tv, iv],
            });
            let s_at = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![sv, q1_i],
            });
            let sum_pair = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![t_at, s_at],
            });
            let probe_dom = alloc_range(&mut arena, 0, 64);
            let probes = arena.alloc(Term::Fam {
                domain: probe_dom,
                key_var: i,
                body: sum_pair,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let let_s = arena.alloc(Term::Let {
                name: s_sym,
                value: slice,
                body: fold,
            });
            let let_t = arena.alloc(Term::Let {
                name: t_sym,
                value: take,
                body: let_s,
            });
            let root = arena.alloc(Term::Let {
                name: f_sym,
                value: fam,
                body: let_t,
            });
            let lo = (n / 4) as i64;
            let expected: i64 = (0..64i64).map(|x| (3 * x + 1) + (3 * (lo + x) + 1)).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_shared,
    )?;
    assert_sublinear(&rep, 1.5, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_take_slice_sparse_n_lookups() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_take_slice_sparse_n_lookups",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let src_sym = interner.intern("src");
            let s_sym = interner.intern("s");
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
            let q1 = arena.alloc(Term::Lit(Value::Int(Int::from((n / 4) as i64))));
            let q3 = arena.alloc(Term::Lit(Value::Int(Int::from(((3 * n) / 4) as i64))));
            let slice = arena.alloc(Term::Prim {
                prim: Prim::Slice,
                args: vec![src_v, q1, q3],
            });
            let sv = arena.alloc(Term::Var(s_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
            let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
            let key = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![iv, two],
            });
            let cond = arena.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![key, sv],
            });
            let at_v = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![sv, key],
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
                name: s_sym,
                value: slice,
                body: fold,
            });
            let expected: i64 = ((n / 4)..((3 * n) / 4)).map(|x| x as i64).sum();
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

fn kernel_take_slice_pmap_rank_of_logn() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_take_slice_pmap_rank_of_logn",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let p_sym = interner.intern("p");
            let s_sym = interner.intern("s");
            let i_sym = interner.intern("i");
            let (pmap_val, families) = build_prepopulated_pmap(n, 2, 1, atoms);
            let mut env = BTreeMap::new();
            env.insert(p_sym, pmap_val);

            let mut arena = TermArena::new();
            let pv = arena.alloc(Term::Var(p_sym));
            let lo = n / 4;
            let hi = (3 * n) / 4;
            let lo_t = arena.alloc(Term::Lit(Value::Int(Int::from(lo as i64))));
            let hi_t = arena.alloc(Term::Lit(Value::Int(Int::from(hi as i64))));
            let slice = arena.alloc(Term::Prim {
                prim: Prim::Slice,
                args: vec![pv, lo_t, hi_t],
            });
            let sv = arena.alloc(Term::Var(s_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
            let idx = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![lo_t, iv],
            });
            let key = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![idx, two],
            });
            let at_v = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![sv, key],
            });
            let probe_dom = alloc_range(&mut arena, 0, 64);
            let probes = arena.alloc(Term::Fam {
                domain: probe_dom,
                key_var: i_sym,
                body: at_v,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let root = arena.alloc(Term::Let {
                name: s_sym,
                value: slice,
                body: fold,
            });
            let expected: i64 = (0..64i64).map(|x| lo as i64 + x).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families,
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_sublinear(&rep, 2.0, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_has_eager_port_push_shared_dag() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_has_eager_port_push_shared_dag",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let f_sym = interner.intern("f");
            let x_sym = interner.intern("x");
            let mut arena = TermArena::new();
            let mut cur = arena.alloc(Term::Var(x_sym));
            for _ in 0..n {
                cur = arena.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![cur, cur],
                });
            }
            let lam = arena.alloc(Term::Lambda {
                params: vec![x_sym],
                body: cur,
            });
            let fv = arena.alloc(Term::Var(f_sym));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let call = arena.alloc(Term::App {
                callee: fv,
                args: vec![one],
            });
            let root = arena.alloc(Term::Let {
                name: f_sym,
                value: lam,
                body: call,
            });
            (arena, root, MemoryPorts::new())
        },
        |(arena, root, ports)| {
            let res = has_eager_port_push(arena, *root, ports);
            assert!(!res);
            black_box(res)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_lazy_fam_count_and_last_o1() -> Result<(), BenchError> {
    let rep_count = check_scaling(
        "kernel_lazy_fam_count_o1",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k = interner.intern("k");
            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mul = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![mul, one],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k,
                body,
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![fam],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(n as i64)),
            }
        },
        run_eval_shared,
    )?;
    assert_sublinear(&rep_count, 1.5, BytesExpectation::MustAllocate);

    let rep_last = check_scaling(
        "kernel_lazy_fam_last_o1",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k = interner.intern("k");
            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mul = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![mul, one],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k,
                body,
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::Last,
                args: vec![fam],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(3 * ((n as i64) - 1) + 1)),
            }
        },
        run_eval_shared,
    )?;
    assert_sublinear(&rep_last, 1.5, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_lazy_pmap_fam_map_get_sublinear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_lazy_pmap_fam_map_get_sublinear",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let p_sym = interner.intern("p");
            let f_sym = interner.intern("f");
            let k_sym = interner.intern("k");
            let i_sym = interner.intern("i");
            let (pmap_val, families) = build_prepopulated_pmap(n, 1, 2, atoms);
            let mut env = BTreeMap::new();
            env.insert(p_sym, pmap_val);

            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k_sym));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let f_body = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k_sym,
                body: f_body,
            });
            let pv = arena.alloc(Term::Var(p_sym));
            let fv = arena.alloc(Term::Var(f_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let off = arena.alloc(Term::Lit(Value::Int(Int::from((n / 2) as i64))));
            let key = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![off, iv],
            });
            let pg = arena.alloc(Term::Prim {
                prim: Prim::MapGet,
                args: vec![pv, key],
            });
            let fg = arena.alloc(Term::Prim {
                prim: Prim::MapGet,
                args: vec![fv, key],
            });
            let sum_pair = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![pg, fg],
            });
            let probe_dom = alloc_range(&mut arena, 0, 64);
            let probes = arena.alloc(Term::Fam {
                domain: probe_dom,
                key_var: i_sym,
                body: sum_pair,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let root = arena.alloc(Term::Let {
                name: f_sym,
                value: fam,
                body: fold,
            });
            let base = (n / 2) as i64;
            let expected: i64 = (0..64i64).map(|x| 5 * (base + x)).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families,
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_sublinear(&rep, 2.0, BytesExpectation::MustAllocate);
    Ok(())
}

fn kernel_lambda_intrinsic_fv_cache_linear() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_lambda_intrinsic_fv_cache_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k_sym = interner.intern("k");
            let x_sym = interner.intern("x");
            let mut arena = TermArena::new();

            let xv = arena.alloc(Term::Var(x_sym));
            let kv = arena.alloc(Term::Var(k_sym));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mut dead = xv;
            for _ in 0..n {
                dead = arena.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![dead, one],
                });
            }
            let fls = arena.alloc(Term::Lit(Value::Bool(false)));
            let live = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![xv, kv],
            });
            let body = arena.alloc(Term::If {
                cond: fls,
                then_br: dead,
                else_br: live,
            });
            let lam = arena.alloc(Term::Lambda {
                params: vec![x_sym],
                body,
            });
            let call = arena.alloc(Term::App {
                callee: lam,
                args: vec![one],
            });
            let dom = alloc_range(&mut arena, 0, n as i64);
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k_sym,
                body: call,
            });
            let root = alloc_sum_fold(&mut arena, fam);
            let expected = (n as i64) * ((n as i64) + 1) / 2;
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_shared,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

#[test]
fn scaling_bf2_audit_suite() -> Result<(), BenchError> {
    kernel_take_slice_contiguous_o1()?;
    kernel_take_slice_sparse_n_lookups()?;
    kernel_take_slice_pmap_rank_of_logn()?;
    kernel_has_eager_port_push_shared_dag()?;
    kernel_lazy_fam_count_and_last_o1()?;
    kernel_lazy_pmap_fam_map_get_sublinear()?;
    kernel_lambda_intrinsic_fv_cache_linear()?;
    Ok(())
}

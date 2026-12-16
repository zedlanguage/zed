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

#[path = "scaling_bf2_audit/cases.rs"]
mod cases;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

pub(crate) struct EvalFixture {
    pub(crate) arena: TermArena,
    pub(crate) root: TermId,
    pub(crate) atoms: BuiltinAtoms,
    pub(crate) env: BTreeMap<SymId, Value>,
    pub(crate) families: FamilyArena,
    pub(crate) expected: Value,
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

pub(crate) fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) {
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

pub(crate) fn assert_sublinear(rep: &ScalingReport, max_ratio: f64, bytes: BytesExpectation) {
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

pub(crate) fn run_eval_shared(fx: &EvalFixture) -> SharedOut {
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

pub(crate) fn run_eval_fresh(fx: EvalFixture) -> FreshOut {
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

pub(crate) fn alloc_range(arena: &mut TermArena, start: i64, end: i64) -> TermId {
    let s = arena.alloc(Term::Lit(Value::Int(Int::from(start))));
    let e = arena.alloc(Term::Lit(Value::Int(Int::from(end))));
    arena.alloc(Term::Range {
        start: s,
        end: Some(e),
        inclusive: false,
    })
}

pub(crate) fn alloc_sum_fold(arena: &mut TermArena, source: TermId) -> TermId {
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
pub(crate) fn build_prepopulated_pmap(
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

#[test]
fn scaling_bf2_audit_suite() -> Result<(), BenchError> {
    kernel_take_slice_contiguous_o1()?;
    kernel_take_slice_sparse_n_lookups()?;
    cases::kernel_take_slice_pmap_rank_of_logn()?;
    cases::kernel_has_eager_port_push_shared_dag()?;
    cases::kernel_lazy_fam_count_and_last_o1()?;
    cases::kernel_lazy_pmap_fam_map_get_sublinear()?;
    cases::kernel_lambda_intrinsic_fv_cache_linear()?;
    Ok(())
}

#[test]
fn scaling_bf2_audit_negative_controls() -> Result<(), BenchError> {
    let quad = check_scaling(
        "bf2_audit_neg_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "bf2_audit_neg_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| black_box(vec![1u8; n * 32].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

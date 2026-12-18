//! Core-0 Hardware-PMU `1x -> 8x` scaling, zero-leak discipline, and
//! fail-closed negative controls for `crates/zed-kernel/**`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, allocated_bytes, black_box, check_scaling, check_scaling_allocating,
};
use zed_intern::{Interner, SymId};
use zed_kernel::family::flatten_keypaths;
use zed_kernel::interval_set::KERNEL_INTERVAL_SET_MAGIC;
use zed_kernel::type_test::eval_type_test;
use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FamilyArena, MemoryPorts, Term, TermArena,
    TermId, Value,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static TEST_LOCK: Mutex<()> = Mutex::new(());

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

struct KernelCase {
    interner: Interner,
    arena: TermArena,
    atoms: BuiltinAtoms,
    env: BTreeMap<SymId, Value>,
    root: TermId,
}

fn eval_case(case: &KernelCase) -> Value {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &case.arena,
        case.env.clone(),
        &mut ports,
        case.atoms,
        EvalConfig::default(),
    )
    .with_interner(&case.interner);
    sess.eval(black_box(case.root)).unwrap_or(Value::Unit)
}

fn build_top_down_discard_chain(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let mut cur = iv(1);
    for i in (0..n).rev() {
        let mut m = BTreeMap::new();
        m.insert(iv(i as i64), cur);
        cur = Value::Family(m);
    }
    let src = arena.alloc(Term::Lit(cur));
    let kv = interner.intern("k");
    let vv = interner.intern("v");
    let pred = arena.alloc(Term::Lit(Value::Bool(true)));
    let root = arena.alloc(Term::Discard {
        source: src,
        key_var: kv,
        val_var: vv,
        pred,
        mode: DiscardMode::TopDown,
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env: BTreeMap::new(),
        root,
    }
}

fn build_flatten_deep_chain(n: usize) -> BTreeMap<Value, Value> {
    let mut cur = BTreeMap::new();
    cur.insert(iv(n as i64), Value::Family(BTreeMap::new()));
    for i in (0..n).rev() {
        let mut next = BTreeMap::new();
        next.insert(iv(i as i64), Value::Family(cur));
        cur = next;
    }
    cur
}

fn build_bimap_inv_case(n: usize) -> KernelCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let mut m = BTreeMap::new();
    for i in 0..n {
        m.insert(iv(i as i64), iv((i as i64) + 10_000));
    }
    let f_inv = interner.intern("inv");
    let src = arena.alloc(Term::Lit(Value::Family(m)));
    let root = arena.alloc(Term::Field {
        target: src,
        field: f_inv,
    });
    KernelCase {
        interner,
        arena,
        atoms,
        env: BTreeMap::new(),
        root,
    }
}

struct IntervalTestFixture {
    arena: FamilyArena,
    blob: Vec<u8>,
    probes: Vec<Value>,
}

fn build_interval_test_fixture(n: usize) -> IntervalTestFixture {
    let mut blob = Vec::with_capacity(16 + n * 16);
    blob.extend_from_slice(KERNEL_INTERVAL_SET_MAGIC);
    blob.extend_from_slice(&[0, 0, 0, 0]);
    blob.extend_from_slice(&(n as u32).to_le_bytes());
    for i in 0..n {
        let lo = (i as i64) * 4;
        let hi = lo + 2;
        blob.extend_from_slice(&lo.to_le_bytes());
        blob.extend_from_slice(&hi.to_le_bytes());
    }
    let probes = (0..256)
        .map(|k| iv((((k * 7) % n) as i64) * 4 + 1))
        .collect();
    IntervalTestFixture {
        arena: FamilyArena::new(),
        blob,
        probes,
    }
}

fn assert_linear_alloc(
    rep: &ScalingReport,
    max_work: f64,
) -> Result<(), Box<dyn std::error::Error>> {
    eprintln!(
        "[audit_kernel_completeness_pmu] {}: work={:.2}x ({} -> {}, {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work}",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {br:.2}x > {PREFERRED_RATIO}",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn zero_leak_steady_allocation_discipline() {
    let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let case = build_bimap_inv_case(64);
    let _ = eval_case(&case);
    let b0 = allocated_bytes();
    let out1 = eval_case(&case);
    let b1 = allocated_bytes();
    let out2 = eval_case(&case);
    let b2 = allocated_bytes();
    assert_eq!(out1, out2);
    let d1 = b1.saturating_sub(b0);
    let d2 = b2.saturating_sub(b1);
    assert!(d1 > 0 && d2 > 0, "expected real evaluation allocations");
    assert_eq!(
        d1, d2,
        "steady-state per-eval allocation drifted across runs: {d1} vs {d2}"
    );
}

#[test]
fn core0_pmu_kernel_completeness_scaling_and_negative_controls()
-> Result<(), Box<dyn std::error::Error>> {
    let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    const RUNS: usize = 3;

    let r_disc = check_scaling_allocating(
        "discard_top_down_chain_o_n",
        64,
        RUNS,
        build_top_down_discard_chain,
        |c| black_box(eval_case(c)),
    )?;
    assert_linear_alloc(&r_disc, PREFERRED_RATIO)?;

    let r_flat = check_scaling_allocating(
        "flatten_keypaths_deep_o_d",
        64,
        RUNS,
        build_flatten_deep_chain,
        |m| black_box(flatten_keypaths(black_box(m))),
    )?;
    assert_linear_alloc(&r_flat, PREFERRED_RATIO)?;

    let r_bimap = check_scaling_allocating(
        "bimap_field_inv_o_n_log_n",
        64,
        RUNS,
        build_bimap_inv_case,
        |c| black_box(eval_case(c)),
    )?;
    assert_linear_alloc(&r_bimap, 10.45)?;

    let r_is = check_scaling(
        "eval_type_test_zedis_o_log_n_zero_alloc",
        256,
        RUNS,
        build_interval_test_fixture,
        |fx| {
            let mut hits = 0usize;
            for p in &fx.probes {
                if eval_type_test(&fx.arena, &fx.blob, p) == Ok(Value::Bool(true)) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "[audit_kernel_completeness_pmu] {}: work={:.2}x ({} -> {}, {:?}), bytes={:?} ({} -> {} B)",
        r_is.name,
        r_is.work_ratio,
        r_is.work_small,
        r_is.work_large,
        r_is.metric,
        r_is.bytes_ratio,
        r_is.bytes_small,
        r_is.bytes_large,
    );
    assert!(
        r_is.work_ratio <= 2.0,
        "O(log n) interval test exceeded 2.0x: {:.2}x",
        r_is.work_ratio
    );
    r_is.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1: quadratic O(n^2) work fails closed under Linear expectation.
    let quad_res = check_scaling(
        "neg_control_quadratic_work",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {quad_res:?}"
    );

    // Negative control 2: unexpected heap allocation fails closed under ExpectZero.
    let alloc_neg = check_scaling_allocating(
        "neg_control_unexpected_alloc",
        32,
        RUNS,
        |n| n,
        |&n| black_box(vec![1u64; black_box(n)]),
    )?;
    let alloc_res = alloc_neg.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        alloc_res.is_err(),
        "expected ExpectZero failure on allocating negative control, got {alloc_res:?}"
    );

    Ok(())
}

#![forbid(unsafe_code)]
//! Adversarial soundness regressions and hardware-PMU `1x -> 8x` scaling proof
//! for `zed-kernel` `@memoized` `Array` (`PVec`) vs `Tuple` key separation
//! (`BUG-1`).

use std::collections::BTreeMap;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncMemoTable, MemoryPorts, Prim, Term, TermArena,
    TermId, Value,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

/// Builds a canonical `ZEDTY\x01\x00\x00` descriptor testing carrier code `7`
/// (`Array` / `PVec`), which is `true` for `Value::Lazy(PVec)` and `false` for
/// `Value::Tuple`.
fn array_carrier_type_test_spec() -> Vec<u8> {
    let mut bytes = Vec::with_capacity(19);
    bytes.extend_from_slice(b"ZEDTY\x01\x00\x00");
    bytes.push(0); // not negated
    bytes.extend_from_slice(&0u32.to_le_bytes()); // root = node 0
    bytes.extend_from_slice(&1u32.to_le_bytes()); // count = 1
    bytes.push(0); // KTypeNode::Carrier
    bytes.push(7); // carrier code 7 = Array (PVec)
    bytes
}

/// Builds a `Term` evaluating `if (scrutinee is Array) then arr_val else tup_val`.
fn if_is_array(arena: &mut TermArena, scrutinee: TermId, arr_val: i64, tup_val: i64) -> TermId {
    let spec = arena.alloc(Term::Lit(Value::Bytes(array_carrier_type_test_spec())));
    let is_arr = arena.alloc(Term::Prim {
        prim: Prim::TestIntervalSet,
        args: vec![spec, scrutinee],
    });
    let then_br = arena.alloc(Term::Lit(Value::Int(Int::from(arr_val))));
    let else_br = arena.alloc(Term::Lit(Value::Int(Int::from(tup_val))));
    arena.alloc(Term::If {
        cond: is_arr,
        then_br,
        else_br,
    })
}

/// Regression for BUG-1: `@memoized` function distinguishing `PVec([1, 2])`
/// from `Tuple(1, 2)` via `is Array` MUST NOT collide on cache key digest.
#[test]
fn memoized_array_vs_tuple_no_hash_collision() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let f = interner.intern("f");
    let mut arena = TermArena::new();

    // f(x) = if (x is Array) then 1 else 2
    let vx = arena.alloc(Term::Var(x));
    let body = if_is_array(&mut arena, vx, 1, 2);
    let lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body,
    });

    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let c2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let single = arena.alloc(Term::Tuple(vec![c1]));
    let arr_arg = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![single, c2],
    });
    let tup_arg = arena.alloc(Term::Tuple(vec![c1, c2]));

    let vf = arena.alloc(Term::Var(f));
    let call_arr1 = arena.alloc(Term::App {
        callee: vf,
        args: vec![arr_arg],
    });
    let call_tup1 = arena.alloc(Term::App {
        callee: vf,
        args: vec![tup_arg],
    });
    let call_arr2 = arena.alloc(Term::App {
        callee: vf,
        args: vec![arr_arg],
    });
    let call_tup2 = arena.alloc(Term::App {
        callee: vf,
        args: vec![tup_arg],
    });
    let results = arena.alloc(Term::Tuple(vec![
        call_arr1, call_tup1, call_arr2, call_tup2,
    ]));
    let root = arena.alloc(Term::Let {
        name: f,
        value: lam,
        body: results,
    });

    let mut table = FuncMemoTable::new();
    table.fn_bodies.insert(body, 0);

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_memo(table);

    let got = sess.eval(root);
    assert_eq!(
        got,
        Ok(Value::Tuple(vec![
            Value::Int(Int::from(1)),
            Value::Int(Int::from(2)),
            Value::Int(Int::from(1)),
            Value::Int(Int::from(2)),
        ])),
        "PVec [1, 2] and Tuple (1, 2) must not collide in @memoized cache"
    );
    assert_eq!(sess.memo_stats(), (2, 2));
}

/// Regression for BUG-1 inside closure captures: two closures sharing the same
/// `@memoized` body `TermId` but capturing `PVec([1, 2])` vs `Tuple(1, 2)`
/// must not collide.
#[test]
fn memoized_captured_array_vs_tuple_no_collision() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let cap = interner.intern("cap");
    let x = interner.intern("x");
    let make_fn = interner.intern("make_fn");
    let f_arr = interner.intern("f_arr");
    let f_tup = interner.intern("f_tup");
    let mut arena = TermArena::new();

    let vcap = arena.alloc(Term::Var(cap));
    let inner_body = if_is_array(&mut arena, vcap, 10, 20);
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: inner_body,
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![cap],
        body: inner_lam,
    });

    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let c2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let single = arena.alloc(Term::Tuple(vec![c1]));
    let arr_val = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![single, c2],
    });
    let tup_val = arena.alloc(Term::Tuple(vec![c1, c2]));

    let vmake = arena.alloc(Term::Var(make_fn));
    let mk_arr = arena.alloc(Term::App {
        callee: vmake,
        args: vec![arr_val],
    });
    let mk_tup = arena.alloc(Term::App {
        callee: vmake,
        args: vec![tup_val],
    });
    let vf_arr = arena.alloc(Term::Var(f_arr));
    let vf_tup = arena.alloc(Term::Var(f_tup));
    let call_a = arena.alloc(Term::App {
        callee: vf_arr,
        args: vec![c1],
    });
    let call_t = arena.alloc(Term::App {
        callee: vf_tup,
        args: vec![c1],
    });
    let pair = arena.alloc(Term::Tuple(vec![call_a, call_t]));
    let let_tup = arena.alloc(Term::Let {
        name: f_tup,
        value: mk_tup,
        body: pair,
    });
    let let_arr = arena.alloc(Term::Let {
        name: f_arr,
        value: mk_arr,
        body: let_tup,
    });
    let root = arena.alloc(Term::Let {
        name: make_fn,
        value: outer_lam,
        body: let_arr,
    });

    let mut table = FuncMemoTable::new();
    table.fn_bodies.insert(inner_body, 0);

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_memo(table);

    assert_eq!(
        sess.eval(root),
        Ok(Value::Tuple(vec![
            Value::Int(Int::from(10)),
            Value::Int(Int::from(20)),
        ]))
    );
    assert_eq!(sess.memo_stats(), (0, 2));
}

fn assert_linear(rep: &ScalingReport) {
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
    assert_eq!(rep.assert_bytes(BytesExpectation::MustAllocate), Ok(()));
    assert!(!rep.above_preferred);
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

/// Hardware-PMU `1x -> 8x` scaling proof that `@memoized` `PVec` key hashing is
/// strictly `O(n)` in instructions and heap bytes, plus a negative control
/// proving an `O(n^2)` workload fails `check_scaling`.
#[test]
fn memoized_pvec_key_hash_scales_linearly_with_negative_control()
-> Result<(), Box<dyn std::error::Error>> {
    struct MemoFixture {
        arena: TermArena,
        root: TermId,
        atoms: BuiltinAtoms,
        interner: Interner,
        table: FuncMemoTable,
    }

    let build = |n: usize| -> MemoFixture {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let x = interner.intern("x");
        let f = interner.intern("f");
        let mut arena = TermArena::new();

        let vx = arena.alloc(Term::Var(x));
        let body = arena.alloc(Term::Prim {
            prim: Prim::ArrayLen,
            args: vec![vx],
        });
        let lam = arena.alloc(Term::Lambda {
            params: vec![x],
            body,
        });
        let prefix: Vec<_> = (0..n.saturating_sub(1))
            .map(|i| arena.alloc(Term::Lit(Value::Int(Int::from(i as i64)))))
            .collect();
        let last = arena.alloc(Term::Lit(Value::Int(Int::from(n as i64))));
        let tup_prefix = arena.alloc(Term::Tuple(prefix));
        let arr = arena.alloc(Term::Prim {
            prim: Prim::ArrayPush,
            args: vec![tup_prefix, last],
        });
        let vf = arena.alloc(Term::Var(f));
        let c1 = arena.alloc(Term::App {
            callee: vf,
            args: vec![arr],
        });
        let c2 = arena.alloc(Term::App {
            callee: vf,
            args: vec![arr],
        });
        let sum = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![c1, c2],
        });
        let root = arena.alloc(Term::Let {
            name: f,
            value: lam,
            body: sum,
        });
        let mut table = FuncMemoTable::new();
        table.fn_bodies.insert(body, 0);
        MemoFixture {
            arena,
            root,
            atoms,
            interner,
            table,
        }
    };

    let rep = check_scaling("kernel_memo_pvec_hash_linear", 256, 5, build, |fx| {
        let mut ports = MemoryPorts::new();
        let mut sess = EvalSession::new(
            &fx.arena,
            BTreeMap::new(),
            &mut ports,
            fx.atoms,
            EvalConfig::default(),
        )
        .with_interner(&fx.interner)
        .with_func_memo(fx.table.clone());
        let out = sess.eval(fx.root);
        black_box((out, sess.memo_stats()))
    })?;
    assert_linear(&rep);

    // Negative control: quadratic O(n^2) workload MUST fail check_scaling.
    let neg = check_scaling(
        "kernel_memo_negative_control_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control must reject O(n^2) scaling, got: {neg:?}"
    );
    Ok(())
}

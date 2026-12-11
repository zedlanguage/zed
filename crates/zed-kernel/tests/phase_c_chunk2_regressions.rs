//! Phase C Chunk 2 regression tests for `zed-kernel`:
//! 1. Strictly iterative `known_domain_len` handles 15,000-deep `Take`/`Drop`/`Slice`
//!    chains over finite AND infinite ranges on a tiny 256 KiB stack without stack overflow.
//! 2. Exact boundary semantics for `Take`/`Drop`/`Slice` compositions over finite and
//!    unbounded ranges (empty slices, excess drops, drop-below-infinite, take-over-drop-infinite).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, IntRange, KernelError, MemoryPorts, Prim, Term,
    TermArena, Value,
};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

fn eval_count_chain(depth: usize, infinite_base: bool) -> Result<Value, KernelError> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let base_range = if infinite_base {
        IntRange::open(Int::zero())
    } else {
        IntRange::half_open(Int::zero(), Int::from(1_000_000))
    };
    let mut cur = arena.alloc(Term::Lit(Value::Range(base_range)));
    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let c_lim = arena.alloc(Term::Lit(Value::Int(Int::from(500_000))));
    let c_lo = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let c_hi = arena.alloc(Term::Lit(Value::Int(Int::from(400_000))));

    // Innermost drop chain over base, then take/slice wrapper chain.
    for i in 0..depth {
        cur = match i % 3 {
            0 => arena.alloc(Term::Prim {
                prim: Prim::Drop,
                args: vec![cur, c1],
            }),
            1 => arena.alloc(Term::Prim {
                prim: Prim::Take,
                args: vec![cur, c_lim],
            }),
            _ => arena.alloc(Term::Prim {
                prim: Prim::Slice,
                args: vec![cur, c_lo, c_hi],
            }),
        };
    }
    if infinite_base {
        // Ensure finite outer bound after arbitrary inner drops on an infinite range.
        let c10 = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
        cur = arena.alloc(Term::Prim {
            prim: Prim::Take,
            args: vec![cur, c10],
        });
    }
    let root = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![cur],
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    sess.eval(root)
}

#[test]
fn deep_take_drop_slice_known_domain_len_is_stack_safe_on_256kib() -> TestRes {
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            // 15,000 nested Drop/Take/Slice frames on a 256 KiB stack would overflow
            // any recursive `known_domain_len`; iterative stack finishes in O(depth).
            let res_fin = eval_count_chain(15_000, false);
            assert!(matches!(res_fin, Ok(Value::Int(ref n)) if n.to_i64() == Some(395_001)));

            let res_inf = eval_count_chain(15_000, true);
            assert!(matches!(res_inf, Ok(Value::Int(ref n)) if n.to_i64() == Some(10)));
        })?;
    handle
        .join()
        .map_err(|_| "deep known_domain_len thread panicked")?;
    Ok(())
}

#[test]
fn take_drop_slice_known_domain_len_handles_infinite_and_edge_bounds() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let inf = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::zero()))));
    let fin = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::zero(),
        Int::from(5),
    ))));
    let c3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let c7 = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let c20 = arena.alloc(Term::Lit(Value::Int(Int::from(20))));

    // Slice(3, 7) over Drop(20) over InfiniteRange == 4.
    let drop_inf = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![inf, c20],
    });
    let slice_inf = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![drop_inf, c3, c7],
    });
    let cnt_slice_inf = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![slice_inf],
    });

    // Drop(20) over finite range of len 5 == 0.
    let drop_excess = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![fin, c20],
    });
    let cnt_drop_excess = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![drop_excess],
    });

    // Inverted Slice(7, 3) over InfiniteRange == 0.
    let inv_slice = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![inf, c7, c3],
    });
    let cnt_inv_slice = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![inv_slice],
    });

    // Bare Drop(20) over InfiniteRange is still UnboundedFamily on count.
    let cnt_unbounded = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![drop_inf],
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(sess.eval(cnt_slice_inf)?, Value::Int(Int::from(4)));
    assert_eq!(sess.eval(cnt_drop_excess)?, Value::Int(Int::zero()));
    assert_eq!(sess.eval(cnt_inv_slice)?, Value::Int(Int::zero()));
    assert!(matches!(
        sess.eval(cnt_unbounded),
        Err(KernelError::UnboundedFamily("count"))
    ));
    Ok(())
}

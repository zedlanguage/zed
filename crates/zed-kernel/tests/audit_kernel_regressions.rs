//! Regression tests for confirmed `zed-kernel` audit findings.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncMemoTable, KernelError, MemoryPorts, Prim, Term,
    TermArena, Value, eval_prim_cast,
};
use zed_num::{CanonF64, Int};

type TestRes = Result<(), Box<dyn std::error::Error>>;

const ZEDTY_MAGIC: &[u8; 8] = b"ZEDTY\x01\x00\x00";

/// Bug K1: `@memoized` cache keys omit captured `Value::Closure` values, causing
/// two distinct memoized closures with the same body `TermId` but different
/// captured function values to collide in the cache and return stale results.
#[test]
fn memo_captured_closures_do_not_collide() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f_sym = interner.intern("f");
    let x_sym = interner.intern("x");
    let make_sym = interner.intern("make_memo");
    let m1_sym = interner.intern("m1");
    let m2_sym = interner.intern("m2");

    let mut arena = TermArena::new();
    let vf = arena.alloc(Term::Var(f_sym));
    let vx = arena.alloc(Term::Var(x_sym));
    let vmake = arena.alloc(Term::Var(make_sym));
    let vm1 = arena.alloc(Term::Var(m1_sym));
    let vm2 = arena.alloc(Term::Var(m2_sym));
    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let c100 = arena.alloc(Term::Lit(Value::Int(Int::from(100))));
    let c5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));

    // Inner @memoized body: f(x)
    let memo_body = arena.alloc(Term::App {
        callee: vf,
        args: vec![vx],
    });
    let memo_lam = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: memo_body,
    });
    let make_memo_lam = arena.alloc(Term::Lambda {
        params: vec![f_sym],
        body: memo_lam,
    });

    // Two distinct closures: |x| x + 1 and |x| x + 100
    let add1_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vx, c1],
    });
    let add1 = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: add1_body,
    });
    let add100_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vx, c100],
    });
    let add100 = arena.alloc(Term::Lambda {
        params: vec![x_sym],
        body: add100_body,
    });

    // let make_memo = |f| (@memoized |x| f(x)) in
    // let m1 = make_memo(|x| x + 1) in
    // let m2 = make_memo(|x| x + 100) in
    // (m1(5), m2(5))
    let call_m1 = arena.alloc(Term::App {
        callee: vm1,
        args: vec![c5],
    });
    let call_m2 = arena.alloc(Term::App {
        callee: vm2,
        args: vec![c5],
    });
    let pair = arena.alloc(Term::Tuple(vec![call_m1, call_m2]));
    let mk_m2 = arena.alloc(Term::App {
        callee: vmake,
        args: vec![add100],
    });
    let let_m2 = arena.alloc(Term::Let {
        name: m2_sym,
        value: mk_m2,
        body: pair,
    });
    let mk_m1 = arena.alloc(Term::App {
        callee: vmake,
        args: vec![add1],
    });
    let let_m1 = arena.alloc(Term::Let {
        name: m1_sym,
        value: mk_m1,
        body: let_m2,
    });
    let root = arena.alloc(Term::Let {
        name: make_sym,
        value: make_memo_lam,
        body: let_m1,
    });

    let mut table = FuncMemoTable::new();
    table.fn_bodies.insert(memo_body, 0);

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

    let res = sess.eval(root)?;
    assert_eq!(
        res,
        Value::Tuple(vec![Value::Int(Int::from(6)), Value::Int(Int::from(105)),])
    );
    Ok(())
}

/// Bug K2: `decode_record` accepts duplicate field `SymId`s in a `ZEDTY`
/// `Record` descriptor, bypassing the closed-record field count check.
#[test]
fn zedty_duplicate_record_field_is_rejected() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_sym = interner.intern("k");
    let extra_sym = interner.intern("extra");

    // Node 0: Carrier(Int = 2)
    // Node 1: Closed Record { k: Node(0), k: Node(0) } (duplicate field!)
    let mut bytes = Vec::new();
    bytes.extend_from_slice(ZEDTY_MAGIC);
    bytes.push(0); // flags: not negated
    bytes.extend_from_slice(&1u32.to_le_bytes()); // root = 1
    bytes.extend_from_slice(&2u32.to_le_bytes()); // count = 2
    // Node 0: tag=0 (Carrier), code=2 (Int)
    bytes.push(0);
    bytes.push(2);
    // Node 1: tag=10 (Record), open=0 (closed), len=2, (k, 0), (k, 0)
    bytes.push(10);
    bytes.push(0);
    bytes.extend_from_slice(&2u32.to_le_bytes());
    bytes.extend_from_slice(&k_sym.0.to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());
    bytes.extend_from_slice(&k_sym.0.to_le_bytes());
    bytes.extend_from_slice(&0u32.to_le_bytes());

    let mut rec = BTreeMap::new();
    rec.insert(k_sym, Value::Int(Int::from(1)));
    rec.insert(extra_sym, Value::Str("unexpected".to_owned()));

    let mut arena = TermArena::new();
    let t_spec = arena.alloc(Term::Lit(Value::Bytes(bytes)));
    let t_rec = arena.alloc(Term::Lit(Value::Record(rec)));
    let t_test = arena.alloc(Term::Prim {
        prim: Prim::TestIntervalSet,
        args: vec![t_spec, t_rec],
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(
        sess.eval(t_test),
        Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet,
        })
    );
}

/// Bug K3: `eval_cast_float_format` and `start_prim_refine` fail to merge
/// multiple failure atoms into `#errs(...)` and swallow sibling `TypeMismatch`.
#[test]
fn cast_float_format_and_refine_merge_atoms_and_check_sibling_types() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_a = Value::atom(atoms.div_by_zero);
    let err_b = Value::atom(atoms.not_found);
    let expected_merged = Value::Atom {
        name: atoms.errs,
        payload: vec![Value::Family(BTreeMap::from([
            (err_a.clone(), err_a.clone()),
            (err_b.clone(), err_b.clone()),
        ]))],
    };

    // CastFloatFormat: two atoms must merge into #errs(...)
    assert_eq!(
        eval_prim_cast(
            Prim::CastFloatFormat,
            &[err_a.clone(), err_b.clone()],
            atoms,
        ),
        Ok(expected_merged.clone())
    );
    // CastFloatFormat: invalid sibling operand must report TypeMismatch
    assert_eq!(
        eval_prim_cast(
            Prim::CastFloatFormat,
            &[err_a.clone(), Value::Str("bad_fmt".to_owned())],
            atoms,
        ),
        Err(KernelError::TypeMismatch {
            prim: Prim::CastFloatFormat,
        })
    );
    assert_eq!(
        eval_prim_cast(
            Prim::CastFloatFormat,
            &[Value::Str("bad_val".to_owned()), err_b.clone()],
            atoms,
        ),
        Err(KernelError::TypeMismatch {
            prim: Prim::CastFloatFormat,
        })
    );

    // Refine: two atoms must merge, and invalid sibling pred must report TypeMismatch
    let mut arena = TermArena::new();
    let ta = arena.alloc(Term::Lit(err_a.clone()));
    let tb = arena.alloc(Term::Lit(err_b.clone()));
    let t_int = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    let refine_two_atoms = arena.alloc(Term::Prim {
        prim: Prim::Refine,
        args: vec![ta, tb],
    });
    let refine_bad_pred = arena.alloc(Term::Prim {
        prim: Prim::Refine,
        args: vec![ta, t_int],
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(sess.eval(refine_two_atoms)?, expected_merged);
    assert_eq!(
        sess.eval(refine_bad_pred),
        Err(KernelError::TypeMismatch { prim: Prim::Refine })
    );

    // CastFloatFormat sanity: normal call still works
    assert_eq!(
        eval_prim_cast(
            Prim::CastFloatFormat,
            &[Value::F64(CanonF64::new(1.5)), Value::Int(Int::from(0))],
            atoms,
        )?,
        Value::F64(CanonF64::new(1.5))
    );
    Ok(())
}

/// Bug K4: `apply_var_index_fast` dispatches `Prim::At` on `Value::Lazy(fid)`
/// directly to `demand_lookup` without checking `families.is_family_value`, so
/// `At(var_pvec, 0)` returns `#notFound` instead of `Err(TypeMismatch)` (unlike
/// the non-variable path `eval_prim_at`).
#[test]
fn borrowed_var_at_on_pvec_reports_type_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let v_sym = interner.intern("v");

    let mut arena = TermArena::new();
    let vv = arena.alloc(Term::Var(v_sym));
    let c0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let empty_arr = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: vec![],
    });
    let at_body = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![vv, c0],
    });
    let let_at = arena.alloc(Term::Let {
        name: v_sym,
        value: empty_arr,
        body: at_body,
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert_eq!(
        sess.eval(let_at),
        Err(KernelError::TypeMismatch { prim: Prim::At })
    );
    Ok(())
}

/// Bug K5: `Prim::Take`, `Prim::Drop`, and `Prim::Slice` fail with `TypeMismatch`
/// on arbitrary-precision negative `Value::Int` counts below `i64::MIN` instead of
/// clamping negative BigInts to 0 (inconsistent with negative `i64` counts).
#[test]
fn family_take_drop_slice_clamp_negative_bigint_counts() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0i64))));
    let five = arena.alloc(Term::Lit(Value::Int(Int::from(5i64))));
    let r05 = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let big_neg = Int::from(i64::MAX).mul(&Int::from(i64::MAX)).neg();
    let neg_term = arena.alloc(Term::Lit(Value::Int(big_neg)));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3i64))));

    let take_neg = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r05, neg_term],
    });
    let drop_neg = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![r05, neg_term],
    });
    let slice_neg_start = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r05, neg_term, three],
    });
    let take_three = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r05, three],
    });

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let all_five = sess.eval(r05)?;
    let first_three = sess.eval(take_three)?;
    assert_eq!(sess.eval(take_neg)?, Value::Family(BTreeMap::new()));
    assert_eq!(sess.eval(drop_neg)?, all_five);
    assert_eq!(sess.eval(slice_neg_start)?, first_three);
    Ok(())
}

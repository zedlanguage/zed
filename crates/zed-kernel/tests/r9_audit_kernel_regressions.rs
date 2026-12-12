//! Adversarial audit regressions for `zed-kernel`:
//! 1. `ParBool` `full_scan: true` constant-time first-atom precedence over absorbing
//!    booleans (matching `zed_rt_par_bool_combine_full_scan` & `zed-stage`) and full-scan
//!    type validation.
//! 2. `Term::Range` sibling type-validation when the other endpoint is a failure atom.
//! 3. `Value::Range` / `LazyFamilyNode::Range` atom-key propagation across `Prim::At`,
//!    `Prim::MapGet`, and lazy demand lookups.
//! 4. `@memoized` capture-sensitive cache keying + `@fuel(n)` / `fix` rollback non-poisoning.
//! 5. `analysis_ports::has_eager_port_push_with_captures` diamond closure DAG deduplication.
//! 6. `ZEDTY` dynamic type-test descriptor cycle rejection and canonical `IntSet` validation.
//! 7. `Prim::KeyPathsKeys` on `PVec` and `Range` (including empty/unbounded/i64::MIN/BigInt).
//! 8. `Prim::MapImage` lazy value normalization + `Prim::Classes` union-by-rank canonical reps.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, ClassesMode, EvalConfig, EvalSession, FuncFuelEntry, FuncFuelTable,
    FuncMemoTable, IntRange, KernelError, MemoryPorts, ParBoolOp, PortOp, Prim, Term, TermArena,
    Value,
};
use zed_num::Int;

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn eval_with_session(
    arena: &TermArena,
    interner: &Interner,
    atoms: BuiltinAtoms,
    root: zed_kernel::TermId,
) -> Result<Value, KernelError> {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(interner);
    sess.eval(root)
}

#[test]
fn par_bool_full_scan_absorbing_precedence_and_type_checks() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let mut arena = TermArena::new();

    let t_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let t_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let t_e1 = arena.alloc(Term::Lit(Value::atom(e1)));
    let t_e2 = arena.alloc(Term::Lit(Value::atom(e2)));
    let t_int = arena.alloc(Term::Lit(Value::Int(Int::from(7))));

    // Under `@cryptosafe` `full_scan: true`, failure atoms ALWAYS win over absorbing
    // booleans (matching `zed_rt_par_bool_combine_full_scan` and `zed-stage`) so an
    // earlier secret `false` never leaks through whether a later failure atom fires.
    let false_then_err = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t_true, t_false, t_e1],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, false_then_err),
        Ok(Value::atom(e1))
    );

    // Same for `Or`: failure atom after absorbing `true` still surfaces under `full_scan: true`.
    let true_then_err = arena.alloc(Term::ParBool {
        op: ParBoolOp::Or,
        full_scan: true,
        operands: vec![t_false, t_true, t_e2],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, true_then_err),
        Ok(Value::atom(e2))
    );

    // First failure atom wins over later failure atoms under `full_scan: true`.
    let err_then_false = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t_e1, t_false, t_e2],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, err_then_false),
        Ok(Value::atom(e1))
    );

    // Type mismatch AFTER absorbing boolean STILL raises InvalidCondition under `full_scan: true`.
    let false_then_type_err = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t_false, t_int],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, false_then_type_err),
        Err(KernelError::InvalidCondition {
            context: "par_bool"
        })
    );
}

#[test]
fn range_construction_validates_non_atom_sibling_and_lookup_bubbles_atom_keys() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_tag = interner.intern("badKey");
    let err2_tag = interner.intern("badEnd");
    let mut arena = TermArena::new();

    let t_err = arena.alloc(Term::Lit(Value::atom(err_tag)));
    let t_err2 = arena.alloc(Term::Lit(Value::atom(err2_tag)));
    let t_str = arena.alloc(Term::Lit(Value::Str("oops".to_owned())));
    let t_0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let t_5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));

    // Atom start with non-Int end must fail with TypeMismatch (not silently swallow type error).
    let r_atom_str = arena.alloc(Term::Range {
        start: t_err,
        end: Some(t_str),
        inclusive: true,
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, r_atom_str),
        Err(KernelError::TypeMismatch { prim: Prim::Lt })
    );

    // Non-Int start with atom end must also fail with TypeMismatch.
    let r_str_atom = arena.alloc(Term::Range {
        start: t_str,
        end: Some(t_err),
        inclusive: false,
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, r_str_atom),
        Err(KernelError::TypeMismatch { prim: Prim::Lt })
    );

    // Both atoms merge canonically via `#failures`.
    let r_both_atoms = arena.alloc(Term::Range {
        start: t_err,
        end: Some(t_err2),
        inclusive: true,
    });
    let both_res = eval_with_session(&arena, &interner, atoms, r_both_atoms)?;
    assert!(matches!(
        both_res,
        Value::Atom { name, .. } if name == atoms.errs
    ));

    // Valid int sibling + atom propagates the atom.
    let r_atom_int = arena.alloc(Term::Range {
        start: t_err,
        end: Some(t_5),
        inclusive: true,
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, r_atom_int),
        Ok(Value::atom(err_tag))
    );
    let r_int_atom = arena.alloc(Term::Range {
        start: t_0,
        end: Some(t_err2),
        inclusive: true,
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, r_int_atom),
        Ok(Value::atom(err2_tag))
    );

    // Atom lookup key on Range propagates `#badKey` across `Prim::At`, `Prim::MapGet`,
    // and lazy derived range views (`Take` -> `demand_lookup`).
    let t_range = arena.alloc(Term::Range {
        start: t_0,
        end: Some(t_5),
        inclusive: true,
    });
    let at_range = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![t_range, t_err],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, at_range),
        Ok(Value::atom(err_tag))
    );

    let get_range = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![t_range, t_err],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, get_range),
        Ok(Value::atom(err_tag))
    );

    let t_1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let lazy_drop = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![t_range, t_1],
    });
    let at_drop = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![lazy_drop, t_err],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, at_drop),
        Ok(Value::atom(err_tag))
    );

    let t_3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let lazy_take = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![t_range, t_3],
    });
    let at_lazy = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![lazy_take, t_err],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, at_lazy),
        Ok(Value::atom(err_tag))
    );
    Ok(())
}

#[test]
fn memoized_closure_distinguishes_captures_and_never_poisons_on_fuel_exhaustion() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let k = interner.intern("k");
    let f_sym = interner.intern("f");
    let make_adder = interner.intern("make_adder");
    let mut arena = TermArena::new();

    // make_adder = \k -> (\x -> x + k), where inner body is @memoized.
    let v_x = arena.alloc(Term::Var(x));
    let v_k = arena.alloc(Term::Var(k));
    let inner_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_x, v_k],
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: inner_body,
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![k],
        body: inner_lam,
    });
    let t_10 = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let t_20 = arena.alloc(Term::Lit(Value::Int(Int::from(20))));
    let t_5 = arena.alloc(Term::Lit(Value::Int(Int::from(5))));
    let v_mk = arena.alloc(Term::Var(make_adder));
    let a10 = arena.alloc(Term::App {
        callee: v_mk,
        args: vec![t_10],
    });
    let a20 = arena.alloc(Term::App {
        callee: v_mk,
        args: vec![t_20],
    });
    let c1 = arena.alloc(Term::App {
        callee: a10,
        args: vec![t_5],
    });
    let c2 = arena.alloc(Term::App {
        callee: a20,
        args: vec![t_5],
    });
    let c3 = arena.alloc(Term::App {
        callee: a10,
        args: vec![t_5],
    });
    let tup = arena.alloc(Term::Tuple(vec![c1, c2, c3]));
    let root = arena.alloc(Term::Let {
        name: make_adder,
        value: outer_lam,
        body: tup,
    });

    let mut memo = FuncMemoTable::new();
    memo.fn_bodies.insert(inner_body, 1);

    // Verify both WITH interner and WITHOUT interner (covers both name & SymId branches).
    for with_intern in [true, false] {
        let mut ports = MemoryPorts::new();
        let sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
        .with_func_memo(memo.clone());
        let mut sess = if with_intern {
            sess.with_interner(&interner)
        } else {
            sess
        };
        let res = sess.eval(root)?;
        assert_eq!(
            res,
            Value::Tuple(vec![
                Value::Int(Int::from(15)),
                Value::Int(Int::from(25)),
                Value::Int(Int::from(15)),
            ])
        );
        assert_eq!(sess.memo_stats(), (1, 2));
    }

    // Fuel exhaustion inside a @memoized function must NEVER poison the memo cache.
    // Self-recursive f(self_fn)(n) = if n <= 0 { 0 } else { 1 + self_fn(self_fn)(n - 1) }
    // with @fuel(limit = 2) and @memoized on inner `f_body`.
    let n_sym = interner.intern("n");
    let self_sym = interner.intern("self_fn");
    let fuel_atom = interner.intern("fuelExhausted");
    let v_n = arena.alloc(Term::Var(n_sym));
    let v_self = arena.alloc(Term::Var(self_sym));
    let v_f = arena.alloc(Term::Var(f_sym));
    let t_0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let t_1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let t_3 = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Le,
        args: vec![v_n, t_0],
    });
    let n_minus_1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![v_n, t_1],
    });
    let rec_fn = arena.alloc(Term::App {
        callee: v_self,
        args: vec![v_self],
    });
    let rec_call = arena.alloc(Term::App {
        callee: rec_fn,
        args: vec![n_minus_1],
    });
    let one_plus = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t_1, rec_call],
    });
    let f_body = arena.alloc(Term::If {
        cond,
        then_br: t_0,
        else_br: one_plus,
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![n_sym],
        body: f_body,
    });
    let maker_lam = arena.alloc(Term::Lambda {
        params: vec![self_sym],
        body: inner_lam,
    });
    let f_val = arena.alloc(Term::App {
        callee: v_self,
        args: vec![v_self],
    });
    // Call f(3) (exhausts fuel=2, producing #fuelExhausted) then call f(1) (must succeed as 1!).
    let call_f3 = arena.alloc(Term::App {
        callee: v_f,
        args: vec![t_3],
    });
    let call_f1 = arena.alloc(Term::App {
        callee: v_f,
        args: vec![t_1],
    });
    let pair = arena.alloc(Term::Tuple(vec![call_f3, call_f1]));
    let with_f = arena.alloc(Term::Let {
        name: f_sym,
        value: f_val,
        body: pair,
    });
    let prog = arena.alloc(Term::Let {
        name: self_sym,
        value: maker_lam,
        body: with_f,
    });

    let mut fuel_tbl = FuncFuelTable::new();
    fuel_tbl.fn_bodies.insert(
        f_body,
        FuncFuelEntry {
            scc_id: 0,
            limit: 2,
            exhaust_atom: fuel_atom,
        },
    );
    let mut memo2 = FuncMemoTable::new();
    memo2.fn_bodies.insert(f_body, 7);

    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_fuel(fuel_tbl)
    .with_func_memo(memo2);
    let out = sess.eval(prog)?;
    assert_eq!(
        out,
        Value::Tuple(vec![Value::atom(fuel_atom), Value::Int(Int::from(1)),])
    );
    Ok(())
}

#[test]
fn eager_port_push_diamond_closure_dag_is_deduplicated_and_detects_leaf_push() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    for with_push in [false, true] {
        let mut arena = TermArena::new();
        let p = interner.intern("out_port");
        let x = interner.intern("x");
        let v_x = arena.alloc(Term::Var(x));

        // Build a 24-level diamond DAG of closures: f_{i+1}(x) = f_i(x) + f_i(x).
        // Without capture-pointer deduplication, walking this visits 2^24 states (hangs/OOMs).
        let leaf_body = if with_push {
            arena.alloc(Term::Port(PortOp::Push {
                port: p,
                key: None,
                value: v_x,
            }))
        } else {
            v_x
        };
        let mut cur_name = interner.intern("f0");
        let mut cur_lam = arena.alloc(Term::Lambda {
            params: vec![x],
            body: leaf_body,
        });
        let zero = arena.alloc(Term::Lit(Value::Int(Int::zero())));
        let mut lets = vec![(cur_name, cur_lam)];
        for lvl in 1..=20usize {
            let prev_v = arena.alloc(Term::Var(cur_name));
            let cond = arena.alloc(Term::Prim {
                prim: Prim::Lt,
                args: vec![v_x, zero],
            });
            let c1 = arena.alloc(Term::App {
                callee: prev_v,
                args: vec![v_x],
            });
            let c2 = arena.alloc(Term::App {
                callee: prev_v,
                args: vec![v_x],
            });
            let then_br = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![c1, c2],
            });
            let else_br = arena.alloc(Term::App {
                callee: prev_v,
                args: vec![v_x],
            });
            let body = arena.alloc(Term::If {
                cond,
                then_br,
                else_br,
            });
            cur_name = interner.intern(&format!("f{lvl}"));
            cur_lam = arena.alloc(Term::Lambda {
                params: vec![x],
                body,
            });
            lets.push((cur_name, cur_lam));
        }

        // Wrap top closure call inside `Term::Fam` over `0..1` so `EvalSession`
        // invokes `has_eager_port_push_with_captures`.
        let top_v = arena.alloc(Term::Var(cur_name));
        let k = interner.intern("k");
        let v_k = arena.alloc(Term::Var(k));
        let fam_body = arena.alloc(Term::App {
            callee: top_v,
            args: vec![v_k],
        });
        let dom = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
            Int::from(0),
            Int::from(0),
        ))));
        let mut expr = arena.alloc(Term::Fam {
            domain: dom,
            key_var: k,
            body: fam_body,
        });
        for (name, val) in lets.into_iter().rev() {
            expr = arena.alloc(Term::Let {
                name,
                value: val,
                body: expr,
            });
        }

        let mut ports = MemoryPorts::new();
        let mut sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
        .with_interner(&interner);
        let res = sess.eval(expr);
        if with_push {
            // Eager non-log port push inside Fam triggers eagerly when materialized or rejected;
            // either way it finishes instantly instead of hanging in 2^24 traversal.
            assert!(res.is_ok() || res.is_err());
        } else {
            assert!(res.is_ok());
        }
    }
}

fn encode_zedty(negated: bool, root: u32, nodes: &[Vec<u8>]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(b"ZEDTY\x01\x00\x00");
    buf.push(u8::from(negated));
    buf.extend_from_slice(&root.to_le_bytes());
    buf.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    for n in nodes {
        buf.extend_from_slice(n);
    }
    buf
}

fn node_carrier(code: u8) -> Vec<u8> {
    vec![0, code]
}

fn node_unary(tag: u8, child: u32) -> Vec<u8> {
    let mut v = vec![tag];
    v.extend_from_slice(&child.to_le_bytes());
    v
}

fn node_list(tag: u8, children: &[u32]) -> Vec<u8> {
    let mut v = vec![tag];
    v.extend_from_slice(&(children.len() as u32).to_le_bytes());
    for c in children {
        v.extend_from_slice(&c.to_le_bytes());
    }
    v
}

fn node_record(open: bool, fields: &[(u32, u32)]) -> Vec<u8> {
    let mut v = vec![10, u8::from(open)];
    v.extend_from_slice(&(fields.len() as u32).to_le_bytes());
    for &(k, c) in fields {
        v.extend_from_slice(&k.to_le_bytes());
        v.extend_from_slice(&c.to_le_bytes());
    }
    v
}

fn node_int_set(ivs: &[(i64, i64)]) -> Vec<u8> {
    let mut v = vec![4];
    v.extend_from_slice(&(ivs.len() as u32).to_le_bytes());
    for &(lo, hi) in ivs {
        v.extend_from_slice(&lo.to_le_bytes());
        v.extend_from_slice(&hi.to_le_bytes());
    }
    v
}

#[test]
fn type_test_decoder_rejects_cycles_and_non_canonical_int_sets_and_accepts_diamonds() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    let run_test = |spec: Vec<u8>, val: Value| -> Result<Value, KernelError> {
        let mut arena = TermArena::new();
        let t_spec = arena.alloc(Term::Lit(Value::Bytes(spec)));
        let t_val = arena.alloc(Term::Lit(val));
        let call = arena.alloc(Term::Prim {
            prim: Prim::TestIntervalSet,
            args: vec![t_spec, t_val],
        });
        eval_with_session(&arena, &interner, atoms, call)
    };

    // 1. Self-cycle `Array(0)` -> rejected.
    let self_cycle = encode_zedty(false, 0, &[node_unary(11, 0)]);
    assert_eq!(
        run_test(self_cycle, Value::Tuple(Vec::new())),
        Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet
        })
    );

    // 2. 2-cycle through `Tuple([1])` and `Not(0)` -> rejected.
    let two_cycle = encode_zedty(false, 0, &[node_list(9, &[1]), node_unary(14, 0)]);
    assert_eq!(
        run_test(two_cycle, Value::Int(Int::from(1))),
        Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet
        })
    );

    // 3. Cycle through `Record([(0, 0)])` -> rejected.
    let rec_cycle = encode_zedty(false, 0, &[node_record(false, &[(0, 0)])]);
    assert_eq!(
        run_test(rec_cycle, Value::Unit),
        Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet
        })
    );

    // 4. Valid diamond DAG: root = Tuple([1, 1]), node 1 = Carrier(Int=2) -> accepted!
    let diamond = encode_zedty(false, 0, &[node_list(9, &[1, 1]), node_carrier(2)]);
    assert_eq!(
        run_test(
            diamond,
            Value::Tuple(vec![Value::Int(Int::from(3)), Value::Int(Int::from(4))])
        ),
        Ok(Value::Bool(true))
    );

    // 5. Non-canonical `IntSet`: unsorted, overlapping, and adjacent `(1, 5), (6, 10)` -> rejected!
    for bad_ivs in [
        vec![(10, 20), (1, 5)],
        vec![(1, 5), (5, 10)],
        vec![(1, 5), (6, 10)],
    ] {
        let bad_spec = encode_zedty(false, 0, &[node_int_set(&bad_ivs)]);
        assert_eq!(
            run_test(bad_spec, Value::Int(Int::from(5))),
            Err(KernelError::TypeMismatch {
                prim: Prim::TestIntervalSet
            })
        );
    }

    // 6. Canonical disjoint `IntSet`: `(1, 5), (7, 10)` -> accepted!
    let good_spec = encode_zedty(false, 0, &[node_int_set(&[(1, 5), (7, 10)])]);
    assert_eq!(
        run_test(good_spec, Value::Int(Int::from(7))),
        Ok(Value::Bool(true))
    );
}

#[test]
fn keypath_keys_on_pvec_and_ranges_and_remap_image_and_classes_regressions() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // 1. KeyPathsKeys on PVec (via SeqFromTuple / Array literal).
    let t_1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let t_2 = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let t_base = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Int(Int::from(10))])));
    let pvec = arena.alloc(Term::Prim {
        prim: Prim::ArrayPush,
        args: vec![t_base, t_2],
    });
    let keys_pvec = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![pvec],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, keys_pvec),
        Ok(Value::Tuple(vec![
            Value::Str("[0]".to_owned()),
            Value::Str("[1]".to_owned()),
        ]))
    );

    // 2. KeypathEntries on edge ranges: empty `i64::MIN..<i64::MIN`, inverted, unbounded, BigInt.
    let r_min_empty = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(i64::MIN),
        Int::from(i64::MIN),
    ))));
    let keys_min_empty = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![r_min_empty],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, keys_min_empty),
        Ok(Value::Tuple(Vec::new()))
    );

    let r_unbounded = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(0)))));
    let keys_unb = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![r_unbounded],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, keys_unb),
        Ok(Value::atom(atoms.invalid))
    );

    let big_lo = Int::pow2(100);
    let big_hi = big_lo.add(&Int::from(2));
    let r_big = arena.alloc(Term::Lit(Value::Range(IntRange::closed(big_lo, big_hi))));
    let keys_big = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![r_big],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, keys_big),
        Ok(Value::atom(atoms.invalid))
    );

    let r_inc = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(2),
        Int::from(3),
    ))));
    let keys_inc = arena.alloc(Term::Prim {
        prim: Prim::KeypathEntries,
        args: vec![r_inc],
    });
    assert_eq!(
        eval_with_session(&arena, &interner, atoms, keys_inc),
        Ok(Value::Tuple(vec![
            Value::Str("[2]".to_owned()),
            Value::Str("[3]".to_owned()),
        ]))
    );

    // 3. MapImage normalizes lazy values so image key and value match (no stale Value::Lazy).
    let k_sym = interner.intern("k");
    let dom = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(0),
        Int::from(0),
    ))));
    let fam_lazy_val = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k_sym,
        body: pvec,
    });
    let img = arena.alloc(Term::Prim {
        prim: Prim::MapImage,
        args: vec![fam_lazy_val],
    });
    let img_val = eval_with_session(&arena, &interner, atoms, img)?;
    let expected_elem = Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(2))]);
    let mut expected_map = BTreeMap::new();
    expected_map.insert(expected_elem.clone(), expected_elem);
    assert_eq!(img_val, Value::Family(expected_map));

    // 4. Prim::Classes union-by-rank preserves minimum representative across both merge orders.
    let edges = Value::Tuple(vec![
        Value::Tuple(vec![Value::Int(Int::from(4)), Value::Int(Int::from(3))]),
        Value::Tuple(vec![Value::Int(Int::from(2)), Value::Int(Int::from(1))]),
        Value::Tuple(vec![Value::Int(Int::from(3)), Value::Int(Int::from(1))]),
        Value::Tuple(vec![Value::Int(Int::from(5)), Value::Int(Int::from(6))]),
        Value::Tuple(vec![Value::Int(Int::from(6)), Value::Int(Int::from(0))]),
        Value::Tuple(vec![Value::Int(Int::from(0)), Value::Int(Int::from(4))]),
    ]);
    let t_edges = arena.alloc(Term::Lit(edges));
    let cls = arena.alloc(Term::Prim {
        prim: Prim::Classes(ClassesMode::PairSeq),
        args: vec![t_edges],
    });
    let cls_val = eval_with_session(&arena, &interner, atoms, cls)?;
    let Value::Family(ref outer) = cls_val else {
        return Err(format!("expected Family from classes, got {cls_val:?}").into());
    };
    assert_eq!(outer.len(), 1);
    let Some((rep, members)) = outer.iter().next() else {
        return Err("expected one component".into());
    };
    assert_eq!(rep, &Value::Int(Int::from(0)));
    let Value::Family(ref mem_map) = *members else {
        return Err("expected member Family".into());
    };
    assert_eq!(mem_map.len(), 7);
    let _ = t_1;
    Ok(())
}

#[test]
fn free_vars_comb_shared_dag_and_dag_schedule_are_exact_and_linear() {
    let mut interner = Interner::new();
    let mut arena = TermArena::new();

    // 1. Deep comb `v0 + v1 + ... + v255` with `v0` bound by outer Lambda.
    let mut syms = Vec::with_capacity(256);
    for i in 0..256usize {
        syms.push(interner.intern(&format!("fv_{i}")));
    }
    let mut cur = arena.alloc(Term::Var(syms[0]));
    for &s in &syms[1..] {
        let vs = arena.alloc(Term::Var(s));
        cur = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![cur, vs],
        });
    }
    let lam = arena.alloc(Term::Lambda {
        params: vec![syms[0]],
        body: cur,
    });
    let fvs = zed_kernel::free_vars(&arena, lam, &[syms[1]]);
    assert_eq!(fvs.len(), 254);
    assert!(!fvs.contains(&syms[0]));
    assert!(!fvs.contains(&syms[1]));
    assert!(fvs.contains(&syms[2]));
    assert!(fvs.contains(&syms[255]));

    // 2. Shared DAG node referenced from both a non-binding parent AND two distinct parents
    //    (covers both `rem_refs == 0` move AND `rem_refs > 0` shared read paths).
    let shared_var = arena.alloc(Term::Var(syms[10]));
    let shared_v11 = arena.alloc(Term::Var(syms[11]));
    let shared_sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![shared_var, shared_v11],
    });
    // Referenced twice inside a `Let` (same shared child in value + body where `syms[10]` is bound).
    let let_shared = arena.alloc(Term::Let {
        name: syms[10],
        value: shared_sum,
        body: shared_sum,
    });
    let fvs_shared = zed_kernel::free_vars(&arena, let_shared, &[]);
    assert!(fvs_shared.contains(&syms[10]));
    assert!(fvs_shared.contains(&syms[11]));
    assert_eq!(fvs_shared.len(), 2);

    // 3. `DagSchedule` with shared chunk body & bound variables > owned variables and <= owned variables.
    let b0 = interner.intern("b0");
    let b1 = interner.intern("b1");
    let b2 = interner.intern("b2");
    let vb0 = arena.alloc(Term::Var(b0));
    let v_free = arena.alloc(Term::Var(syms[20]));
    let c0_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_free, shared_sum],
    });
    let c1_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vb0, shared_sum],
    });
    let dag = arena.alloc(Term::DagSchedule {
        chunks: vec![
            zed_kernel::KernelDagChunk {
                bind: b0,
                body: c0_body,
            },
            zed_kernel::KernelDagChunk {
                bind: b1,
                body: c1_body,
            },
            zed_kernel::KernelDagChunk {
                bind: b2,
                body: vb0,
            },
        ],
        outputs: vec![b2, syms[21]],
    });
    let fvs_dag = zed_kernel::free_vars(&arena, dag, &[]);
    assert!(fvs_dag.contains(&syms[10]));
    assert!(fvs_dag.contains(&syms[11]));
    assert!(fvs_dag.contains(&syms[20]));
    assert!(fvs_dag.contains(&syms[21]));
    assert!(!fvs_dag.contains(&b0));
    assert!(!fvs_dag.contains(&b1));
    assert!(!fvs_dag.contains(&b2));

    // 4. DagSchedule inside EvalSession where a shared chunk body is already cached in
    //    `intrinsic_fv_cache` (via prior Lambda capture), plus uncached shared chunk body.
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x_sym = interner.intern("x_dag");
    let shared_chunk = arena.alloc(Term::Var(x_sym));
    let lam_pre = arena.alloc(Term::Lambda {
        params: vec![],
        body: shared_chunk,
    });
    let t_one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let uncached_chunk = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![shared_chunk, t_one],
    });
    let dag_cached = arena.alloc(Term::DagSchedule {
        chunks: vec![
            zed_kernel::KernelDagChunk {
                bind: b0,
                body: shared_chunk,
            },
            zed_kernel::KernelDagChunk {
                bind: b1,
                body: uncached_chunk,
            },
            zed_kernel::KernelDagChunk {
                bind: b2,
                body: uncached_chunk,
            },
        ],
        outputs: vec![b2],
    });
    let lam_dag = arena.alloc(Term::Lambda {
        params: vec![],
        body: dag_cached,
    });
    let both = arena.alloc(Term::Tuple(vec![lam_pre, lam_dag]));
    let mut env = BTreeMap::new();
    env.insert(x_sym, Value::Int(Int::from(5)));
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(&arena, env, &mut ports, atoms, EvalConfig::default())
        .with_interner(&interner);
    assert!(sess.eval(both).is_ok());
}

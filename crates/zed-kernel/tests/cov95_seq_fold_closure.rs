//! Coverage and soundness closure tests for `seq_prims.rs` and `eval_fold_trampoline.rs`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FoldOp, FoldPolicy, KernelError, MemoryPorts,
    Prim, Term, TermArena, TermId, Value,
};
use zed_num::{CanonF64, Int};

type Res = Result<(), Box<dyn std::error::Error>>;

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn eval_prim_term(it: &mut Interner, prim: Prim, args: Vec<Value>) -> Result<Value, KernelError> {
    let mut arena = TermArena::new();
    let arg_ids: Vec<TermId> = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim,
        args: arg_ids,
    });
    let atoms = BuiltinAtoms::from_interner(it);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(it);
    sess.eval(root)
}

fn make_closure(
    arena: &mut TermArena,
    it: &mut Interner,
    params: Vec<SymId>,
    body: TermId,
) -> Result<Value, KernelError> {
    let lam = arena.alloc(Term::Lambda { params, body });
    let atoms = BuiltinAtoms::from_interner(it);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    sess.eval(lam)
}

fn eval_in_arena(arena: &TermArena, it: &mut Interner, root: TermId) -> Result<Value, KernelError> {
    let atoms = BuiltinAtoms::from_interner(it);
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(it);
    sess.eval(root)
}

#[test]
fn seq_prims_bytes_symbol_maps_hints_and_slice_by_key_closure() -> Res {
    let mut it = Interner::new();
    let mut arena = TermArena::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let err_atom = Value::atom(it.intern("boom"));
    let sym_b = it.intern("beta");
    let sym_a = it.intern("alpha");

    // Symbol-keyed map with interner hits seq_prims.rs:111 and :153
    let mut sym_map = BTreeMap::new();
    sym_map.insert(Value::atom(sym_b), iv(2));
    sym_map.insert(Value::atom(sym_a), iv(1));
    let sym_fam = Value::Family(sym_map);
    assert!(eval_prim_term(&mut it, Prim::SeqOrderedValues, vec![sym_fam.clone()]).is_ok());
    assert!(eval_prim_term(&mut it, Prim::SeqSort, vec![sym_fam.clone(), iv(0)]).is_ok());
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqOrderedValues,
            vec![Value::Bytes(vec![9, 4, 7])]
        )
        .is_ok()
    );
    assert_eq!(
        eval_prim_term(&mut it, Prim::SeqOrderedValues, vec![err_atom.clone()])?,
        err_atom
    );

    // SeqSlice on Bytes, Family, and atom propagation (is_ordered_coll)
    let bs = Value::Bytes(vec![10, 20, 30, 40]);
    assert_eq!(
        eval_prim_term(&mut it, Prim::SeqSlice, vec![bs.clone(), iv(1), iv(3)])?,
        Value::Bytes(vec![20, 30])
    );
    assert!(eval_prim_term(&mut it, Prim::SeqSlice, vec![sym_fam.clone(), iv(0), iv(1)]).is_ok());
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqSlice,
            vec![bs.clone(), err_atom.clone(), iv(2)]
        )?,
        err_atom
    );
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqSlice,
            vec![err_atom.clone(), iv(0), iv(2)]
        )?,
        err_atom
    );

    // SeqRangeSummary with carrier_hint (4th arg), empty slice, Bytes, atom propagation (is_sli
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![bs.clone(), iv(0), iv(2), iv(0)]
        )?,
        iv(30)
    );
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![Value::Tuple(vec![]), iv(0), iv(0), iv(0)]
        )?,
        iv(0)
    );
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![bs.clone(), err_atom.clone(), iv(2)]
        )?,
        err_atom
    );
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![bs.clone(), iv(0), iv(2), iv(-1)]
        )
        .is_err()
    );
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![bs.clone(), iv(0), iv(2), iv(0), iv(0)]
        )
        .is_err()
    );
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqRangeSummary,
            vec![Value::Tuple(vec![Value::Bool(true)]), iv(0), iv(1)]
        )
        .is_err()
    );

    // SeqSort with 2-arg key fn, atom propagation, reverse on Bytes, and SeqChunkBy with 2-arg
    let (k_sym, v_sym) = (it.intern("sk"), it.intern("sv"));
    let v_r = arena.alloc(Term::Var(v_sym));
    let kf2 = make_closure(&mut arena, &mut it, vec![k_sym, v_sym], v_r)?;
    let atom_b = arena.alloc(Term::Lit(err_atom.clone()));
    let kf_atom = make_closure(&mut arena, &mut it, vec![v_sym], atom_b)?;

    let arr = Value::Tuple(vec![iv(3), iv(1), iv(2)]);
    let arr_t1 = arena.alloc(Term::Lit(arr.clone()));
    let mode4_t1 = arena.alloc(Term::Lit(iv(4)));
    let kf2_t1 = arena.alloc(Term::Lit(kf2.clone()));
    let sort_2 = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![arr_t1, mode4_t1, kf2_t1],
    });
    assert!(eval_in_arena(&arena, &mut it, sort_2).is_ok());
    let arr_t2 = arena.alloc(Term::Lit(arr.clone()));
    let mode4_t2 = arena.alloc(Term::Lit(iv(4)));
    let kfa_t1 = arena.alloc(Term::Lit(kf_atom.clone()));
    let sort_a = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![arr_t2, mode4_t2, kfa_t1],
    });
    assert_eq!(eval_in_arena(&arena, &mut it, sort_a)?, err_atom);
    assert_eq!(
        eval_prim_term(&mut it, Prim::SeqSort, vec![bs.clone(), iv(2)])?,
        Value::Bytes(vec![40, 30, 20, 10])
    );
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqSort,
            vec![bs.clone(), iv(2), err_atom.clone()]
        )?,
        err_atom
    );

    let arr_t3 = arena.alloc(Term::Lit(arr.clone()));
    let kf2_t2 = arena.alloc(Term::Lit(kf2));
    let chunk_2 = arena.alloc(Term::Prim {
        prim: Prim::SeqChunkBy,
        args: vec![arr_t3, kf2_t2],
    });
    assert!(eval_in_arena(&arena, &mut it, chunk_2).is_ok());
    let arr_t4 = arena.alloc(Term::Lit(arr));
    let kfa_t2 = arena.alloc(Term::Lit(kf_atom));
    let chunk_a = arena.alloc(Term::Prim {
        prim: Prim::SeqChunkBy,
        args: vec![arr_t4, kfa_t2],
    });
    assert_eq!(eval_in_arena(&arena, &mut it, chunk_a)?, err_atom);
    assert_eq!(
        eval_prim_term(
            &mut it,
            Prim::SeqChunkBy,
            vec![Value::Tuple(vec![iv(1)]), err_atom.clone()]
        )?,
        err_atom
    );

    // SeqSliceByKey on Family with identity projection and bounds
    let mut num_map = BTreeMap::new();
    for k in 1..=5 {
        num_map.insert(iv(k), iv(k * 10));
    }
    let fam = Value::Family(num_map);
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqSliceByKey,
            vec![fam.clone(), iv(0), iv(2), iv(4)]
        )
        .is_ok()
    );
    assert!(
        eval_prim_term(
            &mut it,
            Prim::SeqSliceByKey,
            vec![fam, iv(32), iv(2), iv(4)]
        )
        .is_ok()
    );
    let _ = atoms;
    Ok(())
}

#[test]
fn eval_fold_trampoline_special_f64_and_nested_provenance() -> Res {
    let mut it = Interner::new();
    let mut arena = TermArena::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let (a_sym, b_sym) = (it.intern("fa"), it.intern("fb"));
    let a_r = arena.alloc(Term::Var(a_sym));
    let b_r = arena.alloc(Term::Var(b_sym));
    let add_b = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_r, b_r],
    });
    let add_lam = arena.alloc(Term::Lambda {
        params: vec![a_sym, b_sym],
        body: add_b,
    });

    // Non-empty F64 family under Exact and Compensated closure folds (lines 199 & 207)
    let mut f64_map = BTreeMap::new();
    f64_map.insert(iv(0), Value::F64(CanonF64::new(1.5)));
    f64_map.insert(iv(1), Value::F64(CanonF64::new(2.25)));
    let f64_src = arena.alloc(Term::Lit(Value::Family(f64_map)));
    for policy in [FoldPolicy::Exact, FoldPolicy::Compensated] {
        let fold = arena.alloc(Term::Fold {
            source: f64_src,
            op: FoldOp::Func {
                func: add_lam,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy,
        });
        let mut ports = MemoryPorts::new();
        let mut sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        );
        assert_eq!(sess.eval(fold)?, Value::F64(CanonF64::new(3.75)));
    }

    // Depth-3 nested closure fold with provenance enabled (lines 314, 335, 338, 359, 363, 395)
    let mut inner = BTreeMap::new();
    inner.insert(iv(0), iv(10));
    inner.insert(iv(1), iv(20));
    let mut mid = BTreeMap::new();
    mid.insert(iv(1), Value::Family(inner));
    let mut outer = BTreeMap::new();
    outer.insert(iv(0), Value::Family(mid));
    let nested_src = arena.alloc(Term::Lit(Value::Family(outer)));
    let nested_fold = arena.alloc(Term::Fold {
        source: nested_src,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 3,
        policy: FoldPolicy::Default,
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::with_provenance(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        Digest::from_bytes([0x5A; 32]),
    );
    let out = sess.eval(nested_fold)?;
    let Value::Family(ref o_m) = out else {
        return Err("expected outer Family".into());
    };
    let Value::Family(m_m) = o_m.get(&iv(0)).ok_or("missing outer key")? else {
        return Err("expected mid Family".into());
    };
    assert_eq!(m_m.get(&iv(1)), Some(&iv(30)));
    Ok(())
}

#[test]
fn eval_fold_trampoline_fix_discovery_propagates_fix_pending() -> Res {
    let mut it = Interner::new();
    let mut arena = TermArena::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let (f_s, k_s, a_s, b_s) = (
        it.intern("fix_f"),
        it.intern("fix_k"),
        it.intern("fa2"),
        it.intern("fb2"),
    );
    let a_r = arena.alloc(Term::Var(a_s));
    let b_r = arena.alloc(Term::Var(b_s));
    let add_b = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_r, b_r],
    });
    let add_lam = arena.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: add_b,
    });
    let z0 = arena.alloc(Term::Lit(iv(0)));
    let z1 = arena.alloc(Term::Lit(iv(1)));
    let z2 = arena.alloc(Term::Lit(iv(2)));
    let r02 = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let k_r = arena.alloc(Term::Var(k_s));
    let f_r = arena.alloc(Term::Var(f_s));
    let is_one = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_r, z1],
    });
    let prev_val = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_r, z1],
    });
    let mut base_map = BTreeMap::new();
    base_map.insert(iv(0), iv(10));
    let base_fam = arena.alloc(Term::Lit(Value::Family(base_map)));
    let fold_with_pending_id = arena.alloc(Term::Fold {
        source: base_fam,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: Some(prev_val),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let step = arena.alloc(Term::If {
        cond: is_one,
        then_br: z1,
        else_br: fold_with_pending_id,
    });
    let empty_f = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fix_t = arena.alloc(Term::Fix {
        self_var: f_s,
        init: empty_f,
        step,
        kind: FixKind::Definedness {
            key_var: k_s,
            domain: Some(r02),
        },
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    let out = sess.eval(fix_t)?;
    let Value::Family(ref m) = out else {
        return Err("expected fix Family".into());
    };
    assert_eq!(m.get(&iv(1)), Some(&iv(1)));
    assert_eq!(m.get(&iv(0)), Some(&iv(10)));
    Ok(())
}

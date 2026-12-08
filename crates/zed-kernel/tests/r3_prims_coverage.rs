//! Exhaustive unit coverage for `zed-kernel` `R3-02b2` sequence, prefix-scan,
//! 3-region binary join, structural `diff`, n-way Leapfrog, `MaxEnd` interval,
//! and range-algebra primitives (error atoms, arity/type checks, and edge cases).

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, IntRange, KernelError, MemoryPorts, Prim, Term, TermArena, TermId,
    Value, eval_with_ports, eval_with_ports_and_interner,
};
use zed_num::{CanonF64, Int};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_t(arena: &TermArena, root: TermId, interner: &mut Interner) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let atoms = BuiltinAtoms::from_interner(interner);
    eval_with_ports_and_interner(
        arena,
        root,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        interner,
    )
}

fn eval_no_int(arena: &TermArena, root: TermId, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    eval_with_ports(
        arena,
        root,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
}

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fv(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
}

fn lit_i(a: &mut TermArena, n: i64) -> TermId {
    a.alloc(Term::Lit(iv(n)))
}

fn lit_f(a: &mut TermArena, x: f64) -> TermId {
    a.alloc(Term::Lit(fv(x)))
}

fn prim(a: &mut TermArena, p: Prim, args: Vec<TermId>) -> TermId {
    a.alloc(Term::Prim { prim: p, args })
}

fn fam(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn seq_prims_atom_bubbling_types_and_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let k1 = interner.intern("k1");
    let k2 = interner.intern("k2");
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    let mut a = TermArena::new();
    let l_boom = a.alloc(Term::Lit(Value::atom(boom)));
    let l_unit = a.alloc(Term::Lit(Value::Unit));
    let l_0 = lit_i(&mut a, 0);
    let l_1 = lit_i(&mut a, 1);
    let l_2 = lit_i(&mut a, 2);
    let l_3 = lit_i(&mut a, 3);
    let l_4 = lit_i(&mut a, 4);
    let l_seq = a.alloc(Term::Lit(Value::Tuple(vec![iv(10), iv(20), iv(30)])));
    let l_rng = a.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(10),
        Int::from(20),
    ))));
    let l_bytes = a.alloc(Term::Lit(Value::Bytes(vec![1, 2, 3, 4])));
    let l_sym_map = a.alloc(Term::Lit(fam(vec![
        (Value::atom(k2), iv(20)),
        (Value::atom(k1), iv(10)),
    ])));

    let ov_sym = prim(&mut a, Prim::SeqOrderedValues, vec![l_sym_map]);
    assert_eq!(
        eval_t(&a, ov_sym, &mut interner)?,
        Value::Tuple(vec![iv(10), iv(20)])
    );
    let ov_atom = prim(&mut a, Prim::SeqOrderedValues, vec![l_boom]);
    assert_eq!(eval_t(&a, ov_atom, &mut interner)?, Value::atom(boom));

    let sl_rng = prim(&mut a, Prim::SeqSlice, vec![l_rng, l_1, l_3]);
    assert!(matches!(
        eval_t(&a, sl_rng, &mut interner)?,
        Value::Range(_)
    ));
    let sl_bytes = prim(&mut a, Prim::SeqSlice, vec![l_bytes, l_1, l_3]);
    assert_eq!(
        eval_t(&a, sl_bytes, &mut interner)?,
        Value::Bytes(vec![2, 3])
    );
    let sl_tup = prim(&mut a, Prim::SeqSlice, vec![l_seq, l_1, l_3]);
    assert_eq!(
        eval_t(&a, sl_tup, &mut interner)?,
        Value::Tuple(vec![iv(20), iv(30)])
    );
    let sl_atom = prim(&mut a, Prim::SeqSlice, vec![l_boom, l_0, l_1]);
    assert_eq!(eval_t(&a, sl_atom, &mut interner)?, Value::atom(boom));

    let rs_empty = prim(&mut a, Prim::SeqRangeSummary, vec![l_seq, l_2, l_1]);
    assert_eq!(eval_t(&a, rs_empty, &mut interner)?, iv(0));
    let rs_atom = prim(&mut a, Prim::SeqRangeSummary, vec![l_seq, l_boom, l_2]);
    assert_eq!(eval_t(&a, rs_atom, &mut interner)?, Value::atom(boom));

    let p_x = interner.intern("x");
    let p_i = interner.intern("i");
    let body_boom = a.alloc(Term::Lit(Value::atom(boom)));
    let kf_boom = a.alloc(Term::Lambda {
        params: vec![p_x],
        body: body_boom,
    });
    let kf_2arg_body = a.alloc(Term::Var(p_i));
    let kf_2arg = a.alloc(Term::Lambda {
        params: vec![p_i, p_x],
        body: kf_2arg_body,
    });

    let sort_bad_arity = prim(&mut a, Prim::SeqSort, vec![l_seq]);
    assert!(eval_t(&a, sort_bad_arity, &mut interner).is_err());
    let sort_atom_c = prim(&mut a, Prim::SeqSort, vec![l_boom, l_0]);
    assert_eq!(eval_t(&a, sort_atom_c, &mut interner)?, Value::atom(boom));
    let sort_atom_kf = prim(&mut a, Prim::SeqSort, vec![l_seq, l_4, l_boom]);
    assert_eq!(eval_t(&a, sort_atom_kf, &mut interner)?, Value::atom(boom));
    let sort_kf_err = prim(&mut a, Prim::SeqSort, vec![l_seq, l_4, kf_boom]);
    assert_eq!(eval_t(&a, sort_kf_err, &mut interner)?, Value::atom(boom));
    let sort_kf2 = prim(&mut a, Prim::SeqSort, vec![l_seq, l_4, kf_2arg]);
    assert_eq!(
        eval_t(&a, sort_kf2, &mut interner)?,
        Value::Tuple(vec![iv(10), iv(20), iv(30)])
    );

    let lazy_bytes = prim(&mut a, Prim::BytesMake, vec![l_1, l_2, l_3]);
    let rev_pbytes = prim(&mut a, Prim::SeqSort, vec![lazy_bytes, l_2]);
    assert_eq!(
        eval_t(&a, rev_pbytes, &mut interner)?,
        Value::Bytes(vec![3, 2, 1])
    );

    let cb_atom = prim(&mut a, Prim::SeqChunkBy, vec![l_boom, kf_2arg]);
    assert_eq!(eval_t(&a, cb_atom, &mut interner)?, Value::atom(boom));
    let cb_err = prim(&mut a, Prim::SeqChunkBy, vec![l_seq, kf_boom]);
    assert_eq!(eval_t(&a, cb_err, &mut interner)?, Value::atom(boom));
    let cb_2arg = prim(&mut a, Prim::SeqChunkBy, vec![l_seq, kf_2arg]);
    let cb_val = eval_t(&a, cb_2arg, &mut interner)?;
    assert!(matches!(&cb_val, Value::Tuple(v) if v.len() == 3));

    let sbk_bad = prim(&mut a, Prim::SeqSliceByKey, vec![l_seq]);
    assert!(eval_t(&a, sbk_bad, &mut interner).is_err());
    let sbk_atom = prim(&mut a, Prim::SeqSliceByKey, vec![l_boom, l_0, l_0, l_2]);
    assert_eq!(eval_t(&a, sbk_atom, &mut interner)?, Value::atom(boom));
    let sbk_open_rng = a.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(20)))));
    let sbk_open = prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, l_4, sbk_open_rng]);
    assert_eq!(
        eval_t(&a, sbk_open, &mut interner)?,
        Value::Tuple(vec![iv(20), iv(30)])
    );
    let sbk_kf_err = prim(
        &mut a,
        Prim::SeqSliceByKey,
        vec![l_seq, l_2, l_0, l_3, kf_boom],
    );
    assert_eq!(eval_t(&a, sbk_kf_err, &mut interner)?, Value::atom(boom));
    let sbk_bad_rng = prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, l_4, l_unit]);
    assert!(eval_no_int(&a, sbk_bad_rng, atoms).is_err());
    Ok(())
}

#[test]
fn scan_and_join_prims_atom_bubbling_errors_and_fast_ops() -> TestRes {
    let mut interner = Interner::new();
    let boom = interner.intern("boom");
    let p_a = interner.intern("a");
    let p_b = interner.intern("b");
    let mut a = TermArena::new();

    let l_boom = a.alloc(Term::Lit(Value::atom(boom)));
    let l_unit = a.alloc(Term::Lit(Value::Unit));
    let l_0 = lit_i(&mut a, 0);
    let l_1 = lit_i(&mut a, 1);
    let l_10 = lit_i(&mut a, 10);
    let l_16 = lit_i(&mut a, 16);
    let l_seq = a.alloc(Term::Lit(Value::Tuple(vec![iv(1), iv(2), iv(3)])));
    let l_seq_atom = a.alloc(Term::Lit(Value::Tuple(vec![
        iv(1),
        Value::atom(boom),
        iv(3),
    ])));
    let l_fseq = a.alloc(Term::Lit(Value::Tuple(vec![fv(1.0), fv(2.0), fv(3.0)])));
    let l_fseq_atom = a.alloc(Term::Lit(Value::Tuple(vec![fv(1.0), Value::atom(boom)])));
    let l_bseq = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Bool(true),
        Value::Bool(false),
    ])));
    let body_boom = a.alloc(Term::Lit(Value::atom(boom)));
    let fn_boom = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: body_boom,
    });

    let ps_bad_arity = prim(&mut a, Prim::PrefixScan, vec![l_seq]);
    assert!(eval_t(&a, ps_bad_arity, &mut interner).is_err());
    let ps_bad_flags = prim(&mut a, Prim::PrefixScan, vec![l_seq, l_unit, l_unit]);
    assert!(eval_t(&a, ps_bad_flags, &mut interner).is_err());
    let ps_atom_c = prim(&mut a, Prim::PrefixScan, vec![l_boom, l_0, l_unit]);
    assert_eq!(eval_t(&a, ps_atom_c, &mut interner)?, Value::atom(boom));
    let ps_atom_s = prim(&mut a, Prim::PrefixScan, vec![l_seq, l_0, l_boom]);
    assert_eq!(eval_t(&a, ps_atom_s, &mut interner)?, Value::atom(boom));
    let ps_atom_i = prim(&mut a, Prim::PrefixScan, vec![l_seq, l_16, l_unit, l_boom]);
    assert_eq!(eval_t(&a, ps_atom_i, &mut interner)?, Value::atom(boom));

    let f_lin_add = lit_i(&mut a, 1 << 5);
    let ps_lin_elem_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_seq_atom, f_lin_add, l_unit],
    );
    assert_eq!(
        eval_t(&a, ps_lin_elem_atom, &mut interner)?,
        Value::atom(boom)
    );
    let ps_lin_fn_atom = prim(&mut a, Prim::PrefixScan, vec![l_seq, l_16, fn_boom, l_0]);
    assert_eq!(
        eval_t(&a, ps_lin_fn_atom, &mut interner)?,
        Value::atom(boom)
    );
    let f_excl_init = lit_i(&mut a, 1 | 16);
    let ps_lin_excl_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_seq, f_excl_init, fn_boom, l_0],
    );
    assert_eq!(
        eval_t(&a, ps_lin_excl_atom, &mut interner)?,
        Value::atom(boom)
    );
    let ps_lin_noinit_excl = prim(&mut a, Prim::PrefixScan, vec![l_seq, l_1, fn_boom]);
    assert!(eval_t(&a, ps_lin_noinit_excl, &mut interner).is_err());

    let tree_flags = 1 << 2;
    let f_tree_excl = lit_i(&mut a, tree_flags | 1 | 16 | (11 << 5));
    let lf_nzero = lit_f(&mut a, -0.0);
    let ps_tree_excl = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_excl, l_unit, lf_nzero],
    );
    assert_eq!(
        eval_t(&a, ps_tree_excl, &mut interner)?,
        Value::Tuple(vec![fv(-0.0), fv(1.0), fv(3.0)])
    );
    let f_tree_add = lit_i(&mut a, tree_flags | (11 << 5));
    let ps_tree_elem_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq_atom, f_tree_add, l_unit],
    );
    assert_eq!(
        eval_t(&a, ps_tree_elem_atom, &mut interner)?,
        Value::atom(boom)
    );
    let f_tree_fn = lit_i(&mut a, tree_flags | 16);
    let lf_zero = lit_f(&mut a, 0.0);
    let ps_tree_fn_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_fn, fn_boom, lf_zero],
    );
    assert_eq!(
        eval_t(&a, ps_tree_fn_atom, &mut interner)?,
        Value::atom(boom)
    );
    let f_tree_excl_fn = lit_i(&mut a, tree_flags | 1 | 16);
    let ps_tree_excl_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_excl_fn, fn_boom, lf_zero],
    );
    assert_eq!(
        eval_t(&a, ps_tree_excl_atom, &mut interner)?,
        Value::atom(boom)
    );
    let f_bad_fast = lit_i(&mut a, 31 << 5);
    let ps_bad_fast = prim(&mut a, Prim::PrefixScan, vec![l_seq, f_bad_fast, l_unit]);
    assert!(eval_t(&a, ps_bad_fast, &mut interner).is_err());
    let f_bxor = lit_i(&mut a, 10 << 5);
    let ps_bxor_bad = prim(&mut a, Prim::PrefixScan, vec![l_seq, f_bxor, l_unit]);
    assert!(eval_t(&a, ps_bxor_bad, &mut interner).is_err());
    let ps_bxor_ok = prim(&mut a, Prim::PrefixScan, vec![l_bseq, f_bxor, l_unit]);
    assert_eq!(
        eval_t(&a, ps_bxor_ok, &mut interner)?,
        Value::Tuple(vec![Value::Bool(true), Value::Bool(true)])
    );

    let m_a = a.alloc(Term::Lit(fam(vec![(iv(1), iv(10)), (iv(5), iv(50))])));
    let m_b = a.alloc(Term::Lit(fam(vec![(iv(2), iv(20))])));
    let j3_bad = prim(&mut a, Prim::Join3, vec![m_a]);
    assert!(eval_t(&a, j3_bad, &mut interner).is_err());
    let j3_atom_r = prim(&mut a, Prim::Join3, vec![m_a, l_boom, l_0]);
    assert_eq!(eval_t(&a, j3_atom_r, &mut interner)?, Value::atom(boom));
    let f_j3_h = lit_i(&mut a, 1024 | 1 | (1 << 2) | (1 << 4));
    let j3_atom_h = prim(
        &mut a,
        Prim::Join3,
        vec![m_a, m_b, f_j3_h, l_boom, l_boom, l_boom],
    );
    assert_eq!(eval_t(&a, j3_atom_h, &mut interner)?, Value::atom(boom));
    let f_j3_full = lit_i(&mut a, 1 | (1 << 2) | (1 << 4));
    let j3_tail = prim(&mut a, Prim::Join3, vec![m_a, m_b, f_j3_full]);
    let j3_val = eval_t(&a, j3_tail, &mut interner)?;
    assert!(matches!(&j3_val, Value::Family(m) if m.len() == 3));

    let jd_atom = prim(&mut a, Prim::JoinDiff, vec![l_boom, m_b, l_0]);
    assert_eq!(eval_t(&a, jd_atom, &mut interner)?, Value::atom(boom));
    let jd_atom2 = prim(&mut a, Prim::JoinDiff, vec![m_a, l_boom, l_0]);
    assert_eq!(eval_t(&a, jd_atom2, &mut interner)?, Value::atom(boom));
    let jd_tail = prim(&mut a, Prim::JoinDiff, vec![m_a, m_b, l_0]);
    let jd_val = eval_t(&a, jd_tail, &mut interner)?;
    assert!(matches!(&jd_val, Value::Family(m) if m.len() == 3));

    let p_m = interner.intern("m");
    let mk_pmap = prim(&mut a, Prim::MapMake, vec![l_1, l_10]);
    let vm1 = a.alloc(Term::Var(p_m));
    let vm2 = a.alloc(Term::Var(p_m));
    let jd_same = prim(&mut a, Prim::JoinDiff, vec![vm1, vm2, l_0]);
    let let_same = a.alloc(Term::Let {
        name: p_m,
        value: mk_pmap,
        body: jd_same,
    });
    assert_eq!(
        eval_t(&a, let_same, &mut interner)?,
        Value::Family(BTreeMap::new())
    );

    let f_99 = lit_i(&mut a, 99);
    let jn_bad = prim(&mut a, Prim::JoinNWay, vec![l_0]);
    assert!(eval_t(&a, jn_bad, &mut interner).is_err());
    let jn_atom = prim(&mut a, Prim::JoinNWay, vec![l_0, l_boom, m_b]);
    assert_eq!(eval_t(&a, jn_atom, &mut interner)?, Value::atom(boom));
    let jn_mode = prim(&mut a, Prim::JoinNWay, vec![f_99, m_a, m_b]);
    assert!(eval_t(&a, jn_mode, &mut interner).is_err());

    // Extra coverage: SeqSlice on Family, SeqSort ElideNoOp, Lazy PBytes reverse, 2-arg SliceByKey,
    // atom in SliceByKey rest, BitAnd/BitOr/BitXor fast scans, PMap MapSet identical-root JoinDiff,
    // degenerate/inverted/same-lo intervals in JoinNWay, and Fix UndefinedDep + Err inside callbacks.
    let sl_fam = prim(&mut a, Prim::SeqSlice, vec![m_a, l_0, l_1]);
    assert_eq!(
        eval_t(&a, sl_fam, &mut interner)?,
        Value::Tuple(vec![iv(10)])
    );
    let f_elide = lit_i(&mut a, 8);
    let sort_elide = prim(&mut a, Prim::SeqSort, vec![l_seq, f_elide]);
    assert_eq!(
        eval_t(&a, sort_elide, &mut interner)?,
        Value::Tuple(vec![iv(1), iv(2), iv(3)])
    );
    let l_b1 = a.alloc(Term::Lit(Value::Bytes(vec![1, 2])));
    let l_b2 = a.alloc(Term::Lit(Value::Bytes(vec![3, 4])));
    let pbytes_cat = prim(&mut a, Prim::BytesConcat, vec![l_b1, l_b2]);
    let f_rev = lit_i(&mut a, 2);
    let rev_lazy_bytes = prim(&mut a, Prim::SeqSort, vec![pbytes_cat, f_rev]);
    assert_eq!(
        eval_t(&a, rev_lazy_bytes, &mut interner)?,
        Value::Bytes(vec![4, 3, 2, 1])
    );

    let kf_i = a.alloc(Term::Var(p_a));
    let kf_2 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: kf_i,
    });
    let f_2 = lit_i(&mut a, 2);
    let sbk_2arg = prim(
        &mut a,
        Prim::SeqSliceByKey,
        vec![l_seq, f_2, l_0, l_1, kf_2],
    );
    assert_eq!(
        eval_t(&a, sbk_2arg, &mut interner)?,
        Value::Tuple(vec![iv(1)])
    );
    let sbk_rest_atom = prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, l_0, l_boom, l_1]);
    assert_eq!(eval_t(&a, sbk_rest_atom, &mut interner)?, Value::atom(boom));

    // BitAnd / BitOr / BitXor fast scans + non-int clamp/range errors + open range slice.
    for bit_op in [5i64, 6, 7] {
        let f_op = lit_i(&mut a, bit_op << 5);
        let ps_bit = prim(&mut a, Prim::PrefixScan, vec![l_seq, f_op, l_unit]);
        let _ = eval_t(&a, ps_bit, &mut interner)?;
    }
    let bad_hi = prim(&mut a, Prim::SeqSlice, vec![l_seq, l_0, l_unit]);
    assert!(eval_t(&a, bad_hi, &mut interner).is_err());
    let neg_rng = a.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(-2)))));
    let sl_open_neg = prim(&mut a, Prim::SeqSlice, vec![l_seq, neg_rng, l_unit]);
    assert_eq!(
        eval_t(&a, sl_open_neg, &mut interner)?,
        Value::Tuple(vec![iv(1), iv(2), iv(3)])
    );

    // Identical LazyFamilyNode::PMap root fast path via MapSet.
    let m_set = prim(&mut a, Prim::MapSet, vec![m_a, l_1, l_10]);
    let p_pm = interner.intern("pm");
    let vpm1 = a.alloc(Term::Var(p_pm));
    let vpm2 = a.alloc(Term::Var(p_pm));
    let jd_pm_same = prim(&mut a, Prim::JoinDiff, vec![vpm1, vpm2, l_0]);
    let let_pm = a.alloc(Term::Let {
        name: p_pm,
        value: m_set,
        body: jd_pm_same,
    });
    assert_eq!(
        eval_t(&a, let_pm, &mut interner)?,
        Value::Family(BTreeMap::new())
    );

    // JoinNWay: degenerate/inverted intervals & tied-lo ranges in intervalJoin + rangeUnion/Intersect/Diff.
    let iv_a = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![iv(5), iv(5), iv(1)]),
        Value::Tuple(vec![iv(6), iv(3), iv(2)]),
        Value::Tuple(vec![iv(1), iv(2), iv(3)]),
    ])));
    let iv_b = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![iv(5), iv(5), iv(10)]),
        Value::Tuple(vec![iv(9), iv(4), iv(20)]),
        Value::Tuple(vec![iv(10), iv(12), iv(30)]),
    ])));
    let m_iv_cl = lit_i(&mut a, 2);
    let m_iv_ho = lit_i(&mut a, 3);
    let ij1 = prim(&mut a, Prim::JoinNWay, vec![m_iv_cl, iv_a, iv_b]);
    let _ = eval_t(&a, ij1, &mut interner)?;
    let ij2 = prim(&mut a, Prim::JoinNWay, vec![m_iv_ho, iv_a, iv_b]);
    let _ = eval_t(&a, ij2, &mut interner)?;

    let r_a = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![iv(1), iv(5)]),
        Value::Tuple(vec![iv(1), iv(3)]),
        Value::Tuple(vec![iv(10), iv(20)]),
    ])));
    let r_b = a.alloc(Term::Lit(Value::Tuple(vec![
        Value::Tuple(vec![iv(1), iv(5)]),
        Value::Tuple(vec![iv(1), iv(4)]),
        Value::Tuple(vec![iv(25), iv(30)]),
    ])));
    for mode in [4i64, 5, 6] {
        let m_lit = lit_i(&mut a, mode);
        let op = prim(&mut a, Prim::JoinNWay, vec![m_lit, r_a, r_b]);
        let _ = eval_t(&a, op, &mut interner)?;
    }

    // Closure runtime error (`1 + true`) inside canonical-tree scan (hits push_tree_leaf & finish_tree_prefix Err).
    let l_true = a.alloc(Term::Lit(Value::Bool(true)));
    let l_f3 = lit_f(&mut a, 3.0);
    let l_f0 = lit_f(&mut a, 0.0);
    let bad_add = prim(&mut a, Prim::Add, vec![l_1, l_true]);
    let fn_err = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: bad_add,
    });
    let va_e = a.alloc(Term::Var(p_a));
    let vb_e = a.alloc(Term::Var(p_b));
    let add_ab_e = prim(&mut a, Prim::Add, vec![va_e, vb_e]);
    let eq_b_3 = prim(&mut a, Prim::Eq, vec![vb_e, l_f3]);
    let if_err3 = a.alloc(Term::If {
        cond: eq_b_3,
        then_br: bad_add,
        else_br: add_ab_e,
    });
    let fn_err3 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: if_err3,
    });
    let f_tree_noinit = lit_i(&mut a, 1 << 2);
    let f_tree_excl_noinit = lit_i(&mut a, 1 | (1 << 2));
    let ps_tree_err_inc = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_fn, fn_err, lf_zero],
    );
    assert!(eval_t(&a, ps_tree_err_inc, &mut interner).is_err());
    let ps_tree_err_exc = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_excl_fn, fn_err, lf_zero],
    );
    assert!(eval_t(&a, ps_tree_err_exc, &mut interner).is_err());
    let ps_tree_push_err = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_noinit, fn_err],
    );
    assert!(eval_t(&a, ps_tree_push_err, &mut interner).is_err());
    let ps_tree_fin_err = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_noinit, fn_err3],
    );
    assert!(eval_t(&a, ps_tree_fin_err, &mut interner).is_err());
    let ps_tree_noinit_err = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq, f_tree_excl_noinit, fn_err],
    );
    assert!(eval_t(&a, ps_tree_noinit_err, &mut interner).is_err());

    // Canonical-tree closure returning failure atom short-circuits push_tree_leaf & finish_tree_prefix
    // without passing the failure atom into subsequent step_fn calls.
    let l_fseq4 = a.alloc(Term::Lit(Value::Tuple(vec![
        fv(1.0),
        fv(2.0),
        fv(3.0),
        fv(4.0),
    ])));
    let l_f1 = lit_f(&mut a, 1.0);
    let eq_a_1 = prim(&mut a, Prim::Eq, vec![va_e, l_f1]);
    let if_boom_a1 = a.alloc(Term::If {
        cond: eq_a_1,
        then_br: l_boom,
        else_br: add_ab_e,
    });
    let fn_boom_a1 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: if_boom_a1,
    });
    let ps_tree_push_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq4, f_tree_noinit, fn_boom_a1],
    );
    assert_eq!(
        eval_t(&a, ps_tree_push_atom, &mut interner)?,
        Value::atom(boom)
    );
    let if_boom_b3 = a.alloc(Term::If {
        cond: eq_b_3,
        then_br: l_boom,
        else_br: add_ab_e,
    });
    let fn_boom_b3 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: if_boom_b3,
    });
    let ps_tree_fin_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_fseq4, f_tree_noinit, fn_boom_b3],
    );
    assert_eq!(
        eval_t(&a, ps_tree_fin_atom, &mut interner)?,
        Value::atom(boom)
    );

    // First-element atom in linear inclusive scan, lhs atom in apply_scan_op, and clamp_range_bounds errors/negatives.
    let seq_atom0 = a.alloc(Term::Lit(Value::Tuple(vec![Value::atom(boom), iv(2)])));
    let f_add1 = lit_i(&mut a, 1 << 5);
    let ps_atom0 = prim(&mut a, Prim::PrefixScan, vec![seq_atom0, f_add1, l_unit]);
    assert_eq!(eval_t(&a, ps_atom0, &mut interner)?, Value::atom(boom));
    let f_init_add1 = lit_i(&mut a, 16 | (1 << 5));
    let ps_lhs_atom = prim(
        &mut a,
        Prim::PrefixScan,
        vec![l_seq, f_init_add1, l_unit, l_boom],
    );
    assert_eq!(eval_t(&a, ps_lhs_atom, &mut interner)?, Value::atom(boom));
    let bad_lo = prim(&mut a, Prim::SeqSlice, vec![m_a, l_unit, l_1]);
    assert!(eval_t(&a, bad_lo, &mut interner).is_err());
    let neg_lo = lit_i(&mut a, -2);
    let sl_neg_lo = prim(&mut a, Prim::SeqSlice, vec![m_a, neg_lo, l_1]);
    assert_eq!(
        eval_t(&a, sl_neg_lo, &mut interner)?,
        Value::Tuple(vec![iv(10)])
    );

    // Exhaustive arity / non-int / non-collection / bad-tuple error checks across R3 primitives.
    let f_sort_k = lit_i(&mut a, 4);
    let f_2 = lit_i(&mut a, 2);
    let m_iv_cl_err = lit_i(&mut a, 2);
    let m_rg_u_err = lit_i(&mut a, 4);
    let bad_err_terms = [
        prim(&mut a, Prim::SeqOrderedValues, vec![]),
        prim(&mut a, Prim::SeqOrderedValues, vec![l_1]),
        prim(&mut a, Prim::SeqSlice, vec![l_seq]),
        prim(&mut a, Prim::SeqSlice, vec![l_1, l_0, l_1]),
        prim(&mut a, Prim::SeqRangeSummary, vec![l_seq]),
        prim(&mut a, Prim::SeqRangeSummary, vec![l_seq, l_0, l_unit]),
        prim(&mut a, Prim::SeqRangeSummary, vec![l_1, l_0, l_1]),
        prim(&mut a, Prim::SeqRangeSummary, vec![l_seq, l_unit, l_1]),
        prim(&mut a, Prim::SeqSort, vec![]),
        prim(&mut a, Prim::SeqSort, vec![l_seq]),
        prim(&mut a, Prim::SeqSort, vec![l_seq, l_unit]),
        prim(&mut a, Prim::SeqSort, vec![l_1, l_0]),
        prim(&mut a, Prim::SeqSort, vec![l_seq, f_sort_k]),
        prim(&mut a, Prim::SeqSort, vec![l_1, f_rev]),
        prim(&mut a, Prim::SeqChunkBy, vec![l_seq]),
        prim(&mut a, Prim::SeqChunkBy, vec![l_1, kf_2]),
        prim(&mut a, Prim::SeqSliceByKey, vec![]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_seq]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, l_unit]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_1, l_0, l_0, l_1]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, f_2]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, f_sort_k]),
        prim(&mut a, Prim::SeqSliceByKey, vec![l_seq, l_0, l_0]),
        prim(&mut a, Prim::PrefixScan, vec![]),
        prim(&mut a, Prim::PrefixScan, vec![l_seq]),
        prim(&mut a, Prim::PrefixScan, vec![l_seq, l_0]),
        prim(&mut a, Prim::PrefixScan, vec![l_1, l_0, l_unit]),
        prim(&mut a, Prim::Join3, vec![]),
        prim(&mut a, Prim::Join3, vec![m_a]),
        prim(&mut a, Prim::Join3, vec![m_a, m_b]),
        prim(&mut a, Prim::Join3, vec![m_a, m_b, l_unit]),
        prim(&mut a, Prim::Join3, vec![m_a, m_b, f_j3_h]),
        prim(&mut a, Prim::Join3, vec![m_a, m_b, f_j3_h, kf_2]),
        prim(&mut a, Prim::Join3, vec![m_a, m_b, f_j3_h, kf_2, kf_2]),
        prim(&mut a, Prim::Join3, vec![l_1, m_b, l_0]),
        prim(&mut a, Prim::Join3, vec![m_a, l_1, l_0]),
        prim(&mut a, Prim::JoinDiff, vec![m_a]),
        prim(&mut a, Prim::JoinDiff, vec![m_a, m_b, l_unit]),
        prim(&mut a, Prim::JoinDiff, vec![l_1, m_b, l_0]),
        prim(&mut a, Prim::JoinDiff, vec![m_a, l_1, l_0]),
        prim(&mut a, Prim::JoinNWay, vec![]),
        prim(&mut a, Prim::JoinNWay, vec![l_unit, m_a, m_b]),
        prim(&mut a, Prim::JoinNWay, vec![l_0, l_1, m_b]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, l_1, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, l_seq, l_1]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, l_seq, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, iv_a, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_iv_cl_err, r_a, r_b]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, l_1, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, l_seq, l_1]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, l_seq, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, r_a, l_seq]),
        prim(&mut a, Prim::JoinNWay, vec![m_rg_u_err, iv_a, iv_b]),
    ];
    for t in bad_err_terms {
        assert!(eval_t(&a, t, &mut interner).is_err());
    }

    // UndefinedDep propagation inside Term::Fix across SeqSort, SeqChunkBy, SeqSliceByKey, PrefixScan, Join3.
    let f_sym = interner.intern("self_f");
    let k_sym = interner.intern("k");
    let dom = a.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(0),
        Int::from(1),
    ))));
    let init_empty = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let var_f = a.alloc(Term::Var(f_sym));
    let l_next_k = lit_i(&mut a, 1);
    let read_undef = prim(&mut a, Prim::At, vec![var_f, l_next_k]);
    let lam_u1 = a.alloc(Term::Lambda {
        params: vec![p_a],
        body: read_undef,
    });
    let lam_u2 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: read_undef,
    });
    let eq_a_0 = prim(&mut a, Prim::Eq, vec![va_e, l_f0]);
    let if_u_nz = a.alloc(Term::If {
        cond: eq_a_0,
        then_br: l_f3,
        else_br: read_undef,
    });
    let lam_u2_nz = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: if_u_nz,
    });
    let if_u_b3 = a.alloc(Term::If {
        cond: eq_b_3,
        then_br: read_undef,
        else_br: add_ab_e,
    });
    let lam_u2_b3 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: if_u_b3,
    });
    let lam_id1 = a.alloc(Term::Lambda {
        params: vec![p_a],
        body: va_e,
    });
    let lam_id2 = a.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: va_e,
    });
    let m_b_ov = a.alloc(Term::Lit(fam(vec![(iv(2), iv(20)), (iv(5), iv(500))])));
    let fix_bodies = [
        prim(&mut a, Prim::SeqSort, vec![l_seq, f_sort_k, lam_u1]),
        prim(&mut a, Prim::SeqChunkBy, vec![l_seq, lam_u1]),
        prim(
            &mut a,
            Prim::SeqSliceByKey,
            vec![l_seq, f_2, l_0, l_1, lam_u1],
        ),
        prim(&mut a, Prim::PrefixScan, vec![l_seq, l_16, lam_u2, l_0]),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_seq, f_excl_init, lam_u2, l_0],
        ),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_fseq, f_tree_noinit, lam_u2],
        ),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_fseq, f_tree_noinit, lam_u2_b3],
        ),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_fseq, f_tree_fn, lam_u2, lf_zero],
        ),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_fseq, f_tree_excl_fn, lam_u2, lf_zero],
        ),
        prim(
            &mut a,
            Prim::PrefixScan,
            vec![l_fseq, f_tree_excl_fn, lam_u2_nz, lf_zero],
        ),
        prim(
            &mut a,
            Prim::Join3,
            vec![m_a, m_b_ov, f_j3_h, lam_u1, lam_id2, lam_id1],
        ),
        prim(
            &mut a,
            Prim::Join3,
            vec![m_a, m_b_ov, f_j3_h, lam_id1, lam_u2, lam_id1],
        ),
        prim(
            &mut a,
            Prim::Join3,
            vec![m_a, m_b_ov, f_j3_h, lam_id1, lam_id2, lam_u1],
        ),
    ];
    let inner_f_sym = interner.intern("inner_f");
    let inner_k_sym = interner.intern("inner_k");
    for body in fix_bodies {
        let inner_fx = a.alloc(Term::Fix {
            self_var: inner_f_sym,
            init: init_empty,
            step: body,
            kind: zed_kernel::FixKind::Definedness {
                key_var: inner_k_sym,
                domain: Some(dom),
            },
        });
        let read_inner0 = prim(&mut a, Prim::At, vec![inner_fx, l_0]);
        let fx = a.alloc(Term::Fix {
            self_var: f_sym,
            init: init_empty,
            step: read_inner0,
            kind: zed_kernel::FixKind::Definedness {
                key_var: k_sym,
                domain: Some(dom),
            },
        });
        let mut env = BTreeMap::new();
        let mut ports = MemoryPorts::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let cfg = EvalConfig {
            fuel: None,
            fix_schedule: zed_kernel::FixSchedule::Rounds,
        };
        assert!(
            eval_with_ports_and_interner(&a, fx, &mut env, &mut ports, atoms, cfg, &interner)
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn eval_prim_str_integration_covers_all_ops_and_errors() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err = Value::atom(atoms.div_by_zero);
    let s = Value::Str("aé中🚀".to_owned());
    let b = Value::Bool(true);

    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromCodepoint, &[iv(0x1F680)], atoms)?,
        Value::Str("🚀".to_owned())
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromCodepoint, &[iv(0xD800)], atoms)?,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromCodepoint, std::slice::from_ref(&err), atoms)?,
        err
    );
    assert!(
        zed_kernel::eval_prim_str(Prim::StrFromCodepoint, std::slice::from_ref(&b), atoms).is_err()
    );
    assert!(zed_kernel::eval_prim_str(Prim::Add, &[], atoms).is_err());

    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrCharAt, &[s.clone(), iv(1)], atoms)?,
        Value::Str("é".to_owned())
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrCharAt, &[s.clone(), iv(-1)], atoms)?,
        Value::atom(atoms.out_of_bounds)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrCharAt, &[s.clone(), err.clone()], atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrCharAt, &[iv(0), iv(0)], atoms).is_err());

    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrSlice, &[s.clone(), iv(-5), iv(2)], atoms)?,
        Value::Str("aé".to_owned())
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrSlice, &[s, err.clone(), iv(1)], atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrSlice, &[iv(0), iv(0), iv(1)], atoms).is_err());
    Ok(())
}

#[test]
fn eval_prim_str_integration_covers_bytes_and_len_paths() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err = Value::atom(atoms.div_by_zero);
    let s = Value::Str("aé中🚀".to_owned());
    let b = Value::Bool(true);

    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrByteAt, &[s.clone(), iv(0)], atoms)?,
        iv(97)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrByteAt, &[s.clone(), iv(-1)], atoms)?,
        Value::atom(atoms.out_of_bounds)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrByteAt, &[err.clone(), iv(0)], atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrByteAt, &[s.clone(), b.clone()], atoms).is_err());

    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrByteLen, std::slice::from_ref(&s), atoms)?,
        iv(10)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrByteLen, std::slice::from_ref(&err), atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrByteLen, &[iv(0)], atoms).is_err());

    let bs = zed_kernel::eval_prim_str(Prim::StrBytes, std::slice::from_ref(&s), atoms)?;
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrBytes, std::slice::from_ref(&err), atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrBytes, &[iv(0)], atoms).is_err());
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromBytes, &[bs], atoms)?,
        s
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromBytes, &[Value::Bytes(vec![0xFF])], atoms)?,
        Value::atom(atoms.bad_encoding)
    );
    assert_eq!(
        zed_kernel::eval_prim_str(Prim::StrFromBytes, std::slice::from_ref(&err), atoms)?,
        err
    );
    assert!(zed_kernel::eval_prim_str(Prim::StrFromBytes, &[iv(0)], atoms).is_err());
    Ok(())
}

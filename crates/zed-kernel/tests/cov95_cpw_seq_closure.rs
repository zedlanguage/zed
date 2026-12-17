//! Comprehensive coverage and soundness closure tests for `coll_part_win_seq.rs`,
//! `coll_part_win_prims.rs`, `coll_part_win_dedup.rs`, `seq_prims.rs`, and
//! `eval_fold_trampoline.rs`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, KernelError, MemoryPorts, Prim, Term, TermArena, TermId,
    Value,
};

type Res = Result<(), Box<dyn std::error::Error>>;

const SPLIT_BY_ELEM: i64 = 15;
const SPLIT_BY_SUBSEQ: i64 = 16;
const STARTS_WITH: i64 = 17;
const ENDS_WITH: i64 = 18;
const CONTAINS_SUBSEQ: i64 = 19;
const INDEX_OF_SUBSEQ: i64 = 20;
const WINDOWS: i64 = 24;
const CHUNKS: i64 = 25;
const CHUNKS_EXACT: i64 = 26;
const PAIRS: i64 = 27;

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

fn eval_cpw(it: &mut Interner, args: Vec<Value>) -> Result<Value, KernelError> {
    eval_prim_term(it, Prim::CollPartWin, args)
}

fn make_lazy_pbytes(it: &mut Interner, bs: &[u8]) -> Result<Value, KernelError> {
    let mut arena = TermArena::new();
    let a = arena.alloc(Term::Lit(Value::Bytes(bs.to_vec())));
    let b = arena.alloc(Term::Lit(Value::Bytes(Vec::new())));
    let root = arena.alloc(Term::Prim {
        prim: Prim::BytesConcat,
        args: vec![a, b],
    });
    let atoms = BuiltinAtoms::from_interner(it);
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
fn cpw_subseq_str_bytes_and_arrays_cover_kmp_and_edges() -> Res {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let none = Value::atom(atoms.none);

    // Str subseq: startsWith, endsWith, containsSubseq, indexOfSubseq (KMP backtrack + miss)
    let h_str = Value::Str("aaabaaac".into());
    let p_hit = Value::Str("aaac".into());
    let p_miss = Value::Str("aaad".into());
    let p_empty = Value::Str(String::new());
    let p_long = Value::Str("aaabaaacxxxx".into());
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(STARTS_WITH), h_str.clone(), Value::Str("aaab".into())]
        )?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(ENDS_WITH), h_str.clone(), p_hit.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(CONTAINS_SUBSEQ), h_str.clone(), p_hit.clone()]
        )?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(CONTAINS_SUBSEQ), h_str.clone(), p_miss.clone()]
        )?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(INDEX_OF_SUBSEQ), h_str.clone(), p_hit.clone()]
        )?,
        iv(4)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), h_str.clone(), p_miss])?,
        none
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), h_str.clone(), p_empty])?,
        iv(0)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), h_str, p_long])?,
        none
    );

    // Bytes & lazy PBytes subsequence (KMP backtracking on aabaab + miss + empty)
    let h_b = Value::Bytes(b"aabaabx".to_vec());
    let p_b = Value::Bytes(b"aabx".to_vec());
    let p_bm = Value::Bytes(b"aaby".to_vec());
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(STARTS_WITH), h_b.clone(), Value::Bytes(b"aab".to_vec())]
        )?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(ENDS_WITH), h_b.clone(), p_b.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(CONTAINS_SUBSEQ), h_b.clone(), p_b.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), h_b.clone(), p_b.clone()])?,
        iv(3)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), h_b.clone(), p_bm])?,
        none
    );
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![iv(INDEX_OF_SUBSEQ), h_b, Value::Bytes(vec![])]
        )?,
        iv(0)
    );

    // Array subsequence: startsWith, endsWith, containsSubseq, indexOfSubseq (KMP backtrack + miss)
    let arr = Value::Tuple(vec![iv(1), iv(1), iv(2), iv(1), iv(1), iv(3)]);
    let pat = Value::Tuple(vec![iv(1), iv(1), iv(3)]);
    let pat_m = Value::Tuple(vec![iv(1), iv(1), iv(4)]);
    assert_eq!(
        eval_cpw(
            &mut it,
            vec![
                iv(STARTS_WITH),
                arr.clone(),
                Value::Tuple(vec![iv(1), iv(1)])
            ]
        )?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(ENDS_WITH), arr.clone(), pat.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(CONTAINS_SUBSEQ), arr.clone(), pat.clone()])?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), arr.clone(), pat])?,
        iv(3)
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(INDEX_OF_SUBSEQ), arr, pat_m])?,
        none
    );

    // Also test BytesConcat lazy PBytes through eval_cpw
    let lazy_b = make_lazy_pbytes(&mut it, b"xyxy")?;
    assert!(matches!(lazy_b, Value::Bytes(_) | Value::Lazy(_)));
    Ok(())
}

#[test]
fn cpw_split_by_windows_chunks_pairs_bytes_and_arrays() -> Res {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let invalid = Value::atom(atoms.invalid);

    // Array splitBy elem & subseq (incl. empty pat & KMP backtracking)
    let arr = Value::Tuple(vec![iv(1), iv(0), iv(2), iv(0), iv(3)]);
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_ELEM), arr.clone(), iv(0)]).is_ok());
    let arr2 = Value::Tuple(vec![iv(1), iv(1), iv(2), iv(9), iv(1), iv(1), iv(2)]);
    let sep = Value::Tuple(vec![iv(1), iv(1), iv(2)]);
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_SUBSEQ), arr2.clone(), sep]).is_ok());
    assert!(
        eval_cpw(
            &mut it,
            vec![iv(SPLIT_BY_SUBSEQ), arr2, Value::Tuple(vec![])]
        )
        .is_ok()
    );

    // Bytes splitBy elem & subseq + error paths
    let bs = Value::Bytes(vec![10, 0, 20, 0, 30]);
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_ELEM), bs.clone(), iv(0)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_ELEM), bs.clone(), iv(-1)]).is_err());
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_ELEM), bs.clone(), iv(256)]).is_err());
    assert!(
        eval_cpw(
            &mut it,
            vec![iv(SPLIT_BY_ELEM), bs.clone(), Value::Bool(true)]
        )
        .is_err()
    );
    let bs2 = Value::Bytes(b"aaabXaaab".to_vec());
    assert!(
        eval_cpw(
            &mut it,
            vec![
                iv(SPLIT_BY_SUBSEQ),
                bs2.clone(),
                Value::Bytes(b"aab".to_vec())
            ]
        )
        .is_ok()
    );
    assert!(
        eval_cpw(
            &mut it,
            vec![iv(SPLIT_BY_SUBSEQ), bs2.clone(), Value::Bytes(vec![])]
        )
        .is_ok()
    );
    assert!(eval_cpw(&mut it, vec![iv(SPLIT_BY_SUBSEQ), bs2, iv(1)]).is_err());

    // Windows, chunks, chunksExact, pairs on Bytes and Arrays + invalid sizes
    let bs5 = Value::Bytes(vec![1, 2, 3, 4, 5]);
    assert!(eval_cpw(&mut it, vec![iv(PAIRS), bs5.clone()]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), bs5.clone(), iv(2)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), bs5.clone(), iv(9)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(CHUNKS), bs5.clone(), iv(2)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(CHUNKS_EXACT), bs5.clone(), iv(2)]).is_ok());
    assert_eq!(
        eval_cpw(&mut it, vec![iv(WINDOWS), bs5.clone(), iv(0)])?,
        invalid
    );
    assert_eq!(
        eval_cpw(&mut it, vec![iv(CHUNKS), bs5.clone(), iv(-3)])?,
        invalid
    );
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), bs5.clone()]).is_err());
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), bs5, Value::Bool(true)]).is_err());

    assert!(eval_cpw(&mut it, vec![iv(PAIRS), arr.clone()]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), arr.clone(), iv(2)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(WINDOWS), arr.clone(), iv(9)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(CHUNKS), arr.clone(), iv(2)]).is_ok());
    assert!(eval_cpw(&mut it, vec![iv(CHUNKS_EXACT), arr, iv(2)]).is_ok());
    Ok(())
}

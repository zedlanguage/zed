//! Wave 2 coverage closure tests (part 2) for `zed-kernel`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use zed_intern::{Interner, SymId};
use zed_kernel::{
    BufferedPush, BuiltinAtoms, Commutes, EvalConfig, IntRange, KernelError, MemoryPorts, PortHost,
    PortOp, PortTxMark, Prim, Term, TermArena, TermId, Value, eval_with_interner,
    eval_with_ports_and_interner,
};
use zed_num::{CanonF64, Int, Rat};

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn lit_i(a: &mut TermArena, n: i64) -> TermId {
    a.alloc(Term::Lit(iv(n)))
}

fn mk_prim(a: &mut TermArena, prim: Prim, args: Vec<TermId>) -> TermId {
    a.alloc(Term::Prim { prim, args })
}

fn run_t(
    arena: &TermArena,
    t: TermId,
    atoms: BuiltinAtoms,
    interner: &Interner,
) -> Result<Value, KernelError> {
    eval_with_interner(arena, t, &mut BTreeMap::new(), atoms, interner)
}

#[test]
fn seq_interval_scan_and_port_sync_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let (i1, i2, i3, i5) = (
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 2),
        lit_i(&mut arena, 3),
        lit_i(&mut arena, 5),
    );
    let (i10, i15) = (lit_i(&mut arena, 10), lit_i(&mut arena, 15));
    let is1 = mk_prim(&mut arena, Prim::IntervalSetMake, vec![i1, i5]);
    let is2 = mk_prim(&mut arena, Prim::IntervalSetMake, vec![i10, i15]);
    let s_a = mk_prim(&mut arena, Prim::SeqMake, vec![i3, i1]);
    let s_b = mk_prim(&mut arena, Prim::SeqMake, vec![i2]);
    let s_cat = mk_prim(&mut arena, Prim::SeqConcat, vec![s_a, s_b]);
    let t = mk_prim(&mut arena, Prim::SetUnion, vec![is1, is2]);
    assert!(matches!(
        run_t(&arena, t, atoms, &interner).expect("ok"),
        Value::IntervalSet(_)
    ));
    let t = mk_prim(&mut arena, Prim::SeqSort, vec![s_cat, i1]);
    assert!(run_t(&arena, t, atoms, &interner).is_ok());
    let t = mk_prim(&mut arena, Prim::IntervalSetMake, vec![s_a]);
    assert!(matches!(
        run_t(&arena, t, atoms, &interner).expect("ok"),
        Value::IntervalSet(_)
    ));
}

#[test]
fn prefix_scan_and_interval_join_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let (i1, i2, i3, i5) = (
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 2),
        lit_i(&mut arena, 3),
        lit_i(&mut arena, 5),
    );
    let (i10, i15) = (lit_i(&mut arena, 10), lit_i(&mut arena, 15));
    let s_a = mk_prim(&mut arena, Prim::SeqMake, vec![i3, i1]);
    let s_b = mk_prim(&mut arena, Prim::SeqMake, vec![i2]);
    let s_cat = mk_prim(&mut arena, Prim::SeqConcat, vec![s_a, s_b]);
    let empty_seq = mk_prim(&mut arena, Prim::SeqMake, vec![]);
    let dummy_fn = arena.alloc(Term::Lit(Value::Unit));
    let rng_inc = arena.alloc(Term::Range {
        start: i1,
        end: Some(i3),
        inclusive: true,
    });
    let t = mk_prim(&mut arena, Prim::SeqSort, vec![rng_inc, i2]);
    assert!(run_t(&arena, t, atoms, &interner).is_ok());
    let iv_a = arena.alloc(Term::Tuple(vec![i1, i5, i10]));
    let iv_b = arena.alloc(Term::Tuple(vec![i1, i5, i15]));
    let iv_seq = mk_prim(&mut arena, Prim::SeqMake, vec![iv_a, iv_b]);
    let t = mk_prim(&mut arena, Prim::JoinNWay, vec![i2, iv_seq, iv_seq]);
    assert!(run_t(&arena, t, atoms, &interner).is_ok());
    for (src, flags) in [
        (empty_seq, 0),
        (rng_inc, 2 << 5),
        (s_cat, 3 << 5),
        (s_cat, 4 << 5),
    ] {
        let fl = lit_i(&mut arena, flags);
        let t = mk_prim(&mut arena, Prim::PrefixScan, vec![src, fl, dummy_fn]);
        assert!(run_t(&arena, t, atoms, &interner).is_ok());
    }
}

#[test]
fn prefix_scan_bool_and_str_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let dummy_fn = arena.alloc(Term::Lit(Value::Unit));
    let bt = arena.alloc(Term::Lit(Value::Bool(true)));
    let bf = arena.alloc(Term::Lit(Value::Bool(false)));
    let bool_seq = mk_prim(&mut arena, Prim::SeqMake, vec![bt, bf]);
    let sx = arena.alloc(Term::Lit(Value::Str("x".into())));
    let sy = arena.alloc(Term::Lit(Value::Str("y".into())));
    let str_seq = mk_prim(&mut arena, Prim::SeqMake, vec![sx, sy]);
    for (src, flags) in [(bool_seq, 8 << 5), (bool_seq, 9 << 5), (str_seq, 15 << 5)] {
        let fl = lit_i(&mut arena, flags);
        let t = mk_prim(&mut arena, Prim::PrefixScan, vec![src, fl, dummy_fn]);
        assert!(run_t(&arena, t, atoms, &interner).is_ok());
    }
}

#[test]
fn port_sync_and_memory_ports_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (p_sym, k_a) = (interner.intern("my_port"), interner.intern("a"));
    let mut arena = TermArena::new();
    let (i1, i2, i5) = (
        lit_i(&mut arena, 1),
        lit_i(&mut arena, 2),
        lit_i(&mut arena, 5),
    );
    let mut ports = MemoryPorts::new();
    let (u_t, tup_t, err_a) = (
        arena.alloc(Term::Lit(Value::Unit)),
        arena.alloc(Term::Tuple(vec![i1, i2])),
        arena.alloc(Term::Atom {
            name: k_a,
            payload: vec![],
        }),
    );
    for (op, args) in [(0, u_t), (1, tup_t), (2, i5), (3, err_a)] {
        let sync_t = arena.alloc(Term::Port(PortOp::Sync {
            port: p_sym,
            op,
            args,
        }));
        let _ = eval_with_ports_and_interner(
            &arena,
            sync_t,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
            &interner,
        );
    }
    assert!(ports.remaining_capacity(p_sym).is_none());
    let _ = ports.read_with_interner(p_sym, &[], Some(&interner));
    let _ = ports.lookup_with_interner(p_sym, &iv(1), &[], atoms, Some(&interner));
}

struct MinPort;
impl PortHost for MinPort {
    fn read(&mut self, _: SymId, _: &[Value]) -> Result<Value, KernelError> {
        Ok(Value::Unit)
    }
    fn lookup(
        &mut self,
        _: SymId,
        _: &Value,
        _: &[Value],
        _: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(Value::Unit)
    }
    fn commutes(&self, _: SymId) -> Option<Commutes> {
        None
    }
    fn is_log(&self, _: SymId) -> bool {
        false
    }
    fn push(
        &mut self,
        _: SymId,
        _: Option<Value>,
        _: Value,
        _: &[Value],
        _: BuiltinAtoms,
    ) -> Result<Value, KernelError> {
        Ok(Value::Unit)
    }
    fn begin_tx(&mut self) -> PortTxMark {
        PortTxMark(0)
    }
    fn rollback_tx(&mut self, _: PortTxMark) {}
    fn take_tx(&mut self, _: PortTxMark) -> Vec<BufferedPush> {
        Vec::new()
    }
    fn apply_committed(
        &mut self,
        _: Vec<BufferedPush>,
        _: BuiltinAtoms,
    ) -> Result<(), KernelError> {
        Ok(())
    }
}

#[test]
fn value_hash_ord_closure_and_default_port_host() {
    let vals = [
        Value::Unit,
        Value::UnboundKey,
        Value::Bool(true),
        iv(42),
        Value::Rat(Rat::new(Int::from(3i64), Int::from(4i64)).expect("ok")),
        Value::F64(CanonF64::new(1.5)),
        Value::Str("abc".to_owned()),
        Value::Bytes(vec![1, 2]),
        Value::Range(IntRange {
            start: Int::from(0i64),
            end: Some(Int::from(5i64)),
            inclusive: true,
        }),
        Value::IntervalSet(vec![(1, 3), (5, 7)]),
        Value::Atom {
            name: SymId(3),
            payload: vec![iv(1)],
        },
        Value::Tuple(vec![Value::Bool(false), Value::Unit]),
        Value::Record(BTreeMap::from([(SymId(1), iv(2))])),
        Value::Family(BTreeMap::from([(iv(1), Value::Unit)])),
    ];
    for v in &vals {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        let _ = h.finish();
        assert_eq!(v.cmp(v), std::cmp::Ordering::Equal);
    }
}

#[test]
fn closure_hash_and_default_port_host() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (px, p_sym) = (interner.intern("x"), interner.intern("p"));
    let mut arena = TermArena::new();
    let vx = arena.alloc(Term::Var(px));
    let lam = arena.alloc(Term::Lambda {
        params: vec![px],
        body: vx,
    });
    let closure = run_t(&arena, lam, atoms, &interner).expect("ok");
    let mut h = DefaultHasher::new();
    closure.hash(&mut h);
    let _ = h.finish();
    assert_eq!(closure.cmp(&closure), std::cmp::Ordering::Equal);
    let mut mp = MinPort;
    assert!(mp.remaining_capacity(p_sym).is_none());
    assert_eq!(
        mp.read_with_interner(p_sym, &[], Some(&interner))
            .expect("ok"),
        Value::Unit
    );
    assert_eq!(
        mp.lookup_with_interner(p_sym, &Value::Unit, &[], atoms, Some(&interner))
            .expect("ok"),
        Value::Unit
    );
}

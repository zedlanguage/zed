//! Targeted coverage closure for `crates/zed-kernel/src/**` (`>= 95.00%` unrounded R/F/L).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::type_test::KERNEL_TYPE_TEST_MAGIC;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FuncMemoTable, IntRange, KernelError,
    MemoryPorts, Prim, Term, TermArena, TermId, Value,
};
use zed_num::Int;

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

struct Ctx {
    it: Interner,
    atoms: BuiltinAtoms,
    a: TermArena,
}

impl Ctx {
    fn new() -> Self {
        let mut it = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut it);
        Self {
            it,
            atoms,
            a: TermArena::new(),
        }
    }

    fn lit(&mut self, v: Value) -> TermId {
        self.a.alloc(Term::Lit(v))
    }

    fn var(&mut self, s: SymId) -> TermId {
        self.a.alloc(Term::Var(s))
    }

    fn prim(&mut self, prim: Prim, args: Vec<TermId>) -> TermId {
        self.a.alloc(Term::Prim { prim, args })
    }

    fn lam(&mut self, params: Vec<SymId>, body: TermId) -> TermId {
        self.a.alloc(Term::Lambda { params, body })
    }

    fn eval(&self, root: TermId) -> Result<Value, KernelError> {
        let mut ports = MemoryPorts::new();
        EvalSession::new(
            &self.a,
            BTreeMap::new(),
            &mut ports,
            self.atoms,
            EvalConfig::default(),
        )
        .with_interner(&self.it)
        .eval(root)
    }
}

fn build_carrier_zedty(code: u8) -> Vec<u8> {
    let mut buf = Vec::with_capacity(19);
    buf.extend_from_slice(KERNEL_TYPE_TEST_MAGIC);
    buf.push(0);
    buf.extend_from_slice(&0u32.to_le_bytes());
    buf.extend_from_slice(&1u32.to_le_bytes());
    buf.push(0);
    buf.push(code);
    buf
}

#[test]
fn cov95_type_test_interval_set_and_cpw_closure() {
    let mut c = Ctx::new();
    let (l0, l1, l2) = (c.lit(iv(0)), c.lit(iv(1)), c.lit(iv(2)));
    let l_unit = c.lit(Value::Unit);
    let m0 = c.prim(Prim::MapMake, vec![]);
    let m11 = c.prim(Prim::MapSet, vec![m0, l1, l1]);
    let m_unit = c.prim(Prim::MapSet, vec![m0, l1, l_unit]);
    let rng_spec = c.lit(Value::Bytes(build_carrier_zedty(10)));

    for v in [m11, l1] {
        let t = c.prim(Prim::TestIntervalSet, vec![rng_spec, v]);
        assert_eq!(c.eval(t), Ok(Value::Bool(false)));
    }

    let closed_rng = c.lit(Value::Range(IntRange::closed(Int::zero(), Int::from(1))));
    let lazy_rng = c.prim(Prim::Drop, vec![closed_rng, l0]);
    let nf = c.lit(Value::atom(c.atoms.not_found));
    let is_bad1 = c.prim(Prim::IntervalSetMake, vec![m11]);
    let is_bad2 = c.prim(Prim::IntervalSetMake, vec![l1, m11]);
    let is_atom = c.prim(Prim::IntervalSetMake, vec![lazy_rng, nf]);
    assert!(matches!(
        c.eval(is_bad1),
        Err(KernelError::TypeMismatch { .. })
    ));
    assert!(matches!(
        c.eval(is_bad2),
        Err(KernelError::TypeMismatch { .. })
    ));
    assert_eq!(c.eval(is_atom), Ok(Value::atom(c.atoms.not_found)));

    let (l21, l22, l34) = (c.lit(iv(21)), c.lit(iv(22)), c.lit(iv(34)));
    let arr12 = c.prim(Prim::SeqMake, vec![l1, l2]);
    let px = c.it.intern("x");
    let px_v = c.var(px);
    let id_fn = c.lam(vec![px], px_v);
    let sorted_t = c.prim(Prim::CollPartWin, vec![l21, arr12]);
    assert_eq!(c.eval(sorted_t), Ok(Value::Bool(true)));
    let sorted_by = c.prim(Prim::CollPartWin, vec![l22, arr12, id_fn]);
    assert_eq!(c.eval(sorted_by), Ok(Value::Bool(true)));
    let cnt_by = c.prim(Prim::CollPartWin, vec![l34, arr12, id_fn]);
    assert!(c.eval(cnt_by).is_ok());

    let t_true = c.lit(Value::Bool(true));
    let t_false = c.lit(Value::Bool(false));
    let fn_true = c.lam(vec![px], t_true);
    let fn_false = c.lam(vec![px], t_false);
    let fn_int = c.lam(vec![px], l1);
    let fn_nf = c.lam(vec![px], nf);
    let lit_ap = c.lit(Value::Atom {
        name: c.atoms.ok,
        payload: vec![iv(9)],
    });
    let lit_a0 = c.lit(Value::atom(c.atoms.ok));
    let fn_atom_p = c.lam(vec![px], lit_ap);
    let fn_atom0 = c.lam(vec![px], lit_a0);
    let none_lit = c.lit(Value::atom(c.atoms.none));
    let take_m = c.prim(Prim::Take, vec![m11, l1]);
    let b1 = c.lit(Value::Bytes(vec![1, 2]));
    let b2 = c.lit(Value::Bytes(vec![3]));
    let pbytes = c.prim(Prim::BytesConcat, vec![b1, b2]);

    for (op, coll, f, extra) in [
        (1, m_unit, fn_atom_p, Some(none_lit)),
        (1, m11, fn_atom0, Some(none_lit)),
        (1, take_m, id_fn, Some(none_lit)),
        (1, pbytes, id_fn, Some(none_lit)),
        (3, arr12, fn_false, None),
        (5, arr12, fn_atom_p, None),
        (5, arr12, fn_atom0, None),
        (7, arr12, fn_false, None),
        (9, arr12, fn_false, None),
        (11, arr12, fn_false, None),
        (13, arr12, fn_false, None),
        (13, arr12, fn_true, None),
        (13, pbytes, fn_false, None),
    ] {
        let mut args = vec![c.lit(iv(op)), coll, f];
        if let Some(ex) = extra {
            args.push(ex);
        }
        let t = c.prim(Prim::CollPartWin, args);
        assert!(c.eval(t).is_ok(), "op={op}");
    }
    for op in [3, 5, 7, 9, 11, 13] {
        let op_l = c.lit(iv(op));
        let t = c.prim(Prim::CollPartWin, vec![op_l, arr12, fn_int]);
        assert!(matches!(c.eval(t), Err(KernelError::TypeMismatch { .. })));
    }
    for op in [3, 7, 9, 11, 13] {
        let op_l = c.lit(iv(op));
        let t = c.prim(Prim::CollPartWin, vec![op_l, arr12, fn_nf]);
        assert_eq!(c.eval(t), Ok(Value::atom(c.atoms.not_found)));
    }
    let atom_recv = c.prim(Prim::CollPartWin, vec![l1, nf, id_fn, none_lit]);
    assert_eq!(c.eval(atom_recv), Ok(Value::atom(c.atoms.not_found)));
    let op_999 = c.lit(iv(999));
    let bad_op = c.prim(Prim::CollPartWin, vec![op_999, arr12]);
    assert!(matches!(
        c.eval(bad_op),
        Err(KernelError::TypeMismatch { .. })
    ));
}

#[test]
fn cov95_eval_memo_all_carriers_and_closure_guards() {
    let mut c = Ctx::new();
    let (l0, l1) = (c.lit(iv(0)), c.lit(iv(1)));
    let px = c.it.intern("mx");
    let px_v = c.var(px);
    let body_memo = px_v;
    let lam_memo = c.lam(vec![px], body_memo);
    let body_unmemo = c.lit(iv(43));
    let lam_unmemo = c.lam(vec![px], body_unmemo);

    let mut memo_tbl = FuncMemoTable::new();
    memo_tbl.fn_bodies.insert(body_memo, 1);

    let b1 = c.lit(Value::Bytes(vec![1, 2]));
    let b2 = c.lit(Value::Bytes(vec![3, 4]));
    let pbytes = c.prim(Prim::BytesConcat, vec![b1, b2]);
    let m0 = c.prim(Prim::MapMake, vec![]);
    let m_pmap = c.prim(Prim::MapSet, vec![m0, l1, l1]);
    let m_take = c.prim(Prim::Take, vec![m_pmap, l1]);
    let m_with_clo = c.prim(Prim::MapSet, vec![m0, l1, lam_unmemo]);
    let v_with_clo = c.prim(Prim::SeqMake, vec![lam_unmemo]);
    let fam_clo = c.prim(Prim::MapMake, vec![l1, lam_unmemo]);
    let rec_v = c.lit(Value::Record(BTreeMap::from([(px, iv(7))])));
    let rec_clo = c.a.alloc(Term::Record(vec![(px, lam_unmemo)]));
    let kp_v = c.lit(Value::KeyPath(vec![iv(1), iv(2)]));
    let atom_p = c.lit(Value::Atom {
        name: c.atoms.ok,
        payload: vec![iv(5)],
    });
    let tup_clo = c.a.alloc(Term::Tuple(vec![lam_unmemo]));

    let mut calls = Vec::new();
    for arg in [
        pbytes, pbytes, m_take, m_with_clo, v_with_clo, fam_clo, m_pmap, rec_v, rec_v, rec_clo,
        kp_v, kp_v, atom_p, atom_p, tup_clo, lam_unmemo,
    ] {
        calls.push(c.a.alloc(Term::App {
            callee: lam_memo,
            args: vec![arg],
        }));
    }
    calls.push(c.a.alloc(Term::App {
        callee: lam_unmemo,
        args: vec![l0],
    }));
    // Memoized functions returning closure-bearing containers hit `value_contains_closure`.
    for (idx, ret_body) in [
        v_with_clo, m_with_clo, fam_clo, rec_clo, tup_clo, lam_unmemo,
    ]
    .into_iter()
    .enumerate()
    {
        let p_i = c.it.intern(&format!("mc_{idx}"));
        let lam_ret = c.lam(vec![p_i], ret_body);
        memo_tbl.fn_bodies.insert(ret_body, 1);
        let arg_i = c.lit(iv(idx as i64));
        calls.push(c.a.alloc(Term::App {
            callee: lam_ret,
            args: vec![arg_i],
        }));
    }
    let all = c.a.alloc(Term::Tuple(calls));
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &c.a,
        BTreeMap::new(),
        &mut ports,
        c.atoms,
        EvalConfig::default(),
    )
    .with_interner(&c.it)
    .with_func_memo(memo_tbl);
    assert!(sess.eval(all).is_ok());
    let (hits, misses) = sess.memo_stats();
    assert!(hits >= 4 && misses >= 4, "hits={hits}, misses={misses}");
}

#[test]
fn cov95_cpw_undefined_dep_in_definedness_fix() {
    let mut c = Ctx::new();
    let (f_s, k_s, x_s) = (c.it.intern("df"), c.it.intern("dk"), c.it.intern("dx"));
    let (l0, l1, l2) = (c.lit(iv(0)), c.lit(iv(1)), c.lit(iv(2)));
    let dom = c.a.alloc(Term::Range {
        start: l0,
        end: Some(l2),
        inclusive: false,
    });
    let (f_v, k_v) = (c.var(f_s), c.var(k_s));
    let is_one = c.prim(Prim::Eq, vec![k_v, l1]);
    let arr12 = c.prim(Prim::SeqMake, vec![l1, l2]);
    let read_f1 = c.prim(Prim::At, vec![f_v, l1]);
    let cb_int = c.lam(vec![x_s], read_f1);
    let read_bool = c.prim(Prim::Gt, vec![read_f1, l0]);
    let cb_bool = c.lam(vec![x_s], read_bool);
    let none_lit = c.lit(Value::atom(c.atoms.none));
    let m0 = c.prim(Prim::MapMake, vec![]);

    for (op, cb, extra) in [
        (22, cb_int, None),
        (29, cb_int, None),
        (34, cb_int, None),
        (1, cb_int, Some(none_lit)),
        (3, cb_bool, None),
        (7, cb_bool, None),
        (13, cb_bool, None),
    ] {
        let mut args = vec![c.lit(iv(op)), arr12, cb];
        if let Some(ex) = extra {
            args.push(ex);
        }
        let cpw = c.prim(Prim::CollPartWin, args);
        let step = c.a.alloc(Term::If {
            cond: is_one,
            then_br: l1,
            else_br: cpw,
        });
        let fix = c.a.alloc(Term::Fix {
            kind: FixKind::Definedness {
                key_var: k_s,
                domain: Some(dom),
            },
            self_var: f_s,
            init: m0,
            step,
        });
        let at0 = c.prim(Prim::At, vec![fix, l0]);
        assert!(c.eval(at0).is_ok(), "fix op={op}");
    }
}

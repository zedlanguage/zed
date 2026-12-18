//! Spec-completeness integration suite for `crates/zed-kernel/**`.
//!
//! Verifies `floor`/`ceil`/`trunc`, `Set` vs `Map` carrier identity, `BiMap`
//! `.inv` & collection `Term::Field` projections, `Bytes`/`SmallBytes`/`PBytes`,
//! `ElseHandle` restitution, quantifier upfront validation & 2-arg `(k, v)`,
//! `LazyFamilyNode::Range`, `DagSchedule` outer captures, `JoinNWay`, and
//! `@memoized` `PMap`/`PSet`/`Range` hashing.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::interval_set::KERNEL_INTERVAL_SET_MAGIC;
use zed_kernel::type_test::{KERNEL_TYPE_TEST_MAGIC, eval_type_test};
use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FamilyArena, FuncMemoTable, IntRange,
    KernelDagChunk, KernelError, MatchArm, MemoryPorts, Pattern, Prim, Term, TermArena, TermId,
    Value,
};
use zed_num::{CanonF64, Int};

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}
fn fv(x: f64) -> Value {
    Value::F64(CanonF64::new(x))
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

    fn field_s(&mut self, target: TermId, name: &str) -> TermId {
        let field = self.it.intern(name);
        self.a.alloc(Term::Field { target, field })
    }

    fn discard(&mut self, source: TermId, key_var: SymId, val_var: SymId, pred: TermId) -> TermId {
        self.a.alloc(Term::Discard {
            source,
            key_var,
            val_var,
            pred,
            mode: DiscardMode::Shallow,
        })
    }

    fn lam(&mut self, params: Vec<SymId>, body: TermId) -> TermId {
        self.a.alloc(Term::Lambda { params, body })
    }

    fn else_h(&mut self, expr: TermId, atom: SymId, fallback: TermId) -> TermId {
        self.a.alloc(Term::Else {
            expr,
            atoms: vec![atom],
            bind: None,
            fallback,
        })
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

fn build_zedis_single(lo: i64, hi: i64) -> Vec<u8> {
    let mut buf = Vec::with_capacity(32);
    buf.extend_from_slice(KERNEL_INTERVAL_SET_MAGIC);
    buf.extend_from_slice(&[0, 0, 0, 0]);
    buf.extend_from_slice(&1u32.to_le_bytes());
    buf.extend_from_slice(&lo.to_le_bytes());
    buf.extend_from_slice(&hi.to_le_bytes());
    buf
}

fn emit_math_round(c: &mut Ctx, mode: &str, x_arg: TermId) -> TermId {
    let x_s = c.it.intern("_mx");
    let t_s = c.it.intern("_mt");
    let xv = c.var(x_s);
    let tv = c.var(t_s);
    let t_expr = c.prim(Prim::CastToInt, vec![xv]);
    if mode == "trunc" {
        return c.a.alloc(Term::Let {
            name: x_s,
            value: x_arg,
            body: t_expr,
        });
    }
    let tf = c.prim(Prim::CastToF64, vec![tv]);
    let one = c.lit(iv(1));
    let (cmp, step) = if mode == "floor" {
        (Prim::Lt, Prim::Sub)
    } else {
        (Prim::Gt, Prim::Add)
    };
    let cond = c.prim(cmp, vec![xv, tf]);
    let adj = c.prim(step, vec![tv, one]);
    let body = c.a.alloc(Term::If {
        cond,
        then_br: adj,
        else_br: tv,
    });
    let let_t = c.a.alloc(Term::Let {
        name: t_s,
        value: t_expr,
        body,
    });
    c.a.alloc(Term::Let {
        name: x_s,
        value: x_arg,
        body: let_t,
    })
}

#[test]
fn semantics_math_rounding_and_set_map_identity() {
    let mut c = Ctx::new();
    let two60 = 1_152_921_504_606_846_976.0_f64;
    let nf = Value::atom(c.atoms.not_finite);
    for (x, ef, ec, et) in [
        (-3.9, iv(-4), iv(-3), iv(-3)),
        (-3.0, iv(-3), iv(-3), iv(-3)),
        (-0.0, iv(0), iv(0), iv(0)),
        (0.0, iv(0), iv(0), iv(0)),
        (3.1, iv(3), iv(4), iv(3)),
        (two60, iv(1 << 60), iv(1 << 60), iv(1 << 60)),
        (f64::NAN, nf.clone(), nf.clone(), nf.clone()),
        (f64::INFINITY, nf.clone(), nf.clone(), nf),
    ] {
        let lit = c.lit(fv(x));
        let (tf, tc, tt) = (
            emit_math_round(&mut c, "floor", lit),
            emit_math_round(&mut c, "ceil", lit),
            emit_math_round(&mut c, "trunc", lit),
        );
        assert_eq!(c.eval(tf), Ok(ef));
        assert_eq!(c.eval(tc), Ok(ec));
        assert_eq!(c.eval(tt), Ok(et));
    }

    let set_spec = c.lit(Value::Bytes(build_carrier_zedty(8)));
    let map_spec = c.lit(Value::Bytes(build_carrier_zedty(9)));
    let (l0, l1, l2, l3) = (c.lit(iv(0)), c.lit(iv(1)), c.lit(iv(2)), c.lit(iv(3)));
    let s0 = c.prim(Prim::SetMake, vec![]);
    let s12 = c.prim(Prim::SetMake, vec![l1, l2]);
    let s123 = c.prim(Prim::SetInsert, vec![s12, l3]);
    let s23 = c.prim(Prim::SetRemove, vec![s123, l1]);
    let su = c.prim(Prim::SetUnion, vec![s23, s12]);
    let si = c.prim(Prim::SetInter, vec![su, s23]);
    let sd = c.prim(Prim::SetDiff, vec![su, s12]);
    let m0 = c.prim(Prim::MapMake, vec![]);
    let m11 = c.prim(Prim::MapSet, vec![m0, l1, l1]);
    let m_img = c.prim(Prim::MapImage, vec![m11]);
    let (kv, vv) = (c.it.intern("k"), c.it.intern("v"));
    let v_ref = c.var(vv);
    let gt1 = c.prim(Prim::Gt, vec![v_ref, l1]);
    let s_where = c.discard(s123, kv, vv, gt1);
    let s_take = c.prim(Prim::Take, vec![s_where, l2]);
    let s_drop = c.prim(Prim::Drop, vec![s_take, l0]);
    let s_slice = c.prim(Prim::Slice, vec![s_drop, l0, l2]);

    for st in [
        s0, s12, s123, s23, su, si, sd, m_img, s_where, s_take, s_drop, s_slice,
    ] {
        let is_s = c.prim(Prim::TestIntervalSet, vec![set_spec, st]);
        let is_m = c.prim(Prim::TestIntervalSet, vec![map_spec, st]);
        assert_eq!(c.eval(is_s), Ok(Value::Bool(true)));
        assert_eq!(c.eval(is_m), Ok(Value::Bool(false)));
    }
    for mt in [m0, m11] {
        let is_s = c.prim(Prim::TestIntervalSet, vec![set_spec, mt]);
        let is_m = c.prim(Prim::TestIntervalSet, vec![map_spec, mt]);
        assert_eq!(c.eval(is_s), Ok(Value::Bool(false)));
        assert_eq!(c.eval(is_m), Ok(Value::Bool(true)));
    }
    let diff_sm = c.prim(Prim::JoinDiff, vec![s0, m0, l0]);
    assert!(c.eval(diff_sm).is_ok());

    let empty_arena = FamilyArena::new();
    let mut raw_set = BTreeMap::new();
    raw_set.insert(iv(5), iv(5));
    assert_eq!(
        eval_type_test(
            &empty_arena,
            &build_carrier_zedty(8),
            &Value::Family(raw_set)
        ),
        Ok(Value::Bool(true))
    );

    let b_emp = c.lit(Value::Bytes(vec![]));
    let b_ty = c.lit(Value::Bytes(build_carrier_zedty(2)));
    let b_is = c.lit(Value::Bytes(build_zedis_single(10, 20)));
    let pb_ty = c.prim(Prim::BytesConcat, vec![b_ty, b_emp]);
    let pb_is = c.prim(Prim::BytesConcat, vec![b_is, b_emp]);
    let l15 = c.lit(iv(15));
    let tt_pb = c.prim(Prim::TestIntervalSet, vec![pb_ty, l1]);
    let is_pb = c.prim(Prim::TestIntervalSet, vec![pb_is, l15]);
    assert_eq!(c.eval(tt_pb), Ok(Value::Bool(true)));
    assert_eq!(c.eval(is_pb), Ok(Value::Bool(true)));

    let px = c.it.intern("px");
    let px_v = c.var(px);
    let l10 = c.lit(iv(10));
    let mul10 = c.prim(Prim::Mul, vec![px_v, l10]);
    let fn_mul10 = c.lam(vec![px], mul10);
    let none_lit = c.lit(Value::atom(c.atoms.none));
    let set_wm = c.prim(Prim::CollPartWin, vec![l1, s_where, fn_mul10, none_lit]);
    let set_wm_chk = c.prim(Prim::TestIntervalSet, vec![set_spec, set_wm]);
    assert_eq!(c.eval(set_wm_chk), Ok(Value::Bool(true)));

    let l20 = c.lit(iv(20));
    let m12 = c.prim(Prim::MapMake, vec![l1, l10, l2, l20]);
    let k_ref = c.var(kv);
    let k_gt1 = c.prim(Prim::Gt, vec![k_ref, l1]);
    let m_where = c.discard(m12, kv, vv, k_gt1);
    let map_wm = c.prim(Prim::CollPartWin, vec![l1, m_where, fn_mul10, none_lit]);
    let mut exp_map_wm = BTreeMap::new();
    exp_map_wm.insert(iv(2), iv(200));
    assert_eq!(c.eval(map_wm), Ok(Value::Family(exp_map_wm)));

    let mut lit_m = BTreeMap::new();
    lit_m.insert(iv(1), iv(1));
    let closed_rng = c.lit(Value::Range(IntRange::closed(Int::zero(), Int::from(1))));
    let lazy_rng = c.prim(Prim::Drop, vec![closed_rng, l0]);
    let l100 = c.lit(iv(100));
    let l200 = c.lit(iv(200));
    for (scrut, want) in [(m11, iv(100)), (lazy_rng, iv(200))] {
        let mt = c.a.alloc(Term::Match {
            scrutinee: scrut,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Lit(Value::Family(lit_m.clone())),
                    body: l100,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: l200,
                },
            ],
        });
        assert_eq!(c.eval(mt), Ok(want));
    }
}

#[test]
fn semantics_fields_bytes_else_quant_range_dag_and_memo() {
    let mut c = Ctx::new();
    let (l0, l1, l2, l3) = (c.lit(iv(0)), c.lit(iv(1)), c.lit(iv(2)), c.lit(iv(3)));
    let (l10, l20) = (c.lit(iv(10)), c.lit(iv(20)));
    let m0 = c.prim(Prim::MapMake, vec![]);
    let m11 = c.prim(Prim::MapSet, vec![m0, l1, l1]);
    let m12 = c.prim(Prim::MapMake, vec![l1, l10, l2, l20]);
    let rng_spec = c.lit(Value::Bytes(build_carrier_zedty(10)));
    let closed_rng = c.lit(Value::Range(IntRange::closed(Int::zero(), Int::from(1))));
    let lazy_rng = c.prim(Prim::Drop, vec![closed_rng, l0]);

    let m_inv = c.field_s(m12, "inv");
    let m_inv_inv = c.field_s(m_inv, "inverse");
    assert_eq!(c.eval(m_inv_inv), c.eval(m12));
    let f_img_t = c.field_s(m12, "image");
    assert!(c.eval(f_img_t).is_ok());

    let arr_t = c.prim(Prim::SeqMake, vec![l1, l2, l3]);
    let bs_small = c.lit(Value::Bytes((1..15u8).collect()));
    let bs_large = c.lit(Value::Bytes((0..32u8).collect()));
    let bs_pbytes = c.prim(Prim::BytesConcat, vec![bs_small, bs_large]);
    let str_t = c.lit(Value::Str("éa".to_owned()));
    let iset0 = c.prim(Prim::IntervalSetMake, vec![]);
    let iset1 = c.lit(Value::IntervalSet(vec![(10, 12)]));
    let iset2 = c.lit(Value::IntervalSet(vec![(1, 3), (10, 11)]));
    let (f_bad, f_len) = (c.it.intern("no_such_field"), c.it.intern("len"));
    for (target, field, want) in [
        (m12, "keys", Ok(Value::Tuple(vec![iv(1), iv(2)]))),
        (m12, "values", Ok(Value::Tuple(vec![iv(10), iv(20)]))),
        (m12, "count", Ok(iv(2))),
        (m0, "is_empty", Ok(Value::Bool(true))),
        (arr_t, "len", Ok(iv(3))),
        (bs_pbytes, "len", Ok(iv(46))),
        (str_t, "len", Ok(iv(2))),
        (str_t, "byte_len", Ok(iv(3))),
        (iset0, "is_empty", Ok(Value::Bool(true))),
        (iset2, "len", Ok(iv(5))),
        (iset2, "count", Ok(iv(2))),
        (iset2, "interval_count", Ok(iv(2))),
        (m12, "no_such_field", Err(KernelError::MissingField(f_bad))),
        (l1, "len", Err(KernelError::MissingField(f_len))),
    ] {
        let t = c.field_s(target, field);
        assert_eq!(c.eval(t), want);
    }

    // ElseHandle restitution on ArraySet #outOfBounds and ArrayPop #empty.
    let l99 = c.lit(iv(99));
    let oob_set = c.prim(Prim::ArraySet, vec![arr_t, l99, l1]);
    let restituted = c.else_h(oob_set, c.atoms.out_of_bounds, arr_t);
    assert_eq!(
        c.eval(restituted),
        Ok(Value::Tuple(vec![iv(1), iv(2), iv(3)]))
    );
    let empty_arr = c.prim(Prim::SeqMake, vec![]);
    let pop_empty = c.prim(Prim::ArrayPop, vec![empty_arr]);
    let pop_else = c.else_h(pop_empty, c.atoms.empty, arr_t);
    assert_eq!(
        c.eval(pop_else),
        Ok(Value::Tuple(vec![iv(1), iv(2), iv(3)]))
    );

    // Quantifiers & Group upfront validation, 2-arg (k, v), and carriers.
    let (p1, p2, p3) = (c.it.intern("q1"), c.it.intern("q2"), c.it.intern("q3"));
    let t_true = c.lit(Value::Bool(true));
    let fn_3arg = c.lam(vec![p1, p2, p3], t_true);
    for prim in [Prim::Find, Prim::Any, Prim::All, Prim::Group] {
        let bad_call = c.prim(prim, vec![m0, l1]);
        let bad_arity = c.prim(prim, vec![m0, fn_3arg]);
        assert_eq!(c.eval(bad_call), Err(KernelError::NotCallable));
        assert!(matches!(
            c.eval(bad_arity),
            Err(KernelError::ArityMismatch {
                expected: 3,
                got: 1
            })
        ));
    }
    let (v1, v2) = (c.var(p1), c.var(p2));
    let gt_kv = c.prim(Prim::Ge, vec![v2, v1]);
    let fn_kv = c.lam(vec![p1, p2], gt_kv);
    for coll in [arr_t, bs_pbytes, iset1, iset2] {
        let ft = c.prim(Prim::Find, vec![coll, fn_kv]);
        let at = c.prim(Prim::Any, vec![coll, fn_kv]);
        let ot = c.prim(Prim::SeqOrderedValues, vec![coll]);
        assert!(c.eval(ft).is_ok());
        assert_eq!(c.eval(at), Ok(Value::Bool(true)));
        assert!(c.eval(ot).is_ok());
    }

    // LazyFamilyNode::Range across primitives.
    let l4 = c.lit(iv(4));
    let l21 = c.lit(iv(21));
    for (prim, args, want) in [
        (
            Prim::TestIntervalSet,
            vec![rng_spec, lazy_rng],
            Value::Bool(true),
        ),
        (Prim::RangeGet, vec![lazy_rng, l1], iv(1)),
        (Prim::RangeContains, vec![lazy_rng, l1], Value::Bool(true)),
        (
            Prim::IntervalSetMake,
            vec![lazy_rng],
            Value::IntervalSet(vec![(0, 1)]),
        ),
        (
            Prim::SetUnion,
            vec![iset1, lazy_rng],
            Value::IntervalSet(vec![(0, 1), (10, 12)]),
        ),
        (Prim::CollPartWin, vec![l21, lazy_rng], Value::Bool(true)),
        (
            Prim::KeypathEntries,
            vec![lazy_rng],
            Value::Tuple(vec![
                Value::Str("[0]".to_owned()),
                Value::Str("[1]".to_owned()),
            ]),
        ),
        (
            Prim::SeqSliceByKey,
            vec![arr_t, l4, lazy_rng],
            Value::Tuple(vec![iv(1)]),
        ),
    ] {
        let t = c.prim(prim, args);
        assert_eq!(c.eval(t), Ok(want));
    }
    let t_rng_sl = c.prim(Prim::RangeSlice, vec![lazy_rng, l0, l1]);
    assert!(c.eval(t_rng_sl).is_ok());

    // DagSchedule outer captures + JoinNWay inner/zip.
    let (cap_s, ch_s, fk_s) = (
        c.it.intern("cap_outer"),
        c.it.intern("ch0"),
        c.it.intern("fk"),
    );
    let mk_dag = |c: &mut Ctx, body, outputs| {
        c.a.alloc(Term::DagSchedule {
            chunks: vec![KernelDagChunk { bind: ch_s, body }],
            outputs,
        })
    };
    let (dag1, dag2) = (
        mk_dag(&mut c, l1, vec![cap_s]),
        mk_dag(&mut c, l2, vec![cap_s, ch_s]),
    );
    let l77 = c.lit(iv(77));
    for (dag, want) in [(dag1, iv(77)), (dag2, Value::Tuple(vec![iv(77), iv(2)]))] {
        let fam = c.a.alloc(Term::Fam {
            domain: lazy_rng,
            key_var: fk_s,
            body: dag,
        });
        let at0 = c.prim(Prim::At, vec![fam, l0]);
        let wrapped = c.a.alloc(Term::Let {
            name: cap_s,
            value: l77,
            body: at0,
        });
        assert_eq!(c.eval(wrapped), Ok(want));
    }
    let m_single = c.prim(Prim::MapMake, vec![l2, l3]);
    let j_inner = c.prim(Prim::JoinNWay, vec![l0, m12, m_single]);
    let j_zip_fail = c.prim(Prim::JoinNWay, vec![l1, m12, m_single]);
    assert!(c.eval(j_inner).is_ok());
    assert_eq!(c.eval(j_zip_fail), Ok(Value::atom(c.atoms.assert_empty)));

    // @memoized PMap/PSet/Range hashing + apply_closure_with_fuel.
    let mp = c.it.intern("mp");
    let mp_v = c.var(mp);
    let memo_body = c.prim(Prim::Count, vec![mp_v]);
    let memo_lam = c.lam(vec![mp], memo_body);
    let mut memo_tbl = FuncMemoTable::new();
    memo_tbl.fn_bodies.insert(memo_body, 1);
    let m11_dup = c.prim(Prim::MapMake, vec![l1, l1]);
    let s1 = c.prim(Prim::SetMake, vec![l1]);
    let app = |c: &mut Ctx, arg| {
        c.a.alloc(Term::App {
            callee: memo_lam,
            args: vec![arg],
        })
    };
    let (c1, c2, c3, c4) = (
        app(&mut c, m11_dup),
        app(&mut c, m11),
        app(&mut c, s1),
        app(&mut c, lazy_rng),
    );
    let seq_dup = c.prim(Prim::SeqMake, vec![m11, m11, lazy_rng]);
    let sort_dup = c.prim(Prim::SeqSort, vec![seq_dup, l4, memo_lam]);
    let all_memo = c.a.alloc(Term::Tuple(vec![c1, c2, c3, c4, sort_dup]));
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
    assert!(sess.eval(all_memo).is_ok());
    let (hits, misses) = sess.memo_stats();
    assert!(hits >= 4 && misses == 3, "hits={hits}, misses={misses}");
}

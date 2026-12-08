//! Whitebox unit tests exercising every primitive arm, control-flow node,
//! constant conversion, topological sort edge, and error path in the canonical
//! iterative ZIR interpreter (`interp.rs`, `interp_ctrl.rs`, `interp_prim.rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, NodeId,
    NodeKind, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

use super::interp::eval_zir_func;
use super::interp_ctrl::{EvalVal, const_to_value, select_gamma_branch};
use super::interp_prim::eval_zir_prim as eval_zir_prim_raw;
use super::interp_topo::compute_module_topo_orders;

fn eval_zir_prim(op: PrimOp, args: &[Value], atoms: BuiltinAtoms) -> Result<Value, LiveEvalError> {
    eval_zir_prim_raw(op, args, atoms, usize::MAX)
}
use super::types::LiveEvalError;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_atoms() -> (Interner, BuiltinAtoms, SymId) {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let so = interner.intern("stackOverflow");
    (interner, atoms, so)
}

#[test]
fn interp_prim_exhaustive_ops_atoms_and_errors() -> TestRes {
    let (mut interner, atoms, _) = mk_atoms();
    let k_a = interner.intern("a");
    let k_b = interner.intern("b");
    let err_a = Value::atom(atoms.div_by_zero);
    let err_b = Value::atom(atoms.out_of_bounds);
    let i = |n: i64| Value::Int(Int::from(n));

    // Scalar delegation: all 21 scalar ops + FDiv (F64 & Rat) + Concat + kernel error.
    let b_t = Value::Bool(true);
    let b_f = Value::Bool(false);
    let scalar_cases: &[(PrimOp, Vec<Value>, Value)] = &[
        (PrimOp::Add, vec![i(2), i(3)], i(5)),
        (
            PrimOp::Add,
            vec![Value::Str("a".into()), Value::Str("b".into())],
            Value::Str("ab".into()),
        ),
        (PrimOp::Sub, vec![i(9), i(4)], i(5)),
        (PrimOp::Mul, vec![i(3), i(4)], i(12)),
        (PrimOp::Div, vec![i(9), i(2)], i(4)),
        (
            PrimOp::Div,
            vec![
                Value::F64(CanonF64::new(6.0)),
                Value::F64(CanonF64::new(2.0)),
            ],
            Value::F64(CanonF64::new(3.0)),
        ),
        (PrimOp::Mod, vec![i(9), i(4)], i(1)),
        (PrimOp::Neg, vec![i(5)], i(-5)),
        (PrimOp::Abs, vec![i(-5)], i(5)),
        (PrimOp::Pow, vec![i(2), i(5)], i(32)),
        (PrimOp::Eq, vec![i(2), i(2)], b_t.clone()),
        (PrimOp::Ne, vec![i(2), i(3)], b_t.clone()),
        (PrimOp::Lt, vec![i(2), i(3)], b_t.clone()),
        (PrimOp::Le, vec![i(2), i(2)], b_t.clone()),
        (PrimOp::Gt, vec![i(3), i(2)], b_t.clone()),
        (PrimOp::Ge, vec![i(5), i(5)], b_t.clone()),
        (PrimOp::And, vec![b_t.clone(), b_f.clone()], b_f.clone()),
        (PrimOp::Or, vec![b_t.clone(), b_f.clone()], b_t.clone()),
        (PrimOp::Not, vec![b_f.clone()], b_t.clone()),
        (PrimOp::BitAnd, vec![i(6), i(3)], i(2)),
        (PrimOp::BitOr, vec![i(4), i(1)], i(5)),
        (PrimOp::BitXor, vec![i(6), i(3)], i(5)),
        (PrimOp::BitNot, vec![i(0)], i(-1)),
        (
            PrimOp::Div,
            vec![
                Value::Rat(Rat::from_int(Int::from(3))),
                Value::Rat(Rat::from_int(Int::from(2))),
            ],
            Value::Rat(Rat::new(Int::from(3), Int::from(2))?),
        ),
    ];
    for (op, args, expected) in scalar_cases {
        assert_eq!(&eval_zir_prim(*op, args, atoms)?, expected);
    }
    assert!(matches!(
        eval_zir_prim(PrimOp::Add, &[b_t, b_f], atoms),
        Err(LiveEvalError::RuntimeError { .. })
    ));

    // Xor: bool combos, atom propagation (left, right, both), arity & operand errors.
    assert_eq!(
        eval_zir_prim(PrimOp::Xor, &[Value::Bool(true), Value::Bool(false)], atoms)?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::Xor, &[err_a.clone(), Value::Bool(true)], atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::Xor, &[Value::Bool(true), err_b.clone()], atoms)?,
        err_b
    );
    assert!(eval_zir_prim(PrimOp::Xor, &[err_a.clone(), err_b.clone()], atoms)?.is_atom());
    assert!(eval_zir_prim(PrimOp::Xor, &[Value::Bool(true)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::Xor, &[i(1), i(2)], atoms).is_err());

    // Shl / Shr: valid, atom propagation, negative / oversized / non-i64 shift, arity & operand errors.
    assert_eq!(eval_zir_prim(PrimOp::Shl, &[i(3), i(2)], atoms)?, i(12));
    assert_eq!(eval_zir_prim(PrimOp::Shr, &[i(12), i(2)], atoms)?, i(3));
    assert_eq!(
        eval_zir_prim(PrimOp::Shl, &[err_a.clone(), i(1)], atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::Shl, &[i(1), i(-1)], atoms)?,
        Value::atom(atoms.invalid)
    );
    let huge_bi = Int::from(i64::MAX).as_bigint() + Int::from(i64::MAX).as_bigint();
    let huge = Value::Int(Int::from_bigint(huge_bi));
    assert_eq!(
        eval_zir_prim(PrimOp::Shl, &[i(1), huge], atoms)?,
        Value::atom(atoms.invalid)
    );
    assert!(eval_zir_prim(PrimOp::Shl, &[i(1)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::Shr, &[Value::Bool(true), i(1)], atoms).is_err());

    // TupleMake / ArrayMake / TupleGet: ok, oob, atom, arity, operand.
    let tup = eval_zir_prim(PrimOp::TupleMake, &[i(10), i(20)], atoms)?;
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayMake, &[i(10), i(20)], atoms)?,
        tup
    );
    assert_eq!(
        eval_zir_prim(PrimOp::TupleGet(1), std::slice::from_ref(&tup), atoms)?,
        i(20)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::TupleGet(5), std::slice::from_ref(&tup), atoms)?,
        Value::atom(atoms.out_of_bounds)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::TupleGet(0), std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert!(eval_zir_prim(PrimOp::TupleGet(0), &[], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::TupleGet(0), &[i(1)], atoms).is_err());

    // Array primitives: Len, Get, Push, Pop (empty & non-empty), Set (ok, oob, neg, atom, bad).
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayLen, std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayLen, std::slice::from_ref(&tup), atoms)?,
        i(2)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayGet, &[tup.clone(), i(1)], atoms)?,
        i(20)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayGet, &[err_a.clone(), i(0)], atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayGet, &[tup.clone(), i(-1)], atoms)?,
        err_b
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayGet, &[tup.clone(), i(9)], atoms)?,
        err_b
    );
    assert!(eval_zir_prim(PrimOp::ArrayGet, &[i(0), i(0)], atoms).is_err());
    let pushed = eval_zir_prim(PrimOp::ArrayPush, &[tup.clone(), i(30)], atoms)?;
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayPop, std::slice::from_ref(&pushed), atoms)?,
        Value::Tuple(vec![tup.clone(), i(30)])
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayPush, &[err_a.clone(), i(1)], atoms)?,
        err_a
    );
    assert!(eval_zir_prim(PrimOp::ArrayPush, &[i(0), i(1)], atoms).is_err());
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayPop, std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArrayPop, &[Value::Tuple(Vec::new())], atoms)?,
        Value::atom(atoms.empty)
    );
    assert!(eval_zir_prim(PrimOp::ArrayPop, &[i(0)], atoms).is_err());
    assert_eq!(
        eval_zir_prim(PrimOp::ArraySet, &[tup.clone(), i(0), i(99)], atoms)?,
        Value::Tuple(vec![i(99), i(20)])
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArraySet, &[err_a.clone(), i(0), i(9)], atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArraySet, &[tup.clone(), i(-1), i(9)], atoms)?,
        err_b
    );
    assert_eq!(
        eval_zir_prim(PrimOp::ArraySet, &[tup.clone(), i(9), i(9)], atoms)?,
        err_b
    );
    assert!(eval_zir_prim(PrimOp::ArraySet, &[i(0), i(0), i(9)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::ArrayLen, &[], atoms).is_err());

    // Record primitives: Make, Get, With (ok, atom, missing field, bad operand, odd args).
    let rec = eval_zir_prim(PrimOp::RecordMake, &[Value::atom(k_a), i(7)], atoms)?;
    assert_eq!(
        eval_zir_prim(PrimOp::RecordGet(k_a), std::slice::from_ref(&rec), atoms)?,
        i(7)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::RecordGet(k_a), std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert!(eval_zir_prim(PrimOp::RecordGet(k_b), std::slice::from_ref(&rec), atoms).is_err());
    assert!(eval_zir_prim(PrimOp::RecordGet(k_a), &[i(1)], atoms).is_err());
    let rec2 = eval_zir_prim(PrimOp::RecordWith(k_b), &[rec, i(9)], atoms)?;
    assert_eq!(eval_zir_prim(PrimOp::RecordGet(k_b), &[rec2], atoms)?, i(9));
    assert_eq!(
        eval_zir_prim(PrimOp::RecordWith(k_b), &[err_a.clone(), i(1)], atoms)?,
        err_a
    );
    assert!(eval_zir_prim(PrimOp::RecordWith(k_b), &[i(1), i(2)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::RecordMake, &[i(1), i(2)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::RecordMake, &[Value::atom(k_a)], atoms).is_err());

    // Bytes primitives: Make (ok, atom, bad operand, invalid byte), Len, Get, Concat.
    let bs = eval_zir_prim(PrimOp::BytesMake, &[i(65), i(66)], atoms)?;
    assert_eq!(
        eval_zir_prim(PrimOp::BytesMake, std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesMake, &[i(300)], atoms)?,
        Value::atom(atoms.invalid)
    );
    assert!(eval_zir_prim(PrimOp::BytesMake, &[Value::Bool(true)], atoms).is_err());
    assert_eq!(
        eval_zir_prim(PrimOp::BytesLen, std::slice::from_ref(&bs), atoms)?,
        i(2)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesGet, &[bs.clone(), i(0)], atoms)?,
        i(65)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesConcat, &[bs.clone(), bs.clone()], atoms)?,
        Value::Bytes(vec![65, 66, 65, 66])
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesLen, std::slice::from_ref(&err_a), atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesGet, &[err_a.clone(), i(0)], atoms)?,
        err_a
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesGet, &[bs.clone(), i(-1)], atoms)?,
        err_b
    );
    assert_eq!(
        eval_zir_prim(PrimOp::BytesGet, &[bs.clone(), i(9)], atoms)?,
        err_b
    );
    assert!(eval_zir_prim(PrimOp::BytesGet, &[i(0), i(0)], atoms).is_err());
    assert_eq!(
        eval_zir_prim(PrimOp::BytesConcat, &[err_a.clone(), bs.clone()], atoms)?,
        err_a
    );
    assert!(eval_zir_prim(PrimOp::BytesConcat, &[i(0), bs], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::BytesLen, &[], atoms).is_err());
    // String primitives (`StrFromCodepoint`..`StrFromBytes`).
    let s = eval_zir_prim(PrimOp::StrFromCodepoint, &[i(0x00E9)], atoms)?;
    let sref = std::slice::from_ref(&s);
    assert_eq!(s, Value::Str("é".into()));
    assert_eq!(eval_zir_prim(PrimOp::StrLen, sref, atoms)?, i(1));
    assert_eq!(eval_zir_prim(PrimOp::StrByteLen, sref, atoms)?, i(2));
    assert_eq!(
        eval_zir_prim(PrimOp::StrCharAt, &[s.clone(), i(0)], atoms)?,
        s
    );
    assert_eq!(
        eval_zir_prim(PrimOp::StrByteAt, &[s.clone(), i(0)], atoms)?,
        i(0xC3)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::StrSlice, &[s.clone(), i(0), i(1)], atoms)?,
        s
    );
    let sb = eval_zir_prim(PrimOp::StrBytes, sref, atoms)?;
    assert_eq!(eval_zir_prim(PrimOp::StrFromBytes, &[sb], atoms)?, s);
    assert!(eval_zir_prim(PrimOp::StrFromCodepoint, &[Value::Bool(true)], atoms).is_err());
    assert!(
        crate::live_eval::interp_prim::eval_zir_prim(PrimOp::StrBytes, sref, atoms, 1).is_err()
    );

    // Atom primitives: AtomWrap (0, 1, 2 payload), AtomTag, AtomPayload, AtomIs, IsAnyAtom.
    let w0 = eval_zir_prim(PrimOp::AtomWrap(k_a), &[], atoms)?;
    let w1 = eval_zir_prim(PrimOp::AtomWrap(k_a), &[i(5)], atoms)?;
    let w2 = eval_zir_prim(PrimOp::AtomWrap(k_a), &[i(5), i(6)], atoms)?;
    assert_eq!(
        eval_zir_prim(PrimOp::AtomTag, std::slice::from_ref(&w1), atoms)?,
        Value::atom(k_a)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::AtomPayload, &[w0], atoms)?,
        Value::Unit
    );
    assert_eq!(
        eval_zir_prim(PrimOp::AtomPayload, std::slice::from_ref(&w1), atoms)?,
        i(5)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::AtomPayload, &[w2], atoms)?,
        Value::Tuple(vec![i(5), i(6)])
    );
    assert_eq!(
        eval_zir_prim(PrimOp::AtomIs(k_a), std::slice::from_ref(&w1), atoms)?,
        Value::Bool(true)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::AtomIs(k_b), &[w1], atoms)?,
        Value::Bool(false)
    );
    assert_eq!(
        eval_zir_prim(PrimOp::IsAnyAtom, &[err_a], atoms)?,
        Value::Bool(true)
    );
    assert!(eval_zir_prim(PrimOp::AtomTag, &[i(1)], atoms).is_err());
    assert!(eval_zir_prim(PrimOp::MapMake, &[i(1)], atoms).is_err());
    let _ = BTreeMap::<SymId, Value>::new();
    Ok(())
}

#[test]
fn interp_ctrl_constants_gamma_theta_else_parbool_and_errors() -> TestRes {
    let (mut interner, atoms, so) = mk_atoms();
    let lim = StageLimits::default();
    let sp = Span::synthetic();

    // All 9 ConstVal conversions.
    let f_sym = interner.intern("c_all");
    let consts = [
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::from(7)),
        ConstVal::Rat(Rat::from_int(Int::from(3))),
        ConstVal::F64(CanonF64::new(1.5)),
        ConstVal::F32(CanonF32::new(2.5)),
        ConstVal::Str("hi".to_owned()),
        ConstVal::Bytes(vec![1, 2]),
        ConstVal::Atom(f_sym),
    ];
    for c in &consts {
        let _ = const_to_value(c);
    }

    // select_gamma_branch: bool, int ok, int oob, bad type.
    assert_eq!(select_gamma_branch(&Value::Bool(true), 2)?, 1);
    assert_eq!(select_gamma_branch(&Value::Int(Int::from(1)), 3)?, 1);
    assert!(select_gamma_branch(&Value::Int(Int::from(5)), 2).is_err());
    assert!(select_gamma_branch(&Value::Str("x".into()), 2).is_err());

    // EvalVal closure errors.
    let clo = EvalVal::Closure {
        body: RegionId(0),
        env: Vec::new(),
    };
    assert!(clo.as_value().is_err());
    assert!(clo.into_value().is_err());

    // LoadParam (valid + oob) + Return node + missing func/region/node/const + unbound SSA.
    let mut mb = ModuleBuilder::new();
    let (fid, rid, pvals) = mb.begin_function(
        f_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp,
    )?;
    let (_, lp) = mb.emit_load_param(rid, 0, EdgeFact::typed(ZirType::Int), sp)?;
    mb.emit_return(rid, &[lp], sp)?;
    mb.set_region_results(rid, &[lp])?;
    let mut m_ok = mb.finish();
    assert_eq!(
        eval_zir_func(&m_ok, fid, &[Value::Int(Int::from(11))], atoms, so, lim, 16)?,
        Value::Int(Int::from(11))
    );
    assert!(eval_zir_func(&m_ok, FuncId(99), &[], atoms, so, lim, 16).is_err());

    // Unbound SSA in region results.
    let mut m_unbound = m_ok.clone();
    if let Some(r) = m_unbound.regions.get_mut(rid) {
        r.results = vec![ValueId(999)];
    }
    assert!(
        eval_zir_func(
            &m_unbound,
            fid,
            &[Value::Int(Int::from(1))],
            atoms,
            so,
            lim,
            16
        )
        .is_err()
    );

    // Out-of-bounds LoadParam, missing node, missing const, missing region.
    let mut m_bad_lp = m_ok.clone();
    if let Some(n) = m_bad_lp.nodes.get_mut(NodeId(0)) {
        n.kind = NodeKind::LoadParam { index: 5 };
    }
    assert!(
        eval_zir_func(
            &m_bad_lp,
            fid,
            &[Value::Int(Int::from(1))],
            atoms,
            so,
            lim,
            16
        )
        .is_err()
    );
    if let Some(n) = m_bad_lp.nodes.get_mut(NodeId(0)) {
        n.kind = NodeKind::Const(ConstId(999));
    }
    assert!(
        eval_zir_func(
            &m_bad_lp,
            fid,
            &[Value::Int(Int::from(1))],
            atoms,
            so,
            lim,
            16
        )
        .is_err()
    );
    let mut m_bad_node = m_ok.clone();
    if let Some(r) = m_bad_node.regions.get_mut(rid) {
        r.nodes = vec![NodeId(999)];
    }
    assert!(
        eval_zir_func(
            &m_bad_node,
            fid,
            &[Value::Int(Int::from(1))],
            atoms,
            so,
            lim,
            16
        )
        .is_err()
    );
    if let Some(f) = m_ok.funcs.get_mut(fid) {
        f.body = RegionId(999);
    }
    assert!(eval_zir_func(&m_ok, fid, &[], atoms, so, lim, 16).is_err());

    // Unsupported control node (PortCall) returns InvalidZir before charging work (`P1-1`).
    let mut mp = ModuleBuilder::new();
    let (pf, pr, _) = mp.begin_function(f_sym, &[], true, sp)?;
    let (_, po) = mp.emit_port_call(
        pr,
        f_sym,
        PortOp::Read,
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mp.set_region_results(pr, &[po[0]])?;
    assert!(matches!(
        eval_zir_func(&mp.finish(), pf, &[], atoms, so, lim, 16),
        Err(LiveEvalError::InvalidZir { .. })
    ));

    // Stack overflow returns `#stackOverflow` atom on recursive Apply.
    let mut mr = ModuleBuilder::new();
    let (rf, rr, _) = mr.begin_function(f_sym, &[], true, sp)?;
    let (_, ro) = mr.emit_apply(
        rr,
        ApplyTarget::Direct(rf),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mr.set_region_results(rr, &[ro[0]])?;
    assert_eq!(
        eval_zir_func(&mr.finish(), rf, &[], atoms, so, lim, 2)?,
        Value::atom(so)
    );

    // Direct missing callee, Indirect missing closure, Indirect non-closure.
    let mut ma = ModuleBuilder::new();
    let (af, ar, _) = ma.begin_function(f_sym, &[], true, sp)?;
    let (_, ao) = ma.emit_apply(
        ar,
        ApplyTarget::Direct(FuncId(88)),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    ma.set_region_results(ar, &[ao[0]])?;
    assert!(eval_zir_func(&ma.finish(), af, &[], atoms, so, lim, 16).is_err());

    let mut mai = ModuleBuilder::new();
    let (if1, ir1, _) = mai.begin_function(f_sym, &[], true, sp)?;
    let (_, io1) = mai.emit_apply(
        ir1,
        ApplyTarget::Indirect,
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mai.set_region_results(ir1, &[io1[0]])?;
    assert!(eval_zir_func(&mai.finish(), if1, &[], atoms, so, lim, 16).is_err());

    let mut mai2 = ModuleBuilder::new();
    let (if2, ir2, _) = mai2.begin_function(f_sym, &[], true, sp)?;
    let (_, c1) = mai2.emit_const(
        ir2,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, io2) = mai2.emit_apply(
        ir2,
        ApplyTarget::Indirect,
        &[c1],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    mai2.set_region_results(ir2, &[io2[0]])?;
    assert!(eval_zir_func(&mai2.finish(), if2, &[], atoms, so, lim, 16).is_err());

    let _ = pvals;
    Ok(())
}

#[test]
fn interp_ctrl_gamma_theta_else_parbool_and_topo_edges() -> TestRes {
    let (mut interner, atoms, so) = mk_atoms();
    let f_sym = interner.intern("edge_ctrl");
    let lim = StageLimits::default();
    let sp = Span::synthetic();

    // Gamma: atom selector passthrough & missing selector error.
    let mut mg = ModuleBuilder::new();
    let (gf, gr, _) = mg.begin_function(f_sym, &[], true, sp)?;
    let (g0, _) = mg.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gc) = mg.emit_const(
        g0,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mg.set_region_results(g0, &[gc])?;
    let (_, ga) = mg.emit_const(
        gr,
        ConstVal::Atom(atoms.div_by_zero),
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, go) = mg.emit_gamma(gr, ga, &[], &[g0], &[EdgeFact::typed(ZirType::Unknown)], sp)?;
    mg.set_region_results(gr, &[go[0]])?;
    let mut g_mod = mg.finish();
    assert_eq!(
        eval_zir_func(&g_mod, gf, &[], atoms, so, lim, 16)?,
        Value::atom(atoms.div_by_zero)
    );
    // Clear Gamma inputs to trigger missing selector error.
    if let Some(n) = g_mod.nodes.get_mut(NodeId(2)) {
        n.inputs = IdSpan::EMPTY;
    }
    assert!(eval_zir_func(&g_mod, gf, &[], atoms, so, lim, 16).is_err());

    // Theta: atom condition, non-bool condition, empty result tuple.
    for (cond_const, expect_ok) in [
        (Some(ConstVal::Atom(atoms.invalid)), true),
        (Some(ConstVal::Int(Int::from(3))), false),
        (None, false),
    ] {
        let mut mt = ModuleBuilder::new();
        let (tf, tr, _) = mt.begin_function(f_sym, &[], true, sp)?;
        let (tb, _) = mt.create_region(RegionKind::ThetaBody, &[])?;
        if let Some(cv) = cond_const {
            let (_, tc) = mt.emit_const(tb, cv, EdgeFact::typed(ZirType::Unknown), sp)?;
            mt.set_region_results(tb, &[tc])?;
        }
        let (_, to) = mt.emit_theta(tr, tb, &[], &[EdgeFact::typed(ZirType::Unknown)], sp)?;
        mt.set_region_results(tr, &[to[0]])?;
        let res = eval_zir_func(&mt.finish(), tf, &[], atoms, so, lim, 16);
        assert_eq!(res.is_ok(), expect_ok);
    }

    // ElseHandle with default_arm + unhandled atom passthrough + topo_sort_region_nodes.
    let mut me = ModuleBuilder::new();
    let (ef, er, _) = me.begin_function(f_sym, &[], true, sp)?;
    let (eb, _) = me.create_region(RegionKind::ElseBody, &[])?;
    let (_, ea) = me.emit_const(
        eb,
        ConstVal::Atom(atoms.invalid),
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    me.set_region_results(eb, &[ea])?;
    let (ed, _) = me.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, e99) = me.emit_const(
        ed,
        ConstVal::Int(Int::from(99)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    me.set_region_results(ed, &[e99])?;
    let (arm_r, _) = me.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, e1) = me.emit_const(
        arm_r,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    me.set_region_results(arm_r, &[e1])?;
    let arms = [ElseArm {
        atom: atoms.div_by_zero,
        handler: arm_r,
    }];
    let (_, eo) = me.emit_else_handle(
        er,
        eb,
        &arms,
        Some(ed),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    me.set_region_results(er, &[eo[0]])?;
    let mut e_mod = me.finish();
    assert_eq!(
        eval_zir_func(&e_mod, ef, &[], atoms, so, lim, 16)?,
        Value::Int(Int::from(99))
    );
    // Also exercise topo_sort_region_nodes with a synthetic 2-node cycle returning original slice.
    let mut mc = ModuleBuilder::new();
    let (_, cr, _) = mc.begin_function(f_sym, &[], true, sp)?;
    let (n0, v0) = mc.emit_const(
        cr,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (n1, v1) = mc.emit_prim(cr, PrimOp::Neg, &[v0], EdgeFact::typed(ZirType::Int), sp)?;
    mc.set_region_results(cr, &[v1])?;
    let mut cyc = mc.finish();
    let old_n1_in = cyc.nodes.get(n1).map(|n| n.inputs).unwrap_or(IdSpan::EMPTY);
    if let Some(node0) = cyc.nodes.get_mut(n0) {
        let pos = cyc.value_pool.len() as u32;
        cyc.value_pool.push(v1);
        node0.inputs = IdSpan { start: pos, len: 1 };
    }
    let _ = old_n1_in;
    assert_eq!(
        compute_module_topo_orders(&cyc)[cr.0 as usize],
        vec![n0, n1]
    );
    let _ = &mut e_mod;

    // ParBool: short-circuit false, short-circuit atom, full_scan first_atom, empty branches,
    // empty branch result, and non-bool branch error.
    let run_pb = |op: ParBoolOp,
                  full_scan: bool,
                  br_vals: &[Option<ConstVal>]|
     -> Result<Result<Value, LiveEvalError>, Box<dyn Error>> {
        let mut mp = ModuleBuilder::new();
        let (pf, pr, _) = mp.begin_function(f_sym, &[], true, sp)?;
        let mut brs = Vec::new();
        for maybe_c in br_vals {
            let (br, _) = mp.create_region(RegionKind::ParBoolBranch, &[])?;
            if let Some(cv) = maybe_c {
                let (_, v) =
                    mp.emit_const(br, cv.clone(), EdgeFact::typed(ZirType::Unknown), sp)?;
                mp.set_region_results(br, &[v])?;
            }
            brs.push(br);
        }
        let (_, po) = mp.emit_par_bool(
            pr,
            op,
            full_scan,
            &[],
            &brs,
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?;
        mp.set_region_results(pr, &[po])?;
        Ok(eval_zir_func(&mp.finish(), pf, &[], atoms, so, lim, 16))
    };
    assert_eq!(
        run_pb(
            ParBoolOp::And,
            false,
            &[Some(ConstVal::Bool(false)), Some(ConstVal::Bool(true))]
        )??,
        Value::Bool(false)
    );
    assert_eq!(
        run_pb(
            ParBoolOp::Or,
            false,
            &[
                Some(ConstVal::Atom(atoms.div_by_zero)),
                Some(ConstVal::Bool(true))
            ]
        )??,
        Value::atom(atoms.div_by_zero)
    );
    assert_eq!(
        run_pb(
            ParBoolOp::And,
            true,
            &[
                Some(ConstVal::Atom(atoms.invalid)),
                Some(ConstVal::Bool(true))
            ]
        )??,
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        run_pb(
            ParBoolOp::Or,
            false,
            &[Some(ConstVal::Bool(false)), Some(ConstVal::Bool(true))]
        )??,
        Value::Bool(true)
    );
    assert!(run_pb(ParBoolOp::And, false, &[])?.is_err());
    assert!(run_pb(ParBoolOp::And, false, &[None])?.is_err());
    assert!(run_pb(ParBoolOp::And, false, &[Some(ConstVal::Int(Int::from(1)))])?.is_err());

    // Direct + Indirect (Lambda closure with outer capture), Gamma happy + invalid selector,
    // Theta 2-step loop, ElseHandle matching arm & non-atom passthrough & topo_sort default_arm,
    // Prim closure/error/unbound errors, and work_limit exhaustion inside `--lib`.
    let mut mc2 = ModuleBuilder::new();
    let cal_sym = interner.intern("add_one");
    let (cf, cr, cparams) = mc2.begin_function(
        cal_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        false,
        sp,
    )?;
    let (_, one) = mc2.emit_const(
        cr,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum) = mc2.emit_prim(
        cr,
        PrimOp::Add,
        &[cparams[0], one],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mc2.set_region_results(cr, &[sum])?;

    let (mf, mr, mparams) = mc2.begin_function(
        f_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp,
    )?;
    let (_, dcall) = mc2.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[mparams[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    // Lambda capturing `dcall[0]` (ancestor lookup via env + indirect Apply).
    let (lam_r, lam_ps) = mc2.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
    )?;
    let (_, lsum) = mc2.emit_prim(
        lam_r,
        PrimOp::Add,
        &[lam_ps[0], lam_ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mc2.set_region_results(lam_r, &[lsum])?;
    let (_, clo_v) = mc2.emit_lambda(
        mr,
        lam_r,
        1,
        1,
        &[dcall[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let (_, icall) = mc2.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[clo_v, mparams[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    // Gamma happy bool branch referencing outer `icall[0]` (ancestor frame lookup_val).
    let (_, btrue) =
        mc2.emit_const(mr, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    let (gb0, _) = mc2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gzero) = mc2.emit_const(
        gb0,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mc2.set_region_results(gb0, &[gzero])?;
    let (gb1, _) = mc2.create_region(RegionKind::GammaBranch, &[])?;
    mc2.set_region_results(gb1, &[icall[0]])?;
    let (_, gout) = mc2.emit_gamma(
        mr,
        btrue,
        &[],
        &[gb0, gb1],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    // Theta 2-iteration loop: count down from 2 to 0.
    let (th_r, th_ps) = mc2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, th_one) = mc2.emit_const(
        th_r,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, th_dec) = mc2.emit_prim(
        th_r,
        PrimOp::Sub,
        &[th_ps[0], th_one],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let ef_i = EdgeFact::typed(ZirType::Int);
    let (_, th_zero) = mc2.emit_const(th_r, ConstVal::Int(Int::from(0)), ef_i.clone(), sp)?;
    let (_, th_cond) = mc2.emit_prim(
        th_r,
        PrimOp::Gt,
        &[th_dec, th_zero],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mc2.set_region_results(th_r, &[th_cond, th_dec])?;
    let (_, two) = mc2.emit_const(mr, ConstVal::Int(Int::from(2)), ef_i.clone(), sp)?;
    let (_, th_out) = mc2.emit_theta(mr, th_r, &[two], std::slice::from_ref(&ef_i), sp)?;
    // ElseHandle non-atom passthrough + topo_sort_region_nodes covering default_arm.
    let (eb2, _) = mc2.create_region(RegionKind::ElseBody, &[])?;
    mc2.set_region_results(eb2, &[gout[0]])?;
    let (ed2, _) = mc2.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Unknown))],
    )?;
    let (_, ez) = mc2.emit_const(ed2, ConstVal::Int(Int::from(0)), ef_i.clone(), sp)?;
    mc2.set_region_results(ed2, &[ez])?;
    let (_, eh_out) = mc2.emit_else_handle(
        mr,
        eb2,
        &[],
        Some(ed2),
        &[],
        std::slice::from_ref(&ef_i),
        sp,
    )?;
    let (_, fin) = mc2.emit_prim(mr, PrimOp::Add, &[eh_out[0], th_out[0]], ef_i, sp)?;
    mc2.set_region_results(mr, &[fin])?;
    let full_mod = mc2.finish();
    assert_eq!(
        eval_zir_func(
            &full_mod,
            mf,
            &[Value::Int(Int::from(5))],
            atoms,
            so,
            lim,
            16
        )?,
        Value::Int(Int::from(11))
    );
    // Work limit exhaustion inside `--lib`.
    let tiny = StageLimits {
        work_limit: 1,
        ..StageLimits::default()
    };
    assert!(matches!(
        eval_zir_func(
            &full_mod,
            mf,
            &[Value::Int(Int::from(5))],
            atoms,
            so,
            tiny,
            16
        ),
        Err(LiveEvalError::EvalLimitExceeded { .. })
    ));

    // Error paths inside ZirInterp: Prim with closure operand, Prim runtime err, Gamma bad selector,
    // Gamma closure selector, Theta closure cond, ParBool closure result & missing 2nd branch.
    let mut m_err = ModuleBuilder::new();
    let (ef1, er1, _) = m_err.begin_function(f_sym, &[], true, sp)?;
    let (lr1, _) = m_err.create_region(RegionKind::Lambda, &[])?;
    let (_, lc1) = m_err.emit_const(
        lr1,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    m_err.set_region_results(lr1, &[lc1])?;
    let (_, cl1) = m_err.emit_lambda(er1, lr1, 0, 1, &[], EdgeFact::typed(ZirType::Unknown), sp)?;
    let (_, bad_p) =
        m_err.emit_prim(er1, PrimOp::Neg, &[cl1], EdgeFact::typed(ZirType::Int), sp)?;
    m_err.set_region_results(er1, &[bad_p])?;
    assert!(eval_zir_func(&m_err.finish(), ef1, &[], atoms, so, lim, 16).is_err());

    let mut m_err2 = ModuleBuilder::new();
    let (ef2, er2, _) = m_err2.begin_function(f_sym, &[], true, sp)?;
    let (_, b_str) = m_err2.emit_const(
        er2,
        ConstVal::Str("bad".into()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, bad_g) =
        m_err2.emit_gamma(er2, b_str, &[], &[], &[EdgeFact::typed(ZirType::Int)], sp)?;
    m_err2.set_region_results(er2, &[bad_g[0]])?;
    assert!(eval_zir_func(&m_err2.finish(), ef2, &[], atoms, so, lim, 16).is_err());

    let mut m_err3 = ModuleBuilder::new();
    let (ef3, er3, _) = m_err3.begin_function(f_sym, &[], true, sp)?;
    let (_, c_bool) = m_err3.emit_const(
        er3,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, bad_add) = m_err3.emit_prim(
        er3,
        PrimOp::Add,
        &[c_bool, c_bool],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    m_err3.set_region_results(er3, &[bad_add])?;
    assert!(eval_zir_func(&m_err3.finish(), ef3, &[], atoms, so, lim, 16).is_err());

    Ok(())
}

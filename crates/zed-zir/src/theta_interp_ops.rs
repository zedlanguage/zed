//! Runtime value conversions and primitive evaluators backing [`crate::theta_interp`].

use zed_intern::SymId;

use crate::ir::{ConstVal, PrimOp};
use crate::theta_eval::ThetaVal;
use crate::theta_validate::ThetaError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RtVal {
    Unit,
    Int(i64),
    Bool(bool),
    Atom(SymId),
    Tuple(Vec<RtVal>),
    Array(Vec<RtVal>),
}

pub(crate) fn eval_const(c: &ConstVal) -> Result<RtVal, ThetaError> {
    match c {
        ConstVal::Unit => Ok(RtVal::Unit),
        ConstVal::Bool(b) => Ok(RtVal::Bool(*b)),
        ConstVal::Int(i) => Ok(RtVal::Int(i.to_i64().unwrap_or(0))),
        ConstVal::Atom(s) => Ok(RtVal::Atom(*s)),
        _ => Err(ThetaError::Eval {
            reason: "unsupported ConstVal in Theta ZIR interpreter",
        }),
    }
}

pub(crate) fn eval_prim(op: PrimOp, args: &[RtVal]) -> Result<RtVal, ThetaError> {
    match op {
        PrimOp::Add => Ok(RtVal::Int(
            as_int(&args[0])?.wrapping_add(as_int(&args[1])?),
        )),
        PrimOp::Mul => Ok(RtVal::Int(
            as_int(&args[0])?.wrapping_mul(as_int(&args[1])?),
        )),
        PrimOp::Mod => {
            let rhs = as_int(&args[1])?;
            if rhs <= 0 {
                return Err(ThetaError::Eval {
                    reason: "modulo by non-positive divisor",
                });
            }
            Ok(RtVal::Int(as_int(&args[0])?.rem_euclid(rhs)))
        }
        PrimOp::Eq => Ok(RtVal::Bool(args[0] == args[1])),
        PrimOp::Lt => Ok(RtVal::Bool(as_int(&args[0])? < as_int(&args[1])?)),
        PrimOp::Ge => Ok(RtVal::Bool(as_int(&args[0])? >= as_int(&args[1])?)),
        PrimOp::And => Ok(RtVal::Bool(as_bool(&args[0])? && as_bool(&args[1])?)),
        PrimOp::Or => Ok(RtVal::Bool(as_bool(&args[0])? || as_bool(&args[1])?)),
        PrimOp::Not => Ok(RtVal::Bool(!as_bool(&args[0])?)),
        PrimOp::TupleMake => Ok(RtVal::Tuple(args.to_vec())),
        PrimOp::ArrayMake => Ok(RtVal::Array(args.to_vec())),
        PrimOp::ArrayGet => eval_array_get(args),
        PrimOp::ArrayPush => match &args[0] {
            RtVal::Array(xs) => {
                let mut next = xs.clone();
                next.push(args[1].clone());
                Ok(RtVal::Array(next))
            }
            _ => Err(ThetaError::Eval {
                reason: "ArrayPush on non-array",
            }),
        },
        PrimOp::ArraySet => eval_array_set(args),
        _ => Err(ThetaError::Eval {
            reason: "unsupported PrimOp in Theta ZIR interpreter",
        }),
    }
}

fn eval_array_get(args: &[RtVal]) -> Result<RtVal, ThetaError> {
    let RtVal::Array(xs) = &args[0] else {
        return Err(ThetaError::Eval {
            reason: "ArrayGet on non-array",
        });
    };
    let idx = usize::try_from(as_int(&args[1])?).map_err(|_| ThetaError::Eval {
        reason: "negative ArrayGet index",
    })?;
    xs.get(idx).cloned().ok_or(ThetaError::Eval {
        reason: "ArrayGet index out of bounds",
    })
}

fn eval_array_set(args: &[RtVal]) -> Result<RtVal, ThetaError> {
    let RtVal::Array(xs) = &args[0] else {
        return Err(ThetaError::Eval {
            reason: "ArraySet on non-array",
        });
    };
    let idx = usize::try_from(as_int(&args[1])?).map_err(|_| ThetaError::Eval {
        reason: "negative ArraySet index",
    })?;
    let mut next = xs.clone();
    let slot = next.get_mut(idx).ok_or(ThetaError::Eval {
        reason: "ArraySet index out of bounds",
    })?;
    *slot = args[2].clone();
    Ok(RtVal::Array(next))
}

pub(crate) fn as_int(v: &RtVal) -> Result<i64, ThetaError> {
    match v {
        RtVal::Int(n) => Ok(*n),
        _ => Err(ThetaError::Eval {
            reason: "expected Int value",
        }),
    }
}

pub(crate) fn as_bool(v: &RtVal) -> Result<bool, ThetaError> {
    match v {
        RtVal::Bool(b) => Ok(*b),
        _ => Err(ThetaError::Eval {
            reason: "expected Bool value",
        }),
    }
}

pub(crate) fn theta_to_rt(v: &ThetaVal, skipped_atom: SymId, oob_atom: SymId) -> RtVal {
    match v {
        ThetaVal::Unit => RtVal::Unit,
        ThetaVal::Int(n) => RtVal::Int(*n),
        ThetaVal::Bool(b) => RtVal::Bool(*b),
        ThetaVal::IntArray(xs) => RtVal::Array(xs.iter().copied().map(RtVal::Int).collect()),
        ThetaVal::SkippedByBreak => RtVal::Atom(skipped_atom),
        ThetaVal::OutOfBounds => RtVal::Atom(oob_atom),
        ThetaVal::Atom(id) => RtVal::Atom(SymId(*id)),
    }
}

pub(crate) fn rt_to_theta(
    v: &RtVal,
    skipped_atom: SymId,
    oob_atom: SymId,
) -> Result<ThetaVal, ThetaError> {
    match v {
        RtVal::Unit => Ok(ThetaVal::Unit),
        RtVal::Int(n) => Ok(ThetaVal::Int(*n)),
        RtVal::Bool(b) => Ok(ThetaVal::Bool(*b)),
        RtVal::Atom(s) if *s == skipped_atom => Ok(ThetaVal::SkippedByBreak),
        RtVal::Atom(s) if *s == oob_atom => Ok(ThetaVal::OutOfBounds),
        RtVal::Atom(s) => Ok(ThetaVal::Atom(s.0)),
        RtVal::Array(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for item in xs {
                out.push(as_int(item)?);
            }
            Ok(ThetaVal::IntArray(out))
        }
        RtVal::Tuple(_) => Err(ThetaError::Eval {
            reason: "unexpected nested Tuple in scalar ThetaVal conversion",
        }),
    }
}

pub(crate) fn unpack_gen_state(
    val: &RtVal,
    count: usize,
    skipped_atom: SymId,
    oob_atom: SymId,
) -> Result<Vec<ThetaVal>, ThetaError> {
    if count == 0 {
        return Ok(Vec::new());
    }
    let RtVal::Array(items) = val else {
        return Err(ThetaError::Eval {
            reason: "gen_state is not an Array",
        });
    };
    items
        .iter()
        .map(|v| rt_to_theta(v, skipped_atom, oob_atom))
        .collect()
}

pub(crate) fn unpack_locals_buf(
    val: &RtVal,
    count: usize,
    skipped_atom: SymId,
    oob_atom: SymId,
) -> Result<Vec<ThetaVal>, ThetaError> {
    if count == 0 {
        return Ok(Vec::new());
    }
    let RtVal::Array(items) = val else {
        return Err(ThetaError::Eval {
            reason: "locals_buf is not an Array",
        });
    };
    items
        .iter()
        .map(|v| rt_to_theta(v, skipped_atom, oob_atom))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{
        ConstId, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
        ValueId, ZirModule,
    };
    use crate::theta_eval::{ThetaBreakTrigger, ThetaEvalInput};
    use crate::theta_interp::{
        Frame, bind_node_outputs, bind_region_params, enter_gamma, enter_theta, run_zir_func,
        select_effective_break, step_node,
    };
    use zed_num::Int;
    use zed_span::Span;

    #[test]
    fn theta_interp_ops_covers_all_prim_const_and_error_branches() {
        let sk = SymId(10);
        let u = RtVal::Unit;
        let i3 = RtVal::Int(3);
        let i2 = RtVal::Int(2);
        let bt = RtVal::Bool(true);
        let bf = RtVal::Bool(false);

        assert_eq!(eval_const(&ConstVal::Int(Int::from(7))), Ok(RtVal::Int(7)));
        assert_eq!(eval_const(&ConstVal::Bool(true)), Ok(bt.clone()));
        assert_eq!(eval_const(&ConstVal::Atom(sk)), Ok(RtVal::Atom(sk)));
        assert_eq!(eval_const(&ConstVal::Unit), Ok(u.clone()));
        assert!(eval_const(&ConstVal::Str("x".to_owned())).is_err());

        for op in [
            PrimOp::Add,
            PrimOp::Mul,
            PrimOp::Mod,
            PrimOp::Lt,
            PrimOp::Ge,
        ] {
            assert!(eval_prim(op, &[i3.clone(), i2.clone()]).is_ok());
            assert!(eval_prim(op, &[u.clone(), i2.clone()]).is_err());
            assert!(eval_prim(op, &[i3.clone(), u.clone()]).is_err());
        }
        assert!(eval_prim(PrimOp::Mod, &[i3.clone(), RtVal::Int(0)]).is_err());
        assert_eq!(
            eval_prim(PrimOp::Eq, &[i3.clone(), i3.clone()]),
            Ok(bt.clone())
        );

        for op in [PrimOp::And, PrimOp::Or] {
            assert!(eval_prim(op, &[bt.clone(), bf.clone()]).is_ok());
            assert!(eval_prim(op, &[bf.clone(), bt.clone()]).is_ok());
            assert!(eval_prim(op, &[u.clone(), bt.clone()]).is_err());
        }
        assert!(eval_prim(PrimOp::And, &[bt.clone(), u.clone()]).is_err());
        assert!(eval_prim(PrimOp::Or, &[bf.clone(), u.clone()]).is_err());
        assert_eq!(eval_prim(PrimOp::Not, &[bt]), Ok(bf));
        assert!(eval_prim(PrimOp::Not, std::slice::from_ref(&u)).is_err());

        assert_eq!(
            eval_prim(PrimOp::TupleMake, std::slice::from_ref(&i3)),
            Ok(RtVal::Tuple(vec![i3.clone()]))
        );
        let arr = RtVal::Array(vec![i3.clone()]);
        assert_eq!(
            eval_prim(PrimOp::ArrayMake, std::slice::from_ref(&i3)),
            Ok(arr.clone())
        );
        assert_eq!(
            eval_prim(PrimOp::ArrayPush, &[arr.clone(), i2.clone()]),
            Ok(RtVal::Array(vec![i3.clone(), i2.clone()]))
        );
        assert!(eval_prim(PrimOp::ArrayPush, &[i3.clone(), i2.clone()]).is_err());
        assert!(eval_prim(PrimOp::Sub, &[i3.clone(), i2.clone()]).is_err());

        assert_eq!(
            eval_prim(PrimOp::ArrayGet, &[arr.clone(), RtVal::Int(0)]),
            Ok(i3.clone())
        );
        assert!(eval_prim(PrimOp::ArrayGet, &[i3.clone(), RtVal::Int(0)]).is_err());
        assert!(eval_prim(PrimOp::ArrayGet, &[arr.clone(), u.clone()]).is_err());
        assert!(eval_prim(PrimOp::ArrayGet, &[arr.clone(), RtVal::Int(-1)]).is_err());
        assert!(eval_prim(PrimOp::ArrayGet, &[arr.clone(), RtVal::Int(5)]).is_err());

        assert_eq!(
            eval_prim(PrimOp::ArraySet, &[arr.clone(), RtVal::Int(0), i2.clone()]),
            Ok(RtVal::Array(vec![i2.clone()]))
        );
        assert!(eval_prim(PrimOp::ArraySet, &[i3.clone(), RtVal::Int(0), i2.clone()]).is_err());
        assert!(eval_prim(PrimOp::ArraySet, &[arr.clone(), u.clone(), i2.clone()]).is_err());
        assert!(eval_prim(PrimOp::ArraySet, &[arr.clone(), RtVal::Int(-1), i2.clone()]).is_err());
        assert!(eval_prim(PrimOp::ArraySet, &[arr, RtVal::Int(5), i2]).is_err());
    }

    #[test]
    fn theta_interp_ops_covers_value_codecs_and_unpackers() {
        let (sk, oob, other) = (SymId(10), SymId(11), SymId(12));
        let (u, i3, bt, bf) = (
            RtVal::Unit,
            RtVal::Int(3),
            RtVal::Bool(true),
            RtVal::Bool(false),
        );
        let arr = RtVal::Array(vec![i3.clone()]);

        assert_eq!(theta_to_rt(&ThetaVal::Int(4), sk, oob), RtVal::Int(4));
        assert_eq!(theta_to_rt(&ThetaVal::Bool(false), sk, oob), bf);
        assert_eq!(theta_to_rt(&ThetaVal::Unit, sk, oob), u);
        assert_eq!(
            theta_to_rt(&ThetaVal::Atom(other.0), sk, oob),
            RtVal::Atom(other)
        );
        assert_eq!(
            theta_to_rt(&ThetaVal::SkippedByBreak, sk, oob),
            RtVal::Atom(sk)
        );
        assert_eq!(
            theta_to_rt(&ThetaVal::OutOfBounds, sk, oob),
            RtVal::Atom(oob)
        );
        assert_eq!(theta_to_rt(&ThetaVal::IntArray(vec![3]), sk, oob), arr);

        assert_eq!(rt_to_theta(&u, sk, oob), Ok(ThetaVal::Unit));
        assert_eq!(rt_to_theta(&i3, sk, oob), Ok(ThetaVal::Int(3)));
        assert_eq!(rt_to_theta(&bt, sk, oob), Ok(ThetaVal::Bool(true)));
        assert_eq!(
            rt_to_theta(&RtVal::Atom(sk), sk, oob),
            Ok(ThetaVal::SkippedByBreak)
        );
        assert_eq!(
            rt_to_theta(&RtVal::Atom(oob), sk, oob),
            Ok(ThetaVal::OutOfBounds)
        );
        assert_eq!(
            rt_to_theta(&RtVal::Atom(other), sk, oob),
            Ok(ThetaVal::Atom(other.0))
        );
        assert_eq!(rt_to_theta(&arr, sk, oob), Ok(ThetaVal::IntArray(vec![3])));
        assert!(rt_to_theta(&RtVal::Array(vec![u.clone()]), sk, oob).is_err());
        assert!(rt_to_theta(&RtVal::Tuple(vec![]), sk, oob).is_err());

        assert_eq!(unpack_gen_state(&u, 0, sk, oob), Ok(vec![]));
        assert_eq!(
            unpack_gen_state(&arr, 1, sk, oob),
            Ok(vec![ThetaVal::Int(3)])
        );
        assert!(unpack_gen_state(&RtVal::Array(vec![RtVal::Tuple(vec![])]), 1, sk, oob).is_err());
        assert!(unpack_gen_state(&u, 1, sk, oob).is_err());
        assert_eq!(unpack_locals_buf(&u, 0, sk, oob), Ok(vec![]));
        assert_eq!(
            unpack_locals_buf(&arr, 1, sk, oob),
            Ok(vec![ThetaVal::Int(3)])
        );
        assert!(unpack_locals_buf(&RtVal::Array(vec![RtVal::Tuple(vec![])]), 1, sk, oob).is_err());
        assert!(unpack_locals_buf(&u, 1, sk, oob).is_err());
    }

    #[test]
    fn theta_interp_error_guards_func_and_region_checks() {
        let mut inp = ThetaEvalInput {
            bound: 5,
            init_gen_vars: vec![],
            while_limit: None,
            until_limit: None,
            break_triggers: vec![
                ThetaBreakTrigger { step: 1, level: 1 },
                ThetaBreakTrigger { step: 3, level: 2 },
            ],
            guard_atom: None,
            max_steps: 10,
        };
        assert_eq!(select_effective_break(&inp, 2), (1, 1));
        inp.break_triggers.clear();
        assert_eq!(select_effective_break(&inp, 2), (-1, -1));

        let mut m = ZirModule::new();
        assert!(run_zir_func(&m, FuncId(99), &[], 10).is_err());
        let bad_f = m.funcs.push(FuncDef {
            name: SymId(0),
            body: RegionId(99),
            exported: true,
            span: Span::synthetic(),
        });
        assert!(run_zir_func(&m, bad_f, &[], 10).is_err());
        let r_empty = m.regions.push(Region {
            kind: RegionKind::Function,
            params: vec![],
            nodes: vec![],
            results: vec![],
        });
        let f_empty = m.funcs.push(FuncDef {
            name: SymId(1),
            body: r_empty,
            exported: true,
            span: Span::synthetic(),
        });
        assert!(run_zir_func(&m, f_empty, &[RtVal::Int(1)], 10).is_err());
        assert!(run_zir_func(&m, f_empty, &[], 10).is_err());

        let (mut vals, mut stack): (Vec<Option<RtVal>>, Vec<Frame>) = (vec![None; 4], Vec::new());
        assert!(bind_region_params(&m, RegionId(99), &[], &mut vals).is_err());
        assert!(bind_region_params(&m, r_empty, &[RtVal::Unit], &mut vals).is_err());
        assert!(bind_node_outputs(&m, NodeId(99), &[], &mut vals).is_err());
        assert!(step_node(&m, NodeId(99), &mut vals, &mut stack).is_err());
    }

    #[test]
    fn theta_interp_error_guards_node_gamma_and_theta_checks() {
        let mut m = ZirModule::new();
        let r_empty = m.regions.push(Region {
            kind: RegionKind::Function,
            params: vec![],
            nodes: vec![],
            results: vec![],
        });
        let n_in = m.nodes.push(Node {
            kind: NodeKind::Const(ConstId(99)),
            region: r_empty,
            inputs: IdSpan::new(999, 1),
            outputs: IdSpan::new(0, 0),
        });
        let n_c = m.nodes.push(Node {
            kind: NodeKind::Const(ConstId(99)),
            region: r_empty,
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(0, 0),
        });
        let str_cid = m.consts.push(ConstVal::Str("bad".to_owned()));
        let n_s = m.nodes.push(Node {
            kind: NodeKind::Const(str_cid),
            region: r_empty,
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(0, 0),
        });
        m.value_pool.push(ValueId(0));
        let n_p = m.nodes.push(Node {
            kind: NodeKind::Prim(PrimOp::Add),
            region: r_empty,
            inputs: IdSpan::new(0, 1),
            outputs: IdSpan::new(0, 0),
        });
        let (mut vals, mut stack): (Vec<Option<RtVal>>, Vec<Frame>) = (vec![None; 4], Vec::new());
        assert!(step_node(&m, n_in, &mut vals, &mut stack).is_err());
        assert!(step_node(&m, n_c, &mut vals, &mut stack).is_err());
        assert!(step_node(&m, n_s, &mut vals, &mut stack).is_err());
        assert!(bind_node_outputs(&m, n_s, &[RtVal::Unit], &mut vals).is_err());
        assert!(step_node(&m, n_p, &mut vals, &mut stack).is_err());
        let v0 = [ValueId(0)];
        assert!(enter_gamma(&m, n_p, IdSpan::new(99, 2), &v0, &mut vals, &mut stack).is_err());
        vals[0] = Some(RtVal::Bool(true));
        assert!(enter_gamma(&m, n_p, IdSpan::new(99, 2), &v0, &mut vals, &mut stack).is_err());
        assert!(enter_gamma(&m, n_p, IdSpan::new(0, 0), &v0, &mut vals, &mut stack).is_err());
        assert!(enter_theta(&m, n_p, RegionId(99), &v0, &mut vals, &mut stack).is_err());
        assert!(enter_theta(&m, n_p, r_empty, &[ValueId(1)], &mut vals, &mut stack).is_err());
    }

    #[test]
    fn theta_interp_mod_rejects_non_positive_divisors_without_panic() {
        for (lhs, rhs) in [(7i64, 0i64), (7, -1), (-7, -3), (i64::MIN, -1)] {
            let res = eval_prim(PrimOp::Mod, &[RtVal::Int(lhs), RtVal::Int(rhs)]);
            assert!(
                matches!(res, Err(ThetaError::Eval { .. })),
                "expected ThetaError::Eval for {lhs} mod {rhs}, got {res:?}"
            );
        }
        assert_eq!(
            eval_prim(PrimOp::Mod, &[RtVal::Int(-7), RtVal::Int(4)]),
            Ok(RtVal::Int(1))
        );
    }
}

//! Strictly iterative deep kink-atom propagation, structural tangent-type joins,
//! and higher-order function-type dualization for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use crate::facts::ZirType;

use super::carrier::{dual_function_zir_type, is_differentiable_zir_type, scalar_carrier_of};

/// Returns `true` iff `ty` (or any nested `Tuple`/`Record`/`Array`/`Union` leaf)
/// carries a failure/kink atom union arm (strictly iterative, zero recursion).
#[must_use]
pub(crate) fn type_has_atom_union(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) => return true,
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            ZirType::Array(elem) => stack.push(elem),
            _ => {}
        }
    }
    false
}

enum AttachFrame {
    Enter(ZirType),
    Tuple(usize),
    Record(Vec<SymId>),
    Array,
    Union(usize),
}

/// Attaches `| ZirType::Atom(Some(sym))` deeply to every differentiable scalar
/// leaf inside `ty` without wrapping aggregates (`Tuple`/`Record`/`Array`) in a
/// top-level union (strictly iterative, zero native recursion).
#[must_use]
pub(crate) fn attach_not_diff_atom(ty: ZirType, not_diff_atom: Option<SymId>) -> ZirType {
    let Some(sym) = not_diff_atom else {
        return ty;
    };
    if !is_differentiable_zir_type(&ty) {
        return ty;
    }
    let atom = ZirType::Atom(Some(sym));
    let mut frames = vec![AttachFrame::Enter(ty)];
    let mut vals: Vec<ZirType> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            AttachFrame::Enter(cur) => enter_attach(cur, &atom, &mut frames, &mut vals),
            AttachFrame::Tuple(len) => {
                let start = vals.len().saturating_sub(len);
                let elems = vals.split_off(start);
                vals.push(ZirType::Tuple(elems));
            }
            AttachFrame::Record(names) => {
                let start = vals.len().saturating_sub(names.len());
                let tys = vals.split_off(start);
                vals.push(ZirType::Record(names.into_iter().zip(tys).collect()));
            }
            AttachFrame::Array => {
                let elem = vals.pop().unwrap_or(ZirType::Unit);
                vals.push(ZirType::Array(Box::new(elem)));
            }
            AttachFrame::Union(len) => {
                let start = vals.len().saturating_sub(len);
                let arms = vals.split_off(start);
                vals.push(ZirType::Union(arms));
            }
        }
    }
    vals.pop().unwrap_or(ZirType::Unit)
}

fn record_field_names(fields: &[(SymId, ZirType)]) -> Vec<SymId> {
    let mut names = Vec::with_capacity(fields.len());
    for (k, _) in fields {
        names.push(*k);
    }
    names
}

fn enter_attach(
    cur: ZirType,
    atom: &ZirType,
    frames: &mut Vec<AttachFrame>,
    vals: &mut Vec<ZirType>,
) {
    match cur {
        ZirType::F64 | ZirType::F32 | ZirType::Rat => {
            vals.push(ZirType::Union(vec![cur, atom.clone()]));
        }
        ZirType::Tuple(elems) => {
            frames.push(AttachFrame::Tuple(elems.len()));
            for e in elems.into_iter().rev() {
                frames.push(AttachFrame::Enter(e));
            }
        }
        ZirType::Record(fields) => {
            frames.push(AttachFrame::Record(record_field_names(&fields)));
            for (_, v) in fields.into_iter().rev() {
                frames.push(AttachFrame::Enter(v));
            }
        }
        ZirType::Array(elem) => {
            frames.push(AttachFrame::Array);
            frames.push(AttachFrame::Enter(*elem));
        }
        ZirType::Union(mut arms) => {
            if scalar_carrier_of(&ZirType::Union(arms.clone())).is_some() {
                if !arms.contains(atom) {
                    arms.push(atom.clone());
                }
                vals.push(ZirType::Union(arms));
            } else {
                frames.push(AttachFrame::Union(arms.len()));
                for arm in arms.into_iter().rev() {
                    frames.push(AttachFrame::Enter(arm));
                }
            }
        }
        other => vals.push(other),
    }
}

enum JoinFrame<'a> {
    Enter(&'a ZirType, &'a ZirType),
    Tuple(usize),
    Record(Vec<SymId>),
    Array,
}

/// Structurally joins two tangent types `a` and `b` so any leaf kink atom union
/// in either operand propagates into the joined aggregate or scalar type.
#[must_use]
pub(crate) fn join_tangent_types(
    a: &ZirType,
    b: &ZirType,
    not_diff_atom: Option<SymId>,
) -> ZirType {
    if a == b {
        return a.clone();
    }
    let mut frames = vec![JoinFrame::Enter(a, b)];
    let mut vals: Vec<ZirType> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            JoinFrame::Enter(la, lb) => enter_join(la, lb, not_diff_atom, &mut frames, &mut vals),
            JoinFrame::Tuple(len) => {
                let start = vals.len().saturating_sub(len);
                let elems = vals.split_off(start);
                vals.push(ZirType::Tuple(elems));
            }
            JoinFrame::Record(names) => {
                let start = vals.len().saturating_sub(names.len());
                let tys = vals.split_off(start);
                vals.push(ZirType::Record(names.into_iter().zip(tys).collect()));
            }
            JoinFrame::Array => {
                let elem = vals.pop().unwrap_or(ZirType::Unit);
                vals.push(ZirType::Array(Box::new(elem)));
            }
        }
    }
    vals.pop().unwrap_or(ZirType::Unit)
}

fn enter_join<'a>(
    la: &'a ZirType,
    lb: &'a ZirType,
    not_diff_atom: Option<SymId>,
    frames: &mut Vec<JoinFrame<'a>>,
    vals: &mut Vec<ZirType>,
) {
    if la == lb {
        vals.push(la.clone());
        return;
    }
    match (la, lb) {
        (ZirType::Tuple(ea), ZirType::Tuple(eb)) if ea.len() == eb.len() => {
            frames.push(JoinFrame::Tuple(ea.len()));
            for (x, y) in ea.iter().zip(eb.iter()).rev() {
                frames.push(JoinFrame::Enter(x, y));
            }
        }
        (ZirType::Record(fa), ZirType::Record(fb)) if fa.len() == fb.len() => {
            frames.push(JoinFrame::Record(record_field_names(fa)));
            for ((_, ta), (_, tb)) in fa.iter().zip(fb.iter()).rev() {
                frames.push(JoinFrame::Enter(ta, tb));
            }
        }
        (ZirType::Array(ea), ZirType::Array(eb)) => {
            frames.push(JoinFrame::Array);
            frames.push(JoinFrame::Enter(ea, eb));
        }
        _ => {
            let has_kink = type_has_atom_union(la) || type_has_atom_union(lb);
            let joined = if has_kink {
                attach_not_diff_atom(la.clone(), not_diff_atom)
            } else {
                la.clone()
            };
            vals.push(joined);
        }
    }
}

enum DualPrimalFrame<'a> {
    Enter(&'a ZirType),
    Tuple(usize),
    Record(Vec<SymId>),
    Array,
    Function(usize, usize),
}

/// Dualizes any `ZirType::Function` occurring inside a primal type so higher-order
/// function parameters and closure returns carry accurate JVP dual signatures.
#[must_use]
pub(crate) fn dualize_primal_zir_type(
    ty: &ZirType,
    may_kink: bool,
    not_diff_atom: Option<SymId>,
) -> ZirType {
    let mut frames = vec![DualPrimalFrame::Enter(ty)];
    let mut vals: Vec<ZirType> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            DualPrimalFrame::Enter(cur) => match cur {
                ZirType::Tuple(elems) => {
                    frames.push(DualPrimalFrame::Tuple(elems.len()));
                    for e in elems.iter().rev() {
                        frames.push(DualPrimalFrame::Enter(e));
                    }
                }
                ZirType::Record(fields) => {
                    frames.push(DualPrimalFrame::Record(record_field_names(fields)));
                    for (_, t) in fields.iter().rev() {
                        frames.push(DualPrimalFrame::Enter(t));
                    }
                }
                ZirType::Array(elem) => {
                    frames.push(DualPrimalFrame::Array);
                    frames.push(DualPrimalFrame::Enter(elem));
                }
                ZirType::Function { params, results } => {
                    frames.push(DualPrimalFrame::Function(params.len(), results.len()));
                    for r in results.iter().rev() {
                        frames.push(DualPrimalFrame::Enter(r));
                    }
                    for p in params.iter().rev() {
                        frames.push(DualPrimalFrame::Enter(p));
                    }
                }
                other => vals.push(other.clone()),
            },
            DualPrimalFrame::Tuple(len) => {
                let start = vals.len().saturating_sub(len);
                let elems = vals.split_off(start);
                vals.push(ZirType::Tuple(elems));
            }
            DualPrimalFrame::Record(names) => {
                let start = vals.len().saturating_sub(names.len());
                let tys = vals.split_off(start);
                vals.push(ZirType::Record(names.into_iter().zip(tys).collect()));
            }
            DualPrimalFrame::Array => {
                let elem = vals.pop().unwrap_or(ZirType::Unit);
                vals.push(ZirType::Array(Box::new(elem)));
            }
            DualPrimalFrame::Function(np, nr) => {
                let r_start = vals.len().saturating_sub(nr);
                let d_res = vals.split_off(r_start);
                let p_start = vals.len().saturating_sub(np);
                let d_params = vals.split_off(p_start);
                vals.push(dual_function_zir_type(
                    &d_params,
                    &d_res,
                    may_kink,
                    not_diff_atom,
                ));
            }
        }
    }
    vals.pop().unwrap_or(ZirType::Unit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;

    #[test]
    fn attach_not_diff_handles_none_atom_and_existing_scalar_union() {
        let mut interner = Interner::new();
        let nd = interner.intern("notDifferentiable");
        let other = interner.intern("divByZero");
        let fa = interner.intern("a");

        assert_eq!(attach_not_diff_atom(ZirType::F64, None), ZirType::F64);
        let u = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(other))]);
        let attached = attach_not_diff_atom(u, Some(nd));
        assert_eq!(
            attached,
            ZirType::Union(vec![
                ZirType::F64,
                ZirType::Atom(Some(other)),
                ZirType::Atom(Some(nd)),
            ])
        );
        let rec = ZirType::Record(vec![(fa, ZirType::F64)]);
        let rec_nd = attach_not_diff_atom(rec.clone(), Some(nd));
        assert!(type_has_atom_union(&rec_nd));
        assert_eq!(join_tangent_types(&rec, &rec_nd, Some(nd)), rec_nd);
    }
}
